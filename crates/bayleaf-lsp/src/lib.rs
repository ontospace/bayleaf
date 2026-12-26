mod analysis;
pub mod json;
pub mod protocol;
mod server;

use std::collections::HashMap;
use std::io::{self, BufRead, Write};
use std::path::PathBuf;
use std::sync::mpsc::{self, Sender};
use std::thread;

use bayleaf_core::{
    DafnyOptions, Diagnostic, ExitValue, FileId, Severity, SourceFile, SourceMap, Span,
};
use bayleaf_resolve::{ResolvedProgram, VarDeclHir};

use analysis::{AnalysisInputs, Findings, IncludeSet};
use json::Json;
use protocol::{read_message, write_message};
use server::{Event, RequestOrder, serve, verify_job};

const JSONRPC_METHOD_NOT_FOUND: i64 = -32601;

#[derive(Debug, Clone)]
struct LspDiag {
    start_line: usize,
    start_char: usize,
    end_line: usize,
    end_char: usize,
    severity: i64,
    message: String,
}

#[derive(Debug, Clone)]
struct SymbolEntry {
    name: String,
    full_name: String,
    detail: String,
    kind: i64,
    start_line: usize,
    start_char: usize,
    end_line: usize,
    end_char: usize,
    verifiable: bool,
}

struct DocumentState {
    text: String,
    version: i64,
    symbols: Vec<SymbolEntry>,
    /// Identifies the analysis of this text, also across a close and reopen.
    revision: u64,
    inputs: AnalysisInputs,
    includes: Option<IncludeSet>,
    /// The published result; `None` while verification is pending.
    findings: Option<Findings>,
}

struct CursorWord {
    simple: String,
    qualified: String,
}

/// Start the Dafny Language Server Protocol (LSP) stdio loop.
///
/// Requests are answered while verification runs.
#[must_use]
pub fn run_stdio_server(opts: &DafnyOptions) -> ExitValue {
    let (events, inbox) = mpsc::channel();
    // Detached: a client can keep stdin open after the server decides to stop.
    let reader_events = events.clone();
    let reader = thread::Builder::new()
        .name("lsp-reader".to_owned())
        .spawn(move || {
            read_events(&mut io::BufReader::new(io::stdin()), &reader_events);
        });
    if reader.is_err() {
        return ExitValue::DafnyError;
    }
    let mut writer = io::stdout().lock();
    serve(
        opts,
        RequestOrder::Interactive,
        events,
        inbox,
        &mut writer,
        &|job| verify_job(opts, job),
    )
}

/// Run the LSP JSON-RPC server against arbitrary buffered input/output streams.
///
/// This is for scripted sessions: each message waits until the diagnostics of the text before it
/// are published, so the transcript does not depend on timing. After a write error, this returns
/// when `reader` delivers its next message or ends.
pub fn run_server_io(
    opts: &DafnyOptions,
    reader: &mut (impl BufRead + Send),
    writer: &mut impl Write,
) -> ExitValue {
    let (events, inbox) = mpsc::channel();
    thread::scope(|scope| {
        let reader_events = events.clone();
        scope.spawn(move || read_events(reader, &reader_events));
        serve(
            opts,
            RequestOrder::AfterVerification,
            events,
            inbox,
            writer,
            &|job| verify_job(opts, job),
        )
    })
}

/// Forward messages until `exit`, the end of the input, or a server that stopped listening.
fn read_events(reader: &mut impl BufRead, events: &Sender<Event>) {
    loop {
        let (event, is_last) = match read_message(reader) {
            Ok(Some(msg)) => {
                let is_exit = msg.get("method").and_then(Json::as_str) == Some("exit");
                (Event::Message(msg), is_exit)
            }
            Ok(None) => (Event::InputClosed, true),
            Err(_) => (Event::InputBroken, true),
        };
        if events.send(event).is_err() || is_last {
            return;
        }
    }
}

/// Exit value for a closed stream or `exit` notification: success only after `shutdown`.
const fn exit_status(shutdown_requested: bool) -> ExitValue {
    if shutdown_requested {
        ExitValue::Success
    } else {
        ExitValue::DafnyError
    }
}

fn document_uri(params: Option<&Json>) -> Option<&str> {
    params?.get("textDocument")?.get("uri")?.as_str()
}

fn uri_to_path(uri: &str) -> Option<PathBuf> {
    let rest = uri.strip_prefix("file://")?;
    let raw_path = rest
        .strip_prefix("localhost")
        .filter(|tail| tail.starts_with('/'))
        .unwrap_or(rest);
    let decoded = percent_decode(raw_path);
    Some(PathBuf::from(decoded))
}

fn percent_decode(input: &str) -> String {
    let bytes = input.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut idx = 0_usize;
    while let Some(&b) = bytes.get(idx) {
        if b == b'%'
            && let Some(&h1) = bytes.get(idx + 1)
            && let Some(&h2) = bytes.get(idx + 2)
            && let (Some(d1), Some(d2)) = (hex_val(h1), hex_val(h2))
        {
            out.push((d1 << 4) | d2);
            idx += 3;
            continue;
        }
        out.push(b);
        idx += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

const fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn publish_doc_status(
    writer: &mut impl Write,
    uri: &str,
    version: i64,
    symbols: &[SymbolEntry],
    findings: &Findings,
) -> io::Result<()> {
    let diag_json: Vec<Json> = findings
        .diags
        .iter()
        .map(|d| {
            Json::object(vec![
                (
                    "range",
                    make_range(d.start_line, d.start_char, d.end_line, d.end_char),
                ),
                ("severity", Json::Int(d.severity)),
                ("source", Json::Str("bayleaf".to_owned())),
                ("message", Json::Str(d.message.clone())),
            ])
        })
        .collect();
    publish_diagnostics(writer, uri, diag_json)?;

    let gutter_items: Vec<Json> = symbols
        .iter()
        .filter(|s| s.verifiable)
        .map(|s| {
            // Dafny's `PublishedVerificationStatus`: `Error` or `Correct`.
            let status = if findings.failed_members.contains(&s.full_name) {
                4
            } else {
                5
            };
            Json::object(vec![
                (
                    "nameRange",
                    make_range(s.start_line, s.start_char, s.end_line, s.end_char),
                ),
                ("status", Json::Int(status)),
            ])
        })
        .collect();
    send_notification(
        writer,
        "dafny/textDocument/symbolStatus",
        Json::object(vec![
            ("uri", Json::Str(uri.to_owned())),
            ("version", Json::Int(version)),
            ("namedVerifiables", Json::Array(gutter_items)),
        ]),
    )
}

fn publish_diagnostics(writer: &mut impl Write, uri: &str, diags: Vec<Json>) -> io::Result<()> {
    send_notification(
        writer,
        "textDocument/publishDiagnostics",
        Json::object(vec![
            ("uri", Json::Str(uri.to_owned())),
            ("diagnostics", Json::Array(diags)),
        ]),
    )
}

fn format_params(params: &[VarDeclHir]) -> String {
    params
        .iter()
        .map(|p| format!("{}: {}", p.name, p.ty))
        .collect::<Vec<_>>()
        .join(", ")
}

fn qualify_symbol(module_path: &[String], name: &str) -> String {
    if module_path.is_empty() {
        name.to_owned()
    } else {
        format!("{}.{name}", module_path.join("."))
    }
}

fn collect_symbols(
    resolved: &ResolvedProgram,
    root_file_id: FileId,
    sources: &SourceMap,
    out: &mut Vec<SymbolEntry>,
) {
    collect_type_symbols(resolved, root_file_id, sources, out);
    collect_callable_symbols(resolved, root_file_id, sources, out);
}

fn collect_type_symbols(
    resolved: &ResolvedProgram,
    root_file_id: FileId,
    sources: &SourceMap,
    out: &mut Vec<SymbolEntry>,
) {
    let datatypes = resolved
        .datatypes
        .iter()
        .map(|d| (d.span, &d.module_path, &d.name, "datatype", 23));
    let classes = resolved
        .classes
        .iter()
        .map(|c| (c.span, &c.module_path, &c.name, "class", 5));
    let traits = resolved
        .traits
        .iter()
        .map(|t| (t.span, &t.module_path, &t.name, "trait", 11));
    for (span, module_path, name, keyword, kind) in datatypes.chain(classes).chain(traits) {
        if span.file != root_file_id {
            continue;
        }
        let full_name = qualify_symbol(module_path, name);
        let (sl, sc, el, ec) = span_to_lsp(span, sources);
        out.push(SymbolEntry {
            name: name.clone(),
            full_name: full_name.clone(),
            detail: format!("{keyword} {full_name}"),
            kind,
            start_line: sl,
            start_char: sc,
            end_line: el,
            end_char: ec,
            verifiable: false,
        });
    }
}

fn collect_callable_symbols(
    resolved: &ResolvedProgram,
    root_file_id: FileId,
    sources: &SourceMap,
    out: &mut Vec<SymbolEntry>,
) {
    for f in &resolved.functions {
        if !f.is_included && f.file_id == root_file_id {
            let (sl, sc, el, ec) = span_to_lsp(f.span, sources);
            out.push(SymbolEntry {
                name: f.name.clone(),
                full_name: f.full_name.clone(),
                detail: format!(
                    "function {}({}): {}",
                    f.full_name,
                    format_params(&f.params),
                    f.return_ty
                ),
                kind: 12,
                start_line: sl,
                start_char: sc,
                end_line: el,
                end_char: ec,
                verifiable: true,
            });
        }
    }
    for m in &resolved.methods {
        if !m.is_included && m.file_id == root_file_id {
            let (sl, sc, el, ec) = span_to_lsp(m.span, sources);
            out.push(SymbolEntry {
                name: m.name.clone(),
                full_name: m.full_name.clone(),
                detail: format!("method {}({})", m.full_name, format_params(&m.params)),
                kind: 6,
                start_line: sl,
                start_char: sc,
                end_line: el,
                end_char: ec,
                verifiable: true,
            });
        }
    }
}

fn build_document_symbols(state: Option<&DocumentState>) -> Json {
    let Some(doc) = state else {
        return Json::Array(Vec::new());
    };
    let items: Vec<Json> = doc
        .symbols
        .iter()
        .map(|s| {
            let rng = make_range(s.start_line, s.start_char, s.end_line, s.end_char);
            Json::object(vec![
                ("name", Json::Str(s.name.clone())),
                ("detail", Json::Str(s.detail.clone())),
                ("kind", Json::Int(s.kind)),
                ("range", rng.clone()),
                ("selectionRange", rng),
            ])
        })
        .collect();
    Json::Array(items)
}

fn find_symbol<'a>(doc: &'a DocumentState, word: &CursorWord) -> Option<&'a SymbolEntry> {
    doc.symbols
        .iter()
        .find(|s| s.full_name == word.qualified)
        .or_else(|| {
            let suffix = format!(".{}", word.qualified);
            doc.symbols.iter().find(|s| s.full_name.ends_with(&suffix))
        })
        .or_else(|| {
            doc.symbols
                .iter()
                .find(|s| s.full_name == word.simple || s.name == word.simple)
        })
}

fn handle_hover(docs: &HashMap<String, DocumentState>, params: Option<&Json>) -> Json {
    let Some((_, doc, word)) = lookup_word_at_cursor(docs, params) else {
        return Json::Null;
    };
    let Some(sym) = find_symbol(doc, &word) else {
        return Json::Null;
    };
    Json::object(vec![(
        "contents",
        Json::object(vec![
            ("kind", Json::Str("markdown".to_owned())),
            ("value", Json::Str(format!("```dafny\n{}\n```", sym.detail))),
        ]),
    )])
}

fn handle_definition(docs: &HashMap<String, DocumentState>, params: Option<&Json>) -> Json {
    let Some((uri, doc, word)) = lookup_word_at_cursor(docs, params) else {
        return Json::Null;
    };
    let Some(sym) = find_symbol(doc, &word) else {
        return Json::Null;
    };
    Json::object(vec![
        ("uri", Json::Str(uri)),
        (
            "range",
            make_range(sym.start_line, sym.start_char, sym.end_line, sym.end_char),
        ),
    ])
}

fn lookup_word_at_cursor<'a>(
    docs: &'a HashMap<String, DocumentState>,
    params: Option<&Json>,
) -> Option<(String, &'a DocumentState, CursorWord)> {
    let p = params?;
    let uri = document_uri(params)?.to_owned();
    let doc = docs.get(&uri)?;
    let pos = p.get("position")?;
    let line_idx = usize::try_from(pos.get("line")?.as_i64()?).ok()?;
    let utf16_col = usize::try_from(pos.get("character")?.as_i64()?).ok()?;
    let line = doc.text.split('\n').nth(line_idx)?.trim_end_matches('\r');
    let chars: Vec<char> = line.chars().collect();
    let mut utf16_acc = 0_usize;
    let target_char_idx = chars
        .iter()
        .position(|ch| {
            utf16_acc += ch.len_utf16();
            utf16_col < utf16_acc
        })
        .unwrap_or(chars.len());

    let anchor = target_char_idx.min(chars.len().saturating_sub(1));
    let mut start = anchor;
    while start > 0 && chars.get(start - 1).is_some_and(|c| is_ident_char(*c)) {
        start -= 1;
    }
    let mut end = anchor;
    while end < chars.len() && chars.get(end).is_some_and(|c| is_ident_char(*c)) {
        end += 1;
    }
    let simple: String = chars.get(start..end)?.iter().collect();
    if simple.is_empty() {
        return None;
    }

    let mut q_start = start;
    while q_start >= 2
        && chars.get(q_start - 1) == Some(&'.')
        && chars.get(q_start - 2).is_some_and(|c| is_ident_char(*c))
    {
        q_start -= 2;
        while q_start > 0 && chars.get(q_start - 1).is_some_and(|c| is_ident_char(*c)) {
            q_start -= 1;
        }
    }
    let qualified: String = chars.get(q_start..end)?.iter().collect();

    Some((uri, doc, CursorWord { simple, qualified }))
}

const fn is_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '\'' || c == '?'
}

fn diag_to_lsp(d: &Diagnostic, sources: &SourceMap) -> LspDiag {
    let (sl, sc, el, ec) = span_to_lsp(d.span, sources);
    let severity = match d.severity {
        Severity::Error => 1,
        Severity::Warning => 2,
        Severity::Info => 3,
    };
    LspDiag {
        start_line: sl,
        start_char: sc,
        end_line: el,
        end_char: ec,
        severity,
        message: d.message.clone(),
    }
}

fn span_to_lsp(span: Span, sources: &SourceMap) -> (usize, usize, usize, usize) {
    sources
        .get(span.file)
        .map_or((0, 0, 0, 1), |f: &SourceFile| {
            let span = sources.reported(span);
            let s = f.line_col(span.start);
            let e = f.line_col(span.end.max(span.start));
            let sl = usize::try_from(s.line.saturating_sub(1)).unwrap_or(0);
            let sc = usize::try_from(s.col_zero_based).unwrap_or(0);
            let el = usize::try_from(e.line.saturating_sub(1)).unwrap_or(0);
            let ec_raw = usize::try_from(e.col_zero_based).unwrap_or(0);
            let ec = if el == sl { ec_raw.max(sc) } else { ec_raw };
            (sl, sc, el, ec)
        })
}

fn make_range(sl: usize, sc: usize, el: usize, ec: usize) -> Json {
    Json::object(vec![
        (
            "start",
            Json::object(vec![
                ("line", Json::Int(i64::try_from(sl).unwrap_or(0))),
                ("character", Json::Int(i64::try_from(sc).unwrap_or(0))),
            ]),
        ),
        (
            "end",
            Json::object(vec![
                ("line", Json::Int(i64::try_from(el).unwrap_or(0))),
                ("character", Json::Int(i64::try_from(ec).unwrap_or(0))),
            ]),
        ),
    ])
}

fn send_response(writer: &mut impl Write, id: Json, result: Json) -> io::Result<()> {
    let msg = Json::object(vec![
        ("jsonrpc", Json::Str("2.0".to_owned())),
        ("id", id),
        ("result", result),
    ]);
    write_message(writer, &msg)
}

fn send_error_response(
    writer: &mut impl Write,
    id: Json,
    code: i64,
    message: &str,
) -> io::Result<()> {
    let msg = Json::object(vec![
        ("jsonrpc", Json::Str("2.0".to_owned())),
        ("id", id),
        (
            "error",
            Json::object(vec![
                ("code", Json::Int(code)),
                ("message", Json::Str(message.to_owned())),
            ]),
        ),
    ]);
    write_message(writer, &msg)
}

fn send_notification(writer: &mut impl Write, method: &str, params: Json) -> io::Result<()> {
    let msg = Json::object(vec![
        ("jsonrpc", Json::Str("2.0".to_owned())),
        ("method", Json::Str(method.to_owned())),
        ("params", params),
    ]);
    write_message(writer, &msg)
}

#[cfg(test)]
mod tests {
    use std::io::Cursor;

    use super::*;

    fn frame(msg: &Json) -> Vec<u8> {
        let mut buf = Vec::new();
        write_message(&mut buf, msg).expect("frame write");
        buf
    }

    struct FailingWriter;

    impl Write for FailingWriter {
        fn write(&mut self, _buf: &[u8]) -> io::Result<usize> {
            Err(io::Error::new(io::ErrorKind::BrokenPipe, "broken pipe"))
        }

        fn flush(&mut self) -> io::Result<()> {
            Err(io::Error::new(io::ErrorKind::BrokenPipe, "broken pipe"))
        }
    }

    #[test]
    fn json_roundtrip_floats_surrogates_depth_and_whitespace() {
        let obj = Json::object(vec![
            ("ok", Json::Bool(true)),
            ("num", Json::Int(-42)),
            ("flt", Json::Float(1.25)),
            ("text", Json::Str("line1\n\"quoted\"\\u".to_owned())),
            ("arr", Json::Array(vec![Json::Null, Json::Int(7)])),
        ]);
        let raw = obj.to_json_string();
        let parsed = json::parse_json(&raw).expect("parse roundtrip");
        assert_eq!(parsed, obj);

        let emoji = json::parse_json("\"\\uD83D\\uDE00\"").expect("surrogate pair");
        assert_eq!(emoji, Json::Str("😀".to_owned()));

        assert!(json::parse_json("\u{00A0}1").is_err());
        assert_eq!(
            json::parse_json(" \t\r\n1.5e2\n").expect("ws"),
            Json::Float(150.0)
        );

        let deep_ok = format!("{}1{}", "[".repeat(256), "]".repeat(256));
        assert!(json::parse_json(&deep_ok).is_ok());
        let deep_err = format!("{}1{}", "[".repeat(257), "]".repeat(257));
        assert!(json::parse_json(&deep_err).is_err());
    }

    #[test]
    fn protocol_enforces_64_mib_cap() {
        let oversized = b"Content-Length: 67108865\r\n\r\n";
        let mut cursor = Cursor::new(&oversized[..]);
        let err = read_message(&mut cursor).expect_err("oversized content length must fail");
        assert_eq!(err.kind(), io::ErrorKind::InvalidData);
    }

    #[test]
    fn lsp_severity_span_utf16_qualified_uri_and_errors() {
        let mut sm = SourceMap::new();
        let fid = sm.add_file(
            "/tmp/a%20b.dfy",
            false,
            "method M() {\n  var x := 1;\n}".to_owned(),
        );
        let warn = Diagnostic::warning(Span::new(fid, 2, 16), "warn");
        let lsp_w = diag_to_lsp(&warn, &sm);
        assert_eq!(lsp_w.severity, 2);
        assert_eq!(lsp_w.start_line, 0);
        assert_eq!(lsp_w.end_line, 1);
        assert!(lsp_w.end_char < lsp_w.start_char || lsp_w.end_line > lsp_w.start_line);

        let zero_span = Span::new(fid, 5, 5);
        let (sl, sc, el, ec) = span_to_lsp(zero_span, &sm);
        assert_eq!((sl, sc, el), (0, 5, 0));
        assert!(ec >= sc);

        assert_eq!(
            uri_to_path("file:///tmp/my%20dir/test%2B1.dfy"),
            Some(PathBuf::from("/tmp/my dir/test+1.dfy"))
        );

        let init = frame(&Json::object(vec![
            ("jsonrpc", Json::Str("2.0".to_owned())),
            ("id", Json::Int(1)),
            ("method", Json::Str("initialize".to_owned())),
        ]));
        let mut reader = Cursor::new(init);
        let mut failing = FailingWriter;
        assert_eq!(
            run_server_io(&DafnyOptions::default(), &mut reader, &mut failing),
            ExitValue::DafnyError
        );
    }

    #[test]
    fn lsp_qualified_lookup_utf16_cursor_and_unknown_method() {
        let src = concat!(
            "module M1 { function Foo(x: int): int { x + 1 } }\n",
            "module M2 { function Foo(x: int): int { x + 2 } }\n",
            "method Main() { var s := \"😀\"; var y := M2.Foo(1); }\n",
        );
        let uri = "file:///tmp/qual%20test.dfy";
        let mut input = Vec::new();
        input.extend(frame(&Json::object(vec![
            ("jsonrpc", Json::Str("2.0".to_owned())),
            ("method", Json::Str("textDocument/didOpen".to_owned())),
            (
                "params",
                Json::object(vec![(
                    "textDocument",
                    Json::object(vec![
                        ("uri", Json::Str(uri.to_owned())),
                        ("version", Json::Int(1)),
                        ("text", Json::Str(src.to_owned())),
                    ]),
                )]),
            ),
        ])));
        // Line 2: `method Main() { var s := "😀"; var y := M2.Foo(1); }`
        // UTF-16 offset of `Foo` in `M2.Foo`: prefix is 44 chars with 1 emoji (+1 UTF-16) = 45.
        input.extend(frame(&Json::object(vec![
            ("jsonrpc", Json::Str("2.0".to_owned())),
            ("id", Json::Int(2)),
            ("method", Json::Str("textDocument/hover".to_owned())),
            (
                "params",
                Json::object(vec![
                    (
                        "textDocument",
                        Json::object(vec![("uri", Json::Str(uri.to_owned()))]),
                    ),
                    (
                        "position",
                        Json::object(vec![("line", Json::Int(2)), ("character", Json::Int(45))]),
                    ),
                ]),
            ),
        ])));
        input.extend(frame(&Json::object(vec![
            ("jsonrpc", Json::Str("2.0".to_owned())),
            ("id", Json::Int(3)),
            ("method", Json::Str("custom/unknown".to_owned())),
        ])));
        input.extend(frame(&Json::object(vec![
            ("jsonrpc", Json::Str("2.0".to_owned())),
            ("id", Json::Int(4)),
            ("method", Json::Str("shutdown".to_owned())),
        ])));
        input.extend(frame(&Json::object(vec![
            ("jsonrpc", Json::Str("2.0".to_owned())),
            ("method", Json::Str("exit".to_owned())),
        ])));

        let opts = DafnyOptions {
            no_cache: true,
            ..DafnyOptions::default()
        };
        let mut reader = Cursor::new(input);
        let mut output = Vec::new();
        assert_eq!(
            run_server_io(&opts, &mut reader, &mut output),
            ExitValue::Success
        );

        let mut out_reader = Cursor::new(output);
        let mut messages = Vec::new();
        while let Some(msg) = read_message(&mut out_reader).expect("read out") {
            messages.push(msg);
        }
        // 0: publishDiagnostics, 1: symbolStatus, 2: hover, 3: unknown error, 4: shutdown
        let hover_val = messages[2]
            .get("result")
            .and_then(|r| r.get("contents"))
            .and_then(|c| c.get("value"))
            .and_then(Json::as_str)
            .expect("hover");
        assert!(
            hover_val.contains("function M2.Foo(x: int): int"),
            "{hover_val}"
        );

        let err_code = messages[3]
            .get("error")
            .and_then(|e| e.get("code"))
            .and_then(Json::as_i64);
        assert_eq!(err_code, Some(-32601));
    }

    #[test]
    #[allow(clippy::too_many_lines)]
    fn lsp_lifecycle_diagnostics_gutter_symbols_hover_definition() {
        let broken = "function Inc(x: int): int { x + 1 }\nlemma Broken(x: int) ensures x > 0 {}\n";
        let fixed =
            "function Inc(x: int): int { x + 1 }\nlemma Fixed(x: int) ensures Inc(x) == x + 1 {}\n";

        let mut input = Vec::new();
        input.extend(frame(&Json::object(vec![
            ("jsonrpc", Json::Str("2.0".to_owned())),
            ("id", Json::Int(1)),
            ("method", Json::Str("initialize".to_owned())),
            ("params", Json::object(vec![])),
        ])));
        input.extend(frame(&Json::object(vec![
            ("jsonrpc", Json::Str("2.0".to_owned())),
            ("method", Json::Str("initialized".to_owned())),
            ("params", Json::object(vec![])),
        ])));
        input.extend(frame(&Json::object(vec![
            ("jsonrpc", Json::Str("2.0".to_owned())),
            ("method", Json::Str("textDocument/didOpen".to_owned())),
            (
                "params",
                Json::object(vec![(
                    "textDocument",
                    Json::object(vec![
                        ("uri", Json::Str("file:///tmp/lsp_test.dfy".to_owned())),
                        ("version", Json::Int(1)),
                        ("text", Json::Str(broken.to_owned())),
                    ]),
                )]),
            ),
        ])));
        input.extend(frame(&Json::object(vec![
            ("jsonrpc", Json::Str("2.0".to_owned())),
            ("id", Json::Int(2)),
            (
                "method",
                Json::Str("textDocument/documentSymbol".to_owned()),
            ),
            (
                "params",
                Json::object(vec![(
                    "textDocument",
                    Json::object(vec![(
                        "uri",
                        Json::Str("file:///tmp/lsp_test.dfy".to_owned()),
                    )]),
                )]),
            ),
        ])));
        input.extend(frame(&Json::object(vec![
            ("jsonrpc", Json::Str("2.0".to_owned())),
            ("method", Json::Str("textDocument/didChange".to_owned())),
            (
                "params",
                Json::object(vec![
                    (
                        "textDocument",
                        Json::object(vec![
                            ("uri", Json::Str("file:///tmp/lsp_test.dfy".to_owned())),
                            ("version", Json::Int(2)),
                        ]),
                    ),
                    (
                        "contentChanges",
                        Json::Array(vec![Json::object(vec![(
                            "text",
                            Json::Str(fixed.to_owned()),
                        )])]),
                    ),
                ]),
            ),
        ])));
        input.extend(frame(&Json::object(vec![
            ("jsonrpc", Json::Str("2.0".to_owned())),
            ("id", Json::Int(3)),
            ("method", Json::Str("textDocument/hover".to_owned())),
            (
                "params",
                Json::object(vec![
                    (
                        "textDocument",
                        Json::object(vec![(
                            "uri",
                            Json::Str("file:///tmp/lsp_test.dfy".to_owned()),
                        )]),
                    ),
                    (
                        "position",
                        Json::object(vec![("line", Json::Int(1)), ("character", Json::Int(29))]),
                    ),
                ]),
            ),
        ])));
        input.extend(frame(&Json::object(vec![
            ("jsonrpc", Json::Str("2.0".to_owned())),
            ("id", Json::Int(4)),
            ("method", Json::Str("textDocument/definition".to_owned())),
            (
                "params",
                Json::object(vec![
                    (
                        "textDocument",
                        Json::object(vec![(
                            "uri",
                            Json::Str("file:///tmp/lsp_test.dfy".to_owned()),
                        )]),
                    ),
                    (
                        "position",
                        Json::object(vec![("line", Json::Int(1)), ("character", Json::Int(29))]),
                    ),
                ]),
            ),
        ])));
        input.extend(frame(&Json::object(vec![
            ("jsonrpc", Json::Str("2.0".to_owned())),
            ("id", Json::Int(5)),
            ("method", Json::Str("shutdown".to_owned())),
        ])));
        input.extend(frame(&Json::object(vec![
            ("jsonrpc", Json::Str("2.0".to_owned())),
            ("method", Json::Str("exit".to_owned())),
        ])));

        let opts = DafnyOptions {
            no_cache: true,
            ..DafnyOptions::default()
        };
        let mut reader = Cursor::new(input);
        let mut output = Vec::new();
        let exit = run_server_io(&opts, &mut reader, &mut output);
        assert_eq!(exit, ExitValue::Success);

        let mut out_reader = Cursor::new(output);
        let mut messages = Vec::new();
        while let Some(msg) = read_message(&mut out_reader).expect("read out") {
            messages.push(msg);
        }

        // 1: initialize, 2-3: didOpen diags + gutter, 4: documentSymbol, 5-6: didChange diags + gutter, 7: hover, 8: definition, 9: shutdown
        assert_eq!(messages.len(), 9, "msgs={messages:?}");
        assert!(
            messages[0]
                .get("result")
                .and_then(|r| r.get("capabilities"))
                .is_some()
        );

        let diags_open = messages[1]
            .get("params")
            .and_then(|p| p.get("diagnostics"))
            .and_then(Json::as_array)
            .expect("open diags");
        assert!(
            !diags_open.is_empty(),
            "broken lemma must report diagnostic"
        );

        let syms = messages[3]
            .get("result")
            .and_then(Json::as_array)
            .expect("symbols");
        assert_eq!(syms.len(), 2);

        let diags_fixed = messages[4]
            .get("params")
            .and_then(|p| p.get("diagnostics"))
            .and_then(Json::as_array)
            .expect("fixed diags");
        assert!(diags_fixed.is_empty(), "fixed lemma must clear diagnostics");

        let gutter_fixed = messages[5]
            .get("params")
            .and_then(|p| p.get("namedVerifiables"))
            .and_then(Json::as_array)
            .expect("gutter");
        assert!(
            gutter_fixed
                .iter()
                .all(|g| g.get("status") == Some(&Json::Int(5))),
            "all verifiables verified: {gutter_fixed:?}"
        );

        let hover_val = messages[6]
            .get("result")
            .and_then(|r| r.get("contents"))
            .and_then(|c| c.get("value"))
            .and_then(Json::as_str)
            .expect("hover markdown");
        assert!(hover_val.contains("function Inc"), "hover={hover_val}");

        let def_line = messages[7]
            .get("result")
            .and_then(|r| r.get("range"))
            .and_then(|rng| rng.get("start"))
            .and_then(|s| s.get("line"))
            .and_then(Json::as_i64);
        assert_eq!(def_line, Some(0));
    }
}
