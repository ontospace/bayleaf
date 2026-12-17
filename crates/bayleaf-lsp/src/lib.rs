pub mod json;
pub mod protocol;

use std::collections::{BTreeSet, HashMap};
use std::io::{self, BufRead, Write};
use std::path::PathBuf;

use bayleaf_boogie::translate_to_boogie;
use bayleaf_core::{DafnyOptions, Diagnostic, ExitValue, SourceFile, SourceMap, Span};
use bayleaf_resolve::{ResolvedProgram, resolve_units};
use bayleaf_rewrite::rewrite_program;
use bayleaf_smt::{Z3Status, solve_vcs_detailed};
use bayleaf_syntax::{LoadedUnit, lex, parse};
use bayleaf_vc::generate_vcs;

use json::Json;
use protocol::{read_message, write_message};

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

#[derive(Debug, Clone)]
struct DocumentState {
    text: String,
    version: i64,
    symbols: Vec<SymbolEntry>,
}

/// Start the Dafny Language Server Protocol (LSP) stdio loop.
#[must_use]
pub fn run_stdio_server(opts: &DafnyOptions) -> ExitValue {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = stdin.lock();
    let mut writer = stdout.lock();
    run_server_io(opts, &mut reader, &mut writer)
}

/// Run the LSP JSON-RPC server against arbitrary buffered input/output streams.
#[allow(clippy::too_many_lines)]
pub fn run_server_io(
    opts: &DafnyOptions,
    reader: &mut impl BufRead,
    writer: &mut impl Write,
) -> ExitValue {
    let mut docs: HashMap<String, DocumentState> = HashMap::new();
    let mut shutdown_requested = false;

    loop {
        let msg = match read_message(reader) {
            Ok(Some(m)) => m,
            Ok(None) => {
                return if shutdown_requested {
                    ExitValue::Success
                } else {
                    ExitValue::DafnyError
                };
            }
            Err(_) => return ExitValue::DafnyError,
        };

        let id = msg.get("id").cloned();
        let method = msg
            .get("method")
            .and_then(Json::as_str)
            .unwrap_or("")
            .to_owned();
        let params = msg.get("params");

        match method.as_str() {
            "initialize" => {
                if let Some(req_id) = id {
                    let result = Json::object(vec![
                        (
                            "capabilities",
                            Json::object(vec![
                                ("textDocumentSync", Json::Int(1)),
                                ("hoverProvider", Json::Bool(true)),
                                ("definitionProvider", Json::Bool(true)),
                                ("documentSymbolProvider", Json::Bool(true)),
                            ]),
                        ),
                        (
                            "serverInfo",
                            Json::object(vec![
                                ("name", Json::Str("bayleaf-lsp".to_owned())),
                                ("version", Json::Str("0.1.0".to_owned())),
                            ]),
                        ),
                    ]);
                    let _ = send_response(writer, req_id, result);
                }
            }
            "initialized" => {}
            "shutdown" => {
                shutdown_requested = true;
                if let Some(req_id) = id {
                    let _ = send_response(writer, req_id, Json::Null);
                }
            }
            "exit" => {
                return if shutdown_requested {
                    ExitValue::Success
                } else {
                    ExitValue::DafnyError
                };
            }
            "textDocument/didOpen" => {
                if let Some(td) = params.and_then(|p| p.get("textDocument"))
                    && let Some(uri) = td.get("uri").and_then(Json::as_str)
                    && let Some(text) = td.get("text").and_then(Json::as_str)
                {
                    let version = td.get("version").and_then(Json::as_i64).unwrap_or(0);
                    analyze_and_publish(opts, &mut docs, uri, version, text, writer);
                }
            }
            "textDocument/didChange" => {
                if let Some(p) = params
                    && let Some(td) = p.get("textDocument")
                    && let Some(uri) = td.get("uri").and_then(Json::as_str)
                    && let Some(changes) = p.get("contentChanges").and_then(Json::as_array)
                    && let Some(last) = changes.last()
                    && let Some(text) = last.get("text").and_then(Json::as_str)
                {
                    let version = td.get("version").and_then(Json::as_i64).unwrap_or(0);
                    analyze_and_publish(opts, &mut docs, uri, version, text, writer);
                }
            }
            "textDocument/didSave" => {
                if let Some(p) = params
                    && let Some(td) = p.get("textDocument")
                    && let Some(uri) = td.get("uri").and_then(Json::as_str)
                {
                    let text_override = p.get("text").and_then(Json::as_str).map(str::to_owned);
                    if let Some(existing) = docs.get(uri).cloned() {
                        let next_text = text_override.unwrap_or(existing.text);
                        analyze_and_publish(
                            opts,
                            &mut docs,
                            uri,
                            existing.version,
                            &next_text,
                            writer,
                        );
                    }
                }
            }
            "textDocument/didClose" => {
                if let Some(td) = params.and_then(|p| p.get("textDocument"))
                    && let Some(uri) = td.get("uri").and_then(Json::as_str)
                {
                    docs.remove(uri);
                    let _ = send_notification(
                        writer,
                        "textDocument/publishDiagnostics",
                        Json::object(vec![
                            ("uri", Json::Str(uri.to_owned())),
                            ("diagnostics", Json::Array(Vec::new())),
                        ]),
                    );
                }
            }
            "textDocument/documentSymbol" => {
                if let Some(req_id) = id {
                    let uri = params
                        .and_then(|p| p.get("textDocument"))
                        .and_then(|td| td.get("uri"))
                        .and_then(Json::as_str)
                        .unwrap_or("");
                    let result = build_document_symbols(docs.get(uri));
                    let _ = send_response(writer, req_id, result);
                }
            }
            "textDocument/hover" => {
                if let Some(req_id) = id {
                    let result = handle_hover(&docs, params);
                    let _ = send_response(writer, req_id, result);
                }
            }
            "textDocument/definition" => {
                if let Some(req_id) = id {
                    let result = handle_definition(&docs, params);
                    let _ = send_response(writer, req_id, result);
                }
            }
            _ => {
                if let Some(req_id) = id {
                    let _ = send_response(writer, req_id, Json::Null);
                }
            }
        }
    }
}

fn analyze_and_publish(
    opts: &DafnyOptions,
    docs: &mut HashMap<String, DocumentState>,
    uri: &str,
    version: i64,
    text: &str,
    writer: &mut impl Write,
) {
    let label = uri.strip_prefix("file://").unwrap_or(uri);
    let mut sources = SourceMap::new();
    let file_id = sources.add_file(label, true, text.to_owned());

    let (tokens, lex_diags) = lex(file_id, text, opts.unicode_char);
    let (program, parse_diags) = parse(file_id, &tokens, opts);

    let mut lsp_diags = Vec::new();
    let mut symbols = Vec::new();
    let mut failed_members = BTreeSet::new();

    if !lex_diags.is_empty() || !parse_diags.is_empty() {
        for d in lex_diags.iter().chain(parse_diags.iter()) {
            lsp_diags.push(diag_to_lsp(d, &sources));
        }
    } else {
        let unit = LoadedUnit {
            file_id,
            path: PathBuf::from(label),
            is_root: true,
            is_library: false,
            program,
        };
        match resolve_units(&[unit], opts) {
            Err(diags) => {
                for d in &diags {
                    lsp_diags.push(diag_to_lsp(d, &sources));
                }
            }
            Ok(resolved) => {
                collect_symbols(&resolved, &sources, &mut symbols);
                if let Ok(rewritten) = rewrite_program(&resolved, opts) {
                    let boogie = translate_to_boogie(&rewritten, opts);
                    let vcs = generate_vcs(&boogie, opts, &sources);
                    let report = solve_vcs_detailed(&vcs, opts);
                    for (vc, res) in vcs.iter().zip(report.results.iter()) {
                        if res.status != Z3Status::Unsat {
                            failed_members.insert(vc.member_name.clone());
                            if res.failing_assertions.is_empty() {
                                let d = Diagnostic::error(vc.span, "verification failed");
                                lsp_diags.push(diag_to_lsp(&d, &sources));
                            } else {
                                for &idx in &res.failing_assertions {
                                    if let Some(meta) = vc.assertions.get(idx) {
                                        let d = Diagnostic::error(meta.span, meta.message.clone());
                                        lsp_diags.push(diag_to_lsp(&d, &sources));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    docs.insert(
        uri.to_owned(),
        DocumentState {
            text: text.to_owned(),
            version,
            symbols: symbols.clone(),
        },
    );

    publish_doc_status(writer, uri, version, lsp_diags, symbols, &failed_members);
}

fn publish_doc_status(
    writer: &mut impl Write,
    uri: &str,
    version: i64,
    lsp_diags: Vec<LspDiag>,
    symbols: Vec<SymbolEntry>,
    failed_members: &BTreeSet<String>,
) {
    let diag_json: Vec<Json> = lsp_diags
        .into_iter()
        .map(|d| {
            Json::object(vec![
                (
                    "range",
                    make_range(d.start_line, d.start_char, d.end_line, d.end_char),
                ),
                ("severity", Json::Int(d.severity)),
                ("source", Json::Str("bayleaf".to_owned())),
                ("message", Json::Str(d.message)),
            ])
        })
        .collect();
    let _ = send_notification(
        writer,
        "textDocument/publishDiagnostics",
        Json::object(vec![
            ("uri", Json::Str(uri.to_owned())),
            ("diagnostics", Json::Array(diag_json)),
        ]),
    );

    let gutter_items: Vec<Json> = symbols
        .into_iter()
        .filter(|s| s.verifiable)
        .map(|s| {
            let status = if failed_members.contains(&s.full_name) {
                5
            } else {
                4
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
    let _ = send_notification(
        writer,
        "dafny/verification/symbolStatus",
        Json::object(vec![
            ("uri", Json::Str(uri.to_owned())),
            ("version", Json::Int(version)),
            ("namedVerifiables", Json::Array(gutter_items)),
        ]),
    );
}

fn collect_symbols(resolved: &ResolvedProgram, sources: &SourceMap, out: &mut Vec<SymbolEntry>) {
    for dt in &resolved.datatypes {
        let (sl, sc, el, ec) = span_to_lsp(dt.span, sources);
        out.push(SymbolEntry {
            name: dt.name.clone(),
            full_name: dt.name.clone(),
            detail: format!("datatype {}", dt.name),
            kind: 23,
            start_line: sl,
            start_char: sc,
            end_line: el,
            end_char: ec,
            verifiable: false,
        });
    }
    for cls in &resolved.classes {
        let (sl, sc, el, ec) = span_to_lsp(cls.span, sources);
        out.push(SymbolEntry {
            name: cls.name.clone(),
            full_name: cls.name.clone(),
            detail: format!("class {}", cls.name),
            kind: 5,
            start_line: sl,
            start_char: sc,
            end_line: el,
            end_char: ec,
            verifiable: false,
        });
    }
    for tr in &resolved.traits {
        let (sl, sc, el, ec) = span_to_lsp(tr.span, sources);
        out.push(SymbolEntry {
            name: tr.name.clone(),
            full_name: tr.name.clone(),
            detail: format!("trait {}", tr.name),
            kind: 11,
            start_line: sl,
            start_char: sc,
            end_line: el,
            end_char: ec,
            verifiable: false,
        });
    }
    for f in &resolved.functions {
        if !f.is_included {
            let (sl, sc, el, ec) = span_to_lsp(f.span, sources);
            let params: Vec<String> = f
                .params
                .iter()
                .map(|p| format!("{}: {:?}", p.name, p.ty))
                .collect();
            out.push(SymbolEntry {
                name: f.name.clone(),
                full_name: f.full_name.clone(),
                detail: format!(
                    "function {}({}): {:?}",
                    f.full_name,
                    params.join(", "),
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
        if !m.is_included {
            let (sl, sc, el, ec) = span_to_lsp(m.span, sources);
            let params: Vec<String> = m
                .params
                .iter()
                .map(|p| format!("{}: {:?}", p.name, p.ty))
                .collect();
            out.push(SymbolEntry {
                name: m.name.clone(),
                full_name: m.full_name.clone(),
                detail: format!("method {}({})", m.full_name, params.join(", ")),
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

fn handle_hover(docs: &HashMap<String, DocumentState>, params: Option<&Json>) -> Json {
    let Some((uri, doc, word)) = lookup_word_at_cursor(docs, params) else {
        return Json::Null;
    };
    let _ = uri;
    let Some(sym) = doc
        .symbols
        .iter()
        .find(|s| s.name == word || s.full_name == word)
    else {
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
    let Some(sym) = doc
        .symbols
        .iter()
        .find(|s| s.name == word || s.full_name == word)
    else {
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
) -> Option<(String, &'a DocumentState, String)> {
    let p = params?;
    let uri = p.get("textDocument")?.get("uri")?.as_str()?.to_owned();
    let doc = docs.get(&uri)?;
    let pos = p.get("position")?;
    let line_idx = usize::try_from(pos.get("line")?.as_i64()?).ok()?;
    let char_idx = usize::try_from(pos.get("character")?.as_i64()?).ok()?;
    let line = doc.text.lines().nth(line_idx)?;
    let chars: Vec<char> = line.chars().collect();
    if chars.is_empty() {
        return None;
    }
    let anchor = char_idx.min(chars.len().saturating_sub(1));
    let mut start = anchor;
    while start > 0 && is_ident_char(chars[start - 1]) {
        start -= 1;
    }
    let mut end = anchor;
    while end < chars.len() && is_ident_char(chars[end]) {
        end += 1;
    }
    let word: String = chars.get(start..end)?.iter().collect();
    (!word.is_empty()).then_some((uri, doc, word))
}

const fn is_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '\'' || c == '?'
}

fn diag_to_lsp(d: &Diagnostic, sources: &SourceMap) -> LspDiag {
    let (sl, sc, el, ec) = span_to_lsp(d.span, sources);
    LspDiag {
        start_line: sl,
        start_char: sc,
        end_line: el,
        end_char: ec,
        severity: 1,
        message: d.message.clone(),
    }
}

fn span_to_lsp(span: Span, sources: &SourceMap) -> (usize, usize, usize, usize) {
    sources
        .get(span.file)
        .map_or((0, 0, 0, 1), |f: &SourceFile| {
            let s = f.line_col(span.start);
            let e = f.line_col(span.end.max(span.start));
            let sl = usize::try_from(s.line.saturating_sub(1)).unwrap_or(0);
            let sc = usize::try_from(s.col_zero_based).unwrap_or(0);
            let el = usize::try_from(e.line.saturating_sub(1)).unwrap_or(0);
            let ec = usize::try_from(e.col_zero_based.max(s.col_zero_based + 1)).unwrap_or(sc + 1);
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

    #[test]
    fn json_roundtrip_and_escapes() {
        let obj = Json::object(vec![
            ("ok", Json::Bool(true)),
            ("num", Json::Int(-42)),
            ("text", Json::Str("line1\n\"quoted\"\\u".to_owned())),
            ("arr", Json::Array(vec![Json::Null, Json::Int(7)])),
        ]);
        let raw = obj.to_json_string();
        let parsed = json::parse_json(&raw).expect("parse roundtrip");
        assert_eq!(parsed, obj);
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
                .all(|g| g.get("status") == Some(&Json::Int(4))),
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
