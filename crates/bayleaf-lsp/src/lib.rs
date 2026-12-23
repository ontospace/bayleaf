pub mod json;
pub mod protocol;

use std::collections::{BTreeSet, HashMap};
use std::fs;
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};

use bayleaf_boogie::translate_to_boogie;
use bayleaf_core::{
    DafnyOptions, Diagnostic, ExitValue, FileId, Severity, SourceFile, SourceMap, Span,
};
use bayleaf_resolve::types::Ty;
use bayleaf_resolve::{ResolvedProgram, resolve_units};
use bayleaf_rewrite::rewrite_program;
use bayleaf_smt::{Z3Status, solve_vcs_detailed};
use bayleaf_syntax::{LoadedUnit, lex, load_program_with_includes, parse};
use bayleaf_vc::generate_vcs;

use json::Json;
use protocol::{read_message, write_message};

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

#[derive(Debug, Clone)]
struct DocumentState {
    text: String,
    version: i64,
    symbols: Vec<SymbolEntry>,
}

struct CursorWord {
    simple: String,
    qualified: String,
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

        let write_res = match method.as_str() {
            "initialize" => id.map_or(Ok(()), |req_id| {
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
                            ("version", Json::Str(env!("CARGO_PKG_VERSION").to_owned())),
                        ]),
                    ),
                ]);
                send_response(writer, req_id, result)
            }),
            "initialized" => Ok(()),
            "shutdown" => {
                shutdown_requested = true;
                id.map_or(Ok(()), |req_id| send_response(writer, req_id, Json::Null))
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
                    analyze_and_publish(opts, &mut docs, uri, version, text, writer)
                } else {
                    Ok(())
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
                    analyze_and_publish(opts, &mut docs, uri, version, text, writer)
                } else {
                    Ok(())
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
                        )
                    } else {
                        Ok(())
                    }
                } else {
                    Ok(())
                }
            }
            "textDocument/didClose" => {
                if let Some(td) = params.and_then(|p| p.get("textDocument"))
                    && let Some(uri) = td.get("uri").and_then(Json::as_str)
                {
                    docs.remove(uri);
                    send_notification(
                        writer,
                        "textDocument/publishDiagnostics",
                        Json::object(vec![
                            ("uri", Json::Str(uri.to_owned())),
                            ("diagnostics", Json::Array(Vec::new())),
                        ]),
                    )
                } else {
                    Ok(())
                }
            }
            "textDocument/documentSymbol" => id.map_or(Ok(()), |req_id| {
                let uri = params
                    .and_then(|p| p.get("textDocument"))
                    .and_then(|td| td.get("uri"))
                    .and_then(Json::as_str)
                    .unwrap_or("");
                let result = build_document_symbols(docs.get(uri));
                send_response(writer, req_id, result)
            }),
            "textDocument/hover" => id.map_or(Ok(()), |req_id| {
                let result = handle_hover(&docs, params);
                send_response(writer, req_id, result)
            }),
            "textDocument/definition" => id.map_or(Ok(()), |req_id| {
                let result = handle_definition(&docs, params);
                send_response(writer, req_id, result)
            }),
            _ => id.map_or(Ok(()), |req_id| {
                send_error_response(
                    writer,
                    req_id,
                    JSONRPC_METHOD_NOT_FOUND,
                    &format!("Method not found: {method}"),
                )
            }),
        };

        if write_res.is_err() {
            return ExitValue::DafnyError;
        }
    }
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
    String::from_utf8(out).unwrap_or_else(|e| String::from_utf8_lossy(e.as_bytes()).into_owned())
}

const fn hex_val(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn analyze_and_publish(
    opts: &DafnyOptions,
    docs: &mut HashMap<String, DocumentState>,
    uri: &str,
    version: i64,
    text: &str,
    writer: &mut impl Write,
) -> io::Result<()> {
    let (doc_path, is_stdin) =
        uri_to_path(uri).map_or_else(|| (PathBuf::from(uri), true), |p| (p, false));
    let mut sources = SourceMap::new();
    let file_id = sources.add_file(&doc_path, is_stdin, text.to_owned());

    let (tokens, lex_diags) = lex(file_id, text, opts.unicode_char);
    let (program, parse_diags) = parse(&tokens, opts);

    let mut lsp_diags = Vec::new();
    let mut symbols = Vec::new();
    let mut failed_members = BTreeSet::new();

    if !lex_diags.is_empty() || !parse_diags.is_empty() {
        for d in lex_diags.iter().chain(parse_diags.iter()) {
            lsp_diags.push(diag_to_lsp(d, &sources));
        }
    } else {
        let base_dir = doc_path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new("."));
        let include_paths: Vec<PathBuf> = program
            .includes
            .iter()
            .map(|inc| base_dir.join(&inc.path))
            .collect();
        let loaded = load_program_with_includes(&mut sources, &include_paths, None, opts);

        if loaded.diagnostics.is_empty() {
            let root_norm = fs::canonicalize(&doc_path).unwrap_or_else(|_| doc_path.clone());
            let mut units = Vec::with_capacity(1 + loaded.units.len());
            units.push(LoadedUnit {
                file_id,
                path: doc_path,
                is_root: true,
                is_library: false,
                program,
            });
            for mut unit in loaded.units {
                let unit_norm = fs::canonicalize(&unit.path).unwrap_or_else(|_| unit.path.clone());
                if unit_norm == root_norm {
                    continue;
                }
                unit.is_root = false;
                units.push(unit);
            }

            match resolve_units(&units, opts) {
                Err(diags) => {
                    for d in &diags {
                        lsp_diags.push(diag_to_lsp(d, &sources));
                    }
                }
                Ok(resolved) => {
                    collect_symbols(&resolved, file_id, &sources, &mut symbols);
                    verify_resolved(
                        &resolved,
                        opts,
                        &sources,
                        &mut lsp_diags,
                        &mut failed_members,
                    );
                }
            }
        } else {
            for d in &loaded.diagnostics {
                lsp_diags.push(diag_to_lsp(d, &sources));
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

    publish_doc_status(writer, uri, version, lsp_diags, symbols, &failed_members)
}

fn publish_doc_status(
    writer: &mut impl Write,
    uri: &str,
    version: i64,
    lsp_diags: Vec<LspDiag>,
    symbols: Vec<SymbolEntry>,
    failed_members: &BTreeSet<String>,
) -> io::Result<()> {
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
    send_notification(
        writer,
        "textDocument/publishDiagnostics",
        Json::object(vec![
            ("uri", Json::Str(uri.to_owned())),
            ("diagnostics", Json::Array(diag_json)),
        ]),
    )?;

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
    send_notification(
        writer,
        "dafny/verification/symbolStatus",
        Json::object(vec![
            ("uri", Json::Str(uri.to_owned())),
            ("version", Json::Int(version)),
            ("namedVerifiables", Json::Array(gutter_items)),
        ]),
    )
}

fn format_dafny_ty(ty: &Ty) -> String {
    ty.to_string()
}

fn qualify_symbol(module_path: &[String], name: &str) -> String {
    if module_path.is_empty() {
        name.to_owned()
    } else {
        format!("{}.{name}", module_path.join("."))
    }
}

fn verify_resolved(
    resolved: &ResolvedProgram,
    opts: &DafnyOptions,
    sources: &SourceMap,
    lsp_diags: &mut Vec<LspDiag>,
    failed_members: &mut BTreeSet<String>,
) {
    let rewritten = rewrite_program(resolved, opts);
    let boogie = translate_to_boogie(&rewritten, opts);
    let vcs = generate_vcs(&boogie, opts, sources);
    let report = solve_vcs_detailed(&vcs, opts);
    for (vc, res) in vcs.iter().zip(report.results.iter()) {
        if res.status != Z3Status::Unsat {
            failed_members.insert(vc.member_name.clone());
            if res.failing_assertions.is_empty() {
                let d = Diagnostic::error(vc.span, "verification failed");
                lsp_diags.push(diag_to_lsp(&d, sources));
            } else {
                for &idx in &res.failing_assertions {
                    if let Some(meta) = vc.assertions.get(idx) {
                        let d = Diagnostic::error(meta.span, meta.message.clone());
                        lsp_diags.push(diag_to_lsp(&d, sources));
                    }
                }
            }
        }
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
    for dt in &resolved.datatypes {
        if dt.span.file != root_file_id {
            continue;
        }
        let full_name = qualify_symbol(&dt.module_path, &dt.name);
        let (sl, sc, el, ec) = span_to_lsp(dt.span, sources);
        out.push(SymbolEntry {
            name: dt.name.clone(),
            full_name: full_name.clone(),
            detail: format!("datatype {full_name}"),
            kind: 23,
            start_line: sl,
            start_char: sc,
            end_line: el,
            end_char: ec,
            verifiable: false,
        });
    }
    for cls in &resolved.classes {
        if cls.span.file != root_file_id {
            continue;
        }
        let full_name = qualify_symbol(&cls.module_path, &cls.name);
        let (sl, sc, el, ec) = span_to_lsp(cls.span, sources);
        out.push(SymbolEntry {
            name: cls.name.clone(),
            full_name: full_name.clone(),
            detail: format!("class {full_name}"),
            kind: 5,
            start_line: sl,
            start_char: sc,
            end_line: el,
            end_char: ec,
            verifiable: false,
        });
    }
    for tr in &resolved.traits {
        if tr.span.file != root_file_id {
            continue;
        }
        let full_name = qualify_symbol(&tr.module_path, &tr.name);
        let (sl, sc, el, ec) = span_to_lsp(tr.span, sources);
        out.push(SymbolEntry {
            name: tr.name.clone(),
            full_name: full_name.clone(),
            detail: format!("trait {full_name}"),
            kind: 11,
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
            let params: Vec<String> = f
                .params
                .iter()
                .map(|p| format!("{}: {}", p.name, format_dafny_ty(&p.ty)))
                .collect();
            out.push(SymbolEntry {
                name: f.name.clone(),
                full_name: f.full_name.clone(),
                detail: format!(
                    "function {}({}): {}",
                    f.full_name,
                    params.join(", "),
                    format_dafny_ty(&f.return_ty)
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
            let params: Vec<String> = m
                .params
                .iter()
                .map(|p| format!("{}: {}", p.name, format_dafny_ty(&p.ty)))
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
    let uri = p.get("textDocument")?.get("uri")?.as_str()?.to_owned();
    let doc = docs.get(&uri)?;
    let pos = p.get("position")?;
    let line_idx = usize::try_from(pos.get("line")?.as_i64()?).ok()?;
    let utf16_col = usize::try_from(pos.get("character")?.as_i64()?).ok()?;
    let line = doc.text.split('\n').nth(line_idx)?.trim_end_matches('\r');
    let chars: Vec<char> = line.chars().collect();
    if chars.is_empty() {
        return None;
    }

    let mut utf16_acc = 0_usize;
    let mut target_char_idx = chars.len();
    for (i, ch) in chars.iter().enumerate() {
        let next_u16 = utf16_acc + ch.len_utf16();
        if utf16_col < next_u16 {
            target_char_idx = i;
            break;
        }
        utf16_acc = next_u16;
    }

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
