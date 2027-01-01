//! Single-threaded, in-memory WebAssembly entry point for `bayleaf`.
//!
//! Designed for Cloudflare Workers (`workerd`) and browser environments with
//! zero filesystem, OS thread, or subprocess access.

mod session;

use std::fmt::Write as _;
use std::path::PathBuf;

use bayleaf_boogie::{format_boogie_program, translate_to_boogie};
use bayleaf_core::{
    DafnyOptions, Diagnostic, FileId, JsonVal, LogAssertionDetail, LogCounterexample,
    LogMemberOutcome, LogMemberResult, LogSpan, Severity, SourceMap, Span,
    format_counterexample_text, format_json_log, json_string, parse_counterexample_bindings,
    parse_json,
};
use bayleaf_prover::count_cert_steps;
use bayleaf_resolve::{ResolvedProgram, resolve_units};
use bayleaf_rewrite::rewrite_program;
use bayleaf_syntax::{
    FunctionKind, LoadedUnit, MethodKind, format_dafny_source, has_errors, lex, lint_precedence,
    load_program_in_memory, parse_file,
};
use std::collections::HashSet;
use wasm_bindgen::prelude::*;

use crate::session::{Lowered, MAX_JS_STRING, PART_BYTES, Scripts, Shape};

#[wasm_bindgen]
extern "C" {
    /// A JavaScript function that receives one part of a session.
    #[wasm_bindgen(typescript_type = "(part: string) => void")]
    pub type PartSink;

    #[wasm_bindgen(method, catch)]
    fn call(this: &PartSink, this_arg: &JsValue, part: &str) -> Result<JsValue, JsValue>;
}

/// Return the Bayleaf crate version.
#[wasm_bindgen]
#[must_use]
pub fn version() -> String {
    env!("CARGO_PKG_VERSION").to_owned()
}

fn default_opts(timeout_secs: u32) -> DafnyOptions {
    DafnyOptions {
        no_cache: true,
        verification_time_limit: (timeout_secs > 0).then(|| u64::from(timeout_secs)),
        ..DafnyOptions::default()
    }
}

fn json_array(items: impl Iterator<Item = String>) -> String {
    format!("[{}]", items.collect::<Vec<_>>().join(","))
}

fn span_to_json(sources: &SourceMap, span: Span) -> String {
    sources.get(span.file).map_or_else(
        || "null".to_owned(),
        |f| {
            let lc = f.line_col(sources.reported(span).start);
            format!(
                "{{\"file\":{},\"line\":{},\"column\":{}}}",
                json_string(&f.display_path(false)),
                lc.line,
                lc.col_one_based
            )
        },
    )
}

fn diagnostics_to_json(sources: &SourceMap, diags: &[Diagnostic]) -> String {
    json_array(diags.iter().map(|d| {
        let sp = span_to_json(sources, d.span);
        let sev = match d.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Info => "info",
        };
        format!(
            "{{\"severity\":\"{sev}\",\"message\":{},\"span\":{sp}}}",
            json_string(&d.message)
        )
    }))
}

fn parse_error_json(sources: &SourceMap, diags: &[Diagnostic], include_batches: bool) -> String {
    let batches = if include_batches {
        ",\"batches\":[]"
    } else {
        ""
    };
    format!(
        "{{\"ok\":false,\"diagnostics\":{},\"vcs\":[]{batches}}}",
        diagnostics_to_json(sources, diags)
    )
}

fn parse_and_resolve(
    source: &str,
    filename: &str,
    opts: &DafnyOptions,
    include_batches: bool,
) -> Result<(SourceMap, bayleaf_resolve::ResolvedProgram), String> {
    let mut sources = SourceMap::new();
    let file_id = sources.add_file(filename, true, source.to_owned());
    let (tokens, lex_diags) = lex(file_id, source, opts.unicode_char);
    let (mut program, parse_diags) = parse_file(&mut sources, file_id, &tokens, opts);
    lint_precedence(&mut program, &tokens, &sources, file_id);
    let mut diags = lex_diags;
    diags.extend(parse_diags);
    if has_errors(&diags) {
        return Err(parse_error_json(&sources, &diags, include_batches));
    }
    let unit = LoadedUnit {
        file_id,
        path: PathBuf::from(filename),
        is_root: true,
        is_library: false,
        program,
        line_starts: bayleaf_syntax::line_starts(&sources, file_id),
    };
    match resolve_units(&[unit], opts) {
        Ok(mut resolved) => {
            resolved.warnings.splice(0..0, diags);
            Ok((sources, resolved))
        }
        Err(res_diags) => Err(parse_error_json(&sources, &res_diags, include_batches)),
    }
}

/// Parse and resolve an in-memory Dafny source string.
///
/// Returns JSON: `{"ok":bool,"diagnostics":[{"severity":"error"|"warning"|"info","message":string,"span":object|null}]}`.
#[wasm_bindgen]
#[must_use]
pub fn resolve_dafny(source: &str, filename: &str) -> String {
    let opts = default_opts(0);
    match parse_and_resolve(source, filename, &opts, false) {
        Ok((sources, resolved)) => {
            let ok = resolved.warnings.is_empty() || opts.allow_warnings;
            format!(
                "{{\"ok\":{ok},\"diagnostics\":{}}}",
                diagnostics_to_json(&sources, &resolved.warnings)
            )
        }
        Err(err_json) => err_json,
    }
}

/// Compile an in-memory Dafny source string all the way to SMT-LIB2 VCs.
///
/// Returns JSON: `{"ok":bool,"diagnostics":[...],"vcs":[...]}`.
#[wasm_bindgen]
#[must_use]
pub fn compile_to_vcs(source: &str, filename: &str, timeout_secs: u32) -> String {
    let opts = default_opts(timeout_secs);
    let (sources, resolved) = match parse_and_resolve(source, filename, &opts, false) {
        Ok(pair) => pair,
        Err(err_json) => return err_json,
    };
    let shape = Shape {
        scripts: Scripts::Standalone,
        rich: false,
    };
    Lowered::new(sources, resolved, &opts, shape).into_json(&[], MAX_JS_STRING)
}

/// Compile an in-memory Dafny source string into disjunctive SMT-LIB2 batches plus
/// materialized per-VC fallback SMT-LIB2 queries.
///
/// Returns JSON: `{"ok":bool,"diagnostics":[...],"vcs":[...],"batches":[{"vc_indices":[...],"smt2":"..."}]}`.
#[wasm_bindgen]
#[must_use]
pub fn compile_to_vcs_batched(source: &str, filename: &str, timeout_secs: u32) -> String {
    let opts = default_opts(timeout_secs);
    let (sources, resolved) = match parse_and_resolve(source, filename, &opts, true) {
        Ok(pair) => pair,
        Err(err_json) => return err_json,
    };
    let shape = Shape {
        scripts: Scripts::Batched,
        rich: false,
    };
    Lowered::new(sources, resolved, &opts, shape).into_json(&[], MAX_JS_STRING)
}

/// Compile an in-memory Dafny source string into a shared preamble plus compact
/// per-VC and per-batch SMT-LIB2 deltas for persistent solver sessions.
#[wasm_bindgen]
#[must_use]
pub fn compile_to_vcs_session(source: &str, filename: &str, timeout_secs: u32) -> String {
    compile_to_vcs_session_filtered(source, filename, timeout_secs, "")
}

/// Compile an in-memory Dafny source into a shared preamble and deltas, filtered by prefix.
///
/// Filters procedures by comma-separated `member_name` prefixes (empty string includes all).
///
/// A result that is too large for one JavaScript string is `{"ok":false,...}` with an error
/// diagnostic, and also if the memory ends while the conditions are made. The steps before that
/// (parse, resolve, lowering to Boogie) do not check the memory.
/// [`compile_to_vcs_session_parts`] has no limit on the total size of the output.
#[wasm_bindgen]
#[must_use]
pub fn compile_to_vcs_session_filtered(
    source: &str,
    filename: &str,
    timeout_secs: u32,
    member_prefixes_csv: &str,
) -> String {
    let opts = default_opts(timeout_secs);
    match parse_and_resolve(source, filename, &opts, true) {
        Ok((sources, resolved)) => Lowered::new(sources, resolved, &opts, PLAIN_SESSION)
            .into_json(&split_prefixes(member_prefixes_csv), MAX_JS_STRING),
        Err(err_json) => err_json.replacen(
            "{\"ok\":false,",
            "{\"ok\":false,\"shared_preamble\":\"\",",
            1,
        ),
    }
}

const PLAIN_SESSION: Shape = Shape {
    scripts: Scripts::Session,
    rich: false,
};

const RICH_SESSION: Shape = Shape {
    scripts: Scripts::Session,
    rich: true,
};

fn split_prefixes(csv: &str) -> Vec<&str> {
    csv.split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .collect()
}

/// Compile the same session as [`compile_to_vcs_session_filtered`], and give it to `on_part` in
/// parts, for a program whose complete result is too large for one string.
///
/// Each part is a JSON object. The first part is
/// `{"ok":bool,"diagnostics":[...],"shared_preamble":string,"vc_count":n,"batch_count":n}`. Each
/// later part is `{"vcs":[...],"batches":[...]}` with the next items, all `vcs` before all
/// `batches`.
///
/// Returns JSON: `{"ok":bool,"diagnostics":[...],"complete":bool}`. `complete` is `false` if the
/// source has errors, in which case there are no parts, or if the memory was not sufficient.
///
/// # Errors
///
/// Stops with the exception of `on_part` if it throws one.
#[wasm_bindgen]
pub fn compile_to_vcs_session_parts(
    source: &str,
    filename: &str,
    timeout_secs: u32,
    member_prefixes_csv: &str,
    on_part: &PartSink,
) -> Result<String, JsValue> {
    let opts = default_opts(timeout_secs);
    match parse_and_resolve(source, filename, &opts, true) {
        Ok((sources, resolved)) => Lowered::new(sources, resolved, &opts, PLAIN_SESSION)
            .into_parts(
                &split_prefixes(member_prefixes_csv),
                PART_BYTES,
                &mut |part| on_part.call(&JsValue::UNDEFINED, part).map(|_| ()),
            ),
        Err(err_json) => Ok(incomplete_json(&err_json)),
    }
}

fn incomplete_json(err_json: &str) -> String {
    err_json.replacen("{\"ok\":false,", "{\"ok\":false,\"complete\":false,", 1)
}

fn parse_wasm_opts(opts_json: &str) -> (DafnyOptions, Vec<String>) {
    let mut opts = default_opts(10);
    let mut member_prefixes = Vec::new();
    let trimmed = opts_json.trim();
    if trimmed.is_empty() {
        return (opts, member_prefixes);
    }
    let Ok(val) = parse_json(trimmed) else {
        return (opts, member_prefixes);
    };
    if let Some(b) = val.get("allow_warnings").and_then(JsonVal::as_bool) {
        opts.allow_warnings = b;
    }
    if let Some(b) = val.get("unicode_char").and_then(JsonVal::as_bool) {
        opts.unicode_char = b;
        opts.unicode_char_explicit_false = !b;
    }
    if val.get("arithmetic_solver").and_then(JsonVal::as_u64) == Some(6) {
        opts.solver_options.push("smt.arith.solver=6".to_owned());
    }
    if let Some(b) = val.get("standard_libraries").and_then(JsonVal::as_bool) {
        opts.standard_libraries = b;
    }
    if let Some(t) = val.get("timeout_secs").and_then(JsonVal::as_u32) {
        opts.verification_time_limit = if t > 0 { Some(u64::from(t)) } else { None };
    }
    if let Some(rl) = val.get("rlimit").and_then(JsonVal::as_u64) {
        opts.resource_limit = (rl > 0).then_some(rl);
    }
    if let Some(seed) = val.get("random_seed").and_then(JsonVal::as_u64) {
        opts.random_seed = Some(seed);
    }
    if let Some(b) = val
        .get("disable_nonlinear_arithmetic")
        .and_then(JsonVal::as_bool)
    {
        opts.disable_nonlinear_arithmetic = b;
    }
    if let Some(b) = val.get("verify_included_files").and_then(JsonVal::as_bool) {
        opts.verify_included_files = b;
    }
    if let Some(prefixes) = val.get("member_prefixes").and_then(JsonVal::as_array) {
        for item in prefixes {
            if let Some(s) = item.as_str() {
                let clean = s.trim();
                if !clean.is_empty() {
                    member_prefixes.push(clean.to_owned());
                }
            }
        }
    }
    (opts, member_prefixes)
}

fn parse_virtual_files(files_json: &str) -> Result<Vec<(String, String)>, String> {
    let val = parse_json(files_json).map_err(|e| format!("invalid files_json: {e}"))?;
    let arr = val
        .as_array()
        .ok_or_else(|| "files_json must be a JSON array".to_owned())?;
    let mut out = Vec::with_capacity(arr.len());
    for entry in arr {
        let path = entry
            .get("path")
            .and_then(JsonVal::as_str)
            .ok_or_else(|| "each file entry must have string 'path'".to_owned())?;
        let content = entry
            .get("content")
            .and_then(JsonVal::as_str)
            .ok_or_else(|| "each file entry must have string 'content'".to_owned())?;
        out.push((path.to_owned(), content.to_owned()));
    }
    Ok(out)
}

fn span_to_range_json(sources: &SourceMap, span: Span) -> String {
    sources.get(span.file).map_or_else(
        || "null".to_owned(),
        |f| {
            let span = sources.reported(span);
            let start = f.line_col(span.start);
            let end = f.line_col(span.end.max(span.start));
            format!(
                "{{\"file\":{},\"line\":{},\"column\":{},\"end_line\":{},\"end_column\":{}}}",
                json_string(&f.display_path(false)),
                start.line,
                start.col_one_based,
                end.line,
                end.col_one_based
            )
        },
    )
}

fn diagnostics_to_rich_json(sources: &SourceMap, diags: &[Diagnostic]) -> String {
    let mut out = String::from("[");
    for (i, d) in diags.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let sp = span_to_range_json(sources, d.span);
        let sev = match d.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Info => "info",
        };
        let _ = write!(
            out,
            "{{\"severity\":\"{sev}\",\"message\":{},\"span\":{sp},\"related\":[",
            json_string(&d.message)
        );
        for (ri, rel) in d.related.iter().enumerate() {
            if ri > 0 {
                out.push(',');
            }
            let rsp = span_to_range_json(sources, rel.span);
            let _ = write!(
                out,
                "{{\"span\":{rsp},\"message\":{}}}",
                json_string(&rel.message)
            );
        }
        out.push_str("]}");
    }
    out.push(']');
    out
}

fn qualify_sym(module_path: &[String], name: &str) -> String {
    if module_path.is_empty() {
        name.to_owned()
    } else {
        format!("{}.{name}", module_path.join("."))
    }
}

struct SymbolJson<'a> {
    name: &'a str,
    full_name: &'a str,
    kind: &'a str,
    detail: &'a str,
    span: Span,
    verifiable: bool,
}

fn push_symbol_json(
    out: &mut String,
    count: &mut usize,
    sources: &SourceMap,
    sym: &SymbolJson<'_>,
) {
    if *count > 0 {
        out.push(',');
    }
    *count += 1;
    let sp = span_to_range_json(sources, sym.span);
    let _ = write!(
        out,
        "{{\"name\":{},\"full_name\":{},\"kind\":{},\"detail\":{},\"span\":{sp},\"verifiable\":{}}}",
        json_string(sym.name),
        json_string(sym.full_name),
        json_string(sym.kind),
        json_string(sym.detail),
        sym.verifiable
    );
}

fn push_type_symbols(
    out: &mut String,
    count: &mut usize,
    sources: &SourceMap,
    resolved: &ResolvedProgram,
    user_files: &HashSet<FileId>,
) {
    for dt in &resolved.datatypes {
        if !user_files.contains(&dt.span.file) {
            continue;
        }
        let full = qualify_sym(&dt.module_path, &dt.name);
        push_symbol_json(
            out,
            count,
            sources,
            &SymbolJson {
                name: &dt.name,
                full_name: &full,
                kind: "datatype",
                detail: &format!("datatype {full}"),
                span: dt.span,
                verifiable: false,
            },
        );
    }
    for cls in &resolved.classes {
        if !user_files.contains(&cls.span.file) {
            continue;
        }
        let full = qualify_sym(&cls.module_path, &cls.name);
        push_symbol_json(
            out,
            count,
            sources,
            &SymbolJson {
                name: &cls.name,
                full_name: &full,
                kind: "class",
                detail: &format!("class {full}"),
                span: cls.span,
                verifiable: false,
            },
        );
    }
    for tr in &resolved.traits {
        if !user_files.contains(&tr.span.file) {
            continue;
        }
        let full = qualify_sym(&tr.module_path, &tr.name);
        push_symbol_json(
            out,
            count,
            sources,
            &SymbolJson {
                name: &tr.name,
                full_name: &full,
                kind: "trait",
                detail: &format!("trait {full}"),
                span: tr.span,
                verifiable: false,
            },
        );
    }
    for nt in &resolved.newtypes {
        if !user_files.contains(&nt.span.file) {
            continue;
        }
        let full = qualify_sym(&nt.module_path, &nt.name);
        push_symbol_json(
            out,
            count,
            sources,
            &SymbolJson {
                name: &nt.name,
                full_name: &full,
                kind: "newtype",
                detail: &format!("newtype {full} = {}", nt.base),
                span: nt.span,
                verifiable: false,
            },
        );
    }
}

fn push_callable_symbols(
    out: &mut String,
    count: &mut usize,
    sources: &SourceMap,
    resolved: &ResolvedProgram,
    user_files: &HashSet<FileId>,
) {
    for c in &resolved.consts {
        if !user_files.contains(&c.span.file) {
            continue;
        }
        let full = qualify_sym(&c.module_path, &c.name);
        push_symbol_json(
            out,
            count,
            sources,
            &SymbolJson {
                name: &c.name,
                full_name: &full,
                kind: "const",
                detail: &format!("const {full}: {}", c.ty),
                span: c.span,
                verifiable: c.init.is_some(),
            },
        );
    }
    for f in &resolved.functions {
        if !user_files.contains(&f.span.file) {
            continue;
        }
        let kind = match f.kind {
            FunctionKind::Predicate
            | FunctionKind::PredicateMethod
            | FunctionKind::LeastPredicate
            | FunctionKind::GreatestPredicate
            | FunctionKind::TwostatePredicate => "predicate",
            _ => "function",
        };
        let params: Vec<String> = f
            .params
            .iter()
            .map(|p| format!("{}: {}", p.name, p.ty))
            .collect();
        let detail = format!(
            "{kind} {}({}): {}",
            f.full_name,
            params.join(", "),
            f.return_ty
        );
        push_symbol_json(
            out,
            count,
            sources,
            &SymbolJson {
                name: &f.name,
                full_name: &f.full_name,
                kind,
                detail: &detail,
                span: f.span,
                verifiable: !f.verify_disabled,
            },
        );
    }
    for m in &resolved.methods {
        if !user_files.contains(&m.span.file) {
            continue;
        }
        let kind = match m.kind {
            MethodKind::Lemma
            | MethodKind::LeastLemma
            | MethodKind::GreatestLemma
            | MethodKind::TwostateLemma => "lemma",
            MethodKind::Constructor | MethodKind::Method => "method",
        };
        let params: Vec<String> = m
            .params
            .iter()
            .map(|p| format!("{}: {}", p.name, p.ty))
            .collect();
        let detail = format!("{kind} {}({})", m.full_name, params.join(", "));
        push_symbol_json(
            out,
            count,
            sources,
            &SymbolJson {
                name: &m.name,
                full_name: &m.full_name,
                kind,
                detail: &detail,
                span: m.span,
                verifiable: !m.verify_disabled,
            },
        );
    }
}

fn symbols_to_json(
    sources: &SourceMap,
    resolved: &ResolvedProgram,
    user_files: &HashSet<FileId>,
) -> String {
    let mut out = String::from("[");
    let mut count = 0_usize;
    push_type_symbols(&mut out, &mut count, sources, resolved, user_files);
    push_callable_symbols(&mut out, &mut count, sources, resolved, user_files);
    out.push(']');
    out
}

fn load_and_resolve_project(
    files_json: &str,
    entry_file: &str,
    opts: &DafnyOptions,
) -> Result<(SourceMap, ResolvedProgram, HashSet<FileId>), String> {
    let files = parse_virtual_files(files_json).map_err(|msg| {
        format!(
            "{{\"ok\":false,\"diagnostics\":[{{\"severity\":\"error\",\"message\":{},\"span\":null,\"related\":[]}}]}}",
            json_string(&msg)
        )
    })?;
    let mut sources = SourceMap::new();
    let loaded = load_program_in_memory(&mut sources, &files, entry_file, opts);
    if !loaded.diagnostics.is_empty() {
        return Err(format!(
            "{{\"ok\":false,\"diagnostics\":{}}}",
            diagnostics_to_rich_json(&sources, &loaded.diagnostics)
        ));
    }
    let user_files: HashSet<FileId> = loaded
        .units
        .iter()
        .filter(|u| !u.is_library)
        .map(|u| u.file_id)
        .collect();
    match resolve_units(&loaded.units, opts) {
        Ok(mut resolved) => {
            resolved.warnings.splice(0..0, loaded.warnings);
            Ok((sources, resolved, user_files))
        }
        Err(res_diags) => Err(format!(
            "{{\"ok\":false,\"diagnostics\":{}}}",
            diagnostics_to_rich_json(&sources, &res_diags)
        )),
    }
}

/// Format an in-memory Dafny source string after verifying it parses cleanly.
///
/// Returns JSON: `{"ok":bool,"formatted":string,"diagnostics":[...]}`.
#[wasm_bindgen]
#[must_use]
pub fn format_dafny(source: &str) -> String {
    let opts = default_opts(0);
    let mut sources = SourceMap::new();
    let file_id = sources.add_file("model.dfy", true, source.to_owned());
    let (tokens, mut diags) = lex(file_id, source, opts.unicode_char);
    let (_, parse_diags) = parse_file(&mut sources, file_id, &tokens, &opts);
    diags.extend(parse_diags);
    if has_errors(&diags) {
        return format!(
            "{{\"ok\":false,\"formatted\":{},\"diagnostics\":{}}}",
            json_string(source),
            diagnostics_to_rich_json(&sources, &diags)
        );
    }
    let formatted = format_dafny_source(source);
    format!(
        "{{\"ok\":true,\"formatted\":{},\"diagnostics\":[]}}",
        json_string(&formatted)
    )
}

/// Parse and resolve a multi-file in-memory Dafny project and return rich diagnostics and symbols.
///
/// Returns JSON: `{"ok":bool,"diagnostics":[...],"symbols":[...]}`.
#[wasm_bindgen]
#[must_use]
pub fn analyze_project(files_json: &str, entry_file: &str, opts_json: &str) -> String {
    let (opts, _) = parse_wasm_opts(opts_json);
    match load_and_resolve_project(files_json, entry_file, &opts) {
        Ok((sources, resolved, user_files)) => {
            let ok = resolved.warnings.is_empty() || opts.allow_warnings;
            format!(
                "{{\"ok\":{ok},\"diagnostics\":{},\"symbols\":{}}}",
                diagnostics_to_rich_json(&sources, &resolved.warnings),
                symbols_to_json(&sources, &resolved, &user_files)
            )
        }
        Err(err_json) => err_json.replacen("{\"ok\":false,", "{\"ok\":false,\"symbols\":[],", 1),
    }
}

/// Compile a multi-file in-memory Dafny project to formatted Boogie 3.5.8 IR.
///
/// Returns JSON: `{"ok":bool,"diagnostics":[...],"boogie":string}`.
#[wasm_bindgen]
#[must_use]
pub fn compile_project_to_boogie(files_json: &str, entry_file: &str, opts_json: &str) -> String {
    let (opts, _) = parse_wasm_opts(opts_json);
    match load_and_resolve_project(files_json, entry_file, &opts) {
        Ok((sources, resolved, _)) => {
            let rewritten = rewrite_program(&resolved, &opts);
            let boogie = translate_to_boogie(&rewritten, &opts);
            let text = format_boogie_program(&boogie);
            let ok = resolved.warnings.is_empty() || opts.allow_warnings;
            format!(
                "{{\"ok\":{ok},\"diagnostics\":{},\"boogie\":{}}}",
                diagnostics_to_rich_json(&sources, &resolved.warnings),
                json_string(&text)
            )
        }
        Err(err_json) => err_json.replacen("{\"ok\":false,", "{\"ok\":false,\"boogie\":\"\",", 1),
    }
}

/// Compile a multi-file in-memory Dafny project into a shared SMT-LIB2 preamble,
/// per-VC/per-batch deltas, range spans, and pure-Rust fast-path proof summaries.
#[wasm_bindgen]
#[must_use]
pub fn compile_project_to_vcs_session(
    files_json: &str,
    entry_file: &str,
    opts_json: &str,
) -> String {
    let (opts, prefixes_owned) = parse_wasm_opts(opts_json);
    let (sources, resolved, _) = match load_and_resolve_project(files_json, entry_file, &opts) {
        Ok(triple) => triple,
        Err(err_json) => {
            return err_json.replacen(
                "{\"ok\":false,",
                "{\"ok\":false,\"shared_preamble\":\"\",\"vcs\":[],\"batches\":[],",
                1,
            );
        }
    };
    let prefixes: Vec<&str> = prefixes_owned.iter().map(String::as_str).collect();
    Lowered::new(sources, resolved, &opts, RICH_SESSION).into_json(&prefixes, MAX_JS_STRING)
}

/// Compile the same session as [`compile_project_to_vcs_session`], and give it to `on_part` in
/// the parts that [`compile_to_vcs_session_parts`] describes.
///
/// # Errors
///
/// Stops with the exception of `on_part` if it throws one.
#[wasm_bindgen]
pub fn compile_project_to_vcs_session_parts(
    files_json: &str,
    entry_file: &str,
    opts_json: &str,
    on_part: &PartSink,
) -> Result<String, JsValue> {
    let (opts, prefixes_owned) = parse_wasm_opts(opts_json);
    let prefixes: Vec<&str> = prefixes_owned.iter().map(String::as_str).collect();
    match load_and_resolve_project(files_json, entry_file, &opts) {
        Ok((sources, resolved, _)) => Lowered::new(sources, resolved, &opts, RICH_SESSION)
            .into_parts(&prefixes, PART_BYTES, &mut |part| {
                on_part.call(&JsValue::UNDEFINED, part).map(|_| ())
            }),
        Err(err_json) => Ok(incomplete_json(&err_json)),
    }
}

/// Format a raw Z3 `(get-model)` response into readable counterexample text and bindings.
///
/// Returns JSON: `{"raw":string,"bindings":[{"name":string,"value":string}]}`.
#[wasm_bindgen]
#[must_use]
pub fn format_counterexample(model_smt2: &str) -> String {
    let Some(raw) = format_counterexample_text(model_smt2) else {
        return "{\"raw\":\"\",\"bindings\":[]}".to_owned();
    };
    let bindings = parse_counterexample_bindings(&raw);
    let mut out = format!("{{\"raw\":{},\"bindings\":[", json_string(&raw));
    for (i, b) in bindings.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"name\":{},\"value\":{}}}",
            json_string(&b.name),
            json_string(&b.value)
        );
    }
    out.push_str("]}");
    out
}

/// Build a `format_json_log` report from pre-compiled VC metadata and solver verdicts.
///
/// Each line in `verdicts_tsv` has up to 9 tab-separated fields:
/// `member\tkind\toutcome\tduration_micros\tresource_count\tassertion_msg\tcounterexample_raw\tline\tcolumn`.
/// The trailing `line` and `column` fields are optional and default to 1.
/// Passing empty `verdicts_tsv` returns an empty version-1 report.
#[wasm_bindgen]
#[must_use]
pub fn finalize_report(compiled_file: &str, verdicts_tsv: &str) -> String {
    let mut members = Vec::new();
    for line in verdicts_tsv.lines().filter(|l| !l.trim().is_empty()) {
        let cols: Vec<&str> = line.split('\t').collect();
        let col = |i: usize| cols.get(i).copied();
        let name = col(0).unwrap_or("unknown").to_owned();
        let kind = col(1).unwrap_or("correctness").to_owned();
        let outcome = match col(2).unwrap_or("Inconclusive") {
            "Correct" | "Unsat" => LogMemberOutcome::Correct,
            "Errors" | "Sat" => LogMemberOutcome::Errors,
            "TimedOut" => LogMemberOutcome::TimedOut,
            "OutOfResource" => LogMemberOutcome::OutOfResource,
            _ => LogMemberOutcome::Inconclusive,
        };
        let duration_micros = col(3).and_then(|s| s.parse().ok()).unwrap_or(0);
        let resource_count = col(4).and_then(|s| s.parse().ok()).unwrap_or(0);
        let msg = col(5).unwrap_or("").to_owned();
        let ce_raw = col(6).unwrap_or("").replace("\\n", "\n");
        let line_no = col(7).and_then(|s| s.parse().ok()).unwrap_or(1);
        let col_no = col(8).and_then(|s| s.parse().ok()).unwrap_or(1);
        let span = Some(LogSpan {
            file: compiled_file.to_owned(),
            line: line_no,
            column: col_no,
        });
        let assertion_details = if msg.is_empty() {
            Vec::new()
        } else {
            vec![LogAssertionDetail {
                file: compiled_file.to_owned(),
                line: line_no,
                column: col_no,
                message: msg,
                failed: outcome == LogMemberOutcome::Errors,
                related: None,
                related_message: None,
            }]
        };
        let counterexample = (outcome == LogMemberOutcome::Errors && !ce_raw.trim().is_empty())
            .then(|| LogCounterexample::from_raw(ce_raw));
        members.push(LogMemberResult {
            random_seed: 0,
            name,
            kind,
            outcome,
            duration_micros,
            resource_count,
            assertions: Vec::new(),
            span,
            assertion_details,
            counterexample,
        });
    }
    format_json_log(&members)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wasm_project_arithmetic_solver_reaches_the_generated_session() {
        let files =
            r#"[{"path":"model.dfy","content":"method Digit(x: int) { assert x % 10 < x; }"}]"#;
        let requested =
            compile_project_to_vcs_session(files, "model.dfy", r#"{"arithmetic_solver":6}"#);
        assert!(
            requested.contains("(set-option :smt.arith.solver 6)"),
            "{requested}"
        );
        let (default, _) = parse_wasm_opts("{}");
        assert_eq!(default.solver_options, Vec::<String>::new());
    }

    #[test]
    fn resolves_and_compiles_in_memory_dafny_to_vcs() {
        let src = "\
method Inc(x: int) returns (y: int)
  requires x >= 0
  ensures y > x
{
  y := x + 1;
}
";
        let resolved = resolve_dafny(src, "model.dfy");
        assert!(resolved.contains("\"ok\":true"), "resolved={resolved}");

        let compiled = compile_to_vcs(src, "model.dfy", 10);
        assert!(compiled.contains("\"ok\":true"), "compiled={compiled}");
        assert!(compiled.contains("\"smt2\":"), "compiled={compiled}");
        assert!(compiled.contains("Inc"), "compiled={compiled}");
    }

    #[test]
    fn reports_parse_error_and_finalizes_json_report() {
        let bad = resolve_dafny("method Broken( { }", "bad.dfy");
        assert!(bad.contains("\"ok\":false"), "bad={bad}");

        let tsv = "Bad\tcorrectness\tErrors\t1200\t42\tassertion could not be proved\tCounterexample:\\nx = 0\t4\t3\n";
        let rep = finalize_report("model.dfy", tsv);
        assert!(rep.contains("\"version\":1"), "rep={rep}");
        assert!(rep.contains("\"outcome\":\"Errors\""), "rep={rep}");
        assert!(rep.contains("\"name\":\"x\",\"value\":\"0\""), "rep={rep}");
    }

    #[test]
    #[allow(clippy::literal_string_with_formatting_args)]
    fn enforces_dafny_411_parity_rules_in_wasm() {
        let uscore = resolve_dafny("method M() { var _x := 1; }", "u.dfy");
        assert!(uscore.contains("\"ok\":false"), "uscore={uscore}");
        assert!(
            uscore.contains("cannot declare identifier beginning with underscore"),
            "uscore={uscore}"
        );

        let ctor_param = resolve_dafny("datatype D = A(_x: int)", "c.dfy");
        assert!(
            ctor_param.contains("\"ok\":true"),
            "ctor_param={ctor_param}"
        );

        let kw = resolve_dafny("method M() { var assigned := 1; }", "k.dfy");
        assert!(kw.contains("\"ok\":false"), "kw={kw}");

        let kw_expr = resolve_dafny("method M(a: array<int>) { assert assigned(a); }", "ke.dfy");
        assert!(kw_expr.contains("\"ok\":true"), "kw_expr={kw_expr}");

        let bare_assume = resolve_dafny("method M() { assume true; }", "a.dfy");
        assert!(
            bare_assume.contains("\"ok\":false"),
            "bare_assume={bare_assume}"
        );
        assert!(
            bare_assume.contains("\"severity\":\"warning\""),
            "bare_assume={bare_assume}"
        );
        assert!(
            bare_assume.contains("program contains an assume statement (to suppress this warning, annotate the statement with {:axiom})"),
            "bare_assume={bare_assume}"
        );

        let axiom_assume = resolve_dafny("method M() { assume {:axiom} true; }", "ax.dfy");
        assert!(
            axiom_assume.contains("\"ok\":true"),
            "axiom_assume={axiom_assume}"
        );

        let pure_fn = compile_to_vcs(
            "function Add(a: int, b: int): int requires a >= 0 { a + b }",
            "pf.dfy",
            10,
        );
        assert!(pure_fn.contains("\"ok\":true"), "pure_fn={pure_fn}");
        assert!(
            !pure_fn.contains("CheckWellformed"),
            "pure_fn emitted spurious WF VC: {pure_fn}"
        );

        let bad_upd = resolve_dafny(
            "datatype D = D(x: int)\nmethod M(d: D) { var d2 := d.(y := 1); }",
            "upd.dfy",
        );
        assert!(bad_upd.contains("\"ok\":false"), "bad_upd={bad_upd}");
        assert!(
            bad_upd.contains("member 'y' does not exist in datatype 'D'"),
            "bad_upd={bad_upd}"
        );

        let bad_ord = resolve_dafny(r#"method M() { var b := "a" >= "b"; }"#, "ord.dfy");
        assert!(bad_ord.contains("\"ok\":false"), "bad_ord={bad_ord}");
        assert!(bad_ord.contains("arguments to >="), "bad_ord={bad_ord}");

        let bad_card = resolve_dafny("method M(x: int) { var n := |x|; }", "card.dfy");
        assert!(bad_card.contains("\"ok\":false"), "bad_card={bad_card}");
        assert!(
            bad_card.contains("size operator expects a collection argument"),
            "bad_card={bad_card}"
        );
    }

    #[test]
    fn compiles_batched_vcs_with_materialized_fallbacks() {
        let src = "\
method M1(x: int) returns (y: int) ensures y == x + 1 { y := x + 1; }
method M2(x: int) returns (y: int) ensures y == x + 2 { y := x + 2; }
method M3(x: int) returns (y: int) ensures y == x + 3 { y := x + 3; }
method M4(x: int) returns (y: int) ensures y == x + 4 { y := x + 4; }
";
        let out = compile_to_vcs_batched(src, "batch.dfy", 10);
        assert!(out.contains("\"ok\":true"), "out={out}");
        assert!(out.contains("\"batches\":[{\"vc_indices\":["), "out={out}");
        assert!(
            !out.contains("\"smt2\":\"\""),
            "empty fallback smt2 in out={out}"
        );

        let bad = compile_to_vcs_batched("method Broken( { }", "bad.dfy", 10);
        assert!(bad.contains("\"ok\":false"), "bad={bad}");
        assert!(bad.contains("\"batches\":[]"), "bad={bad}");

        let dt_src = "\
datatype Rec = Rec(a: int, b: string)
datatype World = World(items: map<int, Rec>)
predicate Pre_ok(w: World, k: int) { k in w.items }
method Check_A(w: World, k: int) returns (w2: World) requires k in w.items ensures k in w2.items { w2 := w; }
method Check_B(w: World, k: int) returns (w2: World) requires k in w.items ensures k in w2.items { w2 := w; }
method Check_C(w: World, k: int) returns (w2: World) requires k in w.items ensures k in w2.items { w2 := w; }
method Pre_skip(w: World, k: int) returns (b: bool) { b := k in w.items; }
";
        let dt_batched = compile_to_vcs_batched(dt_src, "dt.dfy", 10);
        let sess = compile_to_vcs_session(dt_src, "dt.dfy", 10);
        assert!(sess.contains("\"ok\":true"), "sess={sess}");
        assert!(sess.contains("\"uses_shared\":true"), "sess={sess}");
        assert!(
            sess.len() < dt_batched.len(),
            "session JSON ({}) should be smaller than batched JSON ({})",
            sess.len(),
            dt_batched.len()
        );
        let filtered = compile_to_vcs_session_filtered(dt_src, "dt.dfy", 10, "Check_,Vacuity_");
        assert!(filtered.contains("\"ok\":true"), "filtered={filtered}");
        assert!(
            filtered.contains("\"member\":\"Check_A\""),
            "filtered={filtered}"
        );
        assert!(
            !filtered.contains("\"member\":\"Pre_skip\""),
            "filtered should exclude Pre_skip: {filtered}"
        );
        let sess_bad = compile_to_vcs_session("method Broken( { }", "bad.dfy", 10);
        assert!(sess_bad.contains("\"ok\":false"), "sess_bad={sess_bad}");
        assert!(
            sess_bad.contains("\"shared_preamble\":\"\""),
            "sess_bad={sess_bad}"
        );

        let provable = "\
method Simple(x: int) returns (y: int)
  requires x >= 0
  ensures y >= 1
{
  y := x + 1;
}
";
        let sp = compile_to_vcs_session(provable, "sp.dfy", 10);
        assert!(sp.contains("\"ok\":true"), "sp={sp}");
        assert!(
            sp.contains("\"proved_by_fast_path\":true"),
            "expected fast path proof on Simple: sp={sp}"
        );

        let invalid = "\
method Bad(x: int) returns (y: int)
  requires x >= 0
  ensures y > 10
{
  y := x;
}
";
        let si = compile_to_vcs_session(invalid, "si.dfy", 10);
        assert!(si.contains("\"ok\":true"), "si={si}");
        assert!(
            si.contains("\"proved_by_fast_path\":false"),
            "invalid method must not be proved by fast path: si={si}"
        );
    }

    #[test]
    fn formats_analyzes_and_compiles_multi_file_projects() {
        let formatted = format_dafny("method M(x:int) returns(y:int)\n{\ny:=x+1;\n}\n");
        assert!(formatted.contains("\"ok\":true"), "formatted={formatted}");
        assert!(formatted.contains("  y:=x+1;"), "formatted={formatted}");

        let bad_fmt = format_dafny("method Broken( {");
        assert!(bad_fmt.contains("\"ok\":false"), "bad_fmt={bad_fmt}");

        let files_json = r#"[
            {"path":"main.dfy","content":"include \"math.dfy\"\nmethod Check(x: int) returns (y: int)\n  requires x >= 0\n  ensures y >= 1\n{\n  y := Inc(x);\n}\n"},
            {"path":"math.dfy","content":"function Inc(x: int): int { x + 1 }\n"}
        ]"#;
        let opts_json = r#"{"allow_warnings":false,"timeout_secs":10}"#;

        let analysis = analyze_project(files_json, "main.dfy", opts_json);
        assert!(analysis.contains("\"ok\":true"), "analysis={analysis}");
        assert!(
            analysis.contains("\"name\":\"Check\""),
            "analysis={analysis}"
        );
        assert!(analysis.contains("\"name\":\"Inc\""), "analysis={analysis}");
        assert!(analysis.contains("\"end_line\":"), "analysis={analysis}");

        let boogie = compile_project_to_boogie(files_json, "main.dfy", opts_json);
        assert!(boogie.contains("\"ok\":true"), "boogie={boogie}");
        assert!(
            boogie.contains("Impl$$_module.__default.Check"),
            "boogie={boogie}"
        );

        let sess = compile_project_to_vcs_session(files_json, "main.dfy", opts_json);
        assert!(sess.contains("\"ok\":true"), "sess={sess}");
        assert!(sess.contains("\"fast_path_steps\":"), "sess={sess}");
        assert!(sess.contains("\"shared_preamble\":"), "sess={sess}");

        let std_files = r#"[{"path":"main.dfy","content":"import opened Std.Wrappers\nmethod M() returns (o: Option<int>) { o := Some(1); }\n"}]"#;
        let std_opts = r#"{"standard_libraries":true}"#;
        let std_analysis = analyze_project(std_files, "main.dfy", std_opts);
        assert!(std_analysis.contains("\"ok\":true"), "std={std_analysis}");
        assert!(
            !std_analysis.contains("\"name\":\"Some\""),
            "stdlib symbols should be excluded: {std_analysis}"
        );

        let ce = format_counterexample(
            "(model (define-fun x () Int (- 3)) (define-fun bayleaf_fail_0 () Bool true))",
        );
        assert!(ce.contains("\"name\":\"x\",\"value\":\"(- 3)\""), "ce={ce}");
        assert!(!ce.contains("bayleaf_fail_0"), "ce={ce}");
    }

    #[test]
    fn wasm_session_uses_sliced_prover_narrowing_and_respects_rlimit() {
        let multi_ok = "\
method Multi(x: int) returns (y: int)
  requires x >= 0
  ensures y >= 1
{
  y := x + 1;
  assert y > x;
  assert y >= 1;
}
";
        let files_ok = format!(
            r#"[{{"path":"multi.dfy","content":{}}}]"#,
            json_string(multi_ok)
        );
        let opts_json = r#"{"allow_warnings":false,"timeout_secs":10}"#;
        let ok_sess = compile_project_to_vcs_session(&files_ok, "multi.dfy", opts_json);
        assert!(ok_sess.contains("\"ok\":true"), "ok_sess={ok_sess}");
        assert!(
            ok_sess.contains("\"proved_by_fast_path\":true"),
            "expected multi-assertion method discharged by fast path: {ok_sess}"
        );
        assert!(
            !ok_sess.contains("\"fast_path_steps\":0"),
            "expected nonzero fast_path_steps: {ok_sess}"
        );

        let rlimit_src = "\
method {:rlimit 1000} WithRlimit(x: int) returns (y: int)
  requires x >= 0
  ensures y >= 1
{
  y := x + 1;
}
";
        let sr = compile_to_vcs_session(rlimit_src, "rlimit.dfy", 10);
        assert!(sr.contains("\"ok\":true"), "sr={sr}");
        assert!(
            sr.contains("\"proved_by_fast_path\":false"),
            "rlimit VC must fall back to Z3: {sr}"
        );

        let partial_src = "\
method Partial(x: int) returns (y: int)
  requires x >= 0
  ensures y > 100
{
  y := x + 1;
  assert y >= 1;
}
";
        let sp = compile_to_vcs_session(partial_src, "partial.dfy", 10);
        assert!(sp.contains("\"ok\":true"), "sp={sp}");
        assert!(
            sp.contains("\"proved_by_fast_path\":false"),
            "partially provable VC must not be fully discharged: {sp}"
        );
        let parsed = parse_json(&sp).expect("valid json");
        let smt2 = parsed
            .get("vcs")
            .and_then(JsonVal::as_array)
            .and_then(|arr| arr.first())
            .and_then(|vc| vc.get("smt2"))
            .and_then(JsonVal::as_str)
            .expect("vc smt2");
        assert!(
            smt2.contains("false"),
            "expected narrowed assertion replaced with false in smt2: {smt2}"
        );
    }
}
