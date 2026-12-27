//! Lazy-loaded WebAssembly entry point for `bayleaf` multi-target code generation.
//!
//! Kept separate from `bayleaf-wasm` so Cloudflare Workers builds stay lean and
//! preserve `bayleaf-wasm`'s `forbiddenTransitive` isolation from `bayleaf-codegen`.

use std::fmt::Write as _;

use bayleaf_codegen::outline::{Outline, Unit};
use bayleaf_codegen::{CodegenOptions, Target, compile_program};
use bayleaf_core::{
    DafnyOptions, Diagnostic, JsonVal, Severity, SourceMap, Span, json_string, parse_json,
};
use bayleaf_resolve::resolve_units;
use bayleaf_syntax::load_program_in_memory;
use wasm_bindgen::prelude::*;

/// Return the Bayleaf codegen WASM crate version.
#[wasm_bindgen]
#[must_use]
pub fn version() -> String {
    env!("CARGO_PKG_VERSION").to_owned()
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

fn diagnostics_to_json(sources: &SourceMap, diags: &[Diagnostic]) -> String {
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

fn err_response(diags_json: &str, error: &str) -> String {
    format!(
        "{{\"ok\":false,\"diagnostics\":{diags_json},\"error\":{},\"entry_file\":\"\",\"files\":[]}}",
        json_string(error)
    )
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

fn parse_codegen_opts(opts_json: &str, target_raw: &str) -> (DafnyOptions, bool, bool) {
    let mut opts = DafnyOptions {
        no_cache: true,
        translate_target: Some(target_raw.to_owned()),
        // Dafny translates to Rust only with this option, and the playground has no other command.
        enforce_determinism: target_raw == "rs",
        ..DafnyOptions::default()
    };
    let mut test_mode = false;
    let mut optimize_wrappers = true;
    let trimmed = opts_json.trim();
    if trimmed.is_empty() {
        return (opts, test_mode, optimize_wrappers);
    }
    let Ok(val) = parse_json(trimmed) else {
        return (opts, test_mode, optimize_wrappers);
    };
    if let Some(b) = val.get("allow_warnings").and_then(JsonVal::as_bool) {
        opts.allow_warnings = b;
    }
    if let Some(b) = val.get("unicode_char").and_then(JsonVal::as_bool) {
        opts.unicode_char = b;
        opts.unicode_char_explicit_false = !b;
    }
    if let Some(b) = val.get("enforce_determinism").and_then(JsonVal::as_bool) {
        opts.enforce_determinism = b;
    }
    if let Some(b) = val.get("standard_libraries").and_then(JsonVal::as_bool) {
        opts.standard_libraries = b;
    }
    if let Some(b) = val.get("test_mode").and_then(JsonVal::as_bool) {
        test_mode = b;
    }
    if let Some(b) = val
        .get("optimize_erasable_datatype_wrappers")
        .and_then(JsonVal::as_bool)
    {
        optimize_wrappers = b;
    }
    (opts, test_mode, optimize_wrappers)
}

fn file_stem_of(entry_file: &str) -> String {
    let basename = entry_file.rsplit(['/', '\\']).next().unwrap_or("main");
    let stem = basename
        .strip_suffix(".dfy")
        .or_else(|| basename.strip_suffix(".DFY"))
        .unwrap_or(basename);
    if stem.is_empty() {
        "main".to_owned()
    } else {
        stem.to_owned()
    }
}

/// Translate a multi-file in-memory Dafny project to any supported target language
/// (`rs`, `js`, `py`, `go`, `cs`, `java`).
///
/// Returns JSON: `{"ok":bool,"diagnostics":[...],"error":string|null,"entry_file":string,"files":[{"path":string,"content":string}]}`.
#[wasm_bindgen]
#[must_use]
pub fn translate_project(
    files_json: &str,
    entry_file: &str,
    target: &str,
    opts_json: &str,
) -> String {
    let Some(parsed_target) = Target::parse(target) else {
        return err_response("[]", &format!("unsupported target '{target}'"));
    };
    let files = match parse_virtual_files(files_json) {
        Ok(f) => f,
        Err(msg) => return err_response("[]", &msg),
    };
    let (opts, test_mode, optimize_wrappers) =
        parse_codegen_opts(opts_json, parsed_target.extension());
    let mut sources = SourceMap::new();
    let loaded = load_program_in_memory(&mut sources, &files, entry_file, &opts);
    if !loaded.diagnostics.is_empty() {
        let diags = diagnostics_to_json(&sources, &loaded.diagnostics);
        return err_response(&diags, "parse failed");
    }
    let resolved = match resolve_units(&loaded.units, &opts) {
        Ok(r) => r,
        Err(diags) => {
            let diags_json = diagnostics_to_json(&sources, &diags);
            return err_response(&diags_json, "resolution failed");
        }
    };
    let programs: Vec<_> = (loaded.units.iter())
        .map(|u| resolved.with_inherited(&u.program))
        .collect();
    let units: Vec<Unit<'_>> = (loaded.units.iter().zip(&programs))
        .map(|(u, program)| Unit {
            program,
            is_included: !u.is_root,
            is_library: u.is_library,
        })
        .collect();
    let cg_opts = CodegenOptions {
        target: parsed_target,
        stem: file_stem_of(entry_file),
        test_mode,
        test_filters: Vec::new(),
        optimize_erasable_datatype_wrappers: optimize_wrappers,
        unicode_char: opts.unicode_char,
        enforce_determinism: opts.enforce_determinism,
        emit_uncompilable_code: false,
        general_traits: opts.general_traits,
        outline: Outline::new(&units),
    };
    match compile_program(&resolved, &cg_opts) {
        Ok(generated) => {
            let mut files_out = String::from("[");
            for (i, (path, content)) in generated.files.iter().enumerate() {
                if i > 0 {
                    files_out.push(',');
                }
                let _ = write!(
                    files_out,
                    "{{\"path\":{},\"content\":{}}}",
                    json_string(&path.to_string_lossy()),
                    json_string(content)
                );
            }
            files_out.push(']');
            format!(
                "{{\"ok\":true,\"diagnostics\":{},\"error\":null,\"entry_file\":{},\"files\":{files_out}}}",
                diagnostics_to_json(&sources, &resolved.warnings),
                json_string(&generated.entry_file.to_string_lossy())
            )
        }
        Err(msg) => {
            let diags = diagnostics_to_json(&sources, &resolved.warnings);
            err_response(&diags, &msg)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[allow(clippy::literal_string_with_formatting_args)]
    fn translates_to_all_six_targets_and_supports_test_mode() {
        let files = r#"[{"path":"main.dfy","content":"include \"helper.dfy\"\nmethod {:test} TestDouble() { expect Double(3) == 6; }\nmethod Main() { print \"hello \", Double(21), \"\\n\"; }\n"},{"path":"helper.dfy","content":"function Double(x: int): int { x + x }\n"}]"#;
        for target in ["rs", "js", "py", "go", "cs", "java"] {
            let out = translate_project(files, "main.dfy", target, "{}");
            assert!(out.contains("\"ok\":true"), "target={target} out={out}");
            assert!(out.contains("\"files\":[{"), "target={target} out={out}");
        }
        let js_test = translate_project(files, "main.dfy", "js", r#"{"test_mode":true}"#);
        assert!(js_test.contains("\"ok\":true"), "js_test={js_test}");
        assert!(js_test.contains("TestDouble: "), "js_test={js_test}");
        assert!(js_test.contains("PASSED"), "js_test={js_test}");

        let bad_target = translate_project(files, "main.dfy", "brainfuck", "{}");
        assert!(bad_target.contains("\"ok\":false"), "bad={bad_target}");
    }
}
