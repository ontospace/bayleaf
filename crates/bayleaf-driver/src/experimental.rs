use std::collections::BTreeMap;
use std::collections::btree_map::Entry;
use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::Path;

use bayleaf_boogie::translate_to_boogie;
use bayleaf_core::{AuditReportFormat, DafnyOptions, ExitValue, SourceMap, Span};
use bayleaf_resolve::hir::{ResolvedProgram, VarDeclHir};
use bayleaf_resolve::types::Ty;
use bayleaf_rewrite::rewrite_program;
use bayleaf_smt::solve_vcs_detailed;
use bayleaf_syntax::MethodKind;
use bayleaf_vc::generate_vcs;

use crate::pipeline::{
    LoadedProgram, escape_html, format_dafny_ty, load_and_parse, resolve_loaded, validate_options,
    write_file_creating_parents,
};

fn load_resolved(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> Result<(LoadedProgram, ResolvedProgram), ExitValue> {
    let program = load_and_parse(opts, stdin_override, stdout, "<input>")?;
    let resolved = resolve_loaded(&program, opts, stdout)?;
    Ok((program, resolved))
}

/// Execute `bayleaf doc`.
pub fn run_doc(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let (program, resolved) = match load_resolved(opts, stdin_override, stdout) {
        Ok(loaded) => loaded,
        Err(exit) => return exit,
    };

    let is_html = opts.audit_report_format == Some(AuditReportFormat::Html);
    let rendered = if is_html {
        render_doc_html(&program.primary_basename, &resolved, &program.sources)
    } else {
        render_doc_markdown(&program.primary_basename, &resolved, &program.sources)
    };

    emit_output_or_stdout(opts.output_path.as_deref(), &rendered, stdout)
}

fn extract_doc_comment(sources: &SourceMap, span: Span) -> String {
    let Some(file) = sources.get(span.file) else {
        return String::new();
    };
    let lc = file.line_col(span.start);
    let target_line = usize::try_from(lc.line.saturating_sub(1)).unwrap_or(0);
    if target_line == 0 {
        return String::new();
    }
    let lines: Vec<&str> = file.text.lines().collect();
    let mut doc_lines = Vec::new();
    let mut idx = target_line;
    while idx > 0 {
        idx -= 1;
        let trimmed = lines.get(idx).copied().unwrap_or("").trim();
        if let Some(rest) = trimmed.strip_prefix("///") {
            doc_lines.push(rest.trim());
        } else if !(trimmed.starts_with("{:") || trimmed.is_empty() && doc_lines.is_empty()) {
            break;
        }
    }
    doc_lines.reverse();
    doc_lines.join(" ")
}

fn push_doc_comment(out: &mut String, sources: &SourceMap, span: Span) {
    let doc = extract_doc_comment(sources, span);
    if !doc.is_empty() {
        let _ = writeln!(out, "  - {doc}");
    }
}

fn format_params(params: &[VarDeclHir]) -> String {
    let params: Vec<String> = params
        .iter()
        .map(|p| format!("{}: {}", p.name, format_dafny_ty(&p.ty)))
        .collect();
    params.join(", ")
}

fn render_doc_markdown(title: &str, resolved: &ResolvedProgram, sources: &SourceMap) -> String {
    let mut out = format!("# Dafny Documentation: {title}\n\n");

    if !resolved.datatypes.is_empty() {
        out.push_str("## Datatypes\n\n");
        for dt in &resolved.datatypes {
            let ctors: Vec<&str> = dt.ctors.iter().map(|c| c.name.as_str()).collect();
            let _ = writeln!(out, "- **{}** (`{}`)", dt.name, ctors.join(" | "));
            push_doc_comment(&mut out, sources, dt.span);
        }
        out.push('\n');
    }

    if !resolved.classes.is_empty() || !resolved.traits.is_empty() {
        out.push_str("## Classes and Traits\n\n");
        for tr in &resolved.traits {
            let _ = writeln!(out, "- **trait {}**", tr.name);
            push_doc_comment(&mut out, sources, tr.span);
        }
        for cls in &resolved.classes {
            let _ = writeln!(out, "- **class {}**", cls.name);
            push_doc_comment(&mut out, sources, cls.span);
        }
        out.push('\n');
    }

    out.push_str("## Functions\n\n");
    for f in &resolved.functions {
        if f.is_included {
            continue;
        }
        let _ = writeln!(
            out,
            "- `{}`({}) -> `{}` (requires: {}, ensures: {})",
            f.full_name,
            format_params(&f.params),
            format_dafny_ty(&f.return_ty),
            f.requires.len(),
            f.ensures.len()
        );
        push_doc_comment(&mut out, sources, f.span);
    }
    out.push('\n');

    out.push_str("## Methods and Lemmas\n\n");
    for m in &resolved.methods {
        if m.is_included {
            continue;
        }
        let _ = writeln!(
            out,
            "- `{}`({}) (requires: {}, ensures: {})",
            m.full_name,
            format_params(&m.params),
            m.requires.len(),
            m.ensures.len()
        );
        push_doc_comment(&mut out, sources, m.span);
    }
    out
}

fn render_doc_html(title: &str, resolved: &ResolvedProgram, sources: &SourceMap) -> String {
    let md = render_doc_markdown(title, resolved, sources);
    let escaped_title = escape_html(title);
    let escaped_body = escape_html(&md);
    format!(
        "<!DOCTYPE html>\n<html><head><meta charset=\"utf-8\"><title>{escaped_title}</title></head>\n<body><pre>{escaped_body}</pre></body></html>\n"
    )
}

/// Execute `bayleaf generate-tests`.
pub fn run_generate_tests(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let (program, resolved) = match load_resolved(opts, stdin_override, stdout) {
        Ok(loaded) => loaded,
        Err(exit) => return exit,
    };

    let rewritten = rewrite_program(&resolved, opts);
    let mut ce_opts = opts.clone();
    ce_opts.extract_counterexample = true;
    ce_opts.no_cache = true;
    let boogie = translate_to_boogie(&rewritten, &ce_opts);
    let vcs = generate_vcs(&boogie, &ce_opts, &program.sources);
    let report = solve_vcs_detailed(&vcs, &ce_opts);
    let ce_notes: Vec<(String, String)> = vcs
        .iter()
        .zip(&report.results)
        .filter_map(|(vc, res)| {
            let ce = res.counterexample.as_ref()?;
            Some((vc.member_name.clone(), ce.replace('\n', " | ")))
        })
        .collect();

    let out = render_generated_tests(&program.primary_basename, &resolved, &ce_notes);
    emit_output_or_stdout(opts.output_path.as_deref(), &out, stdout)
}

fn render_generated_tests(
    primary_basename: &str,
    resolved: &ResolvedProgram,
    ce_notes: &[(String, String)],
) -> String {
    let mut out = format!("// Generated tests by bayleaf for {primary_basename}\n");
    for (member, note) in ce_notes {
        let _ = writeln!(out, "// Counterexample for {member}: {note}");
    }

    let test_attr = concat!("{", ":test}");
    let mut test_count = 0_usize;
    for f in &resolved.functions {
        if f.is_included
            || f.is_ghost
            || f.this_param.is_some()
            || f.enclosing_datatype.is_some()
            || !f.type_params.is_empty()
            || !f.requires.is_empty()
        {
            continue;
        }
        let Some(args) = sample_arguments(&f.params) else {
            continue;
        };
        let _ = writeln!(
            out,
            "\nmethod {test_attr} Test_{}_{}() {{",
            sanitize_test_id(&f.full_name),
            test_count
        );
        let _ = writeln!(out, "  var result := {}({});", f.full_name, args.join(", "));
        out.push_str("  expect true;\n}\n");
        test_count += 1;
    }
    for m in &resolved.methods {
        if m.is_included
            || m.is_ghost
            || m.is_test
            || m.kind == MethodKind::Constructor
            || m.this_param.is_some()
            || m.enclosing_datatype.is_some()
            || !m.type_params.is_empty()
            || m.name == "Main"
            || !m.requires.is_empty()
        {
            continue;
        }
        let Some(args) = sample_arguments(&m.params) else {
            continue;
        };
        let _ = writeln!(
            out,
            "\nmethod {test_attr} Test_{}_{}() {{",
            sanitize_test_id(&m.full_name),
            test_count
        );
        if m.returns.is_empty() {
            let _ = writeln!(out, "  {}({});", m.full_name, args.join(", "));
        } else {
            let rets: Vec<String> = (0..m.returns.len()).map(|i| format!("out_{i}")).collect();
            let _ = writeln!(
                out,
                "  var {} := {}({});",
                rets.join(", "),
                m.full_name,
                args.join(", ")
            );
        }
        out.push_str("}\n");
        test_count += 1;
    }

    if test_count == 0 {
        let _ = writeln!(
            out,
            "\nmethod {test_attr} EmptySmokeTest() {{\n  expect true;\n}}"
        );
    }

    out
}

fn sample_arguments(params: &[VarDeclHir]) -> Option<Vec<String>> {
    params.iter().map(|p| sample_dafny_value(&p.ty)).collect()
}

/// A literal of the type. Some types have none, and `0` or `[]` may not be in a constrained type.
fn sample_dafny_value(ty: &Ty) -> Option<String> {
    Some(match ty.unwrap_ghost() {
        Ty::Bool => "true".to_owned(),
        Ty::Int | Ty::Nat => "0".to_owned(),
        Ty::Real | Ty::Fp32 | Ty::Fp64 => "0.0".to_owned(),
        Ty::Char => "'a'".to_owned(),
        Ty::Seq(inner) if matches!(inner.as_ref(), Ty::Char) => "\"\"".to_owned(),
        Ty::Seq(_) => "[]".to_owned(),
        Ty::Set(_) => "{}".to_owned(),
        Ty::ISet(_) => "iset{}".to_owned(),
        Ty::MultiSet(_) => "multiset{}".to_owned(),
        Ty::Map(_, _) => "map[]".to_owned(),
        Ty::IMap(_, _) => "imap[]".to_owned(),
        Ty::Tuple(elems) => {
            let inner: Option<Vec<String>> = elems.iter().map(sample_dafny_value).collect();
            format!("({})", inner?.join(", "))
        }
        Ty::BitVec(w) => format!("(0 as bv{w})"),
        _ => return None,
    })
}

fn sanitize_test_id(s: &str) -> String {
    s.chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect()
}

/// Execute `bayleaf merge-coverage-reports`.
pub fn run_merge_coverage_reports(opts: &DafnyOptions, stdout: &mut impl io::Write) -> ExitValue {
    if let Err(exit) = validate_options(opts, stdout) {
        return exit;
    }

    if opts.inputs.is_empty() {
        let _ = writeln!(
            stdout,
            "CLI: Error: No input coverage files were specified."
        );
        return ExitValue::PreprocessingError;
    }

    let mut header: Option<Vec<String>> = None;
    let mut merged: BTreeMap<String, Vec<String>> = BTreeMap::new();

    for path in &opts.inputs {
        let Ok(content) = fs::read_to_string(path) else {
            let _ = writeln!(stdout, "Error reading coverage report '{}'", path.display());
            return ExitValue::PreprocessingError;
        };
        let records = match parse_csv_records(&content) {
            Ok(r) => r,
            Err(err) => {
                let _ = writeln!(
                    stdout,
                    "Error parsing CSV coverage report '{}': {err}",
                    path.display()
                );
                return ExitValue::DafnyError;
            }
        };
        for cols in records {
            if cols.is_empty() || (cols.len() == 1 && cols[0].is_empty()) {
                continue;
            }
            if is_header_row(&cols) {
                if header.is_none() {
                    header = Some(cols);
                }
                continue;
            }
            match merged.entry(cols[0].clone()) {
                Entry::Vacant(slot) => {
                    slot.insert(cols);
                }
                Entry::Occupied(mut slot) => merge_csv_row(slot.get_mut(), &cols),
            }
        }
    }

    let mut out = String::new();
    if let Some(h) = header {
        out.push_str(&format_csv_record(&h));
        out.push('\n');
    }
    for row in merged.into_values() {
        out.push_str(&format_csv_record(&row));
        out.push('\n');
    }

    emit_output_or_stdout(opts.output_path.as_deref(), &out, stdout)
}

fn parse_csv_records(input: &str) -> Result<Vec<Vec<String>>, String> {
    let chars: Vec<char> = input.chars().collect();
    let mut records = Vec::new();
    let mut row = Vec::new();
    let mut field = String::new();
    let mut in_quotes = false;
    let mut is_quoted = false;
    let mut at_field_start = true;
    let mut idx = 0_usize;

    while let Some(&ch) = chars.get(idx) {
        if in_quotes {
            if ch == '"' {
                if chars.get(idx + 1) == Some(&'"') {
                    field.push('"');
                    idx += 2;
                } else {
                    in_quotes = false;
                    idx += 1;
                }
            } else {
                field.push(ch);
                idx += 1;
            }
        } else if ch == '"' && at_field_start {
            in_quotes = true;
            is_quoted = true;
            at_field_start = false;
            idx += 1;
        } else if ch == ',' {
            row.push(csv_field(&mut field, &mut is_quoted));
            at_field_start = true;
            idx += 1;
        } else if ch == '\r' || ch == '\n' {
            if ch == '\r' && chars.get(idx + 1) == Some(&'\n') {
                idx += 1;
            }
            row.push(csv_field(&mut field, &mut is_quoted));
            if !(row.len() == 1 && row[0].is_empty()) {
                records.push(row);
            }
            row = Vec::new();
            at_field_start = true;
            idx += 1;
        } else {
            field.push(ch);
            at_field_start = false;
            idx += 1;
        }
    }

    if in_quotes {
        return Err("unterminated quoted CSV field".to_owned());
    }
    if !at_field_start || !row.is_empty() {
        row.push(csv_field(&mut field, &mut is_quoted));
        if !(row.len() == 1 && row[0].is_empty()) {
            records.push(row);
        }
    }
    Ok(records)
}

/// Takes the text of a field. The spaces around the text count only in quotes.
fn csv_field(field: &mut String, is_quoted: &mut bool) -> String {
    let text = std::mem::take(field);
    if std::mem::take(is_quoted) {
        text
    } else {
        text.trim().to_owned()
    }
}

fn format_csv_record(cols: &[String]) -> String {
    let formatted: Vec<String> = cols
        .iter()
        .map(|col| {
            if col.contains([',', '"', '\n', '\r']) || col.trim() != col {
                let escaped = col.replace('"', "\"\"");
                format!("\"{escaped}\"")
            } else {
                col.clone()
            }
        })
        .collect();
    formatted.join(",")
}

fn is_header_row(cols: &[String]) -> bool {
    cols.first().is_some_and(|c0| {
        matches!(
            c0.to_ascii_lowercase().as_str(),
            "location" | "file" | "member" | "name"
        )
    })
}

fn merge_csv_row(existing: &mut [String], incoming: &[String]) {
    for (ex, inc) in existing.iter_mut().zip(incoming.iter()).skip(1) {
        if let (Ok(a), Ok(b)) = (ex.parse::<u64>(), inc.parse::<u64>()) {
            *ex = a.saturating_add(b).to_string();
        } else if ex.eq_ignore_ascii_case("covered") || inc.eq_ignore_ascii_case("covered") {
            "covered".clone_into(ex);
        } else if ex.eq_ignore_ascii_case("true") || inc.eq_ignore_ascii_case("true") {
            "true".clone_into(ex);
        }
    }
}

fn emit_output_or_stdout(
    output_path: Option<&Path>,
    content: &str,
    stdout: &mut impl io::Write,
) -> ExitValue {
    if let Some(path) = output_path {
        if let Err(err) = write_file_creating_parents(path, content) {
            let _ = writeln!(stdout, "Error writing '{}': {err}", path.display());
            return ExitValue::PreprocessingError;
        }
    } else {
        let _ = stdout.write_all(content.as_bytes());
    }
    ExitValue::Success
}
