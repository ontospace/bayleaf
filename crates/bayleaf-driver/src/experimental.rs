#![allow(clippy::literal_string_with_formatting_args)]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Read as _};
use std::path::Path;

use bayleaf_boogie::translate_to_boogie;
use bayleaf_core::{
    DafnyOptions, ExitValue, SourceFile, SourceMap, Span, format_parse_error_summary,
    format_resolve_error_summary,
};
use bayleaf_resolve::hir::{
    FunctionHir, MethodHir, ResolvedProgram, SpecClauseHir, SpecKind, TypedExpr, TypedExprKind,
    TypedStmt, TypedStmtKind,
};
use bayleaf_resolve::resolve_units;
use bayleaf_resolve::types::Ty;
use bayleaf_rewrite::rewrite_program;
use bayleaf_smt::{Z3Status, solve_vcs_detailed};
use bayleaf_syntax::load_program_with_includes;
use bayleaf_vc::generate_vcs;

fn load_and_resolve(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> Result<(SourceMap, ResolvedProgram, String), ExitValue> {
    if opts.inputs.is_empty() && !opts.stdin && stdin_override.is_none() {
        let _ = writeln!(stdout, "CLI: Error: No input files were specified.");
        return Err(ExitValue::PreprocessingError);
    }

    let stdin_text = if let Some(s) = stdin_override {
        Some(s)
    } else if opts.stdin {
        let mut buf = String::new();
        if let Err(err) = io::stdin().read_to_string(&mut buf) {
            let _ = writeln!(stdout, "Error reading stdin: {err}");
            return Err(ExitValue::PreprocessingError);
        }
        Some(buf)
    } else {
        None
    };

    let mut sources = SourceMap::new();
    let loaded = load_program_with_includes(&mut sources, &opts.inputs, stdin_text, opts);
    let primary_basename = sources
        .files()
        .first()
        .map_or_else(|| "<input>".to_owned(), SourceFile::basename);

    if !loaded.diagnostics.is_empty() {
        for diag in &loaded.diagnostics {
            let rendered =
                diag.render(&sources, opts.use_basename_for_filename, opts.show_snippets);
            let _ = stdout.write_all(rendered.as_bytes());
        }
        if let Some(exit) = loaded.exit_override {
            return Err(exit);
        }
        let _ = stdout.write_all(
            format_parse_error_summary(loaded.diagnostics.len(), &primary_basename).as_bytes(),
        );
        return Err(ExitValue::DafnyError);
    }

    let resolved = match resolve_units(&loaded.units, opts) {
        Ok(r) => r,
        Err(diags) => {
            for diag in &diags {
                let rendered =
                    diag.render(&sources, opts.use_basename_for_filename, opts.show_snippets);
                let _ = stdout.write_all(rendered.as_bytes());
            }
            let _ = stdout
                .write_all(format_resolve_error_summary(diags.len(), &primary_basename).as_bytes());
            return Err(ExitValue::DafnyError);
        }
    };

    Ok((sources, resolved, primary_basename))
}

/// Execute `bayleaf doc`.
pub fn run_doc(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let Ok((sources, resolved, primary_basename)) = load_and_resolve(opts, stdin_override, stdout)
    else {
        return ExitValue::DafnyError;
    };

    let is_html = opts.audit_report_format == "html";
    let rendered = if is_html {
        render_doc_html(&primary_basename, &resolved, &sources)
    } else {
        render_doc_markdown(&primary_basename, &resolved, &sources)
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

fn render_doc_markdown(title: &str, resolved: &ResolvedProgram, sources: &SourceMap) -> String {
    let mut out = format!("# Dafny Documentation: {title}\n\n");

    if !resolved.datatypes.is_empty() {
        out.push_str("## Datatypes\n\n");
        for dt in &resolved.datatypes {
            let doc = extract_doc_comment(sources, dt.span);
            let ctors: Vec<&str> = dt.ctors.iter().map(|c| c.name.as_str()).collect();
            let _ = writeln!(out, "- **{}** (`{}`)", dt.name, ctors.join(" | "));
            if !doc.is_empty() {
                let _ = writeln!(out, "  - {doc}");
            }
        }
        out.push('\n');
    }

    if !resolved.classes.is_empty() || !resolved.traits.is_empty() {
        out.push_str("## Classes and Traits\n\n");
        for tr in &resolved.traits {
            let doc = extract_doc_comment(sources, tr.span);
            let _ = writeln!(out, "- **trait {}**", tr.name);
            if !doc.is_empty() {
                let _ = writeln!(out, "  - {doc}");
            }
        }
        for cls in &resolved.classes {
            let doc = extract_doc_comment(sources, cls.span);
            let _ = writeln!(out, "- **class {}**", cls.name);
            if !doc.is_empty() {
                let _ = writeln!(out, "  - {doc}");
            }
        }
        out.push('\n');
    }

    out.push_str("## Functions\n\n");
    for f in &resolved.functions {
        if f.is_included {
            continue;
        }
        let doc = extract_doc_comment(sources, f.span);
        let params: Vec<String> = f
            .params
            .iter()
            .map(|p| format!("{}: {:?}", p.name, p.ty))
            .collect();
        let _ = writeln!(
            out,
            "- `{}`({}) -> `{:?}` (requires: {}, ensures: {})",
            f.full_name,
            params.join(", "),
            f.return_ty,
            f.requires.len(),
            f.ensures.len()
        );
        if !doc.is_empty() {
            let _ = writeln!(out, "  - {doc}");
        }
    }
    out.push('\n');

    out.push_str("## Methods and Lemmas\n\n");
    for m in &resolved.methods {
        if m.is_included {
            continue;
        }
        let doc = extract_doc_comment(sources, m.span);
        let params: Vec<String> = m
            .params
            .iter()
            .map(|p| format!("{}: {:?}", p.name, p.ty))
            .collect();
        let _ = writeln!(
            out,
            "- `{}`({}) (requires: {}, ensures: {})",
            m.full_name,
            params.join(", "),
            m.requires.len(),
            m.ensures.len()
        );
        if !doc.is_empty() {
            let _ = writeln!(out, "  - {doc}");
        }
    }
    out
}

fn render_doc_html(title: &str, resolved: &ResolvedProgram, sources: &SourceMap) -> String {
    let md = render_doc_markdown(title, resolved, sources);
    let escaped = md
        .replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;");
    format!(
        "<!DOCTYPE html>\n<html><head><meta charset=\"utf-8\"><title>{title}</title></head>\n<body><pre>{escaped}</pre></body></html>\n"
    )
}

/// Execute `bayleaf generate-tests`.
pub fn run_generate_tests(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let Ok((sources, resolved, primary_basename)) = load_and_resolve(opts, stdin_override, stdout)
    else {
        return ExitValue::DafnyError;
    };

    let mut ce_notes = Vec::new();
    if let Ok(rewritten) = rewrite_program(&resolved, opts) {
        let mut ce_opts = opts.clone();
        ce_opts.extract_counterexample = true;
        ce_opts.no_cache = true;
        let boogie = translate_to_boogie(&rewritten, &ce_opts);
        let vcs = generate_vcs(&boogie, &ce_opts, &sources);
        let report = solve_vcs_detailed(&vcs, &ce_opts);
        for (vc, res) in vcs.iter().zip(report.results.iter()) {
            if let Some(ce) = &res.counterexample {
                ce_notes.push((vc.member_name.clone(), ce.replace('\n', " | ")));
            }
        }
    }

    let mut out = format!("// Generated tests by bayleaf for {primary_basename}\n");
    for (member, note) in &ce_notes {
        let _ = writeln!(out, "// Counterexample for {member}: {note}");
    }

    let mut test_count = 0_usize;
    for f in &resolved.functions {
        if f.is_included
            || f.is_ghost
            || f.enclosing_datatype.is_some()
            || !f.type_params.is_empty()
        {
            continue;
        }
        let args: Vec<String> = f.params.iter().map(|p| sample_dafny_value(&p.ty)).collect();
        let _ = writeln!(
            out,
            "method {{:test}} Test_{}_{}() {{",
            sanitize_test_id(&f.name),
            test_count
        );
        let _ = writeln!(out, "  var _r := {}({});", f.name, args.join(", "));
        out.push_str("  expect true;\n}\n");
        test_count += 1;
    }
    for m in &resolved.methods {
        if m.is_included
            || m.is_ghost
            || m.is_test
            || m.enclosing_datatype.is_some()
            || !m.type_params.is_empty()
            || m.name == "Main"
            || !m.requires.is_empty()
        {
            continue;
        }
        let args: Vec<String> = m.params.iter().map(|p| sample_dafny_value(&p.ty)).collect();
        let _ = writeln!(
            out,
            "method {{:test}} Test_{}_{}() {{",
            sanitize_test_id(&m.name),
            test_count
        );
        if m.returns.is_empty() {
            let _ = writeln!(out, "  {}({});", m.name, args.join(", "));
        } else {
            let rets: Vec<String> = (0..m.returns.len()).map(|i| format!("_out_{i}")).collect();
            let _ = writeln!(
                out,
                "  var {} := {}({});",
                rets.join(", "),
                m.name,
                args.join(", ")
            );
        }
        out.push_str("}\n");
        test_count += 1;
    }

    if test_count == 0 {
        out.push_str("method {:test} EmptySmokeTest() {\n  expect true;\n}\n");
    }

    emit_output_or_stdout(opts.output_path.as_deref(), &out, stdout)
}

fn sample_dafny_value(ty: &Ty) -> String {
    match ty.unwrap_ghost() {
        Ty::Bool => "true".to_owned(),
        Ty::Real => "0.0".to_owned(),
        Ty::Char => "'a'".to_owned(),
        Ty::Seq(inner) if matches!(inner.as_ref(), Ty::Char) => "\"\"".to_owned(),
        Ty::Seq(_) => "[]".to_owned(),
        Ty::Set(_) | Ty::ISet(_) => "{}".to_owned(),
        Ty::MultiSet(_) => "multiset{}".to_owned(),
        Ty::Map(_, _) | Ty::IMap(_, _) => "map[]".to_owned(),
        Ty::Subset { base, .. } | Ty::Newtype { base, .. } => sample_dafny_value(base),
        _ => "0".to_owned(),
    }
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

/// Execute `bayleaf find-dead-code`.
pub fn run_find_dead_code(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let Ok((sources, resolved, _)) = load_and_resolve(opts, stdin_override, stdout) else {
        return ExitValue::DafnyError;
    };

    let mut findings: Vec<(Span, String)> = Vec::new();
    for m in &resolved.methods {
        if m.is_included {
            continue;
        }
        if let Some(body) = &m.body {
            scan_dead_stmts(body, &mut findings);
        }
        if !m.requires.is_empty()
            && !m.is_axiom
            && method_precondition_is_vacuous(&resolved, m, opts, &sources)
        {
            findings.push((
                m.span,
                format!(
                    "Precondition of `{}` is unsatisfiable (vacuous dead code)",
                    m.full_name
                ),
            ));
        }
    }
    for f in &resolved.functions {
        if f.is_included {
            continue;
        }
        if let Some(body) = &f.by_method {
            scan_dead_stmts(body, &mut findings);
        }
        if !f.requires.is_empty()
            && !f.is_axiom
            && function_precondition_is_vacuous(&resolved, f, opts, &sources)
        {
            findings.push((
                f.span,
                format!(
                    "Precondition of `{}` is unsatisfiable (vacuous dead code)",
                    f.full_name
                ),
            ));
        }
    }

    for (span, msg) in &findings {
        let loc = format_loc(*span, &sources, opts.use_basename_for_filename);
        let _ = writeln!(stdout, "{loc}: Warning: [DeadCode] {msg}");
    }
    let _ = writeln!(
        stdout,
        "Dead code analysis complete: {} finding(s).",
        findings.len()
    );
    ExitValue::Success
}

fn scan_dead_stmts(stmts: &[TypedStmt], out: &mut Vec<(Span, String)>) -> bool {
    let mut terminated = false;
    for s in stmts {
        if terminated {
            out.push((s.span, "Unreachable statement".to_owned()));
            break;
        }
        match &s.kind {
            TypedStmtKind::Return { .. }
            | TypedStmtKind::Break { .. }
            | TypedStmtKind::Continue { .. } => {
                terminated = true;
            }
            TypedStmtKind::Assert { expr, .. } | TypedStmtKind::Assume { expr, .. }
                if matches!(expr.kind, TypedExprKind::BoolLit(false)) =>
            {
                terminated = true;
            }
            TypedStmtKind::Block(inner) => {
                if scan_dead_stmts(inner, out) {
                    terminated = true;
                }
            }
            TypedStmtKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                if let Some(c) = cond {
                    if matches!(c.kind, TypedExprKind::BoolLit(false)) {
                        if let Some(first) = then_branch.first() {
                            out.push((
                                first.span,
                                "Unreachable then-branch (`if false`)".to_owned(),
                            ));
                        }
                    } else if matches!(c.kind, TypedExprKind::BoolLit(true))
                        && let Some(el) = else_branch
                    {
                        out.push((el.span, "Unreachable else-branch (`if true`)".to_owned()));
                    }
                }
                let t_term = scan_dead_stmts(then_branch, out);
                let e_term = else_branch
                    .as_deref()
                    .is_some_and(|el| scan_dead_stmts(std::slice::from_ref(el), out));
                if t_term && e_term {
                    terminated = true;
                }
            }
            TypedStmtKind::While { cond, body, .. } => {
                if let Some(c) = cond
                    && matches!(c.kind, TypedExprKind::BoolLit(false))
                    && let Some(b) = body
                    && let Some(first) = b.first()
                {
                    out.push((
                        first.span,
                        "Unreachable loop body (`while false`)".to_owned(),
                    ));
                }
                if let Some(b) = body {
                    let _ = scan_dead_stmts(b, out);
                }
            }
            _ => {}
        }
    }
    terminated
}

fn method_precondition_is_vacuous(
    resolved: &ResolvedProgram,
    m: &MethodHir,
    opts: &DafnyOptions,
    sources: &SourceMap,
) -> bool {
    let mut probe = m.clone();
    probe.body = Some(Vec::new());
    probe.ensures = vec![SpecClauseHir {
        kind: SpecKind::Ensures,
        is_free: false,
        label: None,
        expr: TypedExpr {
            kind: TypedExprKind::BoolLit(false),
            ty: Ty::Bool,
            span: m.span,
        },
        span: m.span,
    }];
    let mut single = resolved.clone();
    single.methods = vec![probe];
    single.functions = Vec::new();
    let Ok(rewritten) = rewrite_program(&single, opts) else {
        return false;
    };
    let boogie = translate_to_boogie(&rewritten, opts);
    let vcs = generate_vcs(&boogie, opts, sources);
    let rep = solve_vcs_detailed(&vcs, opts);
    !rep.results.is_empty() && rep.results.iter().all(|r| r.status == Z3Status::Unsat)
}

fn function_precondition_is_vacuous(
    resolved: &ResolvedProgram,
    f: &FunctionHir,
    opts: &DafnyOptions,
    sources: &SourceMap,
) -> bool {
    let probe = MethodHir {
        id: f.id,
        module_path: f.module_path.clone(),
        name: f.name.clone(),
        full_name: f.full_name.clone(),
        boogie_name: f.boogie_name.clone(),
        enclosing_datatype: f.enclosing_datatype,
        is_static: f.is_static,
        kind: bayleaf_syntax::MethodKind::Lemma,
        is_ghost: true,
        is_test: false,
        is_opaque: false,
        is_axiom: false,
        is_concurrent: false,
        verify_disabled: false,
        is_recursive: false,
        scc_id: None,
        induction_disabled: true,
        induction_vars: Vec::new(),
        resource_limit: None,
        time_limit: None,
        type_params: f.type_params.clone(),
        this_param: f.this_param.clone(),
        params: f.params.clone(),
        returns: Vec::new(),
        requires: f.requires.clone(),
        has_explicit_reads: false,
        reads_star: false,
        ensures: vec![SpecClauseHir {
            kind: SpecKind::Ensures,
            is_free: false,
            label: None,
            expr: TypedExpr {
                kind: TypedExprKind::BoolLit(false),
                ty: Ty::Bool,
                span: f.span,
            },
            span: f.span,
        }],
        reads: Vec::new(),
        modifies: Vec::new(),
        decreases: Vec::new(),
        has_explicit_decreases: false,
        k_param: None,
        body: Some(Vec::new()),
        file_id: f.file_id,
        is_included: false,
        span: f.span,
    };
    let mut single = resolved.clone();
    single.methods = vec![probe];
    single.functions = Vec::new();
    let Ok(rewritten) = rewrite_program(&single, opts) else {
        return false;
    };
    let boogie = translate_to_boogie(&rewritten, opts);
    let vcs = generate_vcs(&boogie, opts, sources);
    let rep = solve_vcs_detailed(&vcs, opts);
    !rep.results.is_empty() && rep.results.iter().all(|r| r.status == Z3Status::Unsat)
}

/// Execute `bayleaf merge-coverage-reports`.
pub fn run_merge_coverage_reports(opts: &DafnyOptions, stdout: &mut impl io::Write) -> ExitValue {
    if opts.inputs.is_empty() {
        let _ = writeln!(
            stdout,
            "CLI: Error: No input coverage files were specified."
        );
        return ExitValue::PreprocessingError;
    }

    let mut header: Option<String> = None;
    let mut merged: BTreeMap<String, Vec<String>> = BTreeMap::new();

    for path in &opts.inputs {
        let Ok(content) = fs::read_to_string(path) else {
            let _ = writeln!(stdout, "Error reading coverage report '{}'", path.display());
            return ExitValue::PreprocessingError;
        };
        for line in content.lines() {
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            let cols: Vec<String> = trimmed.split(',').map(|c| c.trim().to_owned()).collect();
            if is_header_row(&cols) {
                if header.is_none() {
                    header = Some(cols.join(","));
                }
                continue;
            }
            let Some(key) = cols.first().cloned() else {
                continue;
            };
            match merged.get_mut(&key) {
                None => {
                    merged.insert(key, cols);
                }
                Some(existing) => merge_csv_row(existing, &cols),
            }
        }
    }

    let mut out = String::new();
    if let Some(h) = header {
        out.push_str(&h);
        out.push('\n');
    }
    for row in merged.into_values() {
        out.push_str(&row.join(","));
        out.push('\n');
    }

    emit_output_or_stdout(opts.output_path.as_deref(), &out, stdout)
}

fn is_header_row(cols: &[String]) -> bool {
    let Some(c0) = cols.first() else {
        return false;
    };
    let lower = c0.to_ascii_lowercase();
    lower == "location" || lower == "file" || lower == "member" || lower == "name"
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

fn format_loc(span: Span, sources: &SourceMap, use_basename: bool) -> String {
    sources.get(span.file).map_or_else(
        || "<unknown>".to_owned(),
        |f| {
            let lc = f.line_col(span.start);
            let p = if use_basename {
                f.basename()
            } else {
                f.path.to_string_lossy().into_owned()
            };
            format!("{p}({},{})", lc.line, lc.col_zero_based)
        },
    )
}

fn emit_output_or_stdout(
    output_path: Option<&Path>,
    content: &str,
    stdout: &mut impl io::Write,
) -> ExitValue {
    if let Some(path) = output_path {
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
            && let Err(err) = fs::create_dir_all(parent)
        {
            let _ = writeln!(stdout, "Error creating parent directory: {err}");
            return ExitValue::PreprocessingError;
        }
        if let Err(err) = fs::write(path, content) {
            let _ = writeln!(stdout, "Error writing '{}': {err}", path.display());
            return ExitValue::PreprocessingError;
        }
    } else {
        let _ = stdout.write_all(content.as_bytes());
    }
    ExitValue::Success
}
