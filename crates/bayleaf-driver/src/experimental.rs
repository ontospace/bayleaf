use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::Path;

use bayleaf_boogie::translate_to_boogie;
use bayleaf_core::{AuditReportFormat, DafnyOptions, ExitValue, SourceMap, Span};
use bayleaf_resolve::hir::{
    FunctionHir, MethodHir, ResolvedProgram, SpecClauseHir, SpecKind, TypedExpr, TypedExprKind,
    TypedStmt, TypedStmtKind, VarDeclHir,
};
use bayleaf_resolve::types::{DefId, Ty};
use bayleaf_resolve::validate::visitor::{HirVisitor, walk_stmt};
use bayleaf_rewrite::rewrite_program;
use bayleaf_smt::{Z3Status, solve_vcs_detailed};
use bayleaf_syntax::{BinOp, MethodKind, UnOp};
use bayleaf_vc::generate_vcs;

use crate::pipeline::{
    LoadedProgram, escape_html, format_dafny_ty, format_location, load_and_parse, resolve_loaded,
    validate_options, write_file_creating_parents,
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
        Ty::Real => "0.0".to_owned(),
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

/// Execute `bayleaf find-dead-code`.
pub fn run_find_dead_code(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let (program, resolved) = match load_resolved(opts, stdin_override, stdout) {
        Ok(loaded) => loaded,
        Err(exit) => return exit,
    };

    // Probe in declaration order, so that the loops below can take the verdicts in turn.
    let method_probes = resolved
        .methods
        .iter()
        .filter(|m| needs_method_probe(m))
        .map(method_probe);
    let function_probes = resolved
        .functions
        .iter()
        .filter(|f| needs_function_probe(f))
        .map(function_probe);
    let probes: Vec<MethodHir> = method_probes.chain(function_probes).collect();
    let mut vacuous = probe_vacuity(&resolved, probes, opts, &program.sources).into_iter();

    let mut findings: Vec<(Span, String)> = Vec::new();
    for m in &resolved.methods {
        if m.is_included {
            continue;
        }
        if let Some(body) = &m.body {
            scan_dead_stmts(body, &mut findings);
        }
        if needs_method_probe(m) && vacuous.next() == Some(true) {
            findings.push(vacuous_precondition_finding(m.span, &m.full_name));
        }
    }
    for f in &resolved.functions {
        if f.is_included {
            continue;
        }
        if let Some(body) = &f.body {
            scan_dead_expr(body, &mut findings);
        }
        if let Some(body) = &f.by_method {
            scan_dead_stmts(body, &mut findings);
        }
        if needs_function_probe(f) && vacuous.next() == Some(true) {
            findings.push(vacuous_precondition_finding(f.span, &f.full_name));
        }
    }

    for (span, msg) in &findings {
        let loc = format_location(*span, &program.sources, opts.use_basename_for_filename);
        let _ = writeln!(stdout, "{loc}: Warning: [DeadCode] {msg}");
    }
    let _ = writeln!(
        stdout,
        "Dead code analysis complete: {} finding(s).",
        findings.len()
    );
    ExitValue::Success
}

fn vacuous_precondition_finding(span: Span, full_name: &str) -> (Span, String) {
    (
        span,
        format!("Precondition of `{full_name}` is unsatisfiable (vacuous dead code)"),
    )
}

/// Equality of two constant boolean or integer-literal expressions.
fn eval_const_eq(left: &TypedExpr, right: &TypedExpr) -> Option<bool> {
    if let (Some(a), Some(b)) = (eval_const_bool(left), eval_const_bool(right)) {
        Some(a == b)
    } else if let (TypedExprKind::IntLit(a), TypedExprKind::IntLit(b)) = (&left.kind, &right.kind) {
        let pa = a.replace('_', "").parse::<i128>().ok()?;
        let pb = b.replace('_', "").parse::<i128>().ok()?;
        Some(pa == pb)
    } else {
        None
    }
}

fn eval_const_bool(expr: &TypedExpr) -> Option<bool> {
    match &expr.kind {
        TypedExprKind::BoolLit(b) => Some(*b),
        TypedExprKind::Unary {
            op: UnOp::Not,
            expr: inner,
        } => eval_const_bool(inner).map(|b| !b),
        TypedExprKind::Binary { op, left, right } => match op {
            BinOp::And => match (eval_const_bool(left), eval_const_bool(right)) {
                (Some(false), _) | (_, Some(false)) => Some(false),
                (Some(true), Some(true)) => Some(true),
                _ => None,
            },
            BinOp::Or => match (eval_const_bool(left), eval_const_bool(right)) {
                (Some(true), _) | (_, Some(true)) => Some(true),
                (Some(false), Some(false)) => Some(false),
                _ => None,
            },
            BinOp::Implies => match (eval_const_bool(left), eval_const_bool(right)) {
                (Some(false), _) | (_, Some(true)) => Some(true),
                (Some(true), Some(false)) => Some(false),
                _ => None,
            },
            BinOp::Explies => match (eval_const_bool(left), eval_const_bool(right)) {
                (Some(true), _) | (_, Some(false)) => Some(true),
                (Some(false), Some(true)) => Some(false),
                _ => None,
            },
            BinOp::Equiv | BinOp::Eq => eval_const_eq(left, right),
            BinOp::Neq => eval_const_eq(left, right).map(|eq| !eq),
            _ => None,
        },
        _ => None,
    }
}

fn scan_dead_expr(expr: &TypedExpr, out: &mut Vec<(Span, String)>) {
    match &expr.kind {
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            scan_dead_expr(cond, out);
            match eval_const_bool(cond) {
                Some(false) => {
                    out.push((
                        then_branch.span,
                        "Unreachable then-branch (`if false`)".to_owned(),
                    ));
                    scan_dead_expr(else_branch, out);
                }
                Some(true) => {
                    out.push((
                        else_branch.span,
                        "Unreachable else-branch (`if true`)".to_owned(),
                    ));
                    scan_dead_expr(then_branch, out);
                }
                None => {
                    scan_dead_expr(then_branch, out);
                    scan_dead_expr(else_branch, out);
                }
            }
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            let _ = scan_dead_stmts(std::slice::from_ref(stmt.as_ref()), out);
            scan_dead_expr(inner, out);
        }
        TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::Cast { expr: inner, .. }
        | TypedExprKind::IsType { expr: inner, .. }
        | TypedExprKind::Cardinality(inner)
        | TypedExprKind::RealFloor(inner)
        | TypedExprKind::Old { expr: inner, .. }
        | TypedExprKind::Fresh { expr: inner, .. }
        | TypedExprKind::Allocated(inner)
        | TypedExprKind::Assigned(inner)
        | TypedExprKind::TupleIndex {
            receiver: inner, ..
        }
        | TypedExprKind::FieldRead {
            receiver: inner, ..
        }
        | TypedExprKind::ArrayLength {
            receiver: inner, ..
        }
        | TypedExprKind::DatatypeDiscriminator {
            receiver: inner, ..
        }
        | TypedExprKind::DatatypeDestructor {
            receiver: inner, ..
        }
        | TypedExprKind::MapMember {
            receiver: inner, ..
        }
        | TypedExprKind::MultiSetFrom(inner) => scan_dead_expr(inner, out),
        TypedExprKind::Binary { left, right, .. } => {
            scan_dead_expr(left, out);
            scan_dead_expr(right, out);
        }
        TypedExprKind::Let { rhs, body, .. } => {
            for r in rhs {
                scan_dead_expr(r, out);
            }
            scan_dead_expr(body, out);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            scan_dead_expr(scrutinee, out);
            for c in cases {
                scan_dead_expr(&c.body, out);
            }
        }
        TypedExprKind::Lambda { body, .. } => scan_dead_expr(body, out),
        _ => {}
    }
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
            | TypedStmtKind::Continue { .. } => terminated = true,
            TypedStmtKind::Assert { expr, by_block, .. } => {
                scan_dead_expr(expr, out);
                if let Some(b) = by_block {
                    let _ = scan_dead_stmts(b, out);
                }
                terminated = eval_const_bool(expr) == Some(false);
            }
            TypedStmtKind::Assume { expr, .. } => {
                scan_dead_expr(expr, out);
                terminated = eval_const_bool(expr) == Some(false);
            }
            TypedStmtKind::Block(inner) => terminated = scan_dead_stmts(inner, out),
            TypedStmtKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                terminated = scan_dead_if(cond.as_ref(), then_branch, else_branch.as_deref(), out);
            }
            TypedStmtKind::IfCase { cases } => {
                let mut all_term = !cases.is_empty();
                for (guard, body, span) in cases {
                    scan_dead_expr(guard, out);
                    if eval_const_bool(guard) == Some(false) {
                        out.push((*span, "Unreachable case branch (`case false`)".to_owned()));
                    } else if !scan_dead_stmts(body, out) {
                        all_term = false;
                    }
                }
                terminated = all_term;
            }
            TypedStmtKind::While { cond, body, .. } => {
                if let Some(c) = cond {
                    scan_dead_expr(c, out);
                    if eval_const_bool(c) == Some(false) {
                        if let Some(b) = body
                            && let Some(first) = b.first()
                        {
                            out.push((
                                first.span,
                                "Unreachable loop body (`while false`)".to_owned(),
                            ));
                        }
                        continue;
                    }
                }
                if let Some(b) = body {
                    let _ = scan_dead_stmts(b, out);
                }
            }
            TypedStmtKind::Opaque { body: b, .. }
            | TypedStmtKind::For { body: Some(b), .. }
            | TypedStmtKind::Forall { body: Some(b), .. } => {
                let _ = scan_dead_stmts(b, out);
            }
            TypedStmtKind::Match { scrutinee, cases } => {
                scan_dead_expr(scrutinee, out);
                for c in cases {
                    let _ = scan_dead_stmts(&c.body, out);
                }
            }
            TypedStmtKind::Label { stmt: inner, label } => {
                let inner = std::slice::from_ref(inner.as_ref());
                let ends = scan_dead_stmts(inner, out);
                let mut breaks = BreaksTo {
                    label,
                    found: false,
                };
                for s in inner {
                    breaks.visit_stmt(s);
                }
                terminated = ends && !breaks.found;
            }
            _ => {}
        }
    }
    terminated
}

/// Finds a `break` that goes to the end of the statement with `label`.
struct BreaksTo<'a> {
    label: &'a str,
    found: bool,
}

impl HirVisitor for BreaksTo<'_> {
    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        if let TypedStmtKind::Break { label: Some(l), .. } = &stmt.kind {
            self.found |= l == self.label;
        }
        walk_stmt(self, stmt);
    }
}

fn scan_dead_if(
    cond: Option<&TypedExpr>,
    then_branch: &[TypedStmt],
    else_branch: Option<&TypedStmt>,
    out: &mut Vec<(Span, String)>,
) -> bool {
    if let Some(c) = cond {
        scan_dead_expr(c, out);
        match eval_const_bool(c) {
            Some(false) => {
                if let Some(first) = then_branch.first() {
                    out.push((
                        first.span,
                        "Unreachable then-branch (`if false`)".to_owned(),
                    ));
                }
                return else_branch
                    .is_some_and(|el| scan_dead_stmts(std::slice::from_ref(el), out));
            }
            Some(true) => {
                if let Some(el) = else_branch {
                    out.push((el.span, "Unreachable else-branch (`if true`)".to_owned()));
                }
                return scan_dead_stmts(then_branch, out);
            }
            None => {}
        }
    }
    let t_term = scan_dead_stmts(then_branch, out);
    let e_term = else_branch.is_some_and(|el| scan_dead_stmts(std::slice::from_ref(el), out));
    t_term && e_term
}

fn needs_method_probe(m: &MethodHir) -> bool {
    !m.is_included && !m.is_axiom && !m.requires.is_empty()
}

fn needs_function_probe(f: &FunctionHir) -> bool {
    !f.is_included && !f.is_axiom && !f.requires.is_empty()
}

/// Whether each probe verifies, in probe order. One program holds all probes.
fn probe_vacuity(
    resolved: &ResolvedProgram,
    mut probes: Vec<MethodHir>,
    opts: &DafnyOptions,
    sources: &SourceMap,
) -> Vec<bool> {
    if probes.is_empty() {
        return Vec::new();
    }
    let mut program = resolved.clone();
    // A precondition can call a lemma. With an id of its own, no probe is the target of that call,
    // so no probe can use the `ensures false` of another one.
    for probe in &mut probes {
        probe.id = DefId(program.next_def_id);
        program.next_def_id = program.next_def_id.saturating_add(1);
    }
    let names: Vec<String> = probes.iter().map(|p| p.full_name.clone()).collect();
    program.methods = probes;
    for func in &mut program.functions {
        func.is_included = true;
    }

    let mut probe_opts = opts.clone();
    probe_opts.no_cache = true;
    probe_opts.verify_included_files = false;
    probe_opts.filter_symbol.clear();
    probe_opts.filter_position.clear();

    let rewritten = rewrite_program(&program, &probe_opts);
    let boogie = translate_to_boogie(&rewritten, &probe_opts);
    let mut vacuous: HashMap<&str, bool> = HashMap::new();
    let mut vcs = generate_vcs(&boogie, &probe_opts, sources);
    let probe_names: HashSet<&str> = names.iter().map(String::as_str).collect();
    vcs.retain(|vc| probe_names.contains(vc.member_name.as_str()));
    for result in solve_vcs_detailed(&vcs, &probe_opts).results {
        let verified = vacuous
            .entry(&vcs[result.vc_index].member_name)
            .or_insert(true);
        *verified &= result.status == Z3Status::Unsat;
    }
    names
        .iter()
        .map(|name| vacuous.get(name.as_str()) == Some(&true))
        .collect()
}

/// The probe postcondition: it verifies only if the preconditions are contradictory.
const fn ensures_false(span: Span) -> SpecClauseHir {
    SpecClauseHir {
        kind: SpecKind::Ensures,
        is_free: false,
        label: None,
        expr: TypedExpr {
            kind: TypedExprKind::BoolLit(false),
            ty: Ty::Bool,
            span,
        },
        span,
    }
}

fn method_probe(m: &MethodHir) -> MethodHir {
    let mut probe = m.clone();
    probe.body = Some(Vec::new());
    probe.ensures = vec![ensures_false(m.span)];
    probe
}

fn function_probe(f: &FunctionHir) -> MethodHir {
    MethodHir {
        body_start: None,
        id: f.id,
        module_path: f.module_path.clone(),
        name: f.name.clone(),
        full_name: f.full_name.clone(),
        boogie_name: f.boogie_name.clone(),
        enclosing_datatype: f.enclosing_datatype,
        is_static: f.is_static,
        kind: MethodKind::Lemma,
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
        auto_reveal_depth: None,
        type_params: f.type_params.clone(),
        this_param: f.this_param.clone(),
        params: f.params.clone(),
        returns: Vec::new(),
        requires: f.requires.clone(),
        has_explicit_reads: false,
        reads_star: false,
        ensures: vec![ensures_false(f.span)],
        reads: Vec::new(),
        modifies: Vec::new(),
        decreases: Vec::new(),
        has_explicit_decreases: false,
        k_param: None,
        body: Some(Vec::new()),
        file_id: f.file_id,
        is_included: false,
        span: f.span,
    }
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
