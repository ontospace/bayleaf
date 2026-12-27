//! Proof-dependency warnings, refactoring hints, and verification coverage reporting.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::io;

use bayleaf_boogie::{BoogieProc, BoogieProgram, ProofDep, ProofDepKind};
use bayleaf_core::{DafnyOptions, Diagnostic, SourceMap, Span};
use bayleaf_resolve::ResolvedProgram;
use bayleaf_smt::{VcSolveResult, Z3Status};
use bayleaf_syntax::LoadedUnit;
use bayleaf_vc::VerificationCondition;

use crate::coverage::CoverageReport;

const VERIFICATION_COVERAGE_TITLE: &str = "Verification Coverage";
const VERIFICATION_COVERAGE_SUFFIX: &str = "_verification.html";

fn base_proc_name(vc_name: &str) -> &str {
    vc_name.split_once('#').map_or(vc_name, |(base, _)| base)
}

fn start_span(sp: Span) -> Span {
    Span::new(sp.file, sp.start, sp.start)
}

fn span_sort_key(sources: &SourceMap, sp: Span) -> (u32, u32, u32) {
    let sp = sources.reported(sp);
    sources.get(sp.file).map_or((sp.file.0, 0, sp.start), |f| {
        let lc = f.line_col(sp.start);
        (sp.file.0, lc.line, lc.col_zero_based)
    })
}

#[allow(clippy::suspicious_operation_groupings)]
const fn spans_intersect(a: Span, b: Span) -> bool {
    a.file.0 == b.file.0 && a.start < b.end && b.start < a.end
}

fn format_location(sources: &SourceMap, sp: Span, use_basename: bool) -> String {
    let Some(file) = sources.get(sp.file) else {
        return "<no location>".to_owned();
    };
    let sp = sources.reported(sp);
    let lc = file.line_col(sp.start);
    format!(
        "{}({},{})",
        file.display_path(use_basename),
        lc.line,
        lc.col_zero_based
    )
}

fn format_range(sources: &SourceMap, sp: Span, use_basename: bool) -> String {
    let Some(file) = sources.get(sp.file) else {
        return "<no range>".to_owned();
    };
    let sp = sources.reported(sp);
    let start = file.line_col(sp.start);
    let end = file.line_col(sp.end.max(sp.start));
    format!(
        "{}({},{})-({},{})",
        file.display_path(use_basename),
        start.line,
        start.col_one_based,
        end.line,
        end.col_zero_based
    )
}

fn dep_description(dep: &ProofDep) -> &str {
    match &dep.kind {
        ProofDepKind::ProofObligation { description, .. }
        | ProofDepKind::AssumedProofObligation { description }
        | ProofDepKind::Assumption { description, .. } => description.as_str(),
        ProofDepKind::Requires => "requires clause",
        ProofDepKind::Ensures => "ensures clause",
        ProofDepKind::CallRequires { .. } => "requires clause from call",
        ProofDepKind::CallEnsures { .. } => "ensures clause from call",
        ProofDepKind::Call { .. } => "call",
        ProofDepKind::Invariant => "loop invariant",
        ProofDepKind::Assignment => "assignment (or return)",
        ProofDepKind::FunctionDefinition { name } => name.as_str(),
    }
}

fn should_warn_vacuous(proc_decl: &BoogieProc, dep: &ProofDep) -> bool {
    match &dep.kind {
        ProofDepKind::ProofObligation {
            is_assert_false,
            is_contradiction,
            proved_outside_user_code,
            is_definite_assignment,
            ..
        } => {
            !is_definite_assignment
                && !proved_outside_user_code
                && !is_assert_false
                && !is_contradiction
        }
        ProofDepKind::Ensures => !proc_decl.verbose_name.contains("well-formedness"),
        _ => false,
    }
}

fn should_warn_unused(dep: &ProofDep) -> bool {
    match &dep.kind {
        ProofDepKind::Requires => true,
        ProofDepKind::Assumption {
            warn_when_unused,
            is_assume_true,
            ..
        } => *warn_when_unused && !*is_assume_true,
        _ => false,
    }
}

#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
fn collect_diagnostics(
    boogie: &BoogieProgram,
    proc_decl: &BoogieProc,
    vcs: &[VerificationCondition],
    results: &[VcSolveResult],
    vc_idxs: &[usize],
    deps_by_id: &HashMap<&str, &ProofDep>,
    sources: &SourceMap,
    opts: &DafnyOptions,
    coverage: Option<&mut CoverageReport>,
) -> (Vec<Diagnostic>, bool) {
    let all_unsat = vc_idxs
        .iter()
        .all(|&idx| results[idx].status == Z3Status::Unsat);
    if !all_unsat {
        return (Vec::new(), false);
    }

    let mut used_ids: HashSet<&str> = HashSet::new();
    for &idx in vc_idxs {
        for id in &results[idx].unsat_core {
            used_ids.insert(id.as_str());
        }
    }

    let mut potential: Vec<&ProofDep> = proc_decl
        .proof_deps
        .iter()
        .filter_map(|id| deps_by_id.get(id.as_str()).copied())
        .collect();
    potential.sort_by(|a, b| {
        span_sort_key(sources, a.span)
            .cmp(&span_sort_key(sources, b.span))
            .then_with(|| dep_description(a).cmp(dep_description(b)))
    });

    if let Some(cov) = coverage {
        for dep in &potential {
            let sp = sources.reported(dep.span);
            if let Some(file) = sources.get(sp.file) {
                let lc = file.line_col(sp.start);
                let covered = used_ids.contains(dep.id.as_str());
                cov.add_line_label(&file.display_path(false), lc.line, covered);
            }
        }
    }

    let mut diags = Vec::new();
    let mut has_warnings = false;
    let warn_contra = opts.warn_contradictory_assumptions || opts.analyze_proofs;
    let warn_redundant = opts.warn_redundant_assumptions || opts.analyze_proofs;

    // A single `ensures` clause can generate multiple Boogie assertions (one per return path).
    // Treat dependencies sharing `(kind_tag, span)` as one logical dependency: covered if ANY
    // instance is in the unsat core, and warned at most once otherwise.
    let mut used_ensures_spans: HashSet<Span> = HashSet::new();
    for dep in &potential {
        if matches!(dep.kind, ProofDepKind::Ensures) && used_ids.contains(dep.id.as_str()) {
            used_ensures_spans.insert(dep.span);
        }
    }
    let mut warned_ensures_spans: HashSet<Span> = HashSet::new();

    for dep in &potential {
        if used_ids.contains(dep.id.as_str()) {
            continue;
        }
        if warn_contra && should_warn_vacuous(proc_decl, dep) {
            match &dep.kind {
                ProofDepKind::ProofObligation {
                    description,
                    is_assert_stmt,
                    ..
                } => {
                    let mut msg = format!("proved using contradictory assumptions: {description}");
                    if *is_assert_stmt {
                        #[allow(clippy::literal_string_with_formatting_args)]
                        msg.push_str(
                            ". (Use the `{:contradiction}` attribute on the `assert` statement to silence.)",
                        );
                    }
                    diags.push(Diagnostic::warning(start_span(dep.span), msg));
                    has_warnings = true;
                }
                ProofDepKind::Ensures
                    if !used_ensures_spans.contains(&dep.span)
                        && warned_ensures_spans.insert(dep.span) =>
                {
                    diags.push(Diagnostic::warning(
                        start_span(dep.span),
                        "ensures clause proved using contradictory assumptions",
                    ));
                    has_warnings = true;
                }
                _ => {}
            }
        }
        if warn_redundant && should_warn_unused(dep) {
            match &dep.kind {
                ProofDepKind::Requires => {
                    diags.push(Diagnostic::warning(
                        start_span(dep.span),
                        "unnecessary requires clause",
                    ));
                    has_warnings = true;
                }
                ProofDepKind::Assumption { description, .. } => {
                    diags.push(Diagnostic::warning(
                        start_span(dep.span),
                        format!("unnecessary (or partly unnecessary) {description}"),
                    ));
                    has_warnings = true;
                }
                _ => {}
            }
        }
    }

    let want_hints = opts.show_hints
        && (opts.suggest_proof_refactoring || opts.analyze_proofs)
        && proc_decl.is_method_or_ctor;
    if want_hints {
        emit_function_hiding_hint(
            boogie, proc_decl, vcs, vc_idxs, &used_ids, deps_by_id, sources, &mut diags,
        );
        emit_by_proof_hints(
            vcs, results, vc_idxs, &potential, deps_by_id, sources, opts, &mut diags,
        );
    }

    (diags, has_warnings)
}

#[allow(clippy::too_many_arguments)]
fn emit_function_hiding_hint(
    _boogie: &BoogieProgram,
    proc_decl: &BoogieProc,
    vcs: &[VerificationCondition],
    vc_idxs: &[usize],
    used_ids: &HashSet<&str>,
    deps_by_id: &HashMap<&str, &ProofDep>,
    sources: &SourceMap,
    diags: &mut Vec<Diagnostic>,
) {
    let mut visible_fns: Vec<&ProofDep> = Vec::new();
    let mut seen_names: HashSet<&str> = HashSet::new();
    let mut used_names: HashSet<&str> = HashSet::new();
    for &idx in vc_idxs {
        for fn_id in &vcs[idx].visible_fn_dep_ids {
            if let Some(&dep) = deps_by_id.get(fn_id.as_str())
                && let ProofDepKind::FunctionDefinition { name } = &dep.kind
            {
                if used_ids.contains(fn_id.as_str()) {
                    used_names.insert(name.as_str());
                }
                if seen_names.insert(name.as_str()) {
                    visible_fns.push(dep);
                }
            }
        }
    }
    let mut unused: Vec<&ProofDep> = visible_fns
        .into_iter()
        .filter(|dep| {
            matches!(&dep.kind, ProofDepKind::FunctionDefinition { name } if !used_names.contains(name.as_str()))
        })
        .collect();
    if unused.is_empty() {
        return;
    }
    unused.sort_by_key(|dep| span_sort_key(sources, dep.span));
    let names: Vec<&str> = unused
        .iter()
        .filter_map(|dep| match &dep.kind {
            ProofDepKind::FunctionDefinition { name } => Some(name.as_str()),
            _ => None,
        })
        .collect();
    let phrase = if names.len() > 1 {
        "these functions, which are"
    } else {
        "this function, which is"
    };
    diags.push(Diagnostic::info(
        proc_decl.body_start,
        format!(
            "Consider hiding {phrase} unused by the proof: {}",
            names.join(", ")
        ),
    ));
}

#[allow(clippy::too_many_arguments)]
fn emit_by_proof_hints(
    vcs: &[VerificationCondition],
    results: &[VcSolveResult],
    vc_idxs: &[usize],
    potential: &[&ProofDep],
    deps_by_id: &HashMap<&str, &ProofDep>,
    sources: &SourceMap,
    opts: &DafnyOptions,
    diags: &mut Vec<Diagnostic>,
) {
    // Map each fact dep id to the set of assertion dep ids proven in VCs that used that fact.
    let mut proven_by_fact: HashMap<&str, HashSet<&str>> = HashMap::new();
    for &idx in vc_idxs {
        let vc = &vcs[idx];
        let res = &results[idx];
        let vc_assert_ids: Vec<&str> = vc
            .assertions
            .iter()
            .filter_map(|a| a.track_id.as_deref())
            .collect();
        for fact_id in &res.unsat_core {
            let Some(&fact_dep) = deps_by_id.get(fact_id.as_str()) else {
                continue;
            };
            if matches!(
                fact_dep.kind,
                ProofDepKind::Ensures | ProofDepKind::FunctionDefinition { .. }
            ) {
                continue;
            }
            let entry = proven_by_fact.entry(fact_dep.id.as_str()).or_default();
            for &aid in &vc_assert_ids {
                if aid != fact_dep.id.as_str() {
                    entry.insert(aid);
                }
            }
        }
    }

    for dep in potential {
        let Some(asserts) = proven_by_fact.get(dep.id.as_str()) else {
            continue;
        };
        if asserts.len() != 1 {
            continue;
        }
        let Some(&assert_id) = asserts.iter().next() else {
            continue;
        };
        let Some(&assert_dep) = deps_by_id.get(assert_id) else {
            continue;
        };
        if dep.id == assert_dep.id || spans_intersect(dep.span, assert_dep.span) {
            continue;
        }
        if matches!(
            &assert_dep.kind,
            ProofDepKind::ProofObligation {
                has_by_block: true,
                ..
            } | ProofDepKind::CallRequires {
                has_by_block: true,
                ..
            }
        ) {
            continue;
        }
        let (provider, recommendation) = match &dep.kind {
            ProofDepKind::AssumedProofObligation { .. } | ProofDepKind::Assumption { .. } => {
                ("fact", "moving it into")
            }
            ProofDepKind::Requires => ("requires clause", "labelling it and revealing it in"),
            _ => continue,
        };
        let consumer = match &assert_dep.kind {
            ProofDepKind::CallRequires {
                call_span,
                req_count,
                ..
            } => {
                let plural = if *req_count > 1 { "s" } else { "" };
                format!(
                    "precondition{plural} of the method call {}",
                    format_location(sources, *call_span, opts.use_basename_for_filename)
                )
            }
            ProofDepKind::ProofObligation {
                is_assert_stmt: true,
                ..
            } => {
                format!(
                    "assertion {}",
                    format_range(sources, assert_dep.span, opts.use_basename_for_filename)
                )
            }
            _ => continue,
        };
        diags.push(Diagnostic::info(
            start_span(dep.span),
            format!(
                "This {provider} was only used to prove the {consumer}. Consider {recommendation} a by-proof."
            ),
        ));
    }
}

/// Emit `Info: hidden functions: ...` hints for procedures with `hide` statements when
/// `--show-hints` is enabled.
#[must_use]
pub fn collect_hidden_function_hints(
    program: &ResolvedProgram,
    vcs: &[VerificationCondition],
    sources: &SourceMap,
) -> Vec<Diagnostic> {
    let short_names: HashMap<&str, &str> = program
        .functions
        .iter()
        .map(|f| (f.boogie_name.as_str(), f.name.as_str()))
        .collect();

    let mut out: Vec<Diagnostic> = Vec::new();
    let mut seen: HashSet<(Span, String)> = HashSet::new();
    for vc in vcs {
        if vc.hidden_functions.is_empty() {
            continue;
        }
        let mut names: BTreeSet<&str> = BTreeSet::new();
        for bname in &vc.hidden_functions {
            if let Some(&short) = short_names.get(bname.as_str()) {
                names.insert(short);
            }
        }
        if names.is_empty() {
            continue;
        }
        let joined = names.into_iter().collect::<Vec<_>>().join(", ");
        for meta in &vc.assertions {
            let span = if meta.is_at_exit() {
                let Some(rel) = meta.related else {
                    continue;
                };
                rel
            } else if meta.kind == "postcondition violation" || meta.kind == "definite-assignment" {
                continue;
            } else {
                meta.span
            };
            if seen.insert((span, joined.clone())) {
                out.push(Diagnostic::info(
                    span,
                    format!("hidden functions: {joined}"),
                ));
            }
        }
    }
    out.sort_by_key(|d| span_sort_key(sources, d.span));
    out
}

/// Report proof-dependency diagnostics (warnings and refactoring info hints) and optionally write
/// the `--verification-coverage-report` HTML directory. Returns `true` if any warning was emitted.
#[allow(clippy::too_many_arguments)]
pub fn report_proof_dependencies(
    program: &ResolvedProgram,
    boogie: &BoogieProgram,
    vcs: &[VerificationCondition],
    results: &[VcSolveResult],
    units: Option<&[LoadedUnit]>,
    sources: &SourceMap,
    opts: &DafnyOptions,
    write_diag: &mut impl FnMut(&Diagnostic),
    stdout: &mut impl io::Write,
) -> bool {
    if !opts.needs_unsat_cores() && !opts.show_hints {
        return false;
    }

    let mut has_warnings = false;
    if opts.show_hints {
        for hint in collect_hidden_function_hints(program, vcs, sources) {
            write_diag(&hint);
        }
    }

    if !opts.needs_unsat_cores() {
        return false;
    }

    let deps_by_id: HashMap<&str, &ProofDep> = boogie
        .proof_deps
        .iter()
        .map(|d| (d.id.as_str(), d))
        .collect();
    let mut vc_idxs_by_proc: HashMap<&str, Vec<usize>> = HashMap::new();
    for (vc_idx, vc) in vcs.iter().enumerate() {
        vc_idxs_by_proc
            .entry(base_proc_name(&vc.name))
            .or_default()
            .push(vc_idx);
    }

    let mut coverage = opts
        .verification_coverage_report
        .as_ref()
        .and_then(|_| units.map(|u| CoverageReport::new(u, sources, sources)));

    let mut all_diags = Vec::new();
    for proc_decl in &boogie.procs {
        let Some(vc_idxs) = vc_idxs_by_proc.get(proc_decl.name.as_str()) else {
            continue;
        };
        let (diags, warned) = collect_diagnostics(
            boogie,
            proc_decl,
            vcs,
            results,
            vc_idxs,
            &deps_by_id,
            sources,
            opts,
            coverage.as_mut(),
        );
        has_warnings |= warned;
        all_diags.extend(diags);
    }

    all_diags.sort_by_key(|d| span_sort_key(sources, d.span));
    for diag in &all_diags {
        write_diag(diag);
    }

    if let (Some(dir), Some(cov)) = (&opts.verification_coverage_report, &coverage)
        && let Err(err) = cov.write_with_options(
            dir,
            VERIFICATION_COVERAGE_TITLE,
            VERIFICATION_COVERAGE_SUFFIX,
            opts.no_timestamp_for_coverage_report,
            stdout,
        )
    {
        let _ = writeln!(
            stdout,
            "*** Error: cannot write verification coverage report '{}': {err}",
            dir.display()
        );
    }

    has_warnings
}
