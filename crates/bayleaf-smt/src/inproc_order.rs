//! Select diagnostics in counterexample order, then display them in source order.
//! This query only ranks indices from a completed verification. Its result is
//! never used for verification, counterexamples, or either proof cache.

use std::time::Instant;

use bayleaf_core::DafnyOptions;
use bayleaf_vc::{
    PreparedVerification,
    smt2::{DIAGNOSTIC_BLOCK, DIAGNOSTIC_LABEL},
};
use z3::{FuncDecl, Solver, Sort, ast::Int};

use crate::cancel::is_cancelled;
use crate::inproc::{
    build_solver_params, check_counted, set_limits, split_smt2_for_inproc, with_dafny_z3_context,
};
use crate::strategy::{Answer, CEILING_RLIMIT, QueryLimits, WHOLE_RLIMIT};
use crate::{VcSolveResult, Z3Status};

/// Return the selected subset of `failures`, retaining the caller's order.
/// If there is no need or no budget for a choice, keep the original order.
#[must_use]
pub fn limited_failures(
    prepared: &PreparedVerification<'_>,
    opts: &DafnyOptions,
    result: &VcSolveResult,
    failures: &[usize],
    limit: usize,
) -> Option<Vec<usize>> {
    if limit == 0
        || failures.len() <= limit
        || result.status != Z3Status::Sat
        || opts.solver_path.is_some()
        || std::env::var_os("BAYLEAF_Z3_PATH").is_some()
        || is_cancelled()
    {
        return None;
    }
    let started = Instant::now();
    let (script, labels) = prepared.diagnostic_smt2(result.vc_index, opts)?;
    let parsed = split_smt2_for_inproc(&script);
    let budget = if parsed.rlimit == 0 {
        CEILING_RLIMIT
    } else {
        parsed.rlimit
    };
    let mut left = budget
        .saturating_sub(result.resource_count)
        .min(WHOLE_RLIMIT);
    with_dafny_z3_context(|| {
        let solver = Solver::new();
        let mut params = build_solver_params(&parsed.options);
        let mut selected = Vec::with_capacity(limit);
        while selected.len() < limit {
            let elapsed = u64::try_from(started.elapsed().as_millis()).ok()?;
            let used = elapsed.saturating_add(result.duration_micros.div_ceil(1000));
            let timeout_ms = (parsed.timeout_ms > 0)
                .then(|| u32::try_from(parsed.timeout_ms.saturating_sub(used)).unwrap_or(u32::MAX));
            if left == 0 || timeout_ms == Some(0) || is_cancelled() {
                return None;
            }
            let rlimit = u32::try_from(left).unwrap_or(u32::MAX);
            set_limits(&mut params, QueryLimits { rlimit, timeout_ms });
            solver.set_params(&params).ok()?;
            if selected.is_empty() {
                solver.push();
                solver.load_smtlib2(parsed.body.as_bytes()).ok()?;
            }
            let (answer, cost) = check_counted(&solver);
            left = left.saturating_sub(cost);
            // Like Boogie, a partial interpretation can guide the order of
            // existing diagnostics. It cannot add a new failed assertion.
            if !matches!(answer, Answer::Sat | Answer::Incomplete) {
                return None;
            }
            let int = Sort::int();
            let control = FuncDecl::new(DIAGNOSTIC_LABEL, &[&int, &int], &int);
            let label = control
                .apply(&[&Int::from_i64(0), &Int::from_i64(DIAGNOSTIC_BLOCK)])
                .as_int()?;
            let value = solver.get_model()?.eval(&label, false)?;
            let destination = value.as_i64()?.checked_neg()?;
            let idx = labels.iter().position(|&l| l == destination)?;
            if !failures.contains(&idx) || selected.contains(&idx) {
                return None;
            }
            selected.push(idx);
            solver.assert(label.eq(value).not());
        }
        Some(
            failures
                .iter()
                .copied()
                .filter(|i| selected.contains(i))
                .collect(),
        )
    })
}
