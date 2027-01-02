//! Report locations for unresolved assertions in a labelled weakest precondition.
//!
//! A partial model only selects a candidate. Always ask the solver again
//! with all other assertion edges disabled. Never use a partial model
//! for a counterexample, a proof or a proof-cache entry.

use std::time::Instant;

use bayleaf_vc::{
    smt2::DIAGNOSTIC_LABEL,
    smt2_control::{Label, Query},
};
use z3::{
    FuncDecl, Model, Solver, Sort,
    ast::{Bool, Int},
};

use crate::cancel::is_cancelled;
use crate::inproc::{
    build_solver_params, check_counted, set_limits, split_smt2_for_inproc, with_dafny_z3_context,
};
use crate::strategy::{Answer, CEILING_RLIMIT, QueryLimits};
use crate::{VcSolveResult, Z3Status};

fn destination(control: &FuncDecl, block: i64) -> Option<Int> {
    control
        .apply(&[&Int::from_i64(0), &Int::from_i64(block)])
        .as_int()
}

/// Walk the path from the entry, ignoring values for unreachable blocks.
fn select(model: &Model, control: &FuncDecl, labels: &[Label]) -> Option<usize> {
    let mut block = 0;
    // At most two arms and a join per conjunction, plus entry and exit.
    for _ in 0..(3 * labels.len() + 3) {
        let next = model.eval(&destination(control, block)?, false)?.as_i64()?;
        if next < 0 {
            return labels
                .iter()
                .position(|l| l.block == block && l.destination == next);
        }
        block = next;
    }
    None
}

pub fn unresolved(query: &Query, vc_index: usize, started: Instant) -> Option<VcSolveResult> {
    let parsed = split_smt2_for_inproc(&query.script);
    if parsed.rlimit != 0 || is_cancelled() {
        return None;
    }
    with_dafny_z3_context(|| {
        let solver = Solver::new();
        let mut params = build_solver_params(&parsed.options);
        solver.set_params(&params).ok()?;
        let body = parsed
            .body
            .strip_prefix(bayleaf_vc::smt2::INCREMENTAL_SCOPE)?;
        solver.push();
        solver.load_smtlib2(body.as_bytes()).ok()?;
        let int = Sort::int();
        let control = FuncDecl::new(DIAGNOSTIC_LABEL, &[&int, &int], &int);
        let blocked: Vec<_> = query
            .labels
            .iter()
            .map(|label| {
                Some(
                    destination(&control, label.block)?
                        .eq(label.destination)
                        .not(),
                )
            })
            .collect::<Option<_>>()?;
        let mut selected = Vec::new();
        let mut resource_count = 0_u64;
        let mut ask = || {
            let elapsed = u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
            let timeout_ms = (parsed.timeout_ms > 0).then(|| {
                u32::try_from(parsed.timeout_ms.saturating_sub(elapsed)).unwrap_or(u32::MAX)
            });
            let rlimit =
                u32::try_from(CEILING_RLIMIT.saturating_sub(resource_count)).unwrap_or(u32::MAX);
            if rlimit == 0 || timeout_ms == Some(0) || is_cancelled() {
                return Answer::Cut;
            }
            set_limits(&mut params, QueryLimits { rlimit, timeout_ms });
            if let Err(error) = solver.set_params(&params) {
                return Answer::Failed(error.to_string());
            }
            let (answer, cost) = check_counted(&solver);
            resource_count = resource_count.saturating_add(cost);
            answer
        };
        for _ in &query.labels {
            match ask() {
                Answer::Incomplete => (),
                Answer::Sat if !selected.is_empty() => (),
                Answer::Unsat => break,
                // Never return a partial failing-assertion list when the
                // search is cut short or yields no concrete control-flow path.
                Answer::Cut | Answer::Sat | Answer::Failed(_) => return None,
            }
            let Some(idx) = solver
                .get_model()
                .and_then(|model| select(&model, &control, &query.labels))
            else {
                return None;
            };
            let check = query.labels[idx].check;
            if selected.contains(&check) {
                return None;
            }
            let others: Vec<_> = blocked
                .iter()
                .enumerate()
                .filter_map(|(i, term)| (i != idx).then_some(term))
                .collect();
            solver.push();
            solver.assert(Bool::and(&others));
            let isolated = ask();
            solver.pop(1).ok()?;
            match isolated {
                Answer::Sat | Answer::Incomplete => selected.push(check),
                Answer::Unsat => (),
                Answer::Cut | Answer::Failed(_) => return None,
            }
            solver.assert(&blocked[idx]);
        }
        (!selected.is_empty() && !is_cancelled()).then(|| VcSolveResult {
            vc_index,
            status: Z3Status::Unknown,
            failing_assertions: selected,
            duration_micros: u64::try_from(started.elapsed().as_micros()).unwrap_or(u64::MAX),
            resource_count,
            error_detail: None,
            counterexample: None,
            unsat_core: Vec::new(),
        })
    })
}
