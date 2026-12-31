#![forbid(unsafe_code)]
//! Pure-Rust proof-producing fast-path prover with an independently checkable kernel.
//!
//! Zero C/C++ or OS dependencies; compatible with `wasm32-unknown-unknown`.

pub mod cert;
pub mod checker;
pub mod prover;
pub mod simplex;
pub mod slice;

use bayleaf_boogie::BoogieDecl;
use bayleaf_vc::{PrunedDecls, VcPlan};

pub use cert::{FactId, ProofCert, ProofError, ProofStep, Refutation, RefutationEnd};
pub use checker::verify_proof;

/// Hard step cap base across all assertions of a single VC so unprovable VCs fall back to Z3 quickly.
const MAX_TOTAL_STEPS_PER_VC: usize = 384;
const MAX_TOTAL_STEPS_CEILING: usize = 1536;
const STEPS_PER_ASSERTION_BUDGET: usize = 24;
const MAX_ASSERTIONS_FOR_SLICE: usize = 64;
const MAX_BOOL_DEFS_FOR_SLICE: usize = 240;
const FAIL_FAST_MISSES_NO_HITS: usize = 2;
const FAIL_FAST_STEPS_NO_HITS: usize = 128;
const MAX_MISSES_NO_HITS: usize = 3;
const FAIL_FAST_MISSES_WITH_HITS: usize = 4;
const FAIL_FAST_STEPS_WITH_HITS: usize = 160;

/// Attempt to refute `plan.goal_formula` in pure Rust and return a verified [`ProofCert`].
///
/// Always runs [`verify_proof`] before returning `Some(cert)` so no buggy heuristic
/// can ever produce an unsound `UNSAT` verdict.
#[must_use]
pub fn try_prove_unsat(
    all_decls: &[BoogieDecl],
    plan: &VcPlan,
    pruned: &PrunedDecls<'_>,
) -> Option<ProofCert> {
    // A resource limit is defined by what Z3 uses, so only Z3 can answer such a VC.
    if plan.resource_limit.is_some() {
        return None;
    }
    let cert = prover::prove_plan(all_decls, plan, pruned)?;
    verify_proof(all_decls, plan, pruned, &cert).ok()?;
    Some(cert)
}

/// Prove each assertion of `plan` individually using backward cone-of-influence slicing.
///
/// Returns a boolean mask aligned with `plan.assertions` where `true` guarantees an
/// independently verified [`ProofCert`] refuting that assertion's failure flag, along with
/// the total number of proof steps across all verified certificates.
#[must_use]
pub fn prove_assertions_with_steps(
    all_decls: &[BoogieDecl],
    plan: &VcPlan,
    pruned: &PrunedDecls<'_>,
) -> (Vec<bool>, usize) {
    let n = plan.assertions.len();
    if n == 0
        || n > MAX_ASSERTIONS_FOR_SLICE
        || plan.bool_defs.len() > MAX_BOOL_DEFS_FOR_SLICE
        || plan.resource_limit.is_some()
    {
        return (vec![false; n], 0);
    }
    let mut slice_index = slice::SliceIndex::build(plan);
    let mut proved = vec![false; n];
    let mut total_steps = 0_usize;
    let total_budget = n
        .saturating_mul(STEPS_PER_ASSERTION_BUDGET)
        .clamp(MAX_TOTAL_STEPS_PER_VC, MAX_TOTAL_STEPS_CEILING);
    let mut remaining_steps = total_budget;
    let mut consecutive_misses = 0_usize;
    let mut steps_since_hit = 0_usize;
    for (i, (_, flag_name)) in plan.assertions.iter().enumerate() {
        if remaining_steps == 0 {
            break;
        }
        let before = remaining_steps;
        let sliced = slice_index.slice_for_flag(flag_name);
        if let Some(cert) =
            prover::prove_slice_budgeted(all_decls, &sliced, pruned, &mut remaining_steps)
            && verify_proof(all_decls, &sliced, pruned, &cert).is_ok()
        {
            proved[i] = true;
            consecutive_misses = 0;
            steps_since_hit = 0;
            total_steps = total_steps.saturating_add(count_refutation_steps(&cert.root));
        } else {
            consecutive_misses += 1;
            steps_since_hit =
                steps_since_hit.saturating_add(before.saturating_sub(remaining_steps));
            let spent = total_budget.saturating_sub(remaining_steps);
            if total_steps == 0
                && (consecutive_misses >= MAX_MISSES_NO_HITS
                    || (consecutive_misses >= FAIL_FAST_MISSES_NO_HITS
                        && spent >= FAIL_FAST_STEPS_NO_HITS))
            {
                break;
            }
            if total_steps > 0
                && consecutive_misses >= FAIL_FAST_MISSES_WITH_HITS
                && steps_since_hit >= FAIL_FAST_STEPS_WITH_HITS
            {
                break;
            }
        }
    }
    (proved, total_steps)
}

/// Prove each assertion of `plan` individually using backward cone-of-influence slicing.
///
/// Returns a boolean mask aligned with `plan.assertions` where `true` guarantees an
/// independently verified [`ProofCert`] refuting that assertion's failure flag.
#[must_use]
pub fn prove_assertions(
    all_decls: &[BoogieDecl],
    plan: &VcPlan,
    pruned: &PrunedDecls<'_>,
) -> Vec<bool> {
    prove_assertions_with_steps(all_decls, plan, pruned).0
}

/// Count the total number of derivation and split steps in a [`ProofCert`].
#[must_use]
pub fn count_cert_steps(cert: &ProofCert) -> usize {
    count_refutation_steps(&cert.root)
}

fn count_refutation_steps(r: &Refutation) -> usize {
    let base = r.steps.len();
    let tail = match &r.end {
        RefutationEnd::OrSplit { left, right, .. } => {
            count_refutation_steps(left) + count_refutation_steps(right)
        }
        RefutationEnd::ImpliesSplit { not_lhs, rhs, .. } => {
            count_refutation_steps(not_lhs) + count_refutation_steps(rhs)
        }
        RefutationEnd::BoolSplit { pos, neg, .. } => {
            count_refutation_steps(pos) + count_refutation_steps(neg)
        }
        _ => 1,
    };
    base + tail
}
