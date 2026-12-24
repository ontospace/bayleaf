#![forbid(unsafe_code)]
//! Pure-Rust proof-producing fast-path prover with an independently checkable kernel.
//!
//! Zero C/C++ or OS dependencies; compatible with `wasm32-unknown-unknown`.

pub mod cert;
pub mod checker;
pub mod prover;

use bayleaf_boogie::BoogieDecl;
use bayleaf_vc::{PrunedDecls, VcPlan};

pub use cert::{FactId, ProofCert, ProofError, ProofStep, Refutation, RefutationEnd};
pub use checker::verify_proof;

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
