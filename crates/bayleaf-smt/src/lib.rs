use bayleaf_core::DafnyOptions;
use bayleaf_vc::VerificationCondition;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SolverVerdict {
    Unsat,
    Sat,
    Unknown,
    Unimplemented,
}

/// Solve generated verification conditions via Z3 (Phase 2–4).
#[must_use]
pub fn solve_vcs(_vcs: &[VerificationCondition], _opts: &DafnyOptions) -> SolverVerdict {
    SolverVerdict::Unimplemented
}
