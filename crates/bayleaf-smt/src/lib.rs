pub mod cache;
pub mod pool;
pub mod z3;

use bayleaf_core::DafnyOptions;
use bayleaf_vc::VerificationCondition;

pub use pool::{SolveReport, solve_vcs_detailed};
pub use z3::Z3Status;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SolverVerdict {
    Unsat,
    Sat,
    Unknown,
    Unimplemented,
}

#[derive(Debug, Clone)]
pub struct VcSolveResult {
    pub vc_index: usize,
    pub status: Z3Status,
    pub failing_assertions: Vec<usize>,
    pub duration_micros: u64,
    pub resource_count: u64,
    pub error_detail: Option<String>,
    pub counterexample: Option<String>,
}

/// Solve generated verification conditions via Z3.
#[must_use]
pub fn solve_vcs(vcs: &[VerificationCondition], opts: &DafnyOptions) -> SolverVerdict {
    solve_vcs_detailed(vcs, opts).verdict
}

#[cfg(test)]
mod tests {
    use bayleaf_core::Span;
    use bayleaf_vc::AssertMeta;

    use super::*;

    #[test]
    fn solves_valid_and_invalid_smt2_with_exact_failing_flag() {
        let opts = DafnyOptions {
            no_cache: true,
            ..DafnyOptions::default()
        };
        let valid_vc = VerificationCondition {
            name: "valid".to_owned(),
            verbose_name: "Valid".to_owned(),
            member_name: "Valid".to_owned(),
            kind: "correctness",
            span: Span::dummy(),
            smt2: "(declare-const x Int)\n(declare-const bayleaf_fail_0 Bool)\n(assert (= bayleaf_fail_0 (and (<= 0 x) (not (<= 0 (+ x 1))))))\n(assert bayleaf_fail_0)\n(check-sat)\n".to_owned(),
            assertions: vec![AssertMeta {
                id: 0,
                span: Span::dummy(),
                related: None,
                message: "valid".to_owned(),
                kind: "assertion",
                is_split_here: false,
                is_focus: false,
            }],
            flag_names: vec!["bayleaf_fail_0".to_owned()],
        };
        let invalid_vc = VerificationCondition {
            name: "invalid".to_owned(),
            verbose_name: "Invalid".to_owned(),
            member_name: "Invalid".to_owned(),
            kind: "correctness",
            span: Span::dummy(),
            smt2: "(declare-const x Int)\n(declare-const bayleaf_fail_0 Bool)\n(assert (= bayleaf_fail_0 (not (> x 0))))\n(assert bayleaf_fail_0)\n(check-sat)\n".to_owned(),
            assertions: vec![AssertMeta {
                id: 0,
                span: Span::dummy(),
                related: None,
                message: "invalid".to_owned(),
                kind: "assertion",
                is_split_here: false,
                is_focus: false,
            }],
            flag_names: vec!["bayleaf_fail_0".to_owned()],
        };
        let rep = solve_vcs_detailed(&[valid_vc, invalid_vc], &opts);
        assert_eq!(rep.verdict, SolverVerdict::Sat);
        assert_eq!(rep.results[0].status, Z3Status::Unsat);
        assert_eq!(rep.results[1].status, Z3Status::Sat);
        assert_eq!(rep.results[1].failing_assertions, vec![0]);
    }
}
