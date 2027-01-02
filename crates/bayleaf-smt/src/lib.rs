pub mod cache;
pub mod cancel;
pub mod checks;
pub mod cleanup;
pub mod inproc;
mod inproc_control;
mod inproc_order;
pub mod pool;
pub mod prepared;
pub mod prover_options;
pub mod raw_smt;
pub mod reachability;
pub mod solver;
mod strategy;
pub mod z3;

pub use cache::resolve_cache_root;
pub use cancel::{CancelToken, with_cancel_token};
pub use cleanup::clean_stale_cache_entries;
pub use inproc::inproc_z3_version;
pub use inproc_order::limited_failures;
pub use pool::{
    BatchSolveResult, CachedSolveOutcome, SolveReport, WORKER_STACK_BYTES, active_z3_version,
    can_use_ast_path, lookup_structural_vc_cache, parallel_map_with, solve_vc_batches,
    solve_vcs_cached, solve_vcs_detailed, store_structural_vc_unsat,
};
pub use prepared::{
    PreparedSolveStats, ProverOutcome, solve_prepared_vcs, solve_prepared_vcs_partial,
};
pub use raw_smt::{RawSmtOptions, RawSmtOutput, eval_raw_smt2};
pub use reachability::failing_checks;
pub use solver::SmtSolver;
pub use z3::Z3Status;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SolverVerdict {
    Unsat,
    Sat,
    Unknown,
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
    pub unsat_core: Vec<String>,
}

#[cfg(test)]
mod tests {
    use bayleaf_core::{DafnyOptions, Span};
    use bayleaf_vc::{AssertMeta, VerificationCondition};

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
            time_limit: None,
            isolated: false,
            smt2: "(declare-const x Int)\n(declare-const bayleaf_fail_0 Bool)\n(assert (= bayleaf_fail_0 (and (<= 0 x) (not (<= 0 (+ x 1))))))\n(assert bayleaf_fail_0)\n(check-sat)\n".to_owned(),
            uses_shared: false,
            smt2_delta: String::new(),
            assertions: vec![AssertMeta {
                id: 0,
                span: Span::dummy(),
                related: None,
                related_message: None,
                error_message: None,
                nested: Vec::new(),
                message: "valid".to_owned(),
                kind: "assertion",
                is_split_here: false,
                is_path_split: false,
                is_focus: false,
                is_forced: false,
                track_id: None,
            }],
            flag_names: vec!["bayleaf_fail_0".to_owned()],
            parts: bayleaf_vc::VcParts::default(),
            track_ids: Vec::new(),
            visible_fn_dep_ids: Vec::new(),
            hidden_functions: Vec::new(),
        };
        let invalid_vc = VerificationCondition {
            name: "invalid".to_owned(),
            verbose_name: "Invalid".to_owned(),
            member_name: "Invalid".to_owned(),
            kind: "correctness",
            span: Span::dummy(),
            time_limit: None,
            isolated: false,
            smt2: "(declare-const x Int)\n(declare-const bayleaf_fail_0 Bool)\n(assert (= bayleaf_fail_0 (not (> x 0))))\n(assert bayleaf_fail_0)\n(check-sat)\n".to_owned(),
            uses_shared: false,
            smt2_delta: String::new(),
            assertions: vec![AssertMeta {
                id: 0,
                span: Span::dummy(),
                related: None,
                related_message: None,
                error_message: None,
                nested: Vec::new(),
                message: "invalid".to_owned(),
                kind: "assertion",
                is_split_here: false,
                is_path_split: false,
                is_focus: false,
                is_forced: false,
                track_id: None,
            }],
            flag_names: vec!["bayleaf_fail_0".to_owned()],
            parts: bayleaf_vc::VcParts::default(),
            track_ids: Vec::new(),
            visible_fn_dep_ids: Vec::new(),
            hidden_functions: Vec::new(),
        };
        let rep = solve_vcs_detailed(&[valid_vc, invalid_vc], &opts);
        assert_eq!(rep.verdict, SolverVerdict::Sat);
        assert_eq!(rep.results[0].status, Z3Status::Unsat);
        assert_eq!(rep.results[1].status, Z3Status::Sat);
        assert_eq!(rep.results[1].failing_assertions, vec![0]);
    }

    #[test]
    fn inproc_z3_solves_without_external_binary() {
        let ver = inproc::inproc_z3_version();
        assert_eq!(
            ver, "4.16.0.0",
            "the native solver must match the Dafny pin"
        );
        let out = inproc::with_dafny_z3_context(|| {
            let mut w = inproc::InProcZ3Worker::new();
            w.eval_vc(
                "(set-option :timeout 5000)\n(declare-const x Int)\n(declare-const bayleaf_fail_0 Bool)\n(assert (= bayleaf_fail_0 (not (> x 0))))\n(assert bayleaf_fail_0)\n(check-sat)\n",
                &["bayleaf_fail_0".to_owned()],
                true,
            )
        });
        assert_eq!(out.status, Z3Status::Sat);
        assert_eq!(out.failing_flags, vec![0]);
        assert!(out.error_detail.is_none());
        assert!(out.counterexample.is_some());
    }
}
