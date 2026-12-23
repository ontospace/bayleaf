use crate::inproc::InProcZ3Worker;
use crate::z3::{Z3EvalOutput, Z3Worker};

/// Solver backend abstraction for verifying SMT-LIB2 verification conditions.
///
/// Native desktop/CI builds use [`InProcZ3Worker`] or [`Z3Worker`]. WebAssembly
/// hosts do not implement this trait; they pass a JavaScript `WasmSmtSolver`
/// object (`solveVc`) to the `@ontoapp/bayleaf` npm package.
pub trait SmtSolver {
    fn solve_vc(
        &mut self,
        smt2: &str,
        flag_names: &[String],
        extract_counterexample: bool,
    ) -> Z3EvalOutput;
}

impl SmtSolver for InProcZ3Worker {
    fn solve_vc(
        &mut self,
        smt2: &str,
        flag_names: &[String],
        extract_counterexample: bool,
    ) -> Z3EvalOutput {
        self.eval_vc(smt2, flag_names, extract_counterexample)
    }
}

impl SmtSolver for Z3Worker {
    fn solve_vc(
        &mut self,
        smt2: &str,
        flag_names: &[String],
        extract_counterexample: bool,
    ) -> Z3EvalOutput {
        self.eval_vc(smt2, flag_names, extract_counterexample)
    }
}
