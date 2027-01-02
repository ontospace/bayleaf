//! Substitutions on already typed Z3 assertions. Keep raw commands that carry
//! extra solver state (including named assertions) on the original path.

use std::collections::HashSet;

use z3::ast::{Ast, Bool, Dynamic};
use z3::{DeclKind, Model, Solver};

#[derive(Debug, Default, Clone, Copy)]
pub(super) enum Fragment {
    #[default]
    Plain,
    Macros,
    Datatypes,
    Stateful,
}

impl Fragment {
    pub(super) fn observe(&mut self, command: Option<&str>, text: &str) {
        if matches!(self, Self::Stateful) {
            return;
        }
        *self = match command {
            Some("assert") if !text.contains(":named") => *self,
            Some("declare-datatype" | "declare-datatypes") => Self::Datatypes,
            Some("define-fun") if matches!(self, Self::Plain) => Self::Macros,
            Some("declare-const" | "declare-fun" | "define-fun") => *self,
            _ => Self::Stateful,
        };
    }

    pub(super) fn lower(self, solver: &Solver, logic: Option<&str>) -> Reconstruction {
        match self {
            Self::Datatypes => return ground_assignments(solver),
            Self::Plain if matches!(logic, Some("QF_S" | "QF_SLIA")) => {
                super::string::lower(solver);
            }
            _ => {}
        }
        Reconstruction::default()
    }
}

pub(super) fn substitute(solver: &Solver, assertions: &[Bool], pairs: &[(Dynamic, Dynamic)]) {
    if pairs.is_empty() {
        return;
    }
    let replacements: Vec<_> = pairs.iter().map(|(a, b)| (a, b)).collect();
    // Reset clears assertions but retains the configured solver parameters.
    // Re-assert every formula, including the equations providing the bindings.
    solver.reset();
    for assertion in assertions {
        solver.assert(assertion.substitute(&replacements));
    }
}

#[derive(Default)]
pub(super) struct Reconstruction(Vec<(Dynamic, Dynamic)>);

impl Reconstruction {
    pub(super) fn restore(&self, model: &Model) {
        for (constant, value) in &self.0 {
            model.add_const_interp(&constant.decl(), value);
        }
    }
}

/// Z3 can traverse a shared constructor term as a tree when checking whether
/// it is a value. Visit each node once. Only constructor applications are
/// allowed, so the term is ground and independent of every chosen binding.
fn shared_value(root: &Dynamic) -> bool {
    let mut seen = HashSet::new();
    let mut pending = vec![root.clone()];
    let mut shared = false;
    while let Some(node) = pending.pop() {
        if !node.is_app() || node.decl().kind() != DeclKind::DtConstructor {
            return false;
        }
        if seen.insert(node.get_z3_ast()) {
            pending.extend(node.children());
        } else if node.num_children() > 0 {
            shared = true;
        }
    }
    shared
}

fn is_constant(term: &Dynamic) -> bool {
    term.is_app() && term.num_children() == 0 && term.decl().kind() == DeclKind::Uninterpreted
}

/// For a top-level equality c = t with closed t, a model of A[c := t]
/// extends to a model of A by assigning c := t. Conversely all models of A
/// already satisfy that equality. Never choose a binding from a disjunction,
/// an implication, a quantifier, a negation or another conditional position.
fn ground_assignments(solver: &Solver) -> Reconstruction {
    let assertions = solver.get_assertions();
    let mut bound = HashSet::new();
    let mut assignments = Vec::new();
    for assertion in &assertions {
        if !assertion.is_app() || assertion.decl().kind() != DeclKind::Eq {
            continue;
        }
        let (Some(mut constant), Some(mut term)) = (assertion.nth_child(0), assertion.nth_child(1))
        else {
            continue;
        };
        if !is_constant(&constant) {
            std::mem::swap(&mut constant, &mut term);
        }
        if is_constant(&constant) && shared_value(&term) && bound.insert(constant.get_z3_ast()) {
            assignments.push((constant, term));
        }
    }
    substitute(solver, &assertions, &assignments);
    Reconstruction(assignments)
}

#[cfg(test)]
mod tests {
    use crate::{RawSmtOptions, SolverVerdict, eval_raw_smt2};

    const TYPES: &str = r"
        (declare-datatype Tree ((red) (blue) (node (a Tree) (b Tree))))
        (define-fun shared () Tree (node red blue))
        (define-fun value () Tree (node shared shared))";

    #[test]
    fn a_projected_constructor_model_extends_multiple_variables_and_replays() {
        let assertions = r"(assert (= value x))(assert (= y value))
                           (assert (= x y))(assert (= (a x) shared))";
        let input = format!(
            "{TYPES}(declare-const x Tree)(declare-const y Tree){assertions}(check-sat)(get-model)"
        );
        let output = eval_raw_smt2(&input, &RawSmtOptions::default()).expect("typed problem");
        assert_eq!(output.verdict, SolverVerdict::Sat);
        let model = output.model.expect("extended assignments");
        assert!(model.contains("(define-fun x () Tree"), "{model}");
        assert!(model.contains("(define-fun y () Tree"), "{model}");
        let definitions = model
            .strip_prefix("(\n")
            .and_then(|s| s.strip_suffix(")\n"))
            .expect("model body");
        let replay = format!(
            "{TYPES}{definitions}(assert (not (and (= x value) (= y value) (= x y) (= (a x) shared))))(check-sat)"
        );
        let checked = eval_raw_smt2(&replay, &RawSmtOptions::default()).expect("model replay");
        assert_eq!(checked.verdict, SolverVerdict::Unsat);
    }

    #[test]
    fn substitution_keeps_conflicting_definitions_observers_and_conditional_paths() {
        for (formulas, expected) in [
            (
                "(assert (= x value))(assert (= x (node (node blue red) (node blue red))))",
                SolverVerdict::Unsat,
            ),
            (
                "(assert (= x value))(assert (= (b (a x)) red))",
                SolverVerdict::Unsat,
            ),
            (
                "(assert (or (= x value) (= x blue)))(assert (= x blue))",
                SolverVerdict::Sat,
            ),
            (
                "(assert (not (= x value)))(assert (= x blue))",
                SolverVerdict::Sat,
            ),
            (
                "(assert (= x (node (node x red) (node x red))))",
                SolverVerdict::Unsat,
            ),
        ] {
            let input = format!("{TYPES}(declare-const x Tree){formulas}(check-sat)");
            let result = eval_raw_smt2(&input, &RawSmtOptions::default()).expect("valid query");
            assert_eq!(result.verdict, expected, "{formulas}");
        }
    }

    #[test]
    fn lowered_query_keeps_the_user_resource_limit() {
        let query =
            format!("{TYPES}(declare-const x Tree)(assert (= x value))(check-sat)(get-model)");
        let result = eval_raw_smt2(
            &query,
            &RawSmtOptions {
                rlimit: Some(1),
                ..RawSmtOptions::default()
            },
        )
        .expect("limited query");
        assert_eq!(result.verdict, SolverVerdict::Unknown);
        assert!(result.model.is_none());
    }
}
