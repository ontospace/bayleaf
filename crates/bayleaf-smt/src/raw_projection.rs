//! Substitutions on already typed Z3 assertions. Keep raw commands that carry
//! extra solver state (including named assertions) on the original path.

use std::collections::HashSet;

use z3::ast::{Ast, Bool, Dynamic};
use z3::{Model, Solver, SortKind};

#[derive(Debug, Default, Clone, Copy)]
enum FragmentKind {
    #[default]
    Plain,
    Macros,
    Datatypes,
    Stateful,
}

#[derive(Debug, Default)]
pub(super) struct Fragment {
    kind: FragmentKind,
    declared_consts: HashSet<String>,
}

fn unquote_symbol(raw: &str) -> &str {
    raw.strip_prefix('|')
        .and_then(|s| s.strip_suffix('|'))
        .unwrap_or(raw)
}

fn is_empty_param_list(raw: &str) -> bool {
    raw.strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .is_some_and(|inner| inner.trim().is_empty())
}

impl Fragment {
    pub(super) fn observe(&mut self, tokens: &[&str], text: &str) {
        if matches!(self.kind, FragmentKind::Stateful) {
            return;
        }
        let command = tokens.first().copied();
        match command {
            Some("declare-const") => {
                if let Some(&name) = tokens.get(1) {
                    self.declared_consts.insert(unquote_symbol(name).to_owned());
                }
            }
            Some("declare-fun") => {
                if let (Some(&name), Some(&params)) = (tokens.get(1), tokens.get(2))
                    && is_empty_param_list(params)
                {
                    self.declared_consts.insert(unquote_symbol(name).to_owned());
                }
            }
            _ => {}
        }
        self.kind = match command {
            Some("assert") if !text.contains(":named") => self.kind,
            Some("declare-datatype" | "declare-datatypes") => FragmentKind::Datatypes,
            Some("define-fun") if matches!(self.kind, FragmentKind::Plain) => FragmentKind::Macros,
            Some("declare-const" | "declare-fun" | "define-fun") => self.kind,
            _ => FragmentKind::Stateful,
        };
    }

    pub(super) fn lower(self, solver: &Solver, logic: Option<&str>) -> Reconstruction {
        match self.kind {
            FragmentKind::Datatypes => return ground_assignments(solver, &self.declared_consts),
            FragmentKind::Plain if matches!(logic, Some("QF_S" | "QF_SLIA")) => {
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

/// Confirm built-in equality without calling `FuncDecl::kind` (which has
/// shifted discriminants between bundled Z3 4.16.0 and `z3-sys` 0.14.2).
fn is_eq(assertion: &Dynamic) -> bool {
    if !assertion.is_app() || assertion.num_children() != 2 {
        return false;
    }
    let Ok(decl) = assertion.safe_decl() else {
        return false;
    };
    if decl.name() != "=" || decl.arity() != 2 || decl.range() != SortKind::Bool {
        return false;
    }
    let (Some(lhs), Some(rhs)) = (assertion.nth_child(0), assertion.nth_child(1)) else {
        return false;
    };
    if lhs.get_sort() != rhs.get_sort() {
        return false;
    }
    decl.apply(&[&lhs, &lhs])
        .simplify()
        .as_bool()
        .and_then(|b| b.as_bool())
        == Some(true)
}

fn contains_decl_name(root: &Dynamic, target_name: &str) -> bool {
    let mut seen = HashSet::new();
    let mut pending = vec![root.clone()];
    while let Some(node) = pending.pop() {
        if !seen.insert(node.get_z3_ast()) {
            continue;
        }
        if !node.is_app() {
            continue;
        }
        if node.safe_decl().is_ok_and(|d| d.name() == target_name) {
            return true;
        }
        pending.extend(node.children());
    }
    false
}

/// Check whether `node` is a datatype constructor application without calling
/// `FuncDecl::kind` (avoiding invalid-discriminant UB on Z3 4.16.0).
/// - For non-nullary applications (`n > 0`), Z3 simplifies `(= (C a...) (C b...))`
///   by injectivity into child equalities (or a boolean literal for singleton sorts),
///   whereas uninterpreted functions remain unsimplified.
/// - For nullary applications (`n == 0`), exclude declared 0-ary constants.
fn is_dt_constructor(node: &Dynamic, declared_consts: &HashSet<String>) -> bool {
    if !node.is_app() || node.sort_kind() != SortKind::Datatype {
        return false;
    }
    let Ok(decl) = node.safe_decl() else {
        return false;
    };
    let name = decl.name();
    if node.num_children() == 0 {
        return !declared_consts.contains(&name);
    }
    let children = node.children();
    if decl.arity() != children.len() {
        return false;
    }
    let fresh_a: Vec<Dynamic> = children
        .iter()
        .enumerate()
        .map(|(i, c)| Dynamic::fresh_const(&format!("$proj_a{i}"), &c.get_sort()))
        .collect();
    let fresh_b: Vec<Dynamic> = children
        .iter()
        .enumerate()
        .map(|(i, c)| Dynamic::fresh_const(&format!("$proj_b{i}"), &c.get_sort()))
        .collect();
    let a_refs: Vec<&dyn Ast> = fresh_a.iter().map(|a| a as &dyn Ast).collect();
    let b_refs: Vec<&dyn Ast> = fresh_b.iter().map(|b| b as &dyn Ast).collect();
    let eq_term = decl.apply(&a_refs).eq(decl.apply(&b_refs));
    let simplified = eq_term.simplify();
    let simp_dyn = Dynamic::from_ast(&simplified);
    let eq_dyn = Dynamic::from_ast(&eq_term);
    !simp_dyn.ast_eq(&eq_dyn) && !contains_decl_name(&simp_dyn, &name)
}

/// Z3 can traverse a shared constructor term as a tree when checking whether
/// it is a value. Visit each node once. Only constructor applications are
/// allowed, so the term is ground and independent of every chosen binding.
fn shared_value(root: &Dynamic, declared_consts: &HashSet<String>) -> bool {
    let mut seen = HashSet::new();
    let mut pending = vec![root.clone()];
    let mut shared = false;
    while let Some(node) = pending.pop() {
        if !is_dt_constructor(&node, declared_consts) {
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

fn is_constant(term: &Dynamic, declared_consts: &HashSet<String>) -> bool {
    term.is_app()
        && term.num_children() == 0
        && term
            .safe_decl()
            .is_ok_and(|d| declared_consts.contains(&d.name()))
}

/// For a top-level equality c = t with closed t, a model of A[c := t]
/// extends to a model of A by assigning c := t. Conversely all models of A
/// already satisfy that equality. Never choose a binding from a disjunction,
/// an implication, a quantifier, a negation or another conditional position.
fn ground_assignments(solver: &Solver, declared_consts: &HashSet<String>) -> Reconstruction {
    let assertions = solver.get_assertions();
    let mut bound = HashSet::new();
    let mut assignments = Vec::new();
    for assertion in &assertions {
        let dyn_assertion = Dynamic::from_ast(assertion);
        if !is_eq(&dyn_assertion) {
            continue;
        }
        let (Some(mut constant), Some(mut term)) =
            (dyn_assertion.nth_child(0), dyn_assertion.nth_child(1))
        else {
            continue;
        };
        if !is_constant(&constant, declared_consts) {
            std::mem::swap(&mut constant, &mut term);
        }
        if is_constant(&constant, declared_consts)
            && shared_value(&term, declared_consts)
            && constant.eq(&term).simplify().as_bool().is_none()
            && bound.insert(constant.get_z3_ast())
        {
            assignments.push((constant, term));
        }
    }
    substitute(solver, &assertions, &assignments);
    Reconstruction(assignments)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{RawSmtOptions, SolverVerdict, eval_raw_smt2};

    const TYPES: &str = r"
        (declare-datatype Tree ((red) (blue) (node (a Tree) (b Tree))))
        (define-fun shared () Tree (node red blue))
        (define-fun value () Tree (node shared shared))";

    #[test]
    fn ground_assignments_projects_declared_constants_in_both_directions() {
        let mut consts = HashSet::new();
        consts.insert("x".to_owned());
        consts.insert("y".to_owned());

        let solver = Solver::new();
        solver
            .load_smtlib2(format!(
                "{TYPES}(declare-const |x| Tree)(declare-fun y () Tree)
                 (assert (= |x| value))(assert (= value y))(assert (= |x| y))"
            ))
            .expect("valid query");
        let rec = ground_assignments(&solver, &consts);
        assert_eq!(rec.0.len(), 2, "expected both x and y to be projected");
        let after = solver
            .get_assertions()
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join("\n");
        assert!(!after.contains("(= x y)"), "{after}");
        assert!(!after.contains("(= y x)"), "{after}");
    }

    #[test]
    fn rejects_nullary_ctors_constants_in_trees_and_uninterpreted_functions() {
        let mut consts = HashSet::new();
        consts.insert("x".to_owned());
        consts.insert("y".to_owned());

        for (extra, formula) in [
            ("", "(assert (= red value))"),
            ("", "(assert (= x (node (node y red) (node y red))))"),
            (
                "(declare-fun f (Tree Tree) Tree)",
                "(assert (= x (f shared shared)))",
            ),
        ] {
            let solver = Solver::new();
            solver
                .load_smtlib2(format!(
                    "{TYPES}(declare-const x Tree)(declare-const y Tree){extra}{formula}"
                ))
                .expect("valid query");
            let rec = ground_assignments(&solver, &consts);
            assert!(rec.0.is_empty(), "must not project {formula}");
        }

        // All-nullary enum and mutually recursive datatypes.
        let mut enum_consts = HashSet::new();
        enum_consts.insert("c".to_owned());
        let enum_solver = Solver::new();
        enum_solver
            .load_smtlib2(
                "(declare-datatype Color ((r) (g)))
                 (declare-const c Color)
                 (assert (= r g))(assert (= c r))",
            )
            .expect("enum query");
        assert_eq!(ground_assignments(&enum_solver, &enum_consts).0.len(), 0);

        let mut mut_consts = HashSet::new();
        mut_consts.insert("e".to_owned());
        let mut_solver = Solver::new();
        mut_solver
            .load_smtlib2(
                "(declare-datatypes ((Even 0) (Odd 0))
                   (((z) (pair (left Odd) (right Odd))) ((s_even (pred_e Even)))))
                 (declare-const e Even)
                 (define-fun one () Odd (s_even z))
                 (define-fun two () Even (pair one one))
                 (assert (= e (pair (s_even z) (s_even z))))
                 (assert (= e two))",
            )
            .expect("mutual dt query");
        let rec = ground_assignments(&mut_solver, &mut_consts);
        assert_eq!(rec.0.len(), 1);
    }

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
