//! Lower anchored wildcard languages over Z3's string AST, after type checking.
//! All lengths are SMT string lengths, including for non-BMP code points.

use std::collections::HashSet;

use z3::ast::{Ast, Bool, Dynamic, String as ZString};
use z3::{DeclKind, Solver};

fn kind(term: &Dynamic) -> Option<DeclKind> {
    Some(term.safe_decl().ok()?.kind())
}

fn literal(term: &Dynamic) -> Option<ZString> {
    if kind(term)? != DeclKind::SeqToRe {
        return None;
    }
    term.nth_child(0)?.as_string()
}

/// The parser can associate a three-way concatenation in either direction.
fn factors(regex: &Dynamic) -> Option<[Dynamic; 3]> {
    if kind(regex)? != DeclKind::ReConcat {
        return None;
    }
    let parts = regex.children();
    match &parts[..] {
        [a, b, c] => Some([a.clone(), b.clone(), c.clone()]),
        [ab, c] if kind(ab)? == DeclKind::ReConcat && ab.num_children() == 2 => {
            Some([ab.nth_child(0)?, ab.nth_child(1)?, c.clone()])
        }
        [a, bc] if kind(bc)? == DeclKind::ReConcat && bc.num_children() == 2 => {
            Some([a.clone(), bc.nth_child(0)?, bc.nth_child(1)?])
        }
        _ => None,
    }
}

fn anchored(term: &Dynamic) -> Option<Bool> {
    let word = term.nth_child(0)?.as_string()?;
    let [start, middle, end] = factors(&term.nth_child(1)?)?;
    let prefix = literal(&start)?;
    let suffix = literal(&end)?;
    if kind(&middle)? != DeclKind::ReStar || kind(&middle.nth_child(0)?)? != DeclKind::ReFullCharSet
    {
        return None;
    }
    // The middle accepts every string, including the empty string. The
    // length test is necessary and sufficient for the two ends not to overlap.
    Some(Bool::and(&[
        prefix.prefix(&word),
        suffix.suffix(&word),
        word.length().ge(prefix.length() + suffix.length()),
    ]))
}

pub(super) fn lower(solver: &Solver) {
    let assertions = solver.get_assertions();
    let mut pending: Vec<_> = assertions.iter().map(|a| Dynamic::from_ast(a)).collect();
    let mut seen = HashSet::new();
    let mut rewrites = Vec::new();
    while let Some(node) = pending.pop() {
        if !seen.insert(node.get_z3_ast()) {
            continue;
        }
        if !node.is_app() {
            // Do not substitute across a binder.
            return;
        }
        if kind(&node) == Some(DeclKind::SeqInRe)
            && let Some(matches) = anchored(&node)
        {
            rewrites.push((node, Dynamic::from_ast(&matches)));
        } else {
            pending.extend(node.children());
        }
    }
    super::projection::substitute(solver, &assertions, &rewrites);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{RawSmtOptions, SolverVerdict, eval_raw_smt2};

    fn evaluate(input: &str) -> SolverVerdict {
        eval_raw_smt2(input, &RawSmtOptions::default())
            .expect("valid SMT-LIB")
            .verdict
    }

    #[test]
    fn wildcard_projection_preserves_negation_empty_words_and_unicode() {
        for (prefix, suffix, word, matches) in [
            ("ab", "ba", "aba", false),
            ("ab", "ba", "abba", true),
            ("", "", "", true),
            ("", "abc", "ab", false),
            (r"\u{1f300}", r"\u{1f300}", r"\u{1f300}", false),
            ("a", "b", r"a\u{1f300}b", true),
            ("a", "b", "aabx", false),
        ] {
            let declarations = format!(
                r#"(set-logic QF_S)
                (declare-const x String)
                (declare-const p String)
                (assert (= x "{word}"))
                (assert (= p "{prefix}"))"#
            );
            let membership = format!(
                r#"(str.in_re x (re.++ (str.to_re p) (re.* re.allchar) (str.to_re "{suffix}")))"#
            );
            let verdict = |sat| {
                if sat {
                    SolverVerdict::Sat
                } else {
                    SolverVerdict::Unsat
                }
            };
            let positive = format!("{declarations}(assert {membership})(check-sat)");
            let negative = format!("{declarations}(assert (not {membership}))(check-sat)");
            assert_eq!(evaluate(&positive), verdict(matches), "{positive}");
            assert_eq!(evaluate(&negative), verdict(!matches), "{negative}");
        }
    }

    #[test]
    fn only_a_full_character_star_permits_the_length_projection() {
        let query = |star| {
            format!(
                r#"(declare-const word String)
            (assert (str.in_re word (re.++ (str.to_re "a") (re.* {star}) (str.to_re "b"))))"#
            )
        };
        let solver = Solver::new();
        solver.load_smtlib2(query("re.allchar")).expect("pattern");
        lower(&solver);
        let projected = solver
            .get_assertions()
            .first()
            .expect("assertion")
            .to_string();
        assert!(projected.contains("str.prefixof"), "{projected}");
        assert!(projected.contains("str.suffixof"), "{projected}");
        assert!(projected.contains("str.len"), "{projected}");
        assert!(!projected.contains("str.in_re"), "{projected}");

        let strict = query(r#"(str.to_re "x")"#);
        let negative = format!(r#"(set-logic QF_S){strict}(assert (= word "ayb"))(check-sat)"#);
        assert_eq!(evaluate(&negative), SolverVerdict::Unsat);
    }

    #[test]
    fn raw_string_models_replay_on_the_unspecialized_expression() {
        let membership =
            r#"(str.in_re item (re.++ (str.to_re "xy") (re.* re.allchar) (str.to_re "zy")))"#;
        let query = format!(
            "(set-logic QF_S)(declare-const item String)(assert {membership})(check-sat)(get-model)"
        );
        let result = eval_raw_smt2(&query, &RawSmtOptions::default()).expect("string query");
        assert_eq!(result.verdict, SolverVerdict::Sat);
        let model = result.model.expect("original variable");
        let binding = model
            .strip_prefix("(\n")
            .and_then(|m| m.strip_suffix(")\n"))
            .expect("model body");
        let replay = format!("(set-logic QF_S){binding}(assert (not {membership}))(check-sat)");
        assert_eq!(evaluate(&replay), SolverVerdict::Unsat);
    }
}
