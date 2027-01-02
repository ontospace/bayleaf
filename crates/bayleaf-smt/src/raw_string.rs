//! Lower anchored wildcard languages over Z3's string AST, after type checking.
//! All lengths are SMT string lengths, including for non-BMP code points.

use std::collections::HashSet;

use z3::ast::{Ast, Bool, Dynamic, Regexp, String as ZString};
use z3::{FuncDecl, Solver, SortKind};

/// Identify built-in string/regex declarations without calling `FuncDecl::kind`
/// (which has shifted discriminants between bundled Z3 4.16.0 and `z3-sys` 0.14.2).
/// We first filter by canonical name, arity, and sort kinds, then confirm
/// built-in semantics by simplifying ground applications — rejecting user-declared
/// uninterpreted symbols even when they share built-in names and sorts.
fn has_sig(decl: &FuncDecl, names: &[&str], domain: &[SortKind], range: SortKind) -> bool {
    names.contains(&decl.name().as_str())
        && decl.arity() == domain.len()
        && decl.range() == range
        && domain
            .iter()
            .enumerate()
            .all(|(i, sort)| decl.domain(i) == Some(*sort))
}

struct Builtins {
    in_re: FuncDecl,
    a_str: ZString,
    b_str: ZString,
    aa_str: ZString,
    ab_str: ZString,
    ba_str: ZString,
    abc_str: ZString,
    acb_str: ZString,
    a_re: Regexp,
    b_re: Regexp,
    c_re: Regexp,
}

impl Builtins {
    fn new() -> Option<Self> {
        let word = ZString::fresh_const("w");
        let a_re = Regexp::literal("a");
        let b_re = Regexp::literal("b");
        let c_re = Regexp::literal("c");
        let in_re = word.regex_matches(&a_re).safe_decl().ok()?;
        Some(Self {
            in_re,
            a_str: ZString::from("a"),
            b_str: ZString::from("b"),
            aa_str: ZString::from("aa"),
            ab_str: ZString::from("ab"),
            ba_str: ZString::from("ba"),
            abc_str: ZString::from("abc"),
            acb_str: ZString::from("acb"),
            a_re,
            b_re,
            c_re,
        })
    }

    fn accepts(&self, word: &ZString, re: &Dynamic) -> Option<bool> {
        self.in_re
            .apply(&[word, re])
            .simplify()
            .as_bool()?
            .as_bool()
    }

    fn is_in_re(&self, term: &Dynamic) -> bool {
        let Ok(decl) = term.safe_decl() else {
            return false;
        };
        if !has_sig(
            &decl,
            &["str.in_re", "seq.in.re"],
            &[SortKind::Seq, SortKind::Re],
            SortKind::Bool,
        ) {
            return false;
        }
        // Only built-in `str.in_re` simplifies on ground string/regex literals.
        decl.apply(&[&self.a_str, &self.a_re])
            .simplify()
            .as_bool()
            .and_then(|b| b.as_bool())
            == Some(true)
            && decl
                .apply(&[&self.b_str, &self.a_re])
                .simplify()
                .as_bool()
                .and_then(|b| b.as_bool())
                == Some(false)
    }

    fn is_to_re(&self, term: &Dynamic) -> bool {
        let Ok(decl) = term.safe_decl() else {
            return false;
        };
        if !has_sig(
            &decl,
            &["str.to_re", "seq.to.re"],
            &[SortKind::Seq],
            SortKind::Re,
        ) {
            return false;
        }
        let re = decl.apply(&[&self.a_str]);
        self.accepts(&self.a_str, &re) == Some(true)
            && self.accepts(&self.b_str, &re) == Some(false)
    }

    fn is_concat(&self, term: &Dynamic) -> bool {
        let Ok(decl) = term.safe_decl() else {
            return false;
        };
        if has_sig(
            &decl,
            &["re.++"],
            &[SortKind::Re, SortKind::Re],
            SortKind::Re,
        ) {
            let re = decl.apply(&[&self.a_re, &self.b_re]);
            self.accepts(&self.ab_str, &re) == Some(true)
                && self.accepts(&self.ba_str, &re) == Some(false)
        } else if has_sig(
            &decl,
            &["re.++"],
            &[SortKind::Re, SortKind::Re, SortKind::Re],
            SortKind::Re,
        ) {
            let re = decl.apply(&[&self.a_re, &self.b_re, &self.c_re]);
            self.accepts(&self.abc_str, &re) == Some(true)
                && self.accepts(&self.acb_str, &re) == Some(false)
        } else {
            false
        }
    }

    fn is_star(&self, term: &Dynamic) -> bool {
        let Ok(decl) = term.safe_decl() else {
            return false;
        };
        if !has_sig(&decl, &["re.*"], &[SortKind::Re], SortKind::Re) {
            return false;
        }
        let re = decl.apply(&[&self.a_re]);
        self.accepts(&self.aa_str, &re) == Some(true)
            && self.accepts(&self.b_str, &re) == Some(false)
    }

    fn is_allchar(&self, term: &Dynamic) -> bool {
        let Ok(decl) = term.safe_decl() else {
            return false;
        };
        if !has_sig(&decl, &["re.allchar"], &[], SortKind::Re) {
            return false;
        }
        let re = decl.apply(&[]);
        self.accepts(&self.a_str, &re) == Some(true)
            && self.accepts(&self.aa_str, &re) == Some(false)
    }
}

fn literal(term: &Dynamic, builtins: &Builtins) -> Option<ZString> {
    if !builtins.is_to_re(term) || term.num_children() != 1 {
        return None;
    }
    term.nth_child(0)?.as_string()
}

/// The parser can associate a three-way concatenation in either direction.
fn factors(regex: &Dynamic, builtins: &Builtins) -> Option<[Dynamic; 3]> {
    if !builtins.is_concat(regex) {
        return None;
    }
    let parts = regex.children();
    match &parts[..] {
        [a, b, c] => Some([a.clone(), b.clone(), c.clone()]),
        [ab, c] if builtins.is_concat(ab) && ab.num_children() == 2 => {
            Some([ab.nth_child(0)?, ab.nth_child(1)?, c.clone()])
        }
        [a, bc] if builtins.is_concat(bc) && bc.num_children() == 2 => {
            Some([a.clone(), bc.nth_child(0)?, bc.nth_child(1)?])
        }
        _ => None,
    }
}

fn anchored(term: &Dynamic, builtins: &Builtins) -> Option<Bool> {
    if term.num_children() != 2 {
        return None;
    }
    let word = term.nth_child(0)?.as_string()?;
    let [start, middle, end] = factors(&term.nth_child(1)?, builtins)?;
    let prefix = literal(&start, builtins)?;
    let suffix = literal(&end, builtins)?;
    if !builtins.is_star(&middle) || middle.num_children() != 1 {
        return None;
    }
    let star_inner = middle.nth_child(0)?;
    if !builtins.is_allchar(&star_inner) || star_inner.num_children() != 0 {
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
    if assertions.is_empty() {
        return;
    }
    let Some(builtins) = Builtins::new() else {
        return;
    };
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
        if builtins.is_in_re(&node)
            && let Some(matches) = anchored(&node, &builtins)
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

    #[test]
    fn rejects_non_wildcard_regex_and_uninterpreted_shadow_symbols() {
        for star in ["re.none", r#"(str.to_re "x")"#, r#"(re.range "a" "z")"#] {
            let query = format!(
                r#"(declare-const word String)
                (assert (str.in_re word (re.++ (str.to_re "a") (re.* {star}) (str.to_re "b"))))"#
            );
            let solver = Solver::new();
            solver.load_smtlib2(query).expect("non-wildcard regex");
            lower(&solver);
            let kept = solver
                .get_assertions()
                .first()
                .expect("assertion")
                .to_string();
            assert!(kept.contains("str.in_re"), "{star}: {kept}");
            assert!(!kept.contains("str.prefixof"), "{star}: {kept}");
        }

        let shadowed = r#"(declare-sort FakeRe 0)
            (declare-fun |str.in_re| (String FakeRe) Bool)
            (declare-fun |str.to_re| (String) FakeRe)
            (declare-fun |re.++| (FakeRe FakeRe FakeRe) FakeRe)
            (declare-fun |re.*| (FakeRe) FakeRe)
            (declare-const |re.allchar| FakeRe)
            (declare-const word String)
            (assert (|str.in_re| word (|re.++| (|str.to_re| "a") (|re.*| |re.allchar|) (|str.to_re| "b"))))"#;
        let solver = Solver::new();
        solver.load_smtlib2(shadowed).expect("shadowed symbols");
        lower(&solver);
        let kept = solver
            .get_assertions()
            .first()
            .expect("assertion")
            .to_string();
        assert!(kept.contains("str.in_re"), "{kept}");
        assert!(!kept.contains("str.prefixof"), "{kept}");
    }
}
