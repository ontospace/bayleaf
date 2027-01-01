//! Members that a type gets from its traits, and calls and loops that need not terminate.

use bayleaf_core::{DafnyOptions, SourceMap};
use bayleaf_resolve::resolve_units;
use bayleaf_syntax::load_program_with_includes;

fn errors_of(program: &str) -> Vec<String> {
    let opts = DafnyOptions::default();
    let mut sources = SourceMap::new();
    let loaded = load_program_with_includes(&mut sources, &[], Some(program.to_owned()), &opts);
    assert_eq!(loaded.diagnostics, Vec::new(), "{program}");
    match resolve_units(&loaded.units, &opts) {
        Ok(_) => Vec::new(),
        Err(diagnostics) => diagnostics.into_iter().map(|d| d.message).collect(),
    }
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn a_class_implements_the_members_of_its_traits() {
    let decls = "
        trait T {
            method M() function F(): int predicate P() lemma L() least predicate LP()
            method {:extern} E() static method S() method B() { }
        }
        trait U extends T { method M() { } }
        trait A { method M() } ";
    let all = [
        "function 'T.F'",
        "lemma 'T.L'",
        "least predicate 'T.LP'",
        "method 'T.M'",
        "predicate 'T.P'",
    ];
    for (decl, missing) in [
        ("class C extends T { }", &all[..]),
        ("trait C extends T { }", &[]),
        ("class C extends A { }", &["method 'A.M'"]),
        ("class C extends A { method M() }", &[]),
        (
            "class C extends U { function F(): int { 1 } least predicate LP() { true } }",
            &["lemma 'T.L'", "predicate 'T.P'"],
        ),
    ] {
        let expected: Vec<String> = (missing.iter())
            .map(|member| format!("class 'C' does not implement trait {member}"))
            .collect();
        assert_eq!(errors_of(&format!("{decls}{decl}")), expected, "{decl}");
    }
}

#[test]
fn a_member_cannot_come_from_two_traits() {
    let decls = "
        trait A { method M() } trait B { method M() { } } trait A1 extends A { method M() { } }
        trait F extends object { var x: int } trait G { function x(): int { 1 } } ";
    for (decl, expected) in [
        ("class C extends A, B { }", Some(("class", "M", "A", "B"))),
        (
            "class C extends B, A { method M() { } }",
            Some(("class", "M", "B", "A")),
        ),
        ("trait C extends A, B { }", Some(("trait", "M", "A", "B"))),
        ("class C extends F, G { }", Some(("class", "x", "F", "G"))),
        ("class C extends A, A1 { }", None),
        ("class C extends A1, A { }", None),
    ] {
        let expected = expected.map(|(kind, name, first, second)| {
            format!(
                "{kind} 'C' inherits a member named '{name}' from both trait '{first}' and trait '{second}'"
            )
        });
        assert_eq!(
            errors_of(&format!("{decls}{decl}")),
            Vec::from_iter(expected),
            "{decl}"
        );
    }
}

#[test]
fn only_a_method_that_need_not_terminate_calls_another() {
    let decls = "
        method M() decreases * { }
        class C { constructor () decreases * { } }
        class D { constructor Init() { } } ";
    let call = "a call to a possibly non-terminating method is allowed only if";
    let infinite = "a possibly infinite loop is allowed only if";
    let explicit = "a 'for' loop is allowed an explicit 'decreases' clause only if";
    for (decl, expected) in [
        ("method N() { M(); }", vec![call]),
        ("lemma N() { if * { M(); } }", vec![call]),
        ("method N() { var c := new C(); }", vec![call]),
        ("iterator N() { M(); }", vec![call]),
        (
            "method N() decreases * { M(); var c := new C(); while true decreases * { } }",
            vec![],
        ),
        (
            "method N() { var d := new D.Init(); N2(); } method N2() { }",
            vec![],
        ),
        ("method N() { while true decreases * { } }", vec![infinite]),
        ("method N() { for i := 0 to * { } }", vec![infinite]),
        ("method N() { for i := 0 to * decreases 3 - i { } }", vec![]),
        (
            "method N() { for i := 0 to 9 decreases * { } }",
            vec![explicit, infinite],
        ),
        (
            "method N() decreases * { for i := 0 to 9 decreases * { } }",
            vec![explicit],
        ),
        (
            "function F(): int { 3 } by method { while true decreases * { } return 3; }",
            vec![infinite],
        ),
    ] {
        let errors = errors_of(&format!("{decls}{decl}"));
        assert_eq!(errors.len(), expected.len(), "{decl}: {errors:?}");
        for (error, start) in errors.iter().zip(expected) {
            assert!(error.starts_with(start), "{decl}: {errors:?}");
        }
    }
}

#[test]
fn these_errors_hide_the_errors_of_later_stages() {
    let later = "
        class K { constructor () { } } class L { var k: K }
        method P(ghost g: int) { print g; }
        predicate Q() { forall x: int :: x == 3 } ";
    for (decl, expected) in [
        (
            "method M() decreases * { } method N() { M(); }",
            "a call to a possibly",
        ),
        (
            "method N() { while true decreases * { } }",
            "a possibly infinite loop",
        ),
        (
            "trait T { method M() } class C extends T { }",
            "class 'C' does not implement",
        ),
    ] {
        let errors = errors_of(&format!("{later}{decl}"));
        assert_eq!(errors.len(), 1, "{decl}: {errors:?}");
        assert!(errors[0].starts_with(expected), "{decl}: {errors:?}");
    }
}
