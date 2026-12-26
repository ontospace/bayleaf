//! The clause that Dafny uses for a member without `decreases`, and the order of each type. The
//! numbers of errors are those of Dafny.

#![allow(clippy::literal_string_with_formatting_args)] // `{:axiom}` is Dafny code.

mod audit_support;

use audit_support::cli;

fn assert_errors(src: &str, expected: usize) {
    let args = [
        "verify",
        "--stdin",
        "--no-cache",
        "--allow-warnings",
        "--type-system-refresh=false",
        "--general-newtypes=false",
        "--general-traits=legacy",
    ];
    let (_, out) = cli(&args, Some(src));
    let summary = format!("verified, {expected} error");
    assert!(out.contains(&summary), "{src}\n{out}");
}

/// The call of `H` needs `x` in the clause of `H`, and the call of `L` always fails.
#[test]
fn parameters_of_the_clause() {
    let types =
        "class C { } codatatype Co = Co(Co) type A(0) newtype R = real type S = c: C? | true";
    for (ty, expected) in [
        ("int", 1),
        ("real", 1),
        ("R", 1),
        ("bv0", 1),
        ("bv8", 1),
        ("C", 1),
        ("C?", 1),
        ("S", 1),
        ("object?", 1),
        ("array<int>", 1),
        ("(int, int)", 1),
        ("seq<A>", 1),
        ("Co", 2),
        ("A", 2),
        ("X", 2),
        ("iset<int>", 2),
        ("imap<int, int>", 2),
        ("int -> int", 2),
    ] {
        let src = format!(
            "{types} ghost function G<X>(): {ty} lemma L<X>() {{ H<X>(G<X>()); }} lemma H<X>(x: {ty}) {{ if * {{ L<X>(); }} }}"
        );
        assert_errors(&src, expected);
    }
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn a_twostate_lemma_has_its_object_in_the_clause() {
    let src = "lemma L() ensures false { assume {:axiom} exists c: C :: allocated(c); var c: C :| allocated(c); H(c); }
class C { var i: int }
twostate lemma H(c: C) ensures false { L(); }
";
    assert_errors(src, 1);
}

#[test]
fn objects_are_above_null() {
    let class = "class C { }";
    for (method, expected) in [
        (
            "method M(c: C?) decreases c { if c != null { M(null); } }",
            0,
        ),
        ("method M(c: C?, d: C?) decreases c { M(d, c); }", 1),
        (
            "method M(a: C, b: C, n: nat) { if n > 0 { M(b, a, n - 1); } }",
            0,
        ),
        (
            "method M(a: C?, n: nat) { if a != null { M(null, n + 1); } }",
            0,
        ),
    ] {
        assert_errors(&format!("{class} {method}"), expected);
    }
}

/// A real number decreases by at least 1.0 and is not negative.
#[test]
fn real_numbers_decrease_in_steps() {
    for (method, expected) in [
        (
            "method M(r: real) decreases r { if r > 0.0 { M(r / 2.0); } }",
            1,
        ),
        ("method M(r: real) decreases r { M(r - 1.0); }", 1),
        ("method M(r: real) { if r > 0.0 { M(r - 1.0); } }", 0),
        (
            "method M() { var r := 5.0; while r > 0.0 decreases r { r := r / 2.0; } }",
            1,
        ),
    ] {
        assert_errors(method, expected);
    }
}

/// Without `--general-traits`, each trait is a reference type, also without `extends object`.
#[test]
fn objects_of_traits_have_the_same_rank() {
    let types = "trait A { } trait B extends A { } class C extends B { constructor () { } }";
    for (member, expected) in [
        (
            "method M(a: A, b: A, n: nat) { if n > 0 { M(b, a, n - 1); } }",
            0,
        ),
        (
            "method M(a: A, b: B, n: nat) { if n > 0 { M(b, b, n - 1); } }",
            0,
        ),
        (
            "method M(a: A, n: nat) { if n > 0 { var c := new C(); M(c, n - 1); } }",
            0,
        ),
        (
            "lemma M(a: A, b: A, n: nat) { if n > 0 { M(b, a, n - 1); } }",
            0,
        ),
        (
            "ghost function F(a: A, b: A, n: nat): int { if n > 0 then F(b, a, n - 1) else 0 }",
            0,
        ),
        (
            "method M(a: A, b: A, n: nat) decreases a, n { if n > 0 { M(b, a, n - 1); } }",
            0,
        ),
        ("method M(a: A, b: A) decreases a { M(b, a); }", 1),
        (
            "ghost function G(): A lemma L() { H(G()); } lemma H(x: A) { if * { L(); } }",
            1,
        ),
    ] {
        assert_errors(&format!("{types} {member}"), expected);
    }
    let src = "trait T { method M(n: nat) { if n > 0 { N(this, n - 1); } } } method N(t: T, n: nat) { if n > 0 { t.M(n - 1); } }";
    let args = [
        "verify",
        "--stdin",
        "--no-cache",
        "--type-system-refresh=true",
        "--general-traits=datatype",
    ];
    let (_, out) = cli(&args, Some(src));
    assert!(out.contains("verified, 0 errors"), "{out}");
    assert_errors(src, 2);
}

/// Dafny copies the clause of a function to its `by method` body, with the inferred `reads` set.
#[test]
fn a_by_method_body_has_the_frame_of_its_function() {
    let program = |arg: &str| {
        format!(
            "class C {{ var x: int
  function A(k: nat): int reads this {{ if k == 0 then x else A(k - 1) }} by method {{ if k == 0 {{ return x; }} var t := A({arg}); return t; }}
}}
function G(c: C, k: nat): int reads c {{ if k == 0 then c.x else G(c, k - 1) }} by method {{ if k == 0 {{ return c.x; }} var t := G(c, k - 1); return t; }}
function H(a: array<int>, k: nat): int reads a requires k <= a.Length {{ if k == 0 then 0 else H(a, k - 1) + a[k - 1] }} by method {{ if k == 0 {{ return 0; }} var t := H(a, k - 1); return t + a[k - 1]; }}
"
        )
    };
    assert_errors(&program("k - 1"), 0);
    assert_errors(&program("k"), 1);
}
