//! Constructors of generic classes, and constructors with type parameters. The expected errors are
//! those of Dafny 4.11.0.

use bayleaf_core::parse_cli_args;
use bayleaf_driver::run_with_options;

/// A program, and the line and column of each error.
type Case = (&'static str, &'static [(usize, usize)]);

const CONSTRUCTORS: &[Case] = &[
    (
        "class K { var x: int  constructor Init<A(==), B(0)>(a: A, s: set<A>) requires a in s ensures x == |s| { x := |s|; } }
method M() { var a := new K.Init<int, bool>(1, {1,2}); assert a.x == 2; }",
        &[],
    ),
    (
        "class K<Q> { var x: Q  constructor Init<A(0)>(q: Q, a: A) ensures x == q { x := q; var z: A := *; } }
method M() { var a := new K<int>.Init(1, true); assert a.x == 1; }",
        &[],
    ),
    (
        "class K<Q> { var x: Q  constructor Init<A(0)>(q: Q, a: A) ensures x == q { x := q; var z: A := *; } }
method M() { var a := new K.Init(1, true); assert a.x == 1; }",
        &[],
    ),
    (
        "class K<Q> { var x: Q  constructor Init<A(0)>(q: Q, a: A) ensures x == q { x := q; var z: A := *; } }
method M() { var a := new K.Init<nat>(1, 3); assert a.x == 1; var b := new K.Init<nat>(1, -3); }",
        &[(2, 90)],
    ),
    (
        "class K { constructor <A>(a: A, f: A -> int) requires f(a) == 1 { } }
method M() { var a := new K(1, (x: int) => x); var b := new K(2, (x: int) => x); }",
        &[(2, 56)],
    ),
    (
        "function P<A>(a: A): bool
class K { ghost var b: bool constructor I<A>(a: A) ensures b == P<A>(a) { b := P<A>(a); } }
method M() { var k := new K.I(5); assert k.b == P<int>(5); assert k.b == P<nat>(5); }",
        &[(3, 59)],
    ),
    (
        "function P<A>(a: A): bool
method I<A>(a: A) returns (b: bool) requires P<A>(a) || !P<A>(a) ensures b == P<A>(a) { b := P<A>(a); }
method M() { var k := I(5); assert k == P<int>(5); assert k == P<nat>(5); }",
        &[(3, 51)],
    ),
    (
        "function P<A>(a: A): bool
class K<Q> { ghost var b: bool constructor I(a: Q) requires P<Q>(a) ensures b == P<Q>(a) { b := P<Q>(a); } }
method M() { assume {:axiom} P<int>(5); var k := new K<int>.I(5); assert k.b == P<int>(5); assert k.b == P<nat>(5); }",
        &[(3, 91)],
    ),
    (
        "class K<Q(0)> { var q: Q constructor I<A(0)>() { var a: A := *; q := *; } method Put(x: Q) modifies this { q := x; } }
method M() { var k := new K<int>.I<bool>(); k.Put(3); assert k.q == 3; var l := new K<int>.I<int, bool>(); }",
        &[(2, 84)],
    ),
    (
        "class K<Q(0)> { var q: Q constructor I<A(0)>(a: A) { q := *; } }
method M() { var k := new K<int>.I<nat>(-1); }",
        &[(2, 40)],
    ),
    (
        "class K<Q(0)> { var q: Q constructor I(a: int) { q := *; } }",
        &[],
    ),
    (
        "class K<Q> { var q: Q constructor I() { q := *; } }",
        &[(1, 48)],
    ),
    (
        "method M() { var a := new nat[2]; a[0] := *; }",
        &[],
    ),
    (
        "class K { var q: nat constructor I() { var p: int := -1; var r: int := 0; q, r := p, r; } }",
        &[(1, 82)],
    ),
    (
        "class K { var q: int constructor I(a: int) { q := *; } method N() modifies this { q := *; } method R() { var x: int := *; } }",
        &[],
    ),
    (
        "class K { var q: int constructor I(a: int) { q := 1; } }",
        &[],
    ),
    (
        "function P<A>(a: A): bool
class K<Q> { constructor I(a: Q) requires P<Q>(a) { } }
method M() { assume {:axiom} P<int>(5); var k := new K<int>.I(5); }",
        &[],
    ),
    (
        "class K { var q: int constructor I(a: int) { q := 1; new; q := 2; } }",
        &[],
    ),
    (
        "trait T extends object { var z: int } class K extends T { var q: int constructor I(o: K) ensures z == q == 1 { z := 1; q := 1; } }",
        &[],
    ),
    (
        "function P<A>(a: A): bool
class K<Q> { constructor() { } method I(a: Q) requires P<Q>(a) { } }
method M(k: K<int>) { assume {:axiom} P<int>(5); k.I(5); }",
        &[],
    ),
    (
        "function P<A>(a: A): bool
class K<Q> { constructor() { } method I(a: Q) returns (b: bool) ensures b == P<Q>(a) }
method M(k: K<int>) { var c := k.I(5); assert c == P<int>(5); assert c == P<nat>(5); }",
        &[(3, 62)],
    ),
];

fn error_positions(src: &str) -> Vec<(usize, usize)> {
    let opts = parse_cli_args(["verify", "--no-cache", "--stdin"]).expect("parse verify args");
    let mut out = Vec::new();
    run_with_options(&opts, Some(src.to_owned()), &mut out);
    let out = String::from_utf8_lossy(&out);
    let mut positions: Vec<(usize, usize)> = (out.lines())
        .filter_map(|line| {
            let (place, _) = line.split_once("): Error")?;
            let (line, column) = place.rsplit_once('(')?.1.split_once(',')?;
            Some((line.parse().ok()?, column.parse().ok()?))
        })
        .collect();
    positions.sort_unstable();
    positions
}

fn check(cases: &[Case]) {
    for (src, expected) in cases {
        assert_eq!(error_positions(src), *expected, "{src}");
    }
}

#[test]
fn a_constructor_gets_the_type_arguments_of_its_class_and_its_own() {
    check(CONSTRUCTORS);
}
