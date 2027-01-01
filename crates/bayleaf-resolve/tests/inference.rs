//! The inferred types of local variables and type arguments, and the errors for wrong values, compared
//! with Dafny 4.11.0 for both type resolvers.

#![allow(clippy::too_many_lines)] // Tables of cases.

use bayleaf_core::{DafnyOptions, SourceMap};
use bayleaf_resolve::resolve_units;
use bayleaf_syntax::load_program_with_includes;

const PRELUDE: &str = "module M {
trait T extends object {}
trait U extends T {}
class A extends T { var f: int constructor () {} }
class B extends T { constructor () {} }
class C extends U { constructor () {} }
class E {}
trait V {}
class G<X> { constructor () {} }
datatype O<+X> = N | Some(x: X)
datatype IO<!X> = IN | ISome(x: X)
datatype NO<X> = NN | NSome(x: X)
newtype R = r: real | true
newtype I = i: int | true
type Sub = i: int | i < 100
type SR = r: real | r < 100.0 witness 0.0
";

/// The column and the text of an error.
type Expected = (u32, &'static str);

/// The errors of `source`, which is one line.
fn errors(source: &str, refresh: bool) -> Vec<(u32, String)> {
    let opts = DafnyOptions {
        type_system_refresh: refresh,
        general_newtypes: false,
        general_traits: bayleaf_core::GeneralTraits::Legacy,
        ..DafnyOptions::default()
    };
    let mut sources = SourceMap::new();
    let text = format!("{PRELUDE}{source}\n}}\n");
    let line_start = PRELUDE.len();
    let loaded = load_program_with_includes(&mut sources, &[], Some(text), &opts);
    assert_eq!(loaded.diagnostics, Vec::new(), "{source}");
    let mut errors: Vec<_> = (resolve_units(&loaded.units, &opts)
        .err()
        .into_iter()
        .flatten())
    .map(|error| {
        let column = error.span.start as usize - line_start;
        (u32::try_from(column).expect("column"), error.message)
    })
    .collect();
    errors.sort();
    errors
}

/// Each case has the errors of the old and of the new type system.
fn check(cases: &[(&str, &[Expected], &[Expected])]) {
    for &(source, old, new) in cases {
        for (refresh, expected) in [(false, old), (true, new)] {
            let expected: Vec<_> = (expected.iter())
                .map(|&(column, text)| (column, text.to_owned()))
                .collect();
            assert_eq!(
                errors(source, refresh),
                expected,
                "{source} (refresh: {refresh})"
            );
        }
    }
}

#[test]
fn displays_with_a_common_type() {
    check(&[
        ("method M(a: A, b: B) { var y := [a]; y := [b]; }", &[], &[]),
        ("method M(a: A, b: B) { var y := {a}; y := {b}; }", &[], &[]),
        (
            "method M(a: A, b: B) { var y := iset{a}; y := iset{b}; }",
            &[],
            &[],
        ),
        (
            "method M(a: A, b: B) { var y := multiset{a}; y := multiset{b}; }",
            &[],
            &[],
        ),
        (
            "method M(a: A, b: B) { var y := map[1 := a]; y := map[1 := b]; }",
            &[],
            &[],
        ),
        (
            "method M(a: A, b: B) { var y := map[a := 1]; y := map[b := 1]; }",
            &[],
            &[],
        ),
        (
            "method M(a: A, b: B) { var y := imap[1 := a]; y := imap[1 := b]; }",
            &[],
            &[],
        ),
        (
            "method M(a: A, b: B) { var y := [[a]]; y := [[b]]; }",
            &[],
            &[],
        ),
        (
            "method M(a: A, b: B) { var y := [a]; y := [b]; var z: seq<T> := y; }",
            &[],
            &[],
        ),
        (
            "method M(a: A, b: B) { var y := [a]; y := [b]; y := [a]; }",
            &[],
            &[],
        ),
        ("method M(a: A, t: T) { var y := [a]; y := [t]; }", &[], &[]),
        (
            "method M(a: A, b: B) { var y := []; y := [a]; y := [b]; }",
            &[],
            &[],
        ),
        ("method M(a: A, e: E) { var y := [a]; y := [e]; }", &[], &[]),
        (
            "method M(a: A, b: B) { var y := [a]; if * { y := [b]; } else { y := [a]; } }",
            &[],
            &[],
        ),
        (
            "method M(a: A, b: B) { var y; y := [a]; y := [b]; }",
            &[],
            &[],
        ),
        (
            "method M(a: A, b: B) { var y := [a]; y := y[0 := b]; }",
            &[],
            &[],
        ),
        (
            "method M(a: A, b: B) { var y := if true then [a] else [b]; }",
            &[],
            &[],
        ),
        (
            "method M(a: A, b: B, z: bool) { var y := match z { case true => a case false => b }; }",
            &[],
            &[],
        ),
        (
            "method M(a: A, b: B) { var x := a; assert x == b; }",
            &[(44, "arguments must have comparable types (got A and B)")],
            &[],
        ),
    ]);
}

#[test]
fn inferred_type_arguments() {
    check(&[
        (
            "method Gen2<X>(x: X, y: X) {} method M(a: A, b: B) { Gen2(a, b); }",
            &[],
            &[],
        ),
        (
            "method Gen2<X>(x: X, y: X) {} method M(a: A, e: E) { Gen2(a, e); }",
            &[],
            &[],
        ),
        (
            "method Gen2<X>(x: X, y: X) {} method M(a: A, t: T) { Gen2(a, t); }",
            &[],
            &[],
        ),
        (
            "method Gen2<X>(x: X, y: X) {} method M(a: A) { Gen2(a, 3); }",
            &[(
                55,
                "incorrect argument type at index 1 for method in-parameter 'y' (expected A, found int)",
            )],
            &[(55, "integer literal used as if it had type A?")],
        ),
        (
            "method Gen2<X>(x: X, y: X) {} method M(a: A, b: B) { Gen2([a], [b]); }",
            &[],
            &[],
        ),
        (
            "method Gen2<X>(x: X, y: X) {} method M(a: seq<A>, b: seq<B>) { Gen2(a, b); }",
            &[],
            &[],
        ),
        (
            "method Gen2<X>(x: X, y: X) {} method M(a: A, b: B?) { Gen2(a, b); }",
            &[],
            &[],
        ),
        (
            "method Gen2<X>(x: X, y: X) {} method M(a: A, r: R) { Gen2(1.0, r); }",
            &[],
            &[],
        ),
        (
            "method Gen2<X>(x: X, y: X) {} method M(a: A, b: B) { Gen2<A>(a, b); }",
            &[(
                64,
                "incorrect argument type at index 1 for method in-parameter 'y' (expected A, found B)",
            )],
            &[(
                64,
                "incorrect argument type at index 1 for method in-parameter 'y' (expected A, found B)",
            )],
        ),
        (
            "method Gen3<X>(g: G<X>, x: X) {} method M(g: G<A>, b: B) { Gen3(g, b); }",
            &[(
                67,
                "incorrect argument type at index 1 for method in-parameter 'x' (expected A, found B)",
            )],
            &[(
                67,
                "incorrect argument type at index 1 for method in-parameter 'x' (expected A, found B)",
            )],
        ),
        (
            "method Gen3<X>(g: G<X>, x: X) {} method M(g: G<A>, t: T) { Gen3(g, t); }",
            &[],
            &[(
                67,
                "incorrect argument type at index 1 for method in-parameter 'x' (expected A, found T)",
            )],
        ),
        (
            "method Gen3<X>(x: X, g: G<X>) {} method M(g: G<T>, b: B) { Gen3(b, g); }",
            &[],
            &[],
        ),
        (
            "method Gen3<X>(x: X, g: array<X>) {} method M(g: array<T>, b: B) { Gen3(b, g); }",
            &[],
            &[],
        ),
        (
            "method Gen3<X>(g: array<X>, x: X) {} method M(g: array<A>, b: B) { Gen3(g, b); }",
            &[(
                75,
                "incorrect argument type at index 1 for method in-parameter 'x' (expected A, found B)",
            )],
            &[(
                75,
                "incorrect argument type at index 1 for method in-parameter 'x' (expected A, found B)",
            )],
        ),
        (
            "method Gen3<X>(g: X, x: X, h: G<X>) {} method M(a: A, b: B, g: G<A>) { Gen3(a, b, g); }",
            &[(
                79,
                "incorrect argument type at index 1 for method in-parameter 'x' (expected A, found B)",
            )],
            &[(
                79,
                "incorrect argument type at index 1 for method in-parameter 'x' (expected A, found B)",
            )],
        ),
        (
            "method Gen3<X>(g: X, x: X, h: G<X>) {} method M(a: A, b: B, g: G<T>) { Gen3(a, b, g); }",
            &[],
            &[],
        ),
        (
            "method Gen3<X>(x: X, y: X) returns (z: X) {z := x;} method M(a: A, b: B) { var c := Gen3(a, b); var d: T := c; }",
            &[(
                105,
                "RHS (of type object) not assignable to LHS (of type T)",
            )],
            &[],
        ),
        (
            "method Gen3<X>(x: X, y: X) returns (z: X) {z := x;} method M(a: A, b: B) { var c: T := Gen3(a, b); }",
            &[(
                91,
                "incorrect return type for method out-parameter 'z' (expected object, got T)",
            )],
            &[],
        ),
        (
            "function F<X>(x: X, y: X): X { x } method M(a: A) { var c := F(a, 1); }",
            &[(
                66,
                "incorrect argument type at index 1 for function parameter 'y' (expected A, found int)",
            )],
            &[(66, "integer literal used as if it had type A?")],
        ),
        (
            "function F<X>(x: G<X>, y: X): X { y } method M(a: G<A>, b: B) { var c := F(a, b); }",
            &[(
                78,
                "incorrect argument type at index 1 for function parameter 'y' (expected A, found B)",
            )],
            &[(
                78,
                "incorrect argument type at index 1 for function parameter 'y' (expected A, found B)",
            )],
        ),
        (
            "function F<X>(x: NO<X>, y: X): X { y } method M(a: NO<A>, b: B) { var c := F(a, b); }",
            &[(
                80,
                "incorrect argument type at index 1 for function parameter 'y' (expected A, found B)",
            )],
            &[(
                80,
                "incorrect argument type at index 1 for function parameter 'y' (expected A, found B)",
            )],
        ),
        (
            "datatype P<X> = P(x: X, y: X) method M(a: A) { var c := P(a, 1); }",
            &[(
                61,
                "incorrect argument type at index 1 for datatype constructor parameter 'y' (expected A, found int)",
            )],
            &[(61, "integer literal used as if it had type A?")],
        ),
        (
            "class K<X> { constructor (x: X, y: X) {} } method M(a: A, b: B) { var c := new K(a, b); }",
            &[],
            &[],
        ),
        (
            "class K<X> { constructor (x: X, y: X) {} } method M(a: A) { var c := new K(a, 1); }",
            &[(
                78,
                "incorrect argument type at index 1 for constructor parameter 'y' (expected A, found int)",
            )],
            &[(78, "integer literal used as if it had type A?")],
        ),
        (
            "lemma L<X>(x: X, y: X) {} lemma M(a: A, b: B) { L(a, b); }",
            &[],
            &[],
        ),
    ]);
}

#[test]
fn reads_of_a_local_variable_with_a_wider_type() {
    check(&[
        (
            "method M(o: object) { var y: A := o; }",
            &[],
            &[(31, "RHS (of type object) not assignable to LHS (of type A)")],
        ),
        (
            "method M(o: object) { var y: T := o; }",
            &[],
            &[(31, "RHS (of type object) not assignable to LHS (of type T)")],
        ),
        (
            "method M(o: T) { var y: A := o; }",
            &[],
            &[(26, "RHS (of type T) not assignable to LHS (of type A)")],
        ),
        (
            "method M(o: T) { var y: U := o; }",
            &[],
            &[(26, "RHS (of type T) not assignable to LHS (of type U)")],
        ),
        (
            "method M(o: T) { var y: E := o; }",
            &[(26, "RHS (of type T) not assignable to LHS (of type E)")],
            &[(26, "RHS (of type T) not assignable to LHS (of type E)")],
        ),
        (
            "method M(o: object) { var y: array<int> := o; }",
            &[],
            &[(
                40,
                "RHS (of type object) not assignable to LHS (of type array<int>)",
            )],
        ),
        (
            "method M(a: A, b: B) { var x := a; x := b; var y: T := x; }",
            &[(52, "RHS (of type object) not assignable to LHS (of type T)")],
            &[],
        ),
        (
            "method M(a: A, b: B) { var x := a; x := b; P(x); } method P(a: T) {}",
            &[(
                45,
                "incorrect argument type for method in-parameter 'a' (expected T, found object)",
            )],
            &[],
        ),
        (
            "method M(a: A, b: B) returns (r: T) { var x := a; x := b; r := x; }",
            &[(60, "RHS (of type object) not assignable to LHS (of type T)")],
            &[],
        ),
        (
            "method M(a: A, b: B) { var x := a; x := b; assert f(x); } predicate f(a: T) { true }",
            &[(
                52,
                "incorrect argument type for predicate parameter 'a' (expected T, found object)",
            )],
            &[],
        ),
        (
            "method M(a: A, b: B) { var x := a; P(x); x := b; } method P(a: A) {}",
            &[(
                37,
                "incorrect argument type for method in-parameter 'a' (expected A, found object)",
            )],
            &[(43, "RHS (of type B) not assignable to LHS (of type A?)")],
        ),
        (
            "method M(a: A, b: B) { var x := a; var y: A := x; x := b; }",
            &[(44, "RHS (of type object) not assignable to LHS (of type A)")],
            &[(52, "RHS (of type B) not assignable to LHS (of type A?)")],
        ),
        (
            "method M(a: A, e: E) { var x := a; x := e; var y: A := x; }",
            &[(52, "RHS (of type object) not assignable to LHS (of type A)")],
            &[(37, "RHS (of type E) not assignable to LHS (of type A?)")],
        ),
        (
            "method M(t: seq<T>) { var y: seq<A> := t; }",
            &[],
            &[(
                36,
                "RHS (of type seq<T>) not assignable to LHS (of type seq<A>) (covariant type parameter 'T' would require A :> T)",
            )],
        ),
        (
            "method M(t: seq<object>) { var y: seq<A> := t; }",
            &[],
            &[(
                41,
                "RHS (of type seq<object>) not assignable to LHS (of type seq<A>) (covariant type parameter 'T' would require A :> object)",
            )],
        ),
        (
            "method M(t: seq<object>) { var y: seq<T> := t; }",
            &[],
            &[(
                41,
                "RHS (of type seq<object>) not assignable to LHS (of type seq<T>) (covariant type parameter 'T' would require T :> object)",
            )],
        ),
        (
            "method M(t: map<int,T>) { var y: map<int,A> := t; }",
            &[],
            &[(
                44,
                "RHS (of type map<int, T>) not assignable to LHS (of type map<int, A>) (covariant type parameter 'U' would require A :> T)",
            )],
        ),
        (
            "method M(t: O<T>) { var y: O<A> := t; }",
            &[],
            &[(
                32,
                "RHS (of type O<T>) not assignable to LHS (of type O<A>) (covariant type parameter 'X' would require A :> T)",
            )],
        ),
        (
            "method M(a: A, b: B) { var x := a; x := b; var y: A := x as A; }",
            &[(
                57,
                "type cast to reference type 'A' must be from an expression assignable to it (got 'object')",
            )],
            &[],
        ),
        (
            "method M(a: A, b: B) { var x := a; x := b; assert x is A; }",
            &[(
                52,
                "type test for type 'A' must be from an expression assignable to it (got 'object')",
            )],
            &[],
        ),
        (
            "method M(a: A, b: B) { var x: T := a; x := b; var y: A := x; }",
            &[],
            &[(55, "RHS (of type T) not assignable to LHS (of type A)")],
        ),
        (
            "method M(a: A, b: B) { var x := a; while * { var y: A := x; x := b; } }",
            &[(54, "RHS (of type object) not assignable to LHS (of type A)")],
            &[(62, "RHS (of type B) not assignable to LHS (of type A?)")],
        ),
        (
            "trait P1 {} trait P2 extends P1 {} class Q1 extends P2 {} class Q2 extends P2 {} method M(a: Q1, b: Q2) { var x := a; x := b; var y: P2 := x; }",
            &[(
                136,
                "RHS (of type object) not assignable to LHS (of type P2)",
            )],
            &[],
        ),
        (
            "trait P1 {} trait P2 {} class Q1 extends P1, P2 {} class Q2 extends P1, P2 {} method M(a: Q1, b: Q2) { var x := a; x := b; var y: P2 := x; }",
            &[(
                133,
                "RHS (of type object) not assignable to LHS (of type P2)",
            )],
            &[(
                133,
                "RHS (of type object?) not assignable to LHS (of type P2)",
            )],
        ),
        (
            "trait P1 {} class Q1 extends P1 {} class Q2 extends P1 {} method M(a: Q1, b: Q2) { var x := [a]; x := [b]; var y: seq<P1> := x; }",
            &[],
            &[],
        ),
    ]);
}

#[test]
fn local_variables_with_a_fixed_type() {
    check(&[
        (
            "trait W { var w: int } class Q extends W { var q: int } method M(t: seq<W>) { var y: seq<Q> := t; }",
            &[],
            &[(
                92,
                "RHS (of type seq<W>) not assignable to LHS (of type seq<Q>) (covariant type parameter 'T' would require Q :> W)",
            )],
        ),
        (
            "trait W { var w: int } class Q extends W { var q: int } method M(t: W) { var x := t; if x is Q { var y: Q := x as Q; } }",
            &[
                (
                    90,
                    "type test for type 'Q' must be from an expression assignable to it (got 'W')",
                ),
                (
                    111,
                    "type cast to reference type 'Q' must be from an expression assignable to it (got 'W')",
                ),
            ],
            &[],
        ),
        (
            "trait W { var w: int } class Q extends W { var q: int } method M(t: W) { var u := K(t); } function K(q: Q): int",
            &[],
            &[(
                84,
                "incorrect argument type for function parameter 'q' (expected Q, found W)",
            )],
        ),
        (
            "trait W { var w: int } class Q extends W { var q: int } method M(t: W) { K(t); } method K(q: Q)",
            &[],
            &[(
                75,
                "incorrect argument type for method in-parameter 'q' (expected Q, found W)",
            )],
        ),
        (
            "trait W { var w: int } class Q extends W { var q: int } method M() { var y: Q := P(); } method P() returns (w: W)",
            &[],
            &[(
                82,
                "incorrect return type for method out-parameter 'w' (expected W, got Q)",
            )],
        ),
        (
            "trait W { var w: int } class Q extends W { var q: int } method M() { var y: Q := P(); } function P(): W",
            &[],
            &[(78, "RHS (of type W) not assignable to LHS (of type Q)")],
        ),
        (
            "trait W { var w: int } class Q extends W { var q: int } method M(t: W, q: Q) { var x := q; var z := x.w; x := t; }",
            &[],
            &[(107, "RHS (of type W) not assignable to LHS (of type Q?)")],
        ),
        (
            "trait W { var w: int } class Q extends W { var q: int } method M(t: W, q: Q) { var x := q; x := t; var z := x.w; }",
            &[],
            &[(93, "RHS (of type W) not assignable to LHS (of type Q?)")],
        ),
        (
            "trait W { var w: int } class Q extends W { var q: int } method M(t: W, q: Q) { var x := q; while true invariant x.w > 3 { x := t; } }",
            &[],
            &[(124, "RHS (of type W) not assignable to LHS (of type Q?)")],
        ),
        (
            "trait W { var w: int } class Q extends W { var q: int } method M(o: object, t: W) { var y: W := o; var x := o; }",
            &[],
            &[(93, "RHS (of type object) not assignable to LHS (of type W)")],
        ),
        (
            "trait W { var w: int } class Q extends W { var q: int } method M(o: object?, t: W) { var x := o; var y: W? := x; }",
            &[(
                107,
                "RHS (of type object?) not assignable to LHS (of type W?)",
            )],
            &[(
                107,
                "RHS (of type object?) not assignable to LHS (of type W?)",
            )],
        ),
    ]);
}

#[test]
fn empty_frames() {
    check(&[
        ("function F(): int reads {} + {} { 0 }", &[], &[]),
        ("function F(): int reads (var y := {}; y) { 0 }", &[], &[]),
        ("function F(): int reads {} - {} { 0 }", &[], &[]),
        ("function F(): int reads {} * {} { 0 }", &[], &[]),
        ("function F(): int reads [] + [] { 0 }", &[], &[]),
        (
            "function F(a: A): int reads var y := {}; var z := y; z { 0 }",
            &[],
            &[],
        ),
        (
            "function F(a: A): int reads (var y, z := {}, {}; y + z) { 0 }",
            &[],
            &[],
        ),
        (
            "function F(a: A): int reads set x | x in {} { 0 }",
            &[],
            &[],
        ),
        ("method F(a: A) modifies {} + {} { }", &[], &[]),
        ("method F(a: A) modifies (var y := {}; y) { }", &[], &[]),
        (
            "method F(a: A) { while true modifies {} + {} { } }",
            &[],
            &[],
        ),
        (
            "method F(a: A) { while true modifies (var y := {}; y) { } }",
            &[],
            &[],
        ),
        (
            "method F(a: A) { ghost var y := {}; assert unchanged(y); }",
            &[],
            &[],
        ),
    ]);
}

#[test]
fn operands_and_constants() {
    check(&[
        (
            "method M(t: E, i: R) { var x := if true then 1.0 else i; }",
            &[],
            &[],
        ),
        (
            "method M(t: V, i: int) { var x := t; x := 3; }",
            &[(39, "RHS (of type int) not assignable to LHS (of type V)")],
            &[(42, "integer literal used as if it had type V?")],
        ),
        (
            "method M(i: int) { var x := i << 3; }",
            &[(30, "type of << must be a bitvector type (instead got int)")],
            &[(
                30,
                "type of << must be of a bitvector type (instead got int)",
            )],
        ),
        (
            "method M(i: int) { var x := i >> 3; }",
            &[(30, "type of >> must be a bitvector type (instead got int)")],
            &[(
                30,
                "type of >> must be of a bitvector type (instead got int)",
            )],
        ),
        (
            "method M(i: int) { var x := 3 << 3; }",
            &[(30, "type of << must be a bitvector type (instead got int)")],
            &[(
                30,
                "type of << must be of a bitvector type (instead got int)",
            )],
        ),
        (
            "method M(i: int) { var x := 3 << i; }",
            &[(30, "type of << must be a bitvector type (instead got int)")],
            &[(
                30,
                "type of << must be of a bitvector type (instead got int)",
            )],
        ),
        (
            "method M(i: nat) { var x := i << 3; }",
            &[(30, "type of << must be a bitvector type (instead got int)")],
            &[(
                30,
                "type of << must be of a bitvector type (instead got int)",
            )],
        ),
        (
            "method M(i: I) { var x := i << 3; }",
            &[(28, "type of << must be a bitvector type (instead got I)")],
            &[(28, "type of << must be of a bitvector type (instead got I)")],
        ),
        (
            "method M(i: real) { var x := i << 3; }",
            &[(31, "type of << must be a bitvector type (instead got real)")],
            &[(
                31,
                "type of << must be of a bitvector type (instead got real)",
            )],
        ),
        (
            "method M(i: bool) { var x := i << 3; }",
            &[(31, "type of << must be a bitvector type (instead got bool)")],
            &[(
                31,
                "type of << must be of a bitvector type (instead got bool)",
            )],
        ),
        (
            "method M(i: bv8, j: real) { var x := i << j; }",
            &[(
                39,
                "type of right argument to << (real) must be an integer-numeric or bitvector type",
            )],
            &[(
                39,
                "type of right argument to << (real) must be an integer-numeric or bitvector type",
            )],
        ),
        (
            "method M(i: bv8, j: bool) { var x := i >> j; }",
            &[(
                39,
                "type of right argument to >> (bool) must be an integer-numeric or bitvector type",
            )],
            &[(
                39,
                "type of right argument to >> (bool) must be an integer-numeric or bitvector type",
            )],
        ),
        (
            "method M(i: int) { var x := i & 3; }",
            &[
                (
                    30,
                    "first argument to & must be of a bitvector type (instead got int)",
                ),
                (
                    30,
                    "second argument to & must be of a bitvector type (instead got int)",
                ),
            ],
            &[(
                30,
                "type of & must be of a bitvector type (instead got int)",
            )],
        ),
        (
            "method M(i: int) { var x := 3 & 3; }",
            &[
                (
                    30,
                    "first argument to & must be of a bitvector type (instead got int)",
                ),
                (
                    30,
                    "second argument to & must be of a bitvector type (instead got int)",
                ),
            ],
            &[(
                30,
                "type of & must be of a bitvector type (instead got int)",
            )],
        ),
        (
            "method M(i: int) { var x := 3; var y := x << 1; }",
            &[(42, "type of << must be a bitvector type (instead got int)")],
            &[(
                42,
                "type of << must be of a bitvector type (instead got int)",
            )],
        ),
        (
            "method M(i: int) { var x: int := 3 << 1; }",
            &[(35, "type of << must be a bitvector type (instead got int)")],
            &[(
                35,
                "type of << must be of a bitvector type (instead got int)",
            )],
        ),
        (
            "method M(i: int) { var x := (3 << 1) + i; }",
            &[(31, "type of << must be a bitvector type (instead got int)")],
            &[(
                31,
                "type of << must be of a bitvector type (instead got int)",
            )],
        ),
        (
            "const c2 := 3 const c3: bv8 := c2",
            &[(
                20,
                "type for constant 'c3' is 'bv8', but its initialization value type is 'int'",
            )],
            &[(20, "RHS (of type int) not assignable to LHS (of type bv8)")],
        ),
        (
            "const c2 := 3 const c3: ORDINAL := c2",
            &[(
                20,
                "type for constant 'c3' is 'ORDINAL', but its initialization value type is 'int'",
            )],
            &[(
                20,
                "RHS (of type int) not assignable to LHS (of type ORDINAL)",
            )],
        ),
        (
            "const c2 := 3 const c3: I := c2",
            &[(
                20,
                "type for constant 'c3' is 'I', but its initialization value type is 'int'",
            )],
            &[(20, "RHS (of type int) not assignable to LHS (of type I)")],
        ),
        (
            "const c2 := 3.0 const c3: R := c2",
            &[(
                22,
                "type for constant 'c3' is 'R', but its initialization value type is 'real'",
            )],
            &[(22, "RHS (of type real) not assignable to LHS (of type R)")],
        ),
        (
            "const c2 := 3 const c3 := c2 const c4: bv8 := c3",
            &[(
                35,
                "type for constant 'c4' is 'bv8', but its initialization value type is 'int'",
            )],
            &[(35, "RHS (of type int) not assignable to LHS (of type bv8)")],
        ),
        (
            "const c2 := 3 + 4 const c3: bv8 := c2",
            &[(
                24,
                "type for constant 'c3' is 'bv8', but its initialization value type is 'int'",
            )],
            &[(24, "RHS (of type int) not assignable to LHS (of type bv8)")],
        ),
        (
            "const c2 := [3] const c3: seq<bv8> := c2",
            &[(
                22,
                "type for constant 'c3' is 'seq<bv8>', but its initialization value type is 'seq<int>' (covariant type parameter would require int <: bv8)",
            )],
            &[(
                22,
                "RHS (of type seq<int>) not assignable to LHS (of type seq<bv8>) (covariant type parameter 'T' would require bv8 :> int)",
            )],
        ),
        (
            "const c2 := (3, 4) const c3: (bv8, int) := c2",
            &[(
                25,
                "type for constant 'c3' is '(bv8, int)', but its initialization value type is '(int, int)' (covariant type parameter 0 would require int <: bv8)",
            )],
            &[(
                25,
                "RHS (of type (int, int)) not assignable to LHS (of type (bv8, int)) (covariant type parameter 'T0' would require bv8 :> int)",
            )],
        ),
        (
            "const c2 := Some(3) const c3: O<bv8> := c2",
            &[(
                26,
                "type for constant 'c3' is 'O<bv8>', but its initialization value type is 'O<int>' (covariant type parameter would require int <: bv8)",
            )],
            &[(
                26,
                "RHS (of type O<int>) not assignable to LHS (of type O<bv8>) (covariant type parameter 'X' would require bv8 :> int)",
            )],
        ),
        (
            "const c2 := 3 method M() { var x: bv8 := c2; }",
            &[(38, "RHS (of type int) not assignable to LHS (of type bv8)")],
            &[(38, "RHS (of type int) not assignable to LHS (of type bv8)")],
        ),
        (
            "const c2 := 3 function F(): bv8 { c2 }",
            &[(23, "Function body type mismatch (expected bv8, got int)")],
            &[(23, "Function body type mismatch (expected bv8, got int)")],
        ),
        (
            "class K1 { const c2 := 3 const c3: bv8 := c2 }",
            &[(
                31,
                "type for constant 'c3' is 'bv8', but its initialization value type is 'int'",
            )],
            &[(31, "RHS (of type int) not assignable to LHS (of type bv8)")],
        ),
    ]);
}

#[test]
fn values_with_a_common_type() {
    check(&[
        (
            "method M(a: A, b: B, p: seq<A>, q: seq<B>) { var y := p; y := [b]; }",
            &[],
            &[],
        ),
        (
            "method M(a: A, t: T, p: map<int,A>, q: map<int,B>) { var y := p; y := map[1 := t]; }",
            &[],
            &[],
        ),
        (
            "method M(a: A, t: T, p: map<int,A>, q: map<int,B>) { var y := map[1 := a]; y := y[2 := t]; }",
            &[],
            &[],
        ),
        (
            "method M(a: seq<A>, t: T, b: seq<B>) { var y := [a]; y := [b]; }",
            &[],
            &[],
        ),
        (
            "method M(a: A, b: B) { var y := [(a, 1), (b, 1)]; }",
            &[],
            &[],
        ),
        (
            "method M(a: A, b: B) { var y := [Some(a), Some(b)]; }",
            &[],
            &[],
        ),
        (
            "method M(a: A?, b: B) { var y := [a]; y := [b]; }",
            &[],
            &[],
        ),
        (
            "method M(a: A, b: B) { var y := [a, null]; y := [b]; }",
            &[],
            &[],
        ),
        (
            "method P() returns (r: A, s: A) method M(t: T) { var x, y := P(); x := t; }",
            &[],
            &[],
        ),
        (
            "method P() returns (r: A, s: A) method M(t: T) { var x, y := P(); x := t; y.f := 3; }",
            &[],
            &[],
        ),
        (
            "method P() returns (r: A) method M(t: T) { var x := P(); x := t; }",
            &[],
            &[],
        ),
        (
            "method P<X>(x: X) returns (r: X) method M(a: A, t: T) { var x := P(a); x := t; }",
            &[],
            &[],
        ),
        (
            "method M(a: A, b: B, t: T) { var x := a; var y := [x]; x := t; y := [t]; }",
            &[],
            &[],
        ),
    ]);
}

#[test]
fn comparable_types() {
    check(&[
        (
            "method M(a: A, b: B) { assert a == b; }",
            &[(32, "arguments must have comparable types (got A and B)")],
            &[(32, "arguments must have comparable types (got A and B)")],
        ),
        (
            "method M(a: A, b: B) { assert a != b; }",
            &[(32, "arguments must have comparable types (got A and B)")],
            &[(32, "arguments must have comparable types (got A and B)")],
        ),
        (
            "method M(a: A, v: V) { assert a == v; }",
            &[(32, "arguments must have comparable types (got A and V)")],
            &[(32, "arguments must have comparable types (got A and V)")],
        ),
        (
            "method M(a: seq<A>, b: seq<B>) { assert a == b; }",
            &[(
                42,
                "arguments must have comparable types (got seq<A> and seq<B>)",
            )],
            &[(
                42,
                "arguments must have comparable types (got seq<A> and seq<B>)",
            )],
        ),
        (
            "method M(a: set<A>, b: set<B>) { assert a != b; }",
            &[(
                42,
                "arguments must have comparable types (got set<A> and set<B>)",
            )],
            &[(
                42,
                "arguments must have comparable types (got set<A> and set<B>)",
            )],
        ),
        (
            "method M(a: array<int>, b: A) { assert a == b; }",
            &[(
                41,
                "arguments must have comparable types (got array<int> and A)",
            )],
            &[(
                41,
                "arguments must have comparable types (got array<int> and A)",
            )],
        ),
        (
            "method M(a: array<int>, b: T) { assert a == b; }",
            &[(
                41,
                "arguments must have comparable types (got array<int> and T)",
            )],
            &[(
                41,
                "arguments must have comparable types (got array<int> and T)",
            )],
        ),
        (
            "method M(a: G<int>, b: G<bool>) { assert a == b; }",
            &[(
                43,
                "arguments must have comparable types (got G<int> and G<bool>)",
            )],
            &[(
                43,
                "arguments must have comparable types (got G<int> and G<bool>)",
            )],
        ),
        (
            "method M(a: G<A>, b: G<T>) { assert a == b; }",
            &[(
                38,
                "arguments must have comparable types (got G<A> and G<T>)",
            )],
            &[(
                38,
                "arguments must have comparable types (got G<A> and G<T>)",
            )],
        ),
        (
            "method M(t: T, v: V) { assert t == v; }",
            &[(32, "arguments must have comparable types (got T and V)")],
            &[(32, "arguments must have comparable types (got T and V)")],
        ),
    ]);
}

#[test]
fn texts_and_positions() {
    check(&[
        (
            "method M(a: A, b: B) { var y: A := b; }",
            &[(32, "RHS (of type B) not assignable to LHS (of type A)")],
            &[(32, "RHS (of type B) not assignable to LHS (of type A)")],
        ),
        (
            "method M(a: A, b: B) { var y: int := true; }",
            &[(34, "RHS (of type bool) not assignable to LHS (of type int)")],
            &[(37, "boolean literal used as if it had type int")],
        ),
        (
            "method M(a: A, b: B) { var x, y: int := 1, a; }",
            &[(43, "RHS (of type A) not assignable to LHS (of type int)")],
            &[(37, "RHS (of type A) not assignable to LHS (of type int)")],
        ),
        (
            "method M(b: seq<int>) { var y: seq<bool> := [1]; }",
            &[(
                45,
                "All elements of display must have some common supertype (got int, but needed type or type of previous elements is bool)",
            )],
            &[(45, "integer literal used as if it had type bool")],
        ),
        (
            "method M(b: set<int>) { var y: set<bool>; y := b; }",
            &[(
                44,
                "RHS (of type set<int>) not assignable to LHS (of type set<bool>) (covariant type parameter would require int <: bool)",
            )],
            &[(
                44,
                "RHS (of type set<int>) not assignable to LHS (of type set<bool>) (covariant type parameter 'T' would require bool :> int)",
            )],
        ),
        (
            "method M(b: map<int,int>) { var y: map<bool,bool> := b; }",
            &[(
                50,
                "RHS (of type map<int, int>) not assignable to LHS (of type map<bool, bool>) (covariant type parameter 0 would require int <: bool)",
            )],
            &[
                (
                    50,
                    "RHS (of type map<int, int>) not assignable to LHS (of type map<bool, bool>) (covariant type parameter 'T' would require bool :> int)",
                ),
                (
                    50,
                    "RHS (of type map<int, int>) not assignable to LHS (of type map<bool, bool>) (covariant type parameter 'U' would require bool :> int)",
                ),
            ],
        ),
        (
            "method M(b: seq<(int,int)>) { var y: seq<(int,bool)> := b; }",
            &[(
                53,
                "RHS (of type seq<(int, int)>) not assignable to LHS (of type seq<(int, bool)>) (covariant type parameter would require (int, int) <: (int, bool)) (covariant type parameter 1 would require int <: bool)",
            )],
            &[(
                53,
                "RHS (of type seq<(int, int)>) not assignable to LHS (of type seq<(int, bool)>) (covariant type parameter 'T' would require (int, bool) :> (int, int)) (covariant type parameter 'T1' would require bool :> int)",
            )],
        ),
        (
            "method M(b: NO<int>) { var y: NO<bool> := b; }",
            &[(
                39,
                "RHS (of type NO<int>) not assignable to LHS (of type NO<bool>) (non-variant type parameter would require bool = int)",
            )],
            &[(
                39,
                "RHS (of type NO<int>) not assignable to LHS (of type NO<bool>) (non-variant type parameter 'X' would require bool = int)",
            )],
        ),
        (
            "method M(b: array<int>) { var y: array<bool> := b; }",
            &[(
                45,
                "RHS (of type array<int>) not assignable to LHS (of type array<bool>) (nonvariance for type parameter expects bool = int)",
            )],
            &[(
                45,
                "RHS (of type array<int>) not assignable to LHS (of type array<bool>) (non-variant type parameter 'arg' would require bool = int)",
            )],
        ),
        (
            "method M(b: int -> int) { var y: bool -> int := b; }",
            &[(
                45,
                "RHS (of type int -> int) not assignable to LHS (of type bool -> int) (contravariant type parameter 0 would require bool <: int)",
            )],
            &[(
                45,
                "RHS (of type int -> int) not assignable to LHS (of type bool -> int) (contravariant type parameter 'T0' would require int :> bool)",
            )],
        ),
        (
            "method M(b: bv8) { var y: int := b; }",
            &[(30, "RHS (of type bv8) not assignable to LHS (of type int)")],
            &[(30, "RHS (of type bv8) not assignable to LHS (of type int)")],
        ),
        (
            "method M(b: real) { var y: R := b; }",
            &[(29, "RHS (of type real) not assignable to LHS (of type R)")],
            &[(29, "RHS (of type real) not assignable to LHS (of type R)")],
        ),
        (
            "method M(b: Sub) { var y: bool := b; }",
            &[(31, "RHS (of type Sub) not assignable to LHS (of type bool)")],
            &[(31, "RHS (of type Sub) not assignable to LHS (of type bool)")],
        ),
        (
            "method M() { var y: bool := 3; }",
            &[(25, "RHS (of type int) not assignable to LHS (of type bool)")],
            &[(28, "integer literal used as if it had type bool")],
        ),
        (
            "method M() { var y: R := 3; }",
            &[(22, "RHS (of type int) not assignable to LHS (of type R)")],
            &[(25, "integer literal used as if it had type R")],
        ),
        (
            "method M() { var y: string := 'a'; }",
            &[(
                27,
                "RHS (of type char) not assignable to LHS (of type string)",
            )],
            &[(30, "character literal used as if it had type string")],
        ),
        (
            "method M() { var y: int := \"a\"; }",
            &[(
                24,
                "RHS (of type string) not assignable to LHS (of type int)",
            )],
            &[(27, "string literal \"a\" used as if it had type int")],
        ),
        (
            "method M(g: G<A>) { var y: int; y := new int[3]; }",
            &[(34, "type array<int> is not assignable to LHS (of type int)")],
            &[(
                34,
                "type array?<int> is not assignable to LHS (of type int)",
            )],
        ),
        (
            "method M() returns (r: int) { r := true; }",
            &[(32, "RHS (of type bool) not assignable to LHS (of type int)")],
            &[(35, "boolean literal used as if it had type int")],
        ),
        (
            "method M(b: B) returns (q: int, r: A) { return 1, b; }",
            &[(50, "Method return value mismatch (expected A, got B)")],
            &[(40, "RHS (of type B) not assignable to LHS (of type A)")],
        ),
        (
            "function F(b: int): bool { b }",
            &[(9, "Function body type mismatch (expected bool, got int)")],
            &[(9, "Function body type mismatch (expected bool, got int)")],
        ),
        (
            "const z: int := true",
            &[(
                6,
                "type for constant 'z' is 'int', but its initialization value type is 'bool'",
            )],
            &[(16, "boolean literal used as if it had type int")],
        ),
        (
            "class CC { const z: int := true }",
            &[(
                17,
                "type for constant 'z' is 'int', but its initialization value type is 'bool'",
            )],
            &[(27, "boolean literal used as if it had type int")],
        ),
        (
            "class CC { var f: int method M(b: bool) { this.f := b; } }",
            &[(49, "RHS (of type bool) not assignable to LHS (of type int)")],
            &[(49, "RHS (of type bool) not assignable to LHS (of type int)")],
        ),
        (
            "method N(a: int, c: bool) {} method M(b: B) { N(1, 2); }",
            &[(
                51,
                "incorrect argument type at index 1 for method in-parameter 'c' (expected bool, found int)",
            )],
            &[(51, "integer literal used as if it had type bool")],
        ),
        (
            "method N(a: seq<int>) {} method M(b: seq<bool>) { N(b); }",
            &[(
                52,
                "incorrect argument type for method in-parameter 'a' (expected seq<int>, found seq<bool>) (covariant type parameter would require bool <: int)",
            )],
            &[(
                52,
                "incorrect argument type for method in-parameter 'a' (expected seq<int>, found seq<bool>) (covariant type parameter 'T' would require int :> bool)",
            )],
        ),
        (
            "function N(a: int): int { 0 } method M(b: B) { var x := N(true); }",
            &[(
                58,
                "incorrect argument type for function parameter 'a' (expected int, found bool)",
            )],
            &[(58, "boolean literal used as if it had type int")],
        ),
        (
            "predicate N(a: A) { true } method M(b: B) { var x := N(b); }",
            &[(
                55,
                "incorrect argument type for predicate parameter 'a' (expected A, found B)",
            )],
            &[(
                55,
                "incorrect argument type for predicate parameter 'a' (expected A, found B)",
            )],
        ),
        (
            "datatype DD = DD(a: A) method M(b: B) { var x := DD(b); }",
            &[(
                52,
                "incorrect argument type for datatype constructor parameter 'a' (expected A, found B)",
            )],
            &[(
                52,
                "incorrect argument type for datatype constructor parameter 'a' (expected A, found B)",
            )],
        ),
        (
            "datatype DD = DD(int) method M(b: B) { var x := DD(true); }",
            &[(
                51,
                "incorrect argument type for datatype constructor parameter (expected int, found bool)",
            )],
            &[(51, "boolean literal used as if it had type int")],
        ),
        (
            "class CC { constructor Q(a: int) {} } method M(b: B) { var x := new CC.Q(true); }",
            &[(
                73,
                "incorrect argument type for constructor parameter 'a' (expected int, found bool)",
            )],
            &[(73, "boolean literal used as if it had type int")],
        ),
        (
            "class CC { function N(a: int): int { a } } method M(c: CC) { var x := c.N(true); }",
            &[(
                74,
                "incorrect argument type for function parameter 'a' (expected int, found bool)",
            )],
            &[(74, "boolean literal used as if it had type int")],
        ),
        (
            "method N() returns (a: int, b: int) method M() { var x: int, y: bool := N(); }",
            &[(
                73,
                "incorrect return type at index 1 for method out-parameter 'b' (expected int, got bool)",
            )],
            &[(
                73,
                "incorrect return type at index 1 for method out-parameter 'b' (expected int, got bool)",
            )],
        ),
        (
            "method M(f: int -> int) { var x := f(true); }",
            &[(
                37,
                "incorrect argument type for function application parameter (expected int, found bool)",
            )],
            &[(37, "boolean literal used as if it had type int")],
        ),
        (
            "method M(a: array<int>) { a[0] := true; }",
            &[(31, "RHS (of type bool) not assignable to LHS (of type int)")],
            &[(34, "boolean literal used as if it had type int")],
        ),
        (
            "method M(i: int) { var x := i; x := true; }",
            &[(33, "RHS (of type bool) not assignable to LHS (of type int)")],
            &[(36, "boolean literal used as if it had type int")],
        ),
        (
            "method M(s: seq<int>) { var x := s; x := [true]; }",
            &[(
                38,
                "RHS (of type seq<bool>) not assignable to LHS (of type seq<int>) (covariant type parameter would require bool <: int)",
            )],
            &[(42, "boolean literal used as if it had type int")],
        ),
        (
            "method M(i: int) { var x:=i; x:=true; }",
            &[(30, "RHS (of type bool) not assignable to LHS (of type int)")],
            &[(32, "boolean literal used as if it had type int")],
        ),
        (
            "method M(t: T) { var x := t; x := 3; }",
            &[(31, "RHS (of type int) not assignable to LHS (of type T)")],
            &[(34, "integer literal used as if it had type T?")],
        ),
        (
            "method M(t: T, a: A) { var x := a; var y: V := x; }",
            &[(44, "RHS (of type A) not assignable to LHS (of type V)")],
            &[(44, "RHS (of type A?) not assignable to LHS (of type V)")],
        ),
    ]);
}

#[test]
fn numbers_and_nulls() {
    check(&[
        (
            "method M(s: seq<T>) { var y := s[0] as A; }",
            &[(
                36,
                "type cast to reference type 'A' must be from an expression assignable to it (got 'T')",
            )],
            &[],
        ),
        (
            "method M(s: seq<T>) { assert s[0] is A; }",
            &[(
                34,
                "type test for type 'A' must be from an expression assignable to it (got 'T')",
            )],
            &[],
        ),
        (
            "method M(a: A, b: B) { var y := [a]; y := [b]; assert y[0] is A; }",
            &[(
                59,
                "type test for type 'A' must be from an expression assignable to it (got 'object')",
            )],
            &[],
        ),
        (
            "method M(m: map<int,T>) { var y := m[0] as A; }",
            &[(
                40,
                "type cast to reference type 'A' must be from an expression assignable to it (got 'T')",
            )],
            &[],
        ),
        (
            "method M(a: A, b: B) { var x := a; x := b; var y := x as T; }",
            &[(
                54,
                "type cast to reference type 'T' must be from an expression assignable to it (got 'object')",
            )],
            &[],
        ),
        (
            "method M(t: T) { var x := t; var y := x as A; }",
            &[(
                40,
                "type cast to reference type 'A' must be from an expression assignable to it (got 'T')",
            )],
            &[],
        ),
        (
            "method M(t: T) { var x := t; var y := x is A; }",
            &[(
                40,
                "type test for type 'A' must be from an expression assignable to it (got 'T')",
            )],
            &[],
        ),
        (
            "method M() { var y: A := new B(); }",
            &[(22, "type B is not assignable to LHS (of type A)")],
            &[(22, "type B is not assignable to LHS (of type A)")],
        ),
        (
            "method M(a: A, b: B) { var z := {}; z := {a}; z := {b}; }",
            &[],
            &[],
        ),
        (
            "method M() { var x := 1.0; x := x + 2.0; var y: R := x; }",
            &[],
            &[],
        ),
        (
            "method M(r: R) { var x := if true then 1.0 else r; }",
            &[],
            &[],
        ),
        (
            "method M(r: R) { var x := [1.0, r]; var y := [r, 1.0]; }",
            &[],
            &[],
        ),
        (
            "method M(r: R) { for i := 0 to 3.0 { } }",
            &[(
                31,
                "upper bound (of type real) not assignable to index variable (of type int)",
            )],
            &[(
                31,
                "upper bound (of type real) not assignable to index variable (of type int)",
            )],
        ),
        (
            "method M() { var x: int := 1.0; }",
            &[(24, "RHS (of type real) not assignable to LHS (of type int)")],
            &[(27, "decimal literal used as if it had type int")],
        ),
        (
            "function H(x: real): real { x } method M() { var x := 1.0; var y := H(x); var z: R := x; }",
            &[(83, "RHS (of type real) not assignable to LHS (of type R)")],
            &[(83, "RHS (of type real) not assignable to LHS (of type R)")],
        ),
        (
            "const c := 1.0 const d: R := c",
            &[(
                21,
                "type for constant 'd' is 'R', but its initialization value type is 'real'",
            )],
            &[(21, "RHS (of type real) not assignable to LHS (of type R)")],
        ),
    ]);
}

#[test]
fn underspecified_types() {
    check(&[
        (
            "method M() { var y := None; } datatype W<X> = None",
            &[(17, "the type of this variable is underspecified")],
            &[(17, "the type ('W<?0>') of this variable is underspecified")],
        ),
        (
            "method M() { var y := N; assert y == y; }",
            &[(17, "the type of this variable is underspecified")],
            &[(17, "the type ('O<?0>') of this variable is underspecified")],
        ),
        (
            "method M() { var y := N; assert y == N; }",
            &[(17, "the type of this variable is underspecified")],
            &[(17, "the type ('O<?0>') of this variable is underspecified")],
        ),
        (
            "method M() { var y := N; print y; }",
            &[(17, "the type of this variable is underspecified")],
            &[(17, "the type ('O<?0>') of this variable is underspecified")],
        ),
        (
            "method M() { var y := []; assert |y| == 0; }",
            &[(17, "the type of this variable is underspecified")],
            &[(
                17,
                "the type ('seq<?0>') of this variable is underspecified",
            )],
        ),
        (
            "method M() { var y := map[]; }",
            &[(17, "the type of this variable is underspecified")],
            &[(
                17,
                "the type ('map<?0, ?1>') of this variable is underspecified",
            )],
        ),
        (
            "method M() { ghost var y; }",
            &[(23, "the type of this local variable is underspecified")],
            &[(23, "the type of this local variable is underspecified")],
        ),
        (
            "method M() { var y := *; }",
            &[(17, "the type of this variable is underspecified")],
            &[(17, "the type of this variable is underspecified")],
        ),
    ]);
}

#[test]
fn ordinal_is_not_an_integer_type() {
    check(&[
        (
            "const c2: int := 3 const c3: ORDINAL := c2",
            &[(
                25,
                "type for constant 'c3' is 'ORDINAL', but its initialization value type is 'int'",
            )],
            &[(
                25,
                "RHS (of type int) not assignable to LHS (of type ORDINAL)",
            )],
        ),
        (
            "method M(i: int) { var o: ORDINAL := i; }",
            &[(
                34,
                "RHS (of type int) not assignable to LHS (of type ORDINAL)",
            )],
            &[(
                34,
                "RHS (of type int) not assignable to LHS (of type ORDINAL)",
            )],
        ),
        (
            "method M(o: ORDINAL) { var i: int := o; }",
            &[(
                34,
                "RHS (of type ORDINAL) not assignable to LHS (of type int)",
            )],
            &[(
                34,
                "RHS (of type ORDINAL) not assignable to LHS (of type int)",
            )],
        ),
        (
            "function F(o: ORDINAL): int { 3 } method M(i: int) { var z := F(i); }",
            &[(
                64,
                "incorrect argument type for function parameter 'o' (expected ORDINAL, found int)",
            )],
            &[(
                64,
                "incorrect argument type for function parameter 'o' (expected ORDINAL, found int)",
            )],
        ),
        (
            "const c2 := 3 const c3: real := c2",
            &[(
                20,
                "type for constant 'c3' is 'real', but its initialization value type is 'int'",
            )],
            &[(20, "RHS (of type int) not assignable to LHS (of type real)")],
        ),
    ]);
}

#[test]
fn type_arguments_of_compared_classes() {
    check(&[
        (
            "method M(a: G<int>, b: G<nat>) { assert a == b; }",
            &[(
                42,
                "arguments must have comparable types (got G<int> and G<nat>)",
            )],
            &[],
        ),
        (
            "method M(a: G<int>, b: G<Sub>) { assert a == b; }",
            &[(
                42,
                "arguments must have comparable types (got G<int> and G<Sub>)",
            )],
            &[],
        ),
        (
            "method M(a: G<A>, b: G<B>) { assert a == b; }",
            &[(
                38,
                "arguments must have comparable types (got G<A> and G<B>)",
            )],
            &[(
                38,
                "arguments must have comparable types (got G<A> and G<B>)",
            )],
        ),
        (
            "method M(a: G<A>, b: G<A?>) { assert a == b; }",
            &[(
                39,
                "arguments must have comparable types (got G<A> and G<A?>)",
            )],
            &[],
        ),
        (
            "method M<X>(a: G<X>, b: G<int>) { assert a == b; }",
            &[],
            &[(
                43,
                "arguments must have comparable types (got G<X> and G<int>)",
            )],
        ),
        (
            "method M<X,Y>(a: G<X>, b: G<Y>) { assert a == b; }",
            &[],
            &[(
                43,
                "arguments must have comparable types (got G<X> and G<Y>)",
            )],
        ),
        (
            "method M(a: G<int>, b: G<I>) { assert a == b; }",
            &[(
                40,
                "arguments must have comparable types (got G<int> and G<I>)",
            )],
            &[(
                40,
                "arguments must have comparable types (got G<int> and G<I>)",
            )],
        ),
        (
            "method M(a: array<int>, b: array<bool>) { assert a == b; }",
            &[(
                51,
                "arguments must have comparable types (got array<int> and array<bool>)",
            )],
            &[(
                51,
                "arguments must have comparable types (got array<int> and array<bool>)",
            )],
        ),
        (
            "method M(a: array<A>, b: array<T>) { assert a == b; }",
            &[(
                46,
                "arguments must have comparable types (got array<A> and array<T>)",
            )],
            &[(
                46,
                "arguments must have comparable types (got array<A> and array<T>)",
            )],
        ),
        (
            "method M(o: object?) { var x := o; var y: V? := x; }",
            &[(
                45,
                "RHS (of type object?) not assignable to LHS (of type V?)",
            )],
            &[(
                45,
                "RHS (of type object?) not assignable to LHS (of type V?)",
            )],
        ),
        (
            "method M(o: object) { var x := o; var y: V := x; }",
            &[(43, "RHS (of type object) not assignable to LHS (of type V)")],
            &[(
                43,
                "RHS (of type object?) not assignable to LHS (of type V)",
            )],
        ),
        (
            "method M(o: object?, a: A) { var x := o; x := a; var y: A? := x; }",
            &[(
                59,
                "RHS (of type object?) not assignable to LHS (of type A?)",
            )],
            &[(
                59,
                "RHS (of type object?) not assignable to LHS (of type A?)",
            )],
        ),
        (
            "method M(o: object?) { var n; n := o; var y: A? := n; }",
            &[(
                48,
                "RHS (of type object?) not assignable to LHS (of type A?)",
            )],
            &[(
                48,
                "RHS (of type object?) not assignable to LHS (of type A?)",
            )],
        ),
    ]);
}
