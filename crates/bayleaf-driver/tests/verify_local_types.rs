//! The types that local variables get from their first values. The expected errors are those of
//! Dafny 4.11.0.

use bayleaf_core::parse_cli_args;
use bayleaf_driver::run_with_options;

/// A program, and the line and column of each error.
type Case = (&'static str, &'static [(usize, usize)]);

/// A bound variable without a declared type has the base type, unless a use needs the subset type.
const BOUND_VARIABLES: &[Case] = &[
    (
        "method M(s: set<nat>) requires s != {} { var y :| y in s; var z := y; z := *; assert z >= 0; }",
        &[(1, 78)],
    ),
    (
        "method M(s: set<nat>) { if y :| y in s { var z := y; z := *; assert z >= 0; } }",
        &[(1, 61)],
    ),
    (
        "method H() returns (r: int) { r := -5; }
method M(m: map<nat, bool>, n: nat) requires m.Keys != {} { var k :| k in m; var z := k; var i := 0; while i < n { z := *; i := i + 1; } assert z >= 0; }",
        &[(2, 137)],
    ),
    (
        "type E = x: int | x % 2 == 0
method M(s: set<E>) { if y :| y in s { var z := y; z := *; assert z % 2 == 0; } }",
        &[(2, 59)],
    ),
    (
        "method M(s: set<nat>) { forall y | y in s ensures y >= 0 { var z := y; z := *; assert z >= 0; } }",
        &[(1, 79)],
    ),
    (
        "method R() returns (x: int) { x := -1; }
method M(s: set<nat>) { if y :| y in s { var z := y; z := R(); } }",
        &[],
    ),
    (
        "method M(s: set<nat>) { for i := 0 to 3 { if y :| y in s { var z, w := y, i; z := z - 1; w := w - 1; } } }",
        &[],
    ),
    (
        "method M(m: map<nat, nat>) { if y :| y in m { var z := m[y]; z := *; assert z >= 0; var w := y; w := *; assert w >= 0; } }",
        &[(1, 104)],
    ),
    (
        "method M(s: iset<nat>, t: multiset<nat>) { if y :| y in s { var z := y; z := -1; } if y :| y in t { var z := y; z := -1; } }",
        &[],
    ),
    (
        "method M(s: set<nat>) { if y :| y in s && y > 3 { var z := y; z := -1; } if y :| y > 3 && y in s { var z := y; z := -1; } if y :| 3 < y < 9 && y in s { var z := y; z := -1; } }",
        &[],
    ),
    (
        "method M(s: set<nat>) { if y :| y in s && y < 8 { var z := y; z := *; assert z >= 0; } }",
        &[(1, 70)],
    ),
    (
        "method M(s: set<nat>) { forall y | y in s ensures y >= 0 { var z := y; z := -1; } }",
        &[],
    ),
    (
        "method M(s: set<nat>) { calc { 1; { if y :| y in s { var z := y; z := *; assert z >= 0; } } 1; } }",
        &[(1, 73)],
    ),
    (
        r#"method Main() { var s: set<nat> := {4}; var y :| y in s; var z := y; z := z - 10; print z, "\n"; }"#,
        &[],
    ),
    (
        "method M(s: set<nat>) requires s != {} { ghost var y :| y in s; ghost var z := y; z := *; assert z >= 0; }",
        &[(1, 90)],
    ),
    (
        "method M(s: set<nat>) { if y :| y in s { var z := y; z := -1; assert z < 0; } }",
        &[],
    ),
    (
        "method M(s: set<nat>) requires s != {} { var y :| y in s; var z := y; z := -1; assert z < 0; }",
        &[],
    ),
    (
        "method M(s: seq<nat>) { forall y | y in s ensures y >= 0 { } if case y :| y in s => var z := y; z := -1; case true => }",
        &[],
    ),
    (
        "method M(m: map<nat, nat>) { if y :| y in m { var z := m[y]; z := -1; } }",
        &[(1, 66)],
    ),
    (
        "method M(s: set<nat>) requires s != {} { var y :| y in s; var z := y; var w := z; w := -1; }",
        &[],
    ),
    (
        "class C {} trait T {} class D extends T {}
method M(s: set<C>) requires s != {} { var y :| y in s; var z := y; z := null; }",
        &[],
    ),
    (
        "method M(s: set<nat>) { ghost var b := forall y :: y in s ==> (var z := y; z >= 0); assert b; assert forall y | y in s :: y >= 0; }",
        &[],
    ),
    (
        "method M(s: seq<nat>) requires s != [] { var y :| 0 <= y < |s|; var z := s[y]; z := -1; }",
        &[(1, 84)],
    ),
    (
        "method P(n: nat) returns (r: nat) { r := n; } method M(s: set<nat>) requires s != {} { var y :| y in s; var z := P(y); z := -1; }",
        &[(1, 124)],
    ),
    (
        "function F(n: nat): nat { n } method M(s: set<nat>) requires s != {} { var y :| y in s && F(y) == y; var z := y; z := -1; }",
        &[(1, 118)],
    ),
    (
        "method M(n: nat) { var y :| y == n; var z := y; z := -1; }",
        &[],
    ),
    ("method M(n: nat) { var y :| y == n; y := -1; }", &[]),
    (
        "datatype O = N | S(v: nat)
method M(o: O) { match o { case N => case S(v) => var z := v; z := -1; } }",
        &[(2, 67)],
    ),
    (
        "type E = x: int | x % 2 == 0
method M(e: E) { var z := e; z := 1; }",
        &[(2, 34)],
    ),
    (
        "method M(s: set<nat>) requires s != {} { var y :| y in s; var z := if y > 3 then y else y; z := -1; }",
        &[],
    ),
    (
        "method M(s: set<nat>, n: nat) requires s != {} { var y :| y in s; var z := if y > 3 then y else n; z := -1; }",
        &[],
    ),
    (
        "method M(s: set<nat>) requires s != {} { var y :| y in s; var n: nat := y; var z := y; z := -1; }",
        &[(1, 92)],
    ),
    (
        "function F(n: nat): nat { n } method M(s: set<nat>) requires s != {} { var y :| y in s; var k := F(y); var z := y; z := -1; }",
        &[(1, 120)],
    ),
    (
        "function F(n: nat): nat { n } method M(s: set<nat>) { forall y | y in s ensures F(y) >= 0 { var z := y; z := -1; } }",
        &[(1, 109)],
    ),
    (
        "function F(n: nat): nat { n } method M(s: set<nat>) { forall y | y in s ensures F(y) >= 0 { } if y :| y in s { var z := y; z := -1; } }",
        &[],
    ),
    (
        "function F(n: nat): nat { n } method M(s: set<nat>) requires s != {} { var y :| y in s; var z := y; z := -1; var k := F(y); }",
        &[(1, 105)],
    ),
    (
        "function F(n: nat): nat { n } method M(s: set<nat>) requires s != {} { var y :| y in s; var z := y; z := -1; var k := F(y + 1); }",
        &[],
    ),
    (
        "method M(s: set<nat>, a: array<int>) requires s != {} { var y :| y in s; var z := y; if y < a.Length { var q := a[y]; } var x: int := y; z := -1; }",
        &[],
    ),
    (
        "type E = x: int | x % 2 == 0
function F(n: E): int { n } method M(s: set<E>) requires s != {} { var y :| y in s && F(y) == y; var z := y; z := 1; }",
        &[(2, 114)],
    ),
];

/// The verifier compares the constraints in the type arguments of a datatype. The arguments of a
/// class or an array must be equal.
const INVARIANT_ARGUMENTS: &[Case] = &[
    (
        "datatype O<T> = N | S(v: T)
class K { var f: O<nat> constructor() { f := N; } }
method M(k: K, i: O<int>) requires i.N? { var c := k.f; c := i; var a := [k.f]; a := [i]; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
method M(o: O<nat>, i: O<int>) requires i.N? || i.v >= 0 { var c := o; c := i; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
method M(o: O<nat>, i: O<int>) requires i.N? || i.v >= 0 { var c := i; c := o; var d: O<nat> := i; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
method M(o: O<nat>, i: O<int>) requires i.N? || i.v >= 0 { var c := [o]; c := [i]; var d := (o, 1); d := (i, 1); }",
        &[],
    ),
    (
        "class C {} datatype O<T> = N | S(v: T)
method M(o: O<C>, q: O<C?>) requires q.S? && q.v != null { var c := o; c := q; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
datatype V<+T> = VN | VS(v: T)
trait T {} class C extends T {}
method M(o: O<nat>, i: O<int>) requires i.N? { var c := i; c := o; c := S(-1); }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
datatype V<+T> = VN | VS(v: T)
trait T {} class C extends T {}
method M(o: O<nat>, i: O<int>) requires i.N? { var c := o; c := i; c := S(-1); }",
        &[(4, 74)],
    ),
    (
        "datatype O<T> = N | S(v: T)
datatype V<+T> = VN | VS(v: T)
trait T {} class C extends T {}
method M(o: O<nat>, i: O<bool>) { var c := o; c := i; }",
        &[(4, 48)],
    ),
    (
        "datatype O<T> = N | S(v: T)
datatype V<+T> = VN | VS(v: T)
trait T {} class C extends T {}
method M(o: O<T>, i: O<C>) { var c := o; c := i; }",
        &[(4, 43)],
    ),
    (
        "datatype O<T> = N | S(v: T)
datatype V<+T> = VN | VS(v: T)
trait T {} class C extends T {}
method M(o: O<C>, i: O<T>) { var c := o; c := i; }",
        &[(4, 43)],
    ),
    (
        "datatype O<T> = N | S(v: T)
datatype V<+T> = VN | VS(v: T)
trait T {} class C extends T {}
method M(o: O<O<nat>>, i: O<O<int>>) requires i.N? { var c := o; c := i; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
datatype V<+T> = VN | VS(v: T)
trait T {} class C extends T {}
method M(o: V<O<nat>>, i: V<O<int>>) requires i.VN? { var c := o; c := i; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
datatype V<+T> = VN | VS(v: T)
trait T {} class C extends T {}
method M(o: O<nat>, i: O<int>) { var c := o; c := i; }",
        &[(4, 50)],
    ),
    (
        "datatype O<T> = N | S(v: T)
datatype V<+T> = VN | VS(v: T)
trait T {} class C extends T {}
method M(o: O<nat>, i: O<int>, b: bool) requires i.N? { var c := if b then o else i; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
class K<T> {} class C {}
method M(o: array<nat>, i: array<int>) { var c := o; c := i; }",
        &[(3, 55)],
    ),
    (
        "datatype O<T> = N | S(v: T)
class K<T> {} class C {}
method M(o: K<nat>, i: K<int>) { var c := o; c := i; }",
        &[(3, 47)],
    ),
    (
        "datatype O<T> = N | S(v: T)
class K<T> {} class C {}
method M(o: K<C>, i: K<C?>) { var c := o; c := i; }",
        &[(3, 44)],
    ),
    (
        "datatype O<T> = N | S(v: T)
class K<T> {} class C {}
method M(o: array<C>, i: array<C?>) { var c := o; c := i; }",
        &[(3, 52)],
    ),
    (
        "datatype O<T> = N | S(v: T)
class K<T> {} class C {}
method M(o: O<seq<nat>>, i: O<seq<int>>) requires i.N? { var c := o; c := i; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
class K<T> {} class C {}
method M(o: O<int -> nat>, i: O<int -> int>) requires i.N? { var c := o; c := i; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
class K<T> {} class C {}
method M(o: O<int -> int>, i: O<int --> int>) requires i.N? { var c := o; c := i; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
class K<T> {} class C {}
method M(o: O<array<nat>>, i: O<array<int>>) requires i.N? { var c := o; c := i; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
class K<T> {} class C {}
method M(o: O<C>, i: O<C?>) requires i.N? { var c := i; c := o; }",
        &[],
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
fn a_bound_variable_gives_its_base_type() {
    check(BOUND_VARIABLES);
}

#[test]
fn constraints_in_invariant_arguments_are_proof_obligations() {
    check(INVARIANT_ARGUMENTS);
}
