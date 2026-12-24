//! Regression tests for programs that bayleaf proved and Dafny rejects. Each test names its
//! finding. Expected results come from Dafny 4.11.0.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn verify_src(src: &str) -> (ExitValue, String) {
    let opts = parse_cli_args(vec!["verify", "--no-cache", "--stdin"]).expect("parse opts");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, Some(src.to_owned()), &mut out);
    (exit, String::from_utf8_lossy(&out).into_owned())
}

/// The sorted `line,column` positions that follow `marker` in the lines of `out`.
fn positions(out: &str, marker: &str) -> Vec<(u32, u32)> {
    let mut found: Vec<(u32, u32)> = out
        .lines()
        .filter_map(|line| {
            let (head, _) = line.split_once(marker)?;
            let (_, pos) = head.rsplit_once('(')?;
            let (l, c) = pos.split_once(',')?;
            Some((l.parse().ok()?, c.parse().ok()?))
        })
        .collect();
    found.sort_unstable();
    found
}

/// Checks that Dafny's verification errors for `src`, and no others, are reported.
fn assert_errors(src: &str, expected: &[(u32, u32)]) -> String {
    let (exit, out) = verify_src(src);
    assert_eq!(positions(&out, "): Error"), expected, "{out}");
    let expected_exit = if expected.is_empty() {
        ExitValue::Success
    } else {
        ExitValue::VerificationError
    };
    assert_eq!(exit, expected_exit, "{out}");
    out
}

#[test]
fn par_49_decreases_to_has_the_larger_value_on_the_left() {
    assert_errors(
        r"method D() { assert 1 decreases to 2; }
method E() { assert 2 decreases to 1; }
method F() { assert 2 nonincreases to 2; assert 1 nonincreases to 2; }
method G(a: int, b: int) requires a decreases to b ensures a > b { }
method H(a: int, b: int) requires a nonincreases to b ensures a >= b { }
method I(a: int, b: int) requires a decreases to b { assert a < b; }
method L() { assert -1 decreases to -2; }
method L2() { assert 0 decreases to -1; }
method L3(a: nat, b: nat) requires a > b { assert a decreases to b; assert a nonincreases to b; }
",
        &[(1, 13), (3, 41), (6, 53)],
    );
}

#[test]
fn par_49_decreases_to_uses_the_order_of_each_type_without_a_bound() {
    assert_errors(
        r"lemma I(a: int, b: int) { assert (a decreases to b) <==> a > b; }
lemma I2(a: int, b: int) { assert (a nonincreases to b) <==> a >= b; }
lemma R(a: real, b: real) { assert (a decreases to b) <==> b <= a - 1.0; }
lemma R0(a: real, b: real) { assert (a decreases to b) <==> b <= a - 1.0 && 0.0 <= a; }
lemma R2(a: real, b: real) { assert (a nonincreases to b) <==> b <= a - 1.0 || a == b; }
lemma C(a: char, b: char) { assert (a decreases to b) <==> a > b; }
lemma V(a: bv8, b: bv8) { assert (a decreases to b) <==> a > b; }
newtype N = int
lemma NT(a: N, b: N) { assert (a decreases to b) <==> a > b; }
lemma M(a: nat, b: int) { assert (a decreases to b) <==> a > b; }
lemma M2(a: int, b: nat) { assert (a decreases to b) <==> a > b; }
lemma B(a: bool, b: bool) { assert (a decreases to b) <==> (a && !b); }
lemma St(a: set<int>, b: set<int>) { assert (a decreases to b) <==> a > b; }
lemma Mp(a: map<int, int>, b: map<int, int>) { assert (a decreases to b) <==> a.Keys > b.Keys; }
lemma Q(a: seq<int>, b: seq<int>) { assert (a decreases to b) <==> |a| > |b|; }
datatype T = A | B(t: T)
lemma D(t: T) { assert (T.B(t) decreases to t); }
lemma O(a: ORDINAL, b: ORDINAL) { assert (a decreases to b) <==> b < a; }
lemma Ob(a: object?, b: object?) { assert (a decreases to b) <==> (a != null && b == null); }
",
        &[(4, 29), (5, 29), (15, 36)],
    );
}

#[test]
fn par_49_datatype_induction_still_works() {
    assert_errors(
        r"datatype T = A | B(l: T, r: T)
function Size(t: T): nat { match t case A => 1 case B(l, r) => Size(l) + Size(r) }
lemma Pos(t: T) ensures Size(t) > 0 {}
lemma Both(t: T, n: nat) ensures Size(t) + n > n {}
",
        &[],
    );
}

#[test]
fn par_49_decreases_to_compares_component_lists() {
    assert_errors(
        r"datatype Color = Red | Green
method A(x: int, y: int) { assert (x, y decreases to x, y - 1); assert (x, y decreases to x - 1, y + 7); assert (x, y nonincreases to x, y); }
method B(x: int, y: int) { assert (x, y - 1 decreases to x, y); }
method C(x: int, y: int) { assert (x, y nonincreases to x, y + 1); }
method D() { assert (nonincreases to); assert (decreases to 2); assert (3, 4 decreases to 3, 4, 5); assert (3 nonincreases to 3, 4); }
method E() { assert (2 decreases to); }
method F() { assert (decreases to); }
method G() { assert (3, 4 nonincreases to 3); }
method H(x: int, b: bool) { assert (x, 1 decreases to x - 1, b); assert (true, 1 decreases to false, 9); }
method I(x: int, b: bool) { assert (x, 1 decreases to x, b); }
method J(s: set<int>, x: int) requires x in s { var t := s - {x}; assert (s, s decreases to s, t); }
method K(x: int) { assert (1, 2) nonincreases to (1, 2); }
method L(x: int) { assert (1, 2) decreases to (1, 1); }
method M(x: int) { assert (x, 1 nonincreases to x, true); }
",
        &[(3, 27), (4, 27), (6, 13), (7, 13), (10, 28), (13, 19)],
    );
}

#[test]
fn par_58_by_method_body_must_return_the_value_of_the_function() {
    let out = assert_errors(
        r"function F(): int { 1 } by method { return 2; }
function H2(x: nat): (r: int) { x } by method { return x + 1; }
function Ok(x: nat): (r: int) ensures r >= 0 { x } by method { r := x; }
function Rec(n: nat): nat { if n == 0 then 0 else 1 + Rec(n - 1) } by method { var i := 0; while i < n { i := i + 1; } return i; }
function RecOk(n: nat): nat { if n == 0 then 0 else 1 + RecOk(n - 1) }
  by method { var i, a := 0, 0; while i < n invariant i <= n && a == RecOk(i) { i, a := i + 1, a + 1; } return a; }
class C { var v: int function G(): int reads this { v } by method { return v; } function B(): int reads this { v } by method { return v + 1; }
  static function S<T>(x: T, y: T): T { x } by method { return y; } }
function Gen<T>(x: T): T { x } by method { return x; }
opaque function Op(x: int): int { x + 1 } by method { return x + 1; }
opaque function Op2(x: int): int { x + 1 } by method { reveal Op2(); return x + 1; }
function Seq(n: nat): seq<int> { seq(n, i => i) } by method { var s := []; return s; }
predicate P(x: int) { x > 0 } by method { if x > 0 { return true; } return true; }
function Req(x: int): int requires x > 0 { x } by method { assert x > 0; if x == 3 { return 4; } return x; }
function Mult(x: int): int ensures Mult(x) > 0 { 1 } by method { return 1; }
datatype D = D(a: int) { function M(): int { a } by method { return a; } function W(): int { a } by method { return 0; } }
",
        &[
            (1, 36),
            (2, 48),
            (4, 119),
            (7, 127),
            (8, 56),
            (10, 54),
            (12, 75),
            (13, 68),
            (14, 85),
            (16, 109),
        ],
    );
    assert_eq!(
        positions(&out, "): Related"),
        [
            (1, 24),
            (2, 36),
            (4, 67),
            (7, 115),
            (8, 44),
            (10, 42),
            (12, 50),
            (13, 30),
            (14, 47),
            (16, 97)
        ],
        "{out}"
    );
}

#[test]
fn par_58_by_method_has_only_the_postcondition_of_dafny() {
    let out = assert_errors(
        r"function Q(x: int): (r: int) ensures r == 1 { 1 } by method { return 2; }
function Q1(x: int): (r: int) ensures r == 1 { 1 }
  /* c */ by /* d */ method { if x == 1 { return 1; } return 3; }
function Q2(x: int): int ensures Q2(x) >= 0 { if x > 0 then x else 0 } by method { if x > 0 { return x; } return 0; }
function Q3(x: int): (r: nat) requires x >= 0 { x } by method { return x + 1; }
function Q4(x: int): (r: nat) requires x >= 0 { x } by method { r := x; }
function Q5(x: int): (r: seq<int>) ensures |r| == 2 { [x, x] } by method { var s := [x]; r := s + [x]; }
function Q6(x: int): set<int> { {x, 1} } by method { return {1, x}; }
function Q7(x: int): map<int, int> { map[x := 1] } by method { var m := map[]; m := m[x := 1]; return m; }
trait Tr { function T1(): int { 5 } by method { return 5; } }
class K extends Tr { var a: array<int> constructor() { a := new int[3]; }
  function Sum(n: nat): int requires n <= a.Length reads this, a { if n == 0 then 0 else Sum(n - 1) + a[n - 1] }
  by method { var i := 0; var s := 0; while i < n invariant 0 <= i <= n && s == Sum(i) { s := s + a[i]; i := i + 1; } return s; } }
datatype Lst<T> = Nil | Cons(h: T, t: Lst<T>) {
  function Len(): nat { match this case Nil => 0 case Cons(_, t) => 1 + t.Len() }
  by method { var c := this; var n := 0; while c.Cons? invariant n + c.Len() == Len() decreases c { n := n + 1; c := c.t; } return n; } }
function {:fuel 2} Fact(n: nat): nat { if n == 0 then 1 else n * Fact(n - 1) } by method { var i, a := 0, 1; while i < n invariant i <= n && a == Fact(i) { i := i + 1; a := a * i; } return a; }
newtype B = x: int | 0 <= x < 256 { function NN(): int { this as int } by method { return this as int; } function NB(): int { this as int } by method { return 0; } }
predicate PQ<T(==)>(s: seq<T>, y: T) { y in s } by method { for i := 0 to |s| invariant y !in s[..i] { if s[i] == y { return true; } } return false; }
",
        &[(1, 62), (3, 54), (5, 64), (18, 152)],
    );
    assert_eq!(
        positions(&out, "): Related"),
        [(1, 50), (3, 10), (5, 52), (18, 140)],
        "{out}"
    );
}
