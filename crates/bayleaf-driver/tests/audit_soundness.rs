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
