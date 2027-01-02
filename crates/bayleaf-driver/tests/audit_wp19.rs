//! Regression tests for the loop findings of the bug audit (WP-19, RC-47). Each test names its
//! finding. Expected results come from Dafny 4.11.0.

use bayleaf_core::parse_cli_args;
use bayleaf_driver::run_with_options;

const NOT_PROVED: &str = "cannot prove termination; try supplying a decreases clause for the loop";
const NOT_SMALLER: &str = "decreases expression could not be proved to decrease";
const NOT_BOUNDED: &str =
    "decreases expression must be bounded below by 0 at end of loop iteration";
const ASSERTION: &str = "assertion could not be proved";

/// The errors as `(line, column, text)` in order, and the summary line.
fn verify(src: &str) -> (Vec<(u32, u32, String)>, String) {
    let opts = parse_cli_args(["verify", "--no-cache", "--allow-warnings", "--stdin"])
        .expect("parse opts");
    let mut out = Vec::new();
    run_with_options(&opts, Some(src.to_owned()), &mut out);
    let out = String::from_utf8_lossy(&out).into_owned();
    let mut errors: Vec<(u32, u32, String)> = out
        .lines()
        .filter_map(|line| {
            let (place, text) = line.split_once("): Error: ")?;
            let (line, column) = place.rsplit_once('(')?.1.split_once(',')?;
            Some((line.parse().ok()?, column.parse().ok()?, text.to_owned()))
        })
        .collect();
    errors.sort();
    let summary = out
        .lines()
        .find(|line| line.contains("finished with"))
        .unwrap_or(&out)
        .to_owned();
    (errors, summary)
}

fn check(src: &str, expected: &[(u32, u32, &str)], summary: &str) {
    let (errors, actual_summary) = verify(src);
    let errors: Vec<(u32, u32, &str)> = errors
        .iter()
        .map(|(line, column, text)| (*line, *column, text.as_str()))
        .collect();
    assert_eq!(errors, expected);
    assert!(actual_summary.ends_with(summary), "{actual_summary}");
}

const TERMINATION: &str = r"method A1() ensures false { while true { } }
method A2() { while * { } }
method A3(n: nat) { var i := 0; while i < n { } }
method A4(n: int) { var i := 0; while i != n { if * { i := i + 1; } else { i := i - 1; } } }
method A5(n: int) { var i := n; while true decreases i { i := i - 1; } }
method A6(n: int) { var i := n; while i < 100 && n > 3 { i := i - 1; } }
method A7(n: int) { var i := n; while i != 7 { i := i - 1; } }
method A8(s: set<int>) { var t := s; while t != {} { } }
method A9(s: set<int>) { var t := s; while t != {} { var x :| x in t; t := t - {x}; } }
method B1(s: seq<int>) { var t := s; while t != [] { t := t[1..]; } }
method B2(s: seq<int>) { var t := s; while |t| > 0 { t := t[1..]; } }
method B3(r: real) { var x := r; while x > 0.0 { x := x - 1.0; } }
method B4(r: real) { var x := r; while x > 0.0 { x := x - 0.5; } }
method B5(r: bv8) { var x := r; while x > 0 { x := x - 1; } }
method B6(r: bv8) { var x := r; while x != 0 { x := x - 1; } }
method B7() decreases * { while true { } }
method B8() decreases * { while true decreases * { } assert false; }
method B9(a: int, b: int) { var x, y := a, b; while { case x < 10 => x := x + 1; case y > 3 => y := y - 1; } }
method C1(a: int, b: int) { var x, y := a, b; while decreases (if x < 10 then 10 - x else 0) + (if y > 3 then y - 3 else 0) { case x < 10 => x := x + 1; case y > 3 => y := y - 1; } }
method C2(n: nat) { for i := 0 to n { } }
method C4(n: nat) { for i := n downto 0 { if i == 3 { continue; } } }
method C5(n: nat) { for i := 0 to n { if i == 3 { continue; } } }
method C6(n: nat) { for i := 0 to * decreases n - i { if i == n { break; } } }
method C7(n: nat) decreases * { for i := 0 to * decreases * { if i == n { break; } } }
method C8(b0: bool) { var b := b0; while b { b := false; } }
method C9(b0: bool) { var b := b0; while b { b := true; } }
method D1(b0: bool) { var b := b0; while b decreases b { b := false; } }
method D2(n: nat) { var i := 0; label L: while i < n { i := i + 1; if i == 5 { continue L; } } }
method D3(n: nat, m: nat) { var i := 0; while i < n { var j := 0; while j < m { j := j + 1; } i := i + 1; } }
method D4(n: nat, m: nat) { var i := 0; var j := 0; while i < n decreases n - i, m - j { if j < m { j := j + 1; } else { i := i + 1; j := 0; } } }
method D8(s: multiset<int>) { var t := s; while t != multiset{} { var x :| x in t; t := t - multiset{x}; } }
method D9(s: set<int>, u: set<int>) { var t := s; while t < u { var x :| x in u && x !in t; t := t + {x}; } }
";

/// BUG-A-003: Dafny checks each loop for termination and guesses a measure from the guard.
#[test]
fn bug_a_003_loops_need_a_proof_of_termination() {
    check(
        TERMINATION,
        &[
            (1, 28, NOT_PROVED),
            (2, 14, NOT_SMALLER),
            (3, 32, NOT_PROVED),
            (4, 32, NOT_PROVED),
            (5, 53, NOT_BOUNDED),
            (6, 32, NOT_PROVED),
            (7, 32, NOT_PROVED),
            (8, 37, NOT_PROVED),
            (13, 33, NOT_PROVED),
            (16, 26, NOT_PROVED),
            (18, 46, NOT_SMALLER),
            (23, 48, NOT_BOUNDED),
            (25, 35, NOT_PROVED),
            (26, 35, NOT_PROVED),
        ],
        "17 verified, 14 errors",
    );
}

const GUESSES: &str = r"method A(a: array<int>) requires a.Length > 0 { var i, j := 0, 0; while 0 <= i < a.Length && j < 5 { i := i + 1; } }
method B(m: int, n: int) { var i, j := m, n; while !(i >= n || j < 3) { i := i + 1; } }
method C(m: int, n: int) { var i, j := m, n; while i < n || j < 3 { i := i + 1; j := j + 1; } }
method D(m: int, n: int) { var i, j := m, n; while (i < n) == true { i := i + 1; } }
method E(m: int, n: int) { var i, j := m, n; while i < n && j < n { if * { i := i + 1; } else { j := j + 1; } } }
method F(m: real) { var x := m; while x != 0.0 { x := x - 1.0; } }
method G(m: real) { var x := m; while 1.0 <= x { x := x / 2.0; } }
method H(m: map<int, int>) { var x := m; while x != map[] decreases x { x := map[]; } }
method I(m: map<int, int>) { var x := m; while x != map[] { x := map[]; } }
method K(s: seq<int>, t: seq<int>) { var x := s; while [] < x { x := x[1..]; } }
method L(s: seq<int>, t: seq<int>) { var x := s; while x < t { x := t; } }
method M(o: ORDINAL) { var x := o; while x > 0 { x := 0; } }
method N(o: ORDINAL) { var x := o; while x != 0 { x := 0; } }
class Node { var next: Node? }
method O(o: Node) { var x: Node? := o; while x != null { x := null; } }
method P(o: Node) { var x: Node? := o; while x != null decreases x { x := null; } }
datatype Li = Nil | Cons(Li)
method Q(l: Li) { var x := l; while x.Cons? decreases x { match x case Cons(y) => x := y; } }
method R(l: Li) { var x := l; while x.Cons? { match x case Cons(y) => x := y; } }
method S(b: bool, r: real) { var x, y := b, r; while y > 0.0 decreases y { y := y - 0.5; } }
method T(s: iset<int>) { var x := s; while x != iset{} decreases x { x := iset{}; } }
newtype byte = x | 0 <= x < 256
method U(b: byte) { var x := b; while x > 0 { x := x - 1; } var i: byte := 0; while i < 255 { i := i + 1; } }
method V(b: byte) { var x := b; for i: byte := 0 to b { x := 3; } var u: nat := 5; for i := 9 downto u { u := 3; } }
method W(n: nat) { var j := 0; for i := 0 to n { j := i; } assert j <= n; for i := 0 to 10 { j := i; } assert j <= 10; }
method X(n: nat) { for i := n downto 0 invariant i <= n { } var k := 5; for i := k to 10 { k := k + 1; } }
method Y(n: nat) { var i := 0; while i <= n && true { i := i + 1; } while i > 0 && i < 100000 { i := i / 2; } }
method Z(s: seq<int>, k: int) requires k in s { var i := 0; while s[i] != k invariant 0 <= i < |s| && k in s[i..] { i := i + 1; } }
";

/// BUG-A-003: the guess depends on the type of the operands and on the form of the guard.
#[test]
fn bug_a_003_measure_guessed_from_each_guard() {
    check(
        GUESSES,
        &[
            (1, 66, NOT_PROVED),
            (2, 45, NOT_PROVED),
            (3, 45, NOT_PROVED),
            (4, 45, NOT_PROVED),
            (6, 32, NOT_PROVED),
            (7, 32, NOT_PROVED),
            (9, 41, NOT_PROVED),
            (11, 49, NOT_PROVED),
            (15, 39, NOT_PROVED),
            (19, 30, NOT_PROVED),
            (20, 47, NOT_SMALLER),
            (21, 37, NOT_SMALLER),
            (25, 59, ASSERTION),
            (25, 103, ASSERTION),
            (28, 60, NOT_PROVED),
        ],
        "15 errors",
    );
}

const TYPES: &str = r"datatype D = N | C(t: D)
class K { }
method A1(d: D) { var x := d; while x != N decreases x { x := x.t; } }
method A2(m: map<int, int>) { var x := m; while x != map[] decreases x { var k :| k in x; x := x - {k}; } }
method A3(m: map<int, int>) { var x := m; while x != map[] decreases x { } }
method A4(m: iset<int>) { var x := m; while * decreases x { x := iset{}; } }
method A5(m: imap<int, int>) { var x := m; while * decreases x { x := imap[]; } }
method A6(k: K?) { var x := k; while x != null decreases x { x := null; } }
method A7(k: K?) { var x := k; while x != null decreases x { x := new K; } }
method A8(p: (int, D)) { var x := p; while x.1 != N decreases x.1 { x := (x.0, x.1.t); } }
method A9(b: bool) { var x := b; while x decreases x { x := false; } }
method B1(b: bool) { var x := b; while !x decreases x { x := true; } }
method B2(b: char) { var x := b; while x != 'a' decreases x { x := 'a'; } }
method B3(b: real) { var x := b; while x > 0.0 decreases x { x := x - 1.0; } }
method B5(b: seq<D>) { var x := b; while x != [] decreases x { x := x[1..]; } }
method B6(b: set<int>) { var x := b; while x != {} decreases x { x := {}; } }
method B7(b: int, c: int) requires 0 <= c { var x, y := b, c; while x > 0 decreases x, y { if y > 0 { y := y - 1; } else { x := x - 1; y := c; } } }
newtype byte = x: int | 0 <= x < 256
method B9(b: byte) { var i: byte := 0; while i < b { i := i + 1; } }
method C1(b: byte) { for i: byte := 0 to b { if i == 7 { continue; } } }
method C2(n: nat) { var s := 0; for i := n downto 0 { if i == 7 { continue; } s := s + 1; } assert s <= n; }
method C3(n: nat) { var s := 0; for i := 0 to n invariant s <= i { if i == 7 { continue; } s := s + 1; } assert s <= n; }
method C4(n: nat) { label L: for i := 0 to n { for j := 0 to n { if j == 3 { continue L; } if j == 7 { break L; } } } }
method C5(n: nat) { var i := 0; label L: while i < n { i := i + 1; var j := 0; while j < n { if j == 3 { continue L; } j := j + 1; } } }
method C6(n: nat) { var i := 0; label L: while i < n { var j := 0; while j < n { if j == 3 { continue L; } j := j + 1; } i := i + 1; } }
method C7(a: array<int>) modifies a { var i := 0; while i < a.Length { a[i] := 0; i := i + 1; } }
method C8(a: array<int>) { var i := 0; while i < a.Length && a[i] != 0 { i := i + 1; } }
method C9(a: array<int>) { var i := a.Length; while i > 0 && a[i-1] != 0 { i := i - 1; } assert 0 <= i; }
method D1(a: array<int>) { var lo, hi := 0, a.Length; while lo < hi invariant 0 <= lo <= hi <= a.Length { var m := (lo + hi) / 2; if a[m] == 0 { hi := m; } else { lo := m + 1; } } }
method D3(a: int, b: int) { var x := a; while 0 < x <= b { x := x - 1; } }
method D4(a: int, b: int) { var x := a; while !(x <= b) { x := x - 1; } }
method D5(a: int, b: int) { var x := a; while (x > b) { x := x - 1; } }
";

/// BUG-A-028: the strict decrease of a measure for each type, and `continue` in `for` loops.
#[test]
fn bug_a_028_strict_decrease_for_each_type() {
    check(
        TYPES,
        &[
            (5, 42, NOT_SMALLER),
            (6, 38, NOT_SMALLER),
            (7, 43, NOT_SMALLER),
            (9, 31, NOT_SMALLER),
            (12, 33, NOT_SMALLER),
            (13, 33, NOT_SMALLER),
            (21, 92, ASSERTION),
            (25, 41, NOT_PROVED),
            (28, 89, ASSERTION),
            (30, 40, NOT_PROVED),
            (31, 40, NOT_PROVED),
        ],
        "19 verified, 11 errors",
    );
}

const INTERVALS: &str = r"method P1(n: int) requires 0 <= n { var i := n; while i > 0 { if * { i := i - 1; } else { break; } } assert i >= 0; }
method P2(n: nat) { var i := n; while i > 0 { i := i - 1; } assert i == 0; }
method P3() { var i := 0; while i < 3 { i := i + 1; } assert i == 3; }
method P4() { var i := 0; while i <= 3 { i := i + 1; } assert i == 4; }
method P5() { var i := 10; while i > 0 { i := i - 1; } assert i == 0; }
method P6() { var i := 10; while i >= 1 { i := i - 1; } assert i == 0; }
method P7() { var i := 0; while i != 5 { i := i + 1; } assert i <= 5; }
method P8() { var i := 0; while i < 10 { i := i + 2; } assert i <= 11; }
method P9() { var i := 0; while i < 10 { i := i + 3; } assert i <= 12; }
method Q1() { var i, j := 0, 0; while i < 10 { i := i + 1; j := j + 1; } assert j >= 0; assert i == 10; }
method Q2() { var r := 0.0; while r < 10.0 { r := r + 1.0; } assert r >= 0.0; assert r <= 11.0; }
method Q3(b: bool) { var c := true; var i := 0; while i < 10 && c { i := i + 1; if b { c := false; } } assert i <= 10; assert c ==> i == 10; }
method Q4() { var i := 0; var s := 1; while i < 10 { i := i + 1; s := s * 2; } assert s >= 0; }
method Q5() { var i := 0; while i < 10 { var j := i; while j < 10 { j := j + 1; } assert j == 10; i := i + 1; } assert i == 10; }
method Q6() { for i := 0 to 10 { for j := i to 10 { assert j < 10; } } var i := 5; while -3 < i { i := i - 1; } assert i == -3; }
method Q7(a: array<int>) { var n := a.Length; var i := 0; while i < n { i := i + 1; } assert i == n; }
method Q8(a: array<int>) { var i := a.Length; while i > 0 { i := i - 1; } assert i == 0; }
method Q9(s: seq<int>) { var i := |s|; while i != 0 { i := i - 1; } }
method R1(n: nat, m: nat) returns (r: nat) requires m > 0 { r := n; while r >= m { r := r - m; } }
method R2(a: nat, b: nat) requires a > 0 && b > 0 { var x, y := a, b; while x != y { if x < y { y := y - x; } else { x := x - y; } } }
method R3(a: int, b: int) requires a > 0 && b > 0 { var x, y := a, b; while x != y invariant x > 0 && y > 0 { if x < y { y := y - x; } else { x := x - y; } } }
method R4() { var i := 0; while true decreases 10 - i { if i >= 10 { break; } i := i + 1; } assert i == 10; }
";

/// BUG-A-004, BUG-A-027: the bounds that Boogie infers, near the limit of what it can infer.
#[test]
fn bug_a_004_027_bounds_of_the_interval_analysis() {
    check(
        INTERVALS,
        &[
            (2, 60, ASSERTION),
            (4, 55, ASSERTION),
            (8, 55, ASSERTION),
            (9, 55, ASSERTION),
            (11, 78, ASSERTION),
            (13, 79, ASSERTION),
            (16, 86, ASSERTION),
            (17, 74, ASSERTION),
            (18, 39, NOT_PROVED),
            (20, 70, NOT_PROVED),
            (21, 70, NOT_PROVED),
            (22, 92, ASSERTION),
        ],
        "10 verified, 12 errors",
    );
}

#[test]
fn inferred_loop_bounds_use_explicit_facts() {
    check(
        r"function Check(n: nat): bool { true }
method Base(a:nat) {
  var t := a;
  while t > 0 { t := t-1; }
  assert t == 0;
}
method Domain(a:nat) {
  var t := a;
  while t > 0
    invariant Check(t)
  { t := t-1; }
  assert t == 0;
}
method Guarded(a:nat) {
  var t := a;
  while t > 0
    invariant t >= 0
    invariant Check(t)
  { t := t-1; }
  assert t == 0;
}
method Integer(a:int) requires a >= 0 {
  var t := a;
  while t > 0
    invariant Check(t)
  { t := t-1; }
  assert t == 0;
}
method Before(a:nat) {
  var t := a;
  assert t >= 0;
  while t > 0
    invariant Check(t)
  { t := t-1; }
  assert t == 0;
}
",
        &[
            (5, 2, ASSERTION),
            (
                10,
                20,
                "value does not satisfy the subset constraints of 'nat'",
            ),
            (12, 2, ASSERTION),
        ],
        "3 verified, 3 errors",
    );
}

const JUMPS: &str = r"method A(n: nat) { var i := 0; label A: label B: while i < n { i := i + 1; if i == 5 { assert i != 5; } if i == 4 { continue A; } assert i != 4; } assert i == n; }
method B(n: nat) { var i := 0; label A: label B: while i < n { if i == 4 { continue A; } i := i + 1; } }
method C(n: nat) { label A: for i := 0 to n { for j := 0 to n { if j == 4 { continue A; } if j == 5 { assert false; } } } }
method D(n: nat) { var c := 0; label A: for i := 0 to n invariant c <= i { for j := 0 to n invariant c <= i { if j == 4 { c := c + 1; continue A; } } } }
method E(n: nat) { var c := 0; label A: for i := 0 to n { for j := 0 to n { if j == 4 { c := c + 2; continue A; } } } assert c == 0; }
method F(n: nat) { var c := 0; label A: for i := n downto 0 invariant c + i <= n { for j := 0 to n invariant c + i < n { if j == 4 { c := c + 1; continue A; } } } }
method G(n: nat) { var c := 0; while c < n { for j := 0 to 10 { if j == 4 { c := c + 1; break continue; } } c := c + 1; } }
method H(n: nat) { var c := 0; while c < n { for j := 0 to 10 { if j == 4 { break continue; } } c := c + 1; } }
method I(n: nat) { var c := 0; while c < n { for j := 0 to 10 { if j == 4 { break break; } } c := c + 1; } assert c >= n; }
method J() { var i := 0; while i < 10 { i := i + 1; label X: { if i == 3 { break; } } } assert i == 10; }
method K() { var i := 0; var k := 0; while i < 10 { i := i + 1; label X: { k := k + 1; break X; } } assert k == 0; }
method L() { var i := 0; label X: { while i < 10 { i := i + 1; if i == 5 { break X; } } assert i == 10; } assert i == 10 || i == 5; }
";

/// BUG-A-003: jumps to labels keep the checks of the loop that they go to.
#[test]
fn bug_a_003_jumps_to_labeled_loops() {
    check(
        JUMPS,
        &[
            (1, 87, ASSERTION),
            (1, 147, ASSERTION),
            (2, 49, NOT_PROVED),
            (3, 102, ASSERTION),
            (5, 118, ASSERTION),
            (8, 31, NOT_PROVED),
            (9, 107, ASSERTION),
            (10, 88, ASSERTION),
            (11, 100, ASSERTION),
        ],
        "4 verified, 9 errors",
    );
}

/// BUG-A-003: a loop that makes no progress cannot prove `false`.
#[test]
fn bug_a_003_loop_without_progress() {
    check(
        r"method M()
  ensures false
{
  while true { }
}
",
        &[(4, 2, NOT_PROVED)],
        "0 verified, 1 error",
    );
    check(
        r"method M(n: nat) {
  var i := 0;
  while i < n { i := i + 1; }
}

method N()
  decreases *
{
  while true
    decreases *
  { }
}
",
        &[],
        "1 verified, 0 errors",
    );
    check(
        r"method M(n: nat) {
  var i := 0;
  while i < n { }
}
",
        &[(3, 2, NOT_PROVED)],
        "0 verified, 1 error",
    );
    check(
        r"method M(n: nat) {
  var i := 0;
  while i != n {
    if * { i := i + 1; }
  }
}
",
        &[(3, 2, NOT_PROVED)],
        "0 verified, 1 error",
    );
    check(
        r"method M() {
  while * { }
}
",
        &[(2, 2, NOT_SMALLER)],
        "0 verified, 1 error",
    );
}

/// BUG-A-004: a variable that a branch decrements twice has no lower bound.
#[test]
fn bug_a_004_countdown_in_one_branch() {
    check(
        r"method M(n: int)
  requires n >= 0
{
  var x := n;
  var j := 0;
  while j < 10 {
    if x > 0 { x := x - 1; x := x - 1; }
    j := j + 1;
  }
  assert x >= 0;
}
",
        &[(10, 2, ASSERTION)],
        "0 verified, 1 error",
    );
    check(
        r"method M(n: int)
  requires n >= 0
{
  var x := n;
  var j := 0;
  while j < 10 {
    if x > 0 { x := x - 1; }
    j := j + 1;
  }
  assert x >= 0;
}
",
        &[],
        "1 verified, 0 errors",
    );
}

/// BUG-A-027: Boogie infers `i <= 3` for `while i < 3`, but no bound between two variables.
#[test]
fn bug_a_027_constant_bounds() {
    check(
        r"method M() {
  var i := 0;
  while i < 3 { i := i + 1; }
  assert i == 3;
}
",
        &[],
        "1 verified, 0 errors",
    );
    check(
        r"method M(n: int) {
  var i := n;
  var j := 0;
  while j < 10 { i := i + 1; j := j + 1; }
  assert i >= n;
}
",
        &[(5, 2, ASSERTION)],
        "0 verified, 1 error",
    );
}

/// BUG-A-028: an explicit measure must decrease and must have a lower bound.
#[test]
fn bug_a_028_strict_decrease() {
    check(
        r"method M() {
  var i := 0;
  while i < 3
    decreases i
  { i := i + 1; }
}
",
        &[(3, 2, NOT_SMALLER)],
        "0 verified, 1 error",
    );
    check(
        r"method M(n: int) {
  var i := n;
  while true
    decreases i
  { i := i - 1; }
}
",
        &[(4, 14, NOT_BOUNDED)],
        "0 verified, 1 error",
    );
    check(
        r"method M()
  ensures false
{
  var i := 0;
  var k := 0;
  while i < 3 { k := k + 1; }
  assert false;
}
",
        &[(6, 2, NOT_PROVED)],
        "0 verified, 1 error",
    );
}

/// BUG-A-028: a sequence is smaller after the removal of an element from its middle.
#[test]
fn bug_a_028_sequence_without_a_middle_element() {
    check(
        r"type Word = seq<int>
method Middle(s: seq<int>) {
  var t := s;
  while t != [] {
    var i := |t| / 2;
    t := t[..i] + t[i + 1..];
  }
}
method Explicit(s: Word) {
  var t: Word := s;
  while |t| > 2
    decreases t
  {
    t := t[..1] + t[2..];
  }
}
method Nothing(s: seq<int>) {
  var t := s;
  while t != [] {
    var i := |t| / 2;
    t := t[..i] + t[i..];
  }
}
",
        &[(19, 2, NOT_PROVED)],
        "2 verified, 1 error",
    );
}
