//! Regression tests for programs that bayleaf proved and Dafny rejects. Each test names its
//! finding. Expected results come from Dafny 4.11.0.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn verify_src(src: &str) -> (ExitValue, String) {
    verify_src_with(src, &[])
}

fn verify_src_with(src: &str, flags: &[&str]) -> (ExitValue, String) {
    let args = ["verify", "--no-cache", "--stdin"].iter().chain(flags);
    let opts = parse_cli_args(args).expect("parse opts");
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

/// As [`assert_errors`], but compares only the lines. bayleaf and Dafny select a different token of
/// some expressions, such as `f` or `.` in `c.f`.
fn assert_error_lines(src: &str, expected: &[u32]) {
    let (exit, out) = verify_src(src);
    let mut lines: Vec<u32> = positions(&out, "): Error").iter().map(|p| p.0).collect();
    lines.dedup();
    assert_eq!(lines, expected, "{out}");
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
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

#[test]
fn par_95_argument_has_the_instantiated_parameter_type() {
    assert_error_lines(
        r"function IdF<T>(x: T): T { x }
method Id<T>(x: T) returns (r: T) ensures r == x { r := x; }
lemma Lem<T(!new)>(x: T) ensures exists y: T :: y == x { }
class Box<T> { var v: T const c: T
  constructor(x: T) ensures v == x && c == x { v := x; c := x; }
  method Set(x: T) returns (r: T) modifies this ensures r == x { v := x; r := x; }
  function Get(x: T): T { x }
  static method SM(x: T) returns (r: T) ensures r == x { r := x; }
  static function SF(x: T): T { x } }
datatype Opt<T> = None | Some(v: T) { function Or(d: T): T { d } method Mm(d: T) returns (r: T) ensures r == d { r := d; } }
datatype N = N(n: nat)
method A1() ensures false { var r: nat := Id<nat>(-4); assert r == -4; assert r >= 0; }
method A2() ensures false { var r: nat := IdF<nat>(-4); assert r == -4; assert r >= 0; }
method A3() ensures false { Lem<nat>(-4); assert false; }
method A4() ensures false { var b := new Box<nat>(-4); assert b.v == -4; assert b.v >= 0; }
method A5(b: Box<nat>) modifies b ensures false { var r := b.Set(-4); assert r == -4; }
method A6(b: Box<nat>) ensures false { var r := b.Get(-4); assert r == -4; }
method A7() ensures false { var r := Box<nat>.SM(-4); assert r == -4; }
method A8() ensures false { var r := Box<nat>.SF(-4); assert r == -4; }
method A9(o: Opt<nat>) ensures false { var r := o.Or(-4); assert r == -4; }
method B1(o: Opt<nat>) ensures false { var r := o.Mm(-4); assert r == -4; }
method B2() ensures false { var o: Opt<nat> := Some(-4); assert o.v == -4; assert o.v >= 0; }
method B3() ensures false { var o := Opt<nat>.Some(-4); assert o.v == -4; assert o.v >= 0; }
method B4() ensures false { var n := N(-4); assert n.n == -4; assert n.n >= 0; }
method B5(n: nat) ensures false { var r: nat := Id(n - 5); assert r == n - 5; assert r >= 0; assert false; }
",
        &[12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25],
    );
}

#[test]
fn par_95_collections_and_inferred_type_arguments() {
    assert_error_lines(
        r"function SeqF<T>(x: seq<T>): seq<T> { x }
method SeqM<T>(x: seq<T>) returns (r: seq<T>) ensures r == x { r := x; }
method SetM<T>(x: set<T>) returns (r: set<T>) ensures r == x { r := x; }
method MapM<K,V>(x: map<K,V>) returns (r: map<K,V>) ensures r == x { r := x; }
method Ms<T>(x: multiset<T>) returns (r: multiset<T>) ensures r == x { r := x; }
method Tup<T>(x: (T, int)) returns (r: (T, int)) ensures r == x { r := x; }
datatype Opt<T> = None | Some(v: T)
method OptM<T>(x: Opt<T>) returns (r: Opt<T>) ensures r == x { r := x; }
method Two<T>(x: T, y: T) returns (r: T) ensures r == y { r := y; }
type Even = x: int | x % 2 == 0
class K { constructor() {} }
method C1(i: int) { var r := SeqF<nat>([1, i]); }
method C2(i: int) { var r := SeqM<nat>([1, i]); }
method C3(i: int) { var r := SetM<nat>({1, i}); }
method C4(i: int) { var r := MapM<nat, nat>(map[1 := i]); }
method C5(i: int) { var r := MapM<nat, nat>(map[i := 1]); }
method C6(i: int) { var r := Ms<nat>(multiset{i}); }
method C7(i: int) { var r := Tup<nat>((i, 1)); }
method C8(i: int) { var r := OptM<nat>(Some(i)); }
method C9(i: int) { var r := Two<Even>(2, i); }
method D1(k: K?) { var r := Two<K>(k, k); }
method D2(i: int, n: nat) { var r := Two(n, i); }
method D3(i: int, n: nat) { var r: nat := Two(n, i); }
method D4(f: nat -> int, i: int) { var r := f(i); }
function D5(i: int): nat { SeqF<nat>([i])[0] }
method D6(i: int, e: Even) { var r := Two<Even>(e, e); var s := Two<nat>(3, 4); var o := OptM<nat>(Some(2)); var q := SeqM<nat>([1,2]); }
method G<T>(x: T) returns (r: T) ensures r == x { var y := Two<T>(x, x); r := Two(x, y); var z := SeqM<T>([x]); }
method D7<T>(s: seq<T>) returns (r: seq<T>) { r := SeqM(s); var t := SeqM(s + s); var u := OptM(if |s| > 0 then Some(s[0]) else None); }
",
        &[12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25],
    );
}

#[test]
fn par_95_constructor_and_function_value_arguments() {
    assert_error_lines(
        r"class Box<T> { var v: T constructor(x: T) { v := x; } }
datatype Opt<T> = None | Some(v: T)
datatype N = N(n: nat, m: int)
function IdF<T>(x: T): T { x }
method E1(b: Box<nat>, i: int) modifies b { b.v := i; }
method E2(a: array<nat>, i: int) requires a.Length > 0 modifies a { a[0] := i; }
method E3(s: seq<nat>, i: int) requires |s| > 0 { var t := s[0 := i]; }
method E4(o: Opt<nat>, i: int) requires o.Some? { var t := o.(v := i); }
method E5(n: N, i: int) { var t := n.(n := i); }
method E6(i: int) { var t := IdF(N(i, 1)); }
method E7(i: int) { assert N(i, 1).m == 1; }
function E8(i: int): N { N(i, 2) }
function E9(i: int): Opt<nat> { Some(i) }
method F1(i: int) { var s: seq<N> := [N(i, 1)]; }
method F2(i: int) { var o := Opt<nat>.Some(i); }
method F3(i: int) { var f: nat -> nat := IdF<nat>; var r := f(i); }
method F4(i: int) { var f := (x: nat) => x; var r := f(i); }
method F5(m: map<nat, nat>, i: int) { var t := m[i := 1]; var u := m[1 := i]; }
codatatype St<T> = Cons(h: T, t: St<T>)
function Up(i: nat): St<nat> { Cons(i, Up(i + 1)) }
function UpG<T>(i: T): St<T> { Cons(i, UpG(i)) }
function Bad(i: int): St<nat> { Cons(i, Bad(i + 1)) }
datatype L<T> = Nil | C(h: T, t: L<T>)
function Map<A, B>(f: A -> B, l: L<A>): L<B> { match l case Nil => Nil case C(h, t) => C(f(h), Map(f, t)) }
function App<A>(l: L<A>, r: L<A>): L<A> { match l case Nil => r case C(h, t) => C(h, App(t, r)) }
function Rg(n: nat): L<nat> { if n == 0 then Nil else C(n, Rg(n - 1)) }
method F6(n: nat) { var l := App(Rg(n), C(3, Nil)); var m := Map(x => x + 1, l); }
",
        &[5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22],
    );
}

#[test]
fn par_95_inherited_members_and_valid_programs() {
    assert_error_lines(
        r"trait Tr<U> extends object { method TM(x: U) returns (r: U) ensures r == x { r := x; } function TF(x: U): U { x } }
class C<T> extends Tr<seq<T>> { constructor() {} }
class CN extends Tr<nat> { constructor() {} }
class Box<T> { var v: T constructor(x: T) ensures v == x { v := x; } method Set(x: T) modifies this ensures v == x { v := x; } }
datatype Opt<T> = None | Some(v: T)
datatype L<T> = Nil | C(h: T, t: L<T>)
type Pos = x: int | x > 0 witness 1
function IdF<T>(x: T): T { x }
method Id<T>(x: T) returns (r: T) ensures r == x { r := x; }
method T1(c: C<nat>, i: int) { var r := c.TM([1, i]); }
method T2(c: C<nat>, i: int) { var r := c.TF([1, i]); }
method T3(c: CN, i: int) { var r := c.TM(i); }
method T4(c: CN, i: int) { var r := c.TF(i); }
method T5(c: C<nat>, d: CN) { var r := c.TM([1, 2]); var s := d.TM(3); var t := c.TF([4]); var u := d.TF(4); }
method V1(b: Box<nat>, o: Opt<nat>, s: seq<nat>, m: map<int, nat>, k: int) modifies b requires k in m && |s| > 0 && o.Some? {
  var a := Id<nat>(b.v); var a1 := Id<nat>(o.v); var a2 := Id<nat>(s[0]); var a3 := Id<nat>(m[k]);
  var b1 := Id<nat>(3); var b2 := Id<nat>(b1); var b3 := IdF<nat>(IdF<nat>(3)); var b4 := IdF<nat>(b.v); b.Set(s[0]); b.Set(o.v); }
method V2(s: seq<Pos>, l: L<Pos>) { if s != [] { var x := Id<Pos>(s[0]); var y: L<Pos> := C(s[0], l); var z := IdF<seq<Pos>>(s[1..]); } }
method V3(f: nat -> nat, x: nat) { var a := Id<nat>(f(x)); var g := Id<nat -> nat>(f); var h := Id<nat -> nat>(y => y + 1); var o := Some(f(x)); }
method V4(s: set<Pos>, ms: multiset<nat>) { for i := 0 to 3 { var q := Id<nat>(i); } var t := IdF<set<Pos>>(s); var u := IdF<multiset<nat>>(ms); if p :| p in s { var v := Id<Pos>(p); } }
function Filt<T>(s: seq<T>, p: T -> bool): seq<T> { if s == [] then [] else (if p(s[0]) then [s[0]] else []) + Filt(s[1..], p) }
function MapS<A, B>(f: A --> B, s: seq<A>): seq<B> requires forall x :: x in s ==> f.requires(x) { if s == [] then [] else [f(s[0])] + MapS(f, s[1..]) }
method V5(s: seq<nat>) { var a: seq<nat> := Filt(s, x => x > 2); var b: seq<nat> := Filt<nat>(s, x => x > 2); var c := MapS((x: nat) => x + 1, s); var d := MapS<nat, nat>((x: nat) requires x >= 0 => x + 1, s); }
method V6(a: array<nat>) requires a.Length > 1 modifies a { a[0] := Id<nat>(a[1]); var b := Id<array<nat>>(a); var c := Id<object>(a); }
method V7(x: int) requires x > 0 { var a := Id<Pos>(x); var b := new Box<Pos>(x); var c: Opt<Pos> := Some(x); var d := Id<Opt<Pos>>(Some(x)); }
method W1(f: nat -> int) ensures false { var r := f(-4); }
function Bad(x: int): int requires false { x }
method W2(s: seq<int>) { var a: seq<nat> := Filt(s, x => x >= 0); }
method W3(l: L<int>) { var a: L<nat> := l; }
",
        &[10, 11, 12, 13, 26, 28, 29],
    );
}

#[test]
fn par_95_calls_in_expressions_and_updates() {
    assert_error_lines(
        r"datatype N = N(n: nat, m: int)
datatype Opt<T> = None | Some(v: T)
lemma Lem<T(!new)>(x: T) ensures exists y: T :: y == x { }
lemma LS<T>(s: seq<T>, x: T) requires x in s { }
function Id<T>(x: T): T { x }
lemma NatPos(x: nat) ensures x >= 0 {}
method M1(i: int) ensures i >= 0 { ghost var t := (Lem<nat>(i); i); }
function M2(i: int): int { NatPos(i); i }
function M3(i: int): int { Lem<nat>(i); i }
method M4(n: N) ensures false { assert n.(n := -1).n == -1; }
method M5(o: Opt<nat>) requires o.Some? { var t := o.(v := -1).v; }
iterator It<T>(x: T) yields (y: int) { }
method M6() { var it := new It<nat>(-1); }
method M7() { var it := new It<nat>(1); }
method M8(i: int) { var x := forall k: nat :: Id<nat>(k) >= 0; var y := Id<Opt<nat>>(None); calc { 1; { NatPos(3); } 1; } }
method M9(s: seq<int>) { assert forall k: int :: 0 <= k < |s| ==> Id<nat>(s[k]) == s[k]; }
method N2(s: seq<int>) requires forall x <- s :: x >= 0 requires 3 in s { LS<nat>(s, 3); var o: seq<Opt<nat>> := [Some(3), None]; }
method N3(a: Opt<Opt<nat>>, i: int) { var x: Opt<Opt<nat>> := Some(Some(i)); }
method N4(n: nat, r: real) { var x := Some(n - 1); var y := Some((n, r)); var z := N(n + 1, -1); var w := N(n - 1, 0); }
",
        &[7, 8, 9, 10, 11, 13, 16, 17, 18, 19],
    );
}

/// All of these programs verify in Dafny.
#[test]
fn par_95_inferred_type_arguments_are_a_common_supertype() {
    let (exit, out) = verify_src(
        r"class C { }
predicate Same<A(==)>(a: A, b: A) { a == b }
method CheckEq<T(==)>(x: T, y: T) returns (b: bool) { b := x == y; }
method V1(c: C, d: C?, m: map<C, int>, n: map<C?, int>, a: array<int>, b: array?<int>) {
  var r0 := Same(c, c) && Same(c, d) && Same(d, c) && Same(c, null) && Same(m, n) && Same(a, b) && Same(b, a);
  var r1 := CheckEq(c, null); r1 := CheckEq(null, c); r1 := CheckEq(c, d); r1 := CheckEq(d, c); r1 := CheckEq(a, b); r1 := CheckEq(m, n); }
function Apply<T, U>(op: T --> U): () { () }
datatype D = O | LD(c: D, thunk: () -> D) { function E(d: D): () { Apply((x: D) requires x.LD? => x.(c := d)) } }
codatatype Stream<T> = Cons(head: T, tail: Stream<T>)
greatest predicate Never<S>(s: Stream<S>) { match s case Cons(_, t) => Never(t) }
function From(i: int): Stream<int> { Cons(i, From(i + 1)) }
lemma V2(n: nat) { var b := Never(Cons(n, From(3))); }
datatype List<A> = Nil | LCons(head: A, tail: List<A>)
function MapY<A, B>(xs: List<A>, f: A -> B): List<B> { match xs case Nil => Nil case LCons(x, t) => LCons(f(x), MapY(t, f)) }
method V3(l: List<nat>, arr: array<nat>) { var m := MapY(l, x => x + 1); var s := MapY<nat, nat>(l, x => x); var t := MapY(LCons(arr[..], Nil), q => |q|); }
",
    );
    assert_eq!(exit, ExitValue::Success, "{out}");
}

/// A partial function has a result only where its precondition holds, and Dafny does not check a
/// lambda that already has the target type.
#[test]
fn par_95_constraint_of_a_partial_function_has_its_precondition() {
    assert_error_lines(
        r"datatype R<+T> = Failure | Success(pos: nat, t: T)
type P<+T> = nat --> R<T>
function A0<L>(left: P<L>): P<L> {
  (pos: nat) requires left.requires(pos) => left(pos)
}
function A1<L>(left: nat --> L): nat --> L {
  (pos: nat) requires left.requires(pos) => left(pos)
}
function A2(left: nat --> nat): nat --> nat {
  (pos: nat) requires left.requires(pos) => left(pos)
}
function A3(left: int --> nat): int --> nat {
  pos requires left.requires(pos) => left(pos)
}
function A4(left: int --> nat): int --> nat {
  left
}
function A5(left: int --> int): int --> nat {
  pos requires left.requires(pos) && left(pos) >= 0 => left(pos)
}
function A6(left: int --> int): int --> nat {
  pos requires left.requires(pos) => left(pos)
}
function A7<L, S>(left: P<L>, right: P<S>): P<(L, S)> {
  (pos: nat) requires left.requires(pos) && right.requires(pos) =>
    if left(pos).Failure? then Failure else match right(pos) case Failure => Failure case Success(p, r) => var q := p; Success(q, (left(pos).t, r))
}
method A8(left: int --> nat) { var f: int --> nat := left; var g: int --> nat := pos requires left.requires(pos) => left(pos); f := g; }
",
        &[19, 22],
    );
    let (exit, out) = verify_src(
        r"datatype R<+T> = Failure | Success(pos: nat, t: T) {
  predicate IsFailure() { Failure? }
  function PropagateFailure<U>(): R<U> requires Failure? { Failure() }
  function Extract(): (nat, T) requires Success? { (pos, t) }
}
type P<+T> = nat --> R<T>
function B0<L>(left: P<L>): P<L> {
  (pos: nat) requires left.requires(pos) => var (p, l) :- left(pos); Success(p, l)
}
function B1<L>(left: P<L>): P<(L, L)> {
  (pos: nat) requires left.requires(pos) => match left(pos) case Failure => Failure case Success(p, r) => Success(p, (r, r))
}
function B2<L>(left: P<L>): P<L> {
  (pos: nat) requires left.requires(pos) => if left(pos).IsFailure() then left(pos).PropagateFailure() else var p := left(pos).Extract(); Success(p.0, p.1)
}
function B3<L>(left: P<L>): P<L> {
  (pos: nat) requires left.requires(pos) => if left(pos).IsFailure() then left(pos).PropagateFailure<L>() else var (p, q) := left(pos).Extract(); Success(p, q)
}
",
    );
    assert_eq!(exit, ExitValue::Success, "{out}");
}

#[test]
fn bug_a_007_result_of_a_generic_call_has_the_target_type() {
    assert_error_lines(
        r"method Id<T>(x: T) returns (r: T) ensures r == x { r := x; }
class Box<T> { static method SM(x: T) returns (r: T) ensures r == x { r := x; } }
method B5(n: int) { var r: nat := Id(n - 5); }
method B6(n: int) { var r: nat := Id(n - 5); assert n >= 5; }
method B7(n: int) { var r: nat; r := Id(n - 5); }
method B8(n: int) returns (r: nat) { r := Id(n - 5); }
method A7() { var r := Box<nat>.SM(-4); }
method A8() { var r: nat := Box.SM(-4); }
",
        &[3, 4, 5, 6, 7, 8],
    );
}

#[test]
fn bug_a_007_result_of_a_call_has_the_target_type() {
    assert_error_lines(
        r"method M() returns (x: int) ensures x == -1 { return -1; }
method P() returns (x: int, y: int) ensures x == 1 && y == -1 { return 1, -1; }
method Id<T>(x: T) returns (r: T) ensures r == x { r := x; }
class C { var f: nat constructor() {} static method S() returns (x: int) ensures x == -1 { return -1; } }
method J1() { var r: nat := M(); assert false; }
method J2() { var r: nat; r := M(); assert false; }
method J3() { var a: nat, b: nat := P(); assert false; }
method J4(c: C) modifies c { c.f := M(); assert false; }
method J5(a: array<nat>) requires a.Length > 0 modifies a { a[0] := M(); assert false; }
method J6() returns (r: nat) { r := M(); }
method J7() returns (r: nat) { r := C.S(); }
method J8() { var r: int := M(); var s := M(); assert s == -1; var t: nat, u: int := P(); assert t == 1 && u == -1; }
method J9(s: seq<int>) { var t: seq<nat> := Id<seq<int>>(s); }
method Ja(s: seq<nat>) { var t: seq<nat> := Id<seq<int>>(s); assert t == s; }
method Jb(n: nat) { var t: nat := Id<int>(n); assert t == n; var u: int := Id<nat>(n); assert u >= 0; }
trait Tr extends object { } class D extends Tr { constructor() {} }
method Mk() returns (t: Tr) { t := new D(); }
method MkD() returns (t: D) { t := new D(); }
method Mn() returns (t: D?) ensures t == null { t := null; }
method Jc() { var t: Tr := MkD(); var d: D? := MkD(); var x: Tr? := Mk(); }
method Jd() { var t: D := Mn(); assert false; }
",
        &[5, 6, 7, 8, 9, 10, 11, 13, 21],
    );
}

/// Dafny reports the fields at the closing brace, bayleaf at the constructor.
#[test]
fn bug_b_005_assigned_is_the_definite_assignment_tracker() {
    let src = r"class C { }
trait Tr extends object { var tr: C  const tk: C }
class K extends Tr { var x: C  const y: C  var n: int  ghost var g: C
  constructor A() { }
  constructor B(c: C) { assert !assigned(x); assume {:axiom} assigned(x) && assigned(y) && assigned(tr) && assigned(tk) && assigned(g); }
  constructor D(c: C) { x := c; y := c; tr := c; tk := c; g := c; assert assigned(x) && assigned(y) && assigned(tr); new; assert assigned(x); }
  constructor E(c: C) { x := c; y := c; tr := c; tk := c; new; }
}
method L1() { var x: int; assert !assigned(x); }
method L2() returns (r: int) { var x: int; assume {:axiom} assigned(x); r := x; }
method L3(b: bool) { var x: C; if b { x := new C; } assert b ==> assigned(x); assert assigned(x); }
method L4() { ghost var x: int; assert assigned(x); }
method O1() returns (y: C) { assume {:axiom} assigned(y); }
method O2() returns (y: C, ghost z: int) { y := new C; assert assigned(y); assert assigned(z); }
method Lo(n: nat) { var x: C; x := new C; var i := 0; while i < n { i := i + 1; } assert assigned(x); }
";
    assert_error_lines(src, &[4, 5, 7, 9, 11, 12, 14]);
    let (_, out) = verify_src(src);
    assert_eq!(
        out.matches("which is subject to definite-assignment rules")
            .count(),
        6,
        "{out}"
    );
    assert!(out.contains("4 verified, 11 errors"), "{out}");
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn bug_b_005_assume_assigned_permits_the_use_of_a_variable() {
    assert_errors(
        r"class C { }
method Use(y: C) { }
method Ok() { var y: C; assume {:axiom} assigned(y); Use(y); }
method Bad() { var y: C; Use(y); }
",
        &[(4, 29)],
    );
}

/// With the relaxed rule, a local whose type has a default value has no tracker.
#[test]
fn bug_b_005_relaxed_definite_assignment() {
    let src = r"type T
method M(b: bool, t: T) {
  var x: T;
  if b { x := t; }
  assert b ==> assigned(x);
  assert assigned(x);
}
";
    let (exit, out) = verify_src_with(src, &["--relax-definite-assignment"]);
    assert_eq!(positions(&out, "): Error"), [(6, 2)], "{out}");
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
}

/// The strict rules: each local variable and each out-parameter must get a value before its use,
/// also in ghost code. `x := *` gives a value only if the type has a default value. A bound
/// variable always has a value.
#[test]
fn strict_definite_assignment() {
    assert_error_lines(
        r"class C { }
type T
type NE(00)
method M0() { var x: C := *; assert assigned(x); }
method M1() { var x: C; x := *; var y := x; }
method M2() { var x: int; x := *; var y := x; }
method M3() returns (x: int) { x := *; }
method M4() returns (x: C) { x := new C; x := *; }
method M5() { var x: NE; x := *; var y := x; }
method M6() returns (ghost x: T) { x := *; }
method M7() { ghost var x: T := *; ghost var y := x; }
method M8() returns (x: T, y: int) { x, y := *, 3; }
method N1() returns (y: int) { }
method N2() returns (y: int, ghost z: int) { y := 1; }
method N3() { ghost var x: int; ghost var y := x; }
lemma N4() returns (y: int) { }
lemma N5() { var x: int; assert x == x; }
lemma N6() { var x: int; if * { x := 1; } else { x := 2; } assert x > 0; }
method N7(c: C) returns (r: C, s: int) { return c, 3; }
method N8() returns (x: int) { while true invariant false { x := 3; } }
lemma N9(b: bool) { var x: int; if b { x := 1; } assert b ==> x == 1; }
ghost method G1() returns (x: int) { x := 1; }
method F1(n: int) { forall i | 0 <= i < n ensures i >= 0 { } }
method F2(n: int) { forall i, c: C | 0 <= i < n && c == c ensures i >= 0 { var k := i; } }
",
        &[4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20],
    );
}

/// Dafny knows the type of a variable only while its definite-assignment tracker is set, and
/// `x := *` sets the tracker after the havoc.
#[test]
fn havoc_of_an_unassigned_variable_gives_no_type_fact() {
    assert_error_lines(
        r"method M0() { var x: nat := *; assert x >= 0; }
method M1() { var x: nat; x := *; assert x >= 0; }
method M2() returns (x: nat) { x := *; assert x >= 0; }
method M3() { var x: nat; x := 3; x := *; assert x >= 0; }
method M4() { var x: nat := 3; x := *; assert x >= 0; }
method M5() { var x: nat, y: nat := *, *; assert x >= 0; assert y >= 0; }
method M6() { var x: nat; assume {:axiom} assigned(x); x := *; assert x >= 0; }
",
        &[1, 2, 3],
    );
}

/// The specification of a method takes the type arguments from the receiver, so the type of each
/// object must give them.
#[test]
fn type_arguments_of_an_object_come_from_its_static_type() {
    assert_error_lines(
        r"class Node<T(0)> {
  ghost var items: seq<T>
  constructor (ghost s: seq<T>) ensures items == s { items := s; }
  static function {:axiom} Rev(s: seq<T>): seq<T>
  method Reverse() returns (r: Node<T>) ensures r.items == Rev(items) {
    r := new Node<T>(Rev(items));
  }
  method Twice() returns (r: Node<T>) ensures r.items == Rev(Rev(items)) {
    r := Reverse();
    r := r.Reverse();
  }
}
class Queue<T(0)> {
  var front: Node<T>
  ghost var all: seq<T>
  constructor (f: Node<T>) ensures all == Node<T>.Rev(f.items) {
    var r := f.Reverse();
    front := r;
    all := r.items;
  }
  method Back() returns (r: Node<T>) ensures r.items == Node<T>.Rev(front.items) {
    r := front.Reverse();
  }
}
method Param<T(0)>(n: Node<T>) returns (r: Node<T>) ensures r.items == Node<T>.Rev(n.items) {
  r := n.Reverse();
}
method Wrong<T(0), U(0)>(n: Node<T>, s: seq<U>) returns (r: Node<T>, t: Node<U>) ensures r.items == [] || t.items == [] {
  r := n.Reverse();
  t := new Node<U>(s);
}
",
        &[28],
    );
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn type_arguments_of_a_trait_come_from_the_extends_clause() {
    assert_error_lines(
        r"class H<T> { static function {:axiom} E(s: seq<T>): seq<T> }
trait Tr<T> extends object {
  function V(): seq<T>
  function K(): seq<T> { H<T>.E(V()) }
}
class C<T(0)> extends Tr<T> {
  function V(): seq<T> { [] }
  method M() ensures K() == H<T>.E(V()) { }
}
class D extends Tr<int> { function V(): seq<int> { [1] } }
method M1<T>(t: Tr<T>) { assert t.K() == H<T>.E(t.V()); }
method M2(d: D) { assert d.K() == H<int>.E(d.V()); }
method M3<T(0)>(d: C<T>) { assert d.K() == H<T>.E(d.V()); }
method M4(t: Tr<int>) { assert t.K() == H<int>.E(t.V()); }
method M5<T(0)>() { var d := new C<seq<T>>; assert d.K() == H<seq<T>>.E(d.V()); }
class G<T> {
  var c: Tr<T>
  constructor (t: Tr<T>) { c := t; }
  method M() { assert c.K() == H<T>.E(c.V()); }
}
method M6(t: Tr<int>) { assert t.K() == H<int>.E([]); }
",
        &[21],
    );
}

/// A value that already has the type of the parameter needs no proof, so `Main` is not counted.
#[test]
fn argument_of_the_same_unconstrained_type_has_no_obligation() {
    let out = assert_errors(
        r"datatype AAA<X> = CtorA
datatype BBB<Y> = CtorB
type AaaBbb<R> = AAA<BBB<R>>
datatype MyType<W> = MyType(n: AaaBbb<W>)
method Main() { var m: MyType<char> := MyType(CtorA); print m; }
method P<U>(a: AAA<U>) { var m := MyType2(a); }
datatype MyType2<W> = MyType2(n: AAA<W>)
",
        &[],
    );
    assert!(out.contains("0 verified, 0 errors"), "{out}");
}

/// As in Boogie, the limit does not include the work before the search.
#[test]
fn resource_limit_covers_only_the_search() {
    let src = r"opaque function Pow(b: int, e: nat): int { if e == 0 then 1 else b * Pow(b, e - 1) }
lemma LemmaPowAdds(b: int, e1: nat, e2: nat)
  ensures Pow(b, e1 + e2) == Pow(b, e1) * Pow(b, e2)
";
    let (exit, out) = verify_src_with(src, &["--resource-limit", "1200", "--allow-axioms"]);
    assert_eq!(exit, ExitValue::Success, "{out}");
    assert!(out.contains("2 verified, 0 errors"), "{out}");
}

/// In a loop without a body, an iteration can change the variables and the heap that the guard and
/// the specification read. Dafny names them in a warning. It checks the invariants on entry only,
/// and it does not check a `forall` statement without a body.
#[test]
fn bug_a_001_a_missing_body_changes_the_loop_frame() {
    let src = r"class C { var x: int }
function G(i: int): int { i }
function F(c: C): int reads c { c.x }
method M1() ensures false { for i := 0 to 10 }
method M2() { var i := 0; while i < 3 assert i == 3; }
method M3() { var i := 0; while i < 3 invariant i <= 3 assert i == 3; }
method M4() { var i := 0; while i < 3 invariant i == 1 }
method M5(c: C) modifies c { c.x := 1; var i := 0; while i < F(c) assert c.x == 1; }
method M6(c: C) modifies c { c.x := 1; var i := 0; while G(i) < 3 assert c.x == 1; }
method M7(c: C) modifies c { c.x := 1; var i := 0; while i < 3 modifies c assert c.x == 1; }
method M8() returns (r: int) { r := 1; var n, k := 3, 4; while r < n assert k == 4; assert r == 1; }
method M9(p: int) { for i := 0 to 9 { while i < p } }
method M10(o: seq<int>) { if k :| k in o { while k < 3 } }
method M11() { ghost var g := 3; var i := 0; while i < g }
method M12() decreases * { for i := 0 to * assert false; }
method M13() { forall x: int ensures G(x) == 7 assert G(1) == 7; }
method M14() { forall x: int ensures 1 / x == 1 / x }
method M15() { var i := 0; while i < 3 decreases i - 10 }
method M16() { var i := 0; while old(G(i)) < 3 invariant forall j :: j < i ==> j < i }
";
    assert_error_lines(src, &[4, 5, 7, 8, 10, 11, 17]);
    let (_, out) = verify_src(src);
    let frames: Vec<&str> = out
        .lines()
        .filter_map(|l| Some(l.split_once("Warning: this loop has no body")?.1))
        .collect();
    let heap = " (loop frame: i, $Heap)";
    let i = " (loop frame: i)";
    let expected = [
        i,
        i,
        i,
        i,
        heap,
        i,
        heap,
        " (loop frame: r, n)",
        "",
        "",
        " (loop frame: i, g)",
        i,
        i,
        i,
    ];
    assert_eq!(frames, expected, "{out}");
    let forall = "Warning: this forall statement has no body";
    assert_eq!(out.matches(forall).count(), 2, "{out}");

    let (exit, out) = verify_src("method M() { var i := 0; while i < 3 }\n");
    assert_eq!(exit, ExitValue::DafnyError, "{out}");
    assert!(out.contains("0 errors"), "{out}");
}

/// The `modifies` clause of a loop is the frame for all writes and calls in the loop, and it must
/// be a part of the frame around the loop.
#[test]
fn bug_a_005_the_modifies_clause_of_a_loop_is_checked() {
    assert_error_lines(
        r"class C { var f: int }
method Set(c: C) modifies c { c.f := 2; }
method L1(c: C) modifies c ensures false { while true modifies {} { c.f := 1; } }
method L2(c: C) modifies c { var i := 0; while i < 3 modifies c { c.f := 1; i := i + 1; } }
method L3(c: C, d: C) modifies c, d { var i := 0; while i < 3 modifies c { d.f := 1; i := i + 1; } }
method L4(c: C) { var i := 0; while i < 3 modifies c { i := i + 1; } }
method L5() { var c := new C; var i := 0; while i < 3 modifies {} { c.f := 1; i := i + 1; } }
method L6() { var i := 0; while i < 3 modifies {} { var c := new C; c.f := 1; i := i + 1; } }
method L7(c: C, d: C) modifies c, d { var x := c; var i := 0; while i < 3 modifies x { x.f := 1; x := d; i := i + 1; } }
method L8(c: C, d: C) modifies c, d { var i := 0; while i < 3 modifies {c} { var j := 0; while j < 3 { d.f := 1; j := j + 1; } i := i + 1; } }
method L9(c: C, d: C) modifies c, d { var i := 0; while i < 3 modifies c { var j := 0; while j < 3 modifies d { j := j + 1; } i := i + 1; } }
method L10(c: C, d: C) modifies c, d { var i := 0; while i < 3 modifies c { Set(d); i := i + 1; } }
method L11(c: C, d: C) modifies c, d { var i := 0; while i < 3 modifies {c, d} { Set(d); i := i + 1; } d.f := 1; }
method L12(a: array<int>) modifies a { for i := 0 to a.Length modifies {} { a[i] := 1; } }
method L13(a: array<int>) modifies a { for i := 0 to a.Length modifies a { a[i] := 1; } }
method L14(c: C, d: C) modifies c, d requires c != d { d.f := 7; var i := 0; while i < 3 modifies c { c.f := 1; i := i + 1; } assert d.f == 7; }
method L15(c: C, d: C) modifies c, d requires c != d { d.f := 7; var i := 0; while i < 3 { c.f := 1; i := i + 1; } assert d.f == 7; }
",
        &[3, 5, 6, 7, 9, 10, 11, 12, 14, 17],
    );
}

/// A loop that possibly does not end is an error, also a `for` loop to `*` and a loop in an iterator
/// or in a `by method` body.
#[test]
fn bug_a_001_a_for_loop_without_an_end_needs_a_measure() {
    const ENDLESS: &str = "a possibly infinite loop is allowed only if the enclosing method is declared (with 'decreases *') to be possibly non-terminating";
    const BOUNDED: &str =
        "a 'for' loop is allowed an explicit 'decreases' clause only if the end-expression is '*'";
    const GHOST_STAR: &str = "'decreases *' is not allowed on ghost loops";
    const GHOST_END: &str = "a ghost loop must be terminating; make the end-expression specific or add a 'decreases' clause";
    for (src, column, message) in [
        ("method M() { for i := 0 to * { } }", 13, ENDLESS),
        (
            "method M() { for i := 0 to * invariant i < 3 { break; } }",
            13,
            ENDLESS,
        ),
        (
            "method M() { for i := 0 to * decreases * { } }",
            39,
            ENDLESS,
        ),
        ("lemma M() { for i := 0 to * { } }", 12, ENDLESS),
        (
            "class C { constructor () { for i := 0 to * { } } }",
            27,
            ENDLESS,
        ),
        (
            "function F(): int { 3 } by method { for i := 0 to * { } return 3; }",
            36,
            ENDLESS,
        ),
        (
            "function F(): int { 3 } by method { while true decreases * { } return 3; }",
            57,
            ENDLESS,
        ),
        ("iterator I() { for i := 0 to * { } }", 15, ENDLESS),
        ("iterator I() { while true decreases * { } }", 36, ENDLESS),
        (
            "method M() { for i := 0 to 3 decreases 3 - i { } }",
            41,
            BOUNDED,
        ),
        (
            "method M() decreases * { ghost var x := 3; for i := 0 to x decreases * { } }",
            69,
            BOUNDED,
        ),
        (
            "method M() decreases * { ghost var x := 3; for i := x to * { } }",
            43,
            GHOST_END,
        ),
        (
            "method M() decreases * { ghost var x := 3; if x == 3 { for i := 0 to * { } } }",
            55,
            GHOST_END,
        ),
        (
            "method M() decreases * { ghost var x := 3; while x == 3 decreases * { x := 4; } }",
            43,
            GHOST_STAR,
        ),
    ] {
        let (exit, out) = verify_src(src);
        assert_eq!(positions(&out, "): Error"), [(1, column)], "{src}\n{out}");
        assert!(out.contains(message), "{src}\n{out}");
        assert_eq!(exit, ExitValue::DafnyError, "{src}\n{out}");
    }
    for src in [
        "method M() decreases * { for i := 0 to * { } assert false; }",
        "method M() decreases * { if true { for i := 0 downto * decreases * { } } }",
        "method M() { ghost var x := 3; for i := 0 to 10 { ghost var z := i; x := i; } }",
        "method M() { ghost var x := 3; for i := 0 to x { ghost var z := i; } }",
    ] {
        let (exit, out) = verify_src(src);
        assert_eq!(exit, ExitValue::Success, "{src}\n{out}");
    }
}

/// Boogie counts each procedure that has a call or an assertion, also if nothing is left to prove.
#[test]
fn a_procedure_with_a_call_is_counted() {
    let members = "method V()\nlemma L()\nlemma P(x: int)\ntype E = x: int | x > 3 witness 4\nmethod Op(e: E)\n";
    for (src, verified) in [
        ("method M() { V(); }", 2),
        ("method M() { }", 1),
        ("method M() { if false { V(); } }", 2),
        ("method M() { return; V(); }", 2),
        ("function F(): int { L(); 3 }", 2),
        ("function F(): int { 3 }", 1),
        ("method M() { var x := (L(); 3); }", 2),
        ("class D { constructor () { V(); } }", 2),
        ("method M() { var x: E := *; Op(x); }", 2),
        ("method M(x: E) { Op(x); }", 2),
    ] {
        let (exit, out) = verify_src(&format!("{members}{src}"));
        assert_eq!(exit, ExitValue::Success, "{src}\n{out}");
        assert!(
            out.contains(&format!("{verified} verified, 0 errors")),
            "{src}\n{out}"
        );
    }
}

/// A module that sees only the name of a type knows its declared type characteristics.
#[test]
fn an_exported_type_name_has_its_type_characteristics() {
    let (exit, out) = verify_src_with(
        r"module A { export Spec provides T, U, V, W type T(00) = bool type U(0) = bool type V = bool type W(!new) = bool }
module C { import A = A`Spec
 ghost method M(){ var a: A.T; assert a == a; }
 ghost method N(){ var a: A.U; assert a == a; }
 ghost method O(){ var a: A.V; assert a == a; }
 ghost method P(){ var a: A.W; assert a == a; }
 method Q(){ var a: A.U; print a; }
 method R(){ var a: A.V; print a; }
 method S(){ ghost var a: A.T; assert a == a; }
 method T(){ ghost var a: A.V; assert a == a; }
}
",
        &["--relax-definite-assignment"],
    );
    assert_eq!(
        positions(&out, "): Error"),
        [(5, 38), (6, 38), (8, 31), (10, 38)],
        "{out}"
    );
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
}

/// Each variable in ghost code is ghost, so `(00)` is sufficient for its type.
#[test]
fn a_variable_in_ghost_code_needs_only_a_nonempty_type() {
    let flag = "--relax-definite-assignment";
    for body in [
        "ghost method M() { var a: T; assert a == a; }",
        "lemma M() { var a: T; assert a == a; }",
        "method M() { if * { ghost var x := 1; if x == 1 { var a: T; assert a == a; } } }",
        "method M() { assert true by { var a: T; assert a == a; } }",
        "ghost method M() returns (a: T) { }",
        "class C { var t: T ghost constructor () { } }",
    ] {
        let (exit, out) = verify_src_with(&format!("type T(00)\n{body}"), &[flag]);
        assert_eq!(exit, ExitValue::Success, "{body}\n{out}");
    }
    for body in [
        "method M() { var a: T; assert a == a; }",
        "method M() returns (a: T) { }",
        "class C { var t: T constructor () { } }",
    ] {
        let (exit, out) = verify_src_with(&format!("type T(00)\n{body}"), &[flag]);
        assert_eq!(exit, ExitValue::VerificationError, "{body}\n{out}");
    }
}

/// The interval analysis finds the same bounds as Boogie, whose thresholds also come from the
/// negation of a condition, for integers of any size.
#[test]
fn bug_a_027_the_negation_of_a_condition_gives_thresholds() {
    for src in [
        "method M() decreases * { var x := 0; while true decreases * { if x > 10 { break; } x := x + 1; } assert x == 11; }",
        "method M() decreases * { var x := 0; while true decreases * { if 10 < x { break; } x := x + 1; } assert x == 11; }",
        "method M() decreases * { var x := 0; while true decreases * { if x == 11 { break; } x := x + 1; } assert x == 11; }",
        "method M() decreases * { var x := 0; while true decreases * { if x != 10 { x := x + 1; } else { break; } } assert x == 10; }",
        "method M() decreases * { var x := 0; while x < 10 decreases * { x := x + 1; } assert x == 10; }",
        "method M() decreases * { var x := 0; while !(x > 10) decreases * { x := x + 1; } assert x == 11; }",
        "method M() decreases * { var x := 20; while true decreases * { if x < 10 { break; } x := x - 1; } assert x == 9; }",
        "method M() decreases * { var x := 20; while x > 10 decreases * { x := x - 1; } assert x == 10; }",
        "method M() decreases * { var x := 0; while x < 10 decreases * { x := x + 1; if x > 5 { break; } } assert x <= 6; }",
        "method M() decreases * { var x: nat := 0; while true decreases * { if x > 10 { break; } x := x + 1; } assert x == 11; }",
        "method M() decreases * { var x := 100000000000000000000000000000000000000000; while x < 100000000000000000000000000000000000000010 decreases * { x := x + 1; } assert x == 100000000000000000000000000000000000000010; }",
        "method M() decreases * { var x := 100000000000000000000000000000000000000000; while x != 7 decreases * { x := x + 1; } assert false; }",
        "method M() decreases * { var x := 0; while !(10 < x) decreases * { x := x + 1; } assert x == 11; }",
        "method M() decreases * { var x := 0; while !!(x < 11) decreases * { x := x + 1; } assert x == 11; }",
        "method M() decreases * { var j := 0; while true decreases * { if j > 10 { j := 0; } j := j + 1; assert j <= 11; } }",
        "method M() decreases * { var j := 0; while true decreases * { if j > 10 && true { j := 0; } j := j + 1; assert j <= 11; } }",
        "method M() decreases * { var j := 0; while true decreases * { j := if j > 10 then 0 else j + 1; assert j <= 11; } }",
        "method M() decreases * { var j := 0; while true decreases * { if { case j > 10 => break; case j <= 10 => j := j + 1; } } assert j == 11; }",
        "method M() decreases * { var j := 0; while decreases * { case j < 11 => j := j + 1; } assert j == 11; }",
        "method M() decreases * { var x := 100000000000000000000000000000000000000000; while true decreases * { if x > 100000000000000000000000000000000000000010 { break; } x := x + 1; } assert x == 100000000000000000000000000000000000000011; }",
        "method M() decreases * { var x := -100000000000000000000000000000000000000000; while x < -99999999999999999999999999999999999999990 decreases * { x := x + 1; } assert x == -99999999999999999999999999999999999999990; }",
        "method M(b: bool) decreases * { var j := 0; while true decreases * { if { case b => j := 0; case j > 10 => break; case j <= 10 => j := j + 1; } } assert j == 11; }",
        "method M(b: bool) decreases * { var j := 0; while decreases * { case b && j < 11 => j := j + 1; case !b && j < 12 => j := j + 1; } assert j <= 12; }",
    ] {
        let (exit, out) = verify_src(src);
        assert_eq!(exit, ExitValue::Success, "{src}\n{out}");
    }
    for src in [
        "method M() decreases * { var x := 0; while true decreases * { if x >= 11 { break; } x := x + 1; } assert x == 11; }",
        "method M() decreases * { var x := 0; while true decreases * { if !(x <= 10) { break; } x := x + 1; } assert x == 11; }",
        "method M() decreases * { var x := 0; while x <= 10 decreases * { x := x + 1; } assert x == 11; }",
        "method M() decreases * { var x := 20; while x >= 10 decreases * { x := x - 1; } assert x == 9; }",
        "method M() decreases * { var x := 0; while true decreases * { if x > 10 { break; } x := x + 2; } assert x <= 12; }",
        "method M() decreases * { var x := 0; while true decreases * { if x > 10 { break; } x := x + 2; } assert x <= 100; }",
        "method M() decreases * { var x := 1.0; while x < 10.0 decreases * { x := x + 1.0; } assert x <= 11.0; }",
        "method M() decreases * { var x := 0; while true decreases * { if !(x > 10) { x := x + 1; } else { break; } } assert x == 11; }",
        "method M() decreases * { var x := 0; while !(x >= 11) decreases * { x := x + 1; } assert x == 11; }",
        "method M() decreases * { var j := 0; while true decreases * { match j > 10 { case true => break; case false => j := j + 1; } } assert j == 11; }",
        "method M() decreases * { var j := 0; while true decreases * { assert j > 20 || true; if j <= 30 { j := j + 1; } else { break; } } assert j == 31; }",
        "method M() decreases * { var x := 3.5; while true decreases * { if x > 10.0 { break; } x := x + 1.0; } assert x <= 11.0; }",
    ] {
        let (exit, out) = verify_src(src);
        assert_eq!(exit, ExitValue::VerificationError, "{src}\n{out}");
    }
}

/// A wrong argument in an element of a collection is one error, at the argument.
#[test]
fn par_95_an_element_with_a_wrong_argument_is_one_error() {
    let decls =
        "type Pos = x: int | x > 0 witness 1 class C<T> { static function F(x: T): T { x } }";
    for src in [
        "method M() { var s := set x: int | 0 <= x < 3 :: C<Pos>.F(x); }",
        "method M() { var s := seq(3, i => C<Pos>.F(i)); }",
        "method M() { var s := map x: int | 0 <= x < 3 :: C<Pos>.F(x); }",
        "method M() { var s := map x: int | 0 <= x < 3 :: C<Pos>.F(x) := 1; }",
        "method M() { var s := map x: int | 0 <= x < 5 :: C<Pos>.F(x) := x; }",
        "method M() returns (s: set<Pos>) { s := set x: int | 0 <= x < 3; }",
        "method M() returns (s: set<Pos>) { s := set x: int | 0 <= x < 3 :: x; }",
        "method M() returns (s: seq<Pos>) { s := seq(3, i => i); }",
        "method M() returns (s: map<int, Pos>) { s := map x: int | 0 <= x < 3 :: x; }",
        "method M() returns (s: set<Pos>) { s := set x: int | 0 <= x < 3 :: C<Pos>.F(x); }",
        "method M() returns (s: iset<Pos>) { s := iset x: int | 0 <= x < 3 :: C<Pos>.F(x); }",
        "method M() returns (s: seq<Pos>) { s := [C<Pos>.F(0)]; }",
        "method M() returns (s: set<Pos>) { s := {C<Pos>.F(0)}; }",
        "method M() { var s := [C<Pos>.F(0)]; }",
        "method M() { var s := map[1 := C<Pos>.F(0)]; }",
        "method M() { var s := (C<Pos>.F(0), 1); }",
        "method M() { var s := multiset{C<Pos>.F(0)}; }",
        "method M(b: bool) { var s := if b then {C<Pos>.F(0)} else {}; }",
        "method M() { var f := (i: int) => C<Pos>.F(i); }",
        "method M(p: Pos) { var s := {p} + {C<Pos>.F(0)}; }",
    ] {
        let (exit, out) = verify_src(&format!("{decls}\n{src}"));
        assert!(out.contains("1 verified, 1 error\n"), "{src}\n{out}");
        assert_eq!(exit, ExitValue::VerificationError, "{src}\n{out}");
    }
}

/// As in Dafny, the existence check of `var t :| P` first tries values that the bounds in `P` give.
#[test]
fn a_such_that_declaration_tries_the_bounds_as_witnesses() {
    let decls = "type Pos = x: int | x > 0 witness 1 datatype T = A(x: int) | B";
    for src in [
        "method M() { var t :| t < 0; }",
        "method M() { var t :| t > 3; }",
        "method M() { var t: int :| t < 0; }",
        "method M() { var t: nat :| t > 3; }",
        "method M() { var t: Pos :| t > 3; }",
        "method M() { var t :| t == 5; }",
        "method M() { var t :| 3 < t < 9; }",
        "method M() { var t :| t > 3 && t % 2 == 0; }",
        "method M() { var t: bool :| t; }",
        "method M() { var t: T :| t.B?; }",
        "method M() { var t; t :| t < 0; }",
        "method M(s: set<int>) requires s != {} { var t :| t in s; }",
        "method M() { var t :| 0 - t > 5; }",
        "method M() { var t :| t + 1 > 5; }",
        "method M() { var t :| t <= -4; }",
        "method M() { var t :| 10 < t; }",
        "method M() { var t :| t != 7; }",
        "method M() { var t :| t < -100000; }",
    ] {
        let (exit, out) = verify_src(&format!("{decls}\n{src}"));
        assert_eq!(exit, ExitValue::Success, "{src}\n{out}");
    }
    for src in [
        "method M() { var t :| t < 0 && t > 0; }",
        "method M() { var t: nat :| t < 0; }",
        "method M(s: set<int>) { var t :| t in s; }",
    ] {
        let (exit, out) = verify_src(&format!("{decls}\n{src}"));
        assert_eq!(exit, ExitValue::VerificationError, "{src}\n{out}");
    }
}

/// The type of an expression is its last type: a later use can widen `nat` to `int`, and an update
/// of a datatype value does not keep the constraint of a subset type.
#[test]
fn a_widened_type_is_not_trusted() {
    let decls = "type E = x: int | x % 2 == 0 ghost predicate EvenNat(n: nat) { n % 2 == 0 } ghost predicate TrueInt(x: int) { true } ghost predicate GE(e: E) { e % 2 == 0 } datatype B = Bb(t: int) type SB = b: B | b.t == 0 witness Bb(0) ghost predicate GB(b: SB) { b.t == 0 } type S3 = s: seq<int> | |s| == 3 witness [1,2,3] ghost predicate G3(s: S3) { |s| == 3 } ghost predicate GN(s: seq<nat>) { forall i :: 0 <= i < |s| ==> s[i] >= 0 } type M1 = m: map<int,int> | 1 in m witness map[1 := 1] ghost predicate GM(m: M1) { 1 in m } type ST = s: set<int> | |s| > 0 witness {1} ghost predicate GS(s: ST) { |s| > 0 }";
    for src in [
        "method M() { assert forall n :: GE(n) || true; }",
        "method M() { ghost var s := iset n | EvenNat(n) && n == 3 :: n; }",
    ] {
        // The pinned nightly infers the base domain. 4.11 inferred the
        // subset, which is still correct when the refresh is disabled.
        let text = format!("{decls}\n{src}");
        let (exit, out) = verify_src_with(
            &text,
            &["--type-system-refresh=false", "--general-newtypes=false"],
        );
        assert_eq!(exit, ExitValue::Success, "{src}\n{out}");
        assert_error_lines(&text, &[2]);
    }
    for src in [
        "method M() { assert forall n: E :: GE(n) || true; }",
        "method M() { ghost var s := iset n: nat | EvenNat(n) && n == 3 :: n; }",
    ] {
        let (exit, out) = verify_src(&format!("{decls}\n{src}"));
        assert_eq!(exit, ExitValue::Success, "{src}\n{out}");
    }
    for src in [
        "method M() { assert forall n :: EvenNat(n) ==> TrueInt(n); }",
        "method M() { assert forall n :: GE(n) ==> TrueInt(n); }",
        "method M(b: SB) { ghost var x := GB(b.(t := 1)); }",
        "method M(b: SB) { var c := b.(t := 1); ghost var x := GB(c); }",
        "method M(n: nat) { ghost var x := EvenNat(n - 1); }",
        "method M(b: SB) { ghost var x := GB(var q := b; q.(t := 4)); }",
        "method M() { ghost var x := forall n :: n == -1 && EvenNat(if true then n else n) ==> TrueInt(n); }",
        "method M() { ghost var x := forall n :: n == -1 && EvenNat((n, 1).0) ==> TrueInt(n); }",
        "method M() { ghost var x := forall n :: n == -1 && EvenNat([n][0]) ==> TrueInt(n); }",
        "method M() { ghost var x := forall n :: n == -1 && EvenNat(var q := n; q) ==> TrueInt(n); }",
    ] {
        let (exit, out) = verify_src(&format!("{decls}\n{src}"));
        assert_eq!(exit, ExitValue::VerificationError, "{src}\n{out}");
    }
}

/// A value of a subset type is always a value of each base type, and not the opposite.
#[test]
fn a_value_of_a_subset_type_is_a_value_of_its_base_types() {
    let decls = "type A = x: int | 0 <= x witness 1 type B = y: A | y < 100 witness 2 type C = z: B | z % 2 == 0 witness 4 type N = n: nat | n < 9 type Em = x: int | false witness * type Em2 = x: Em | true witness * type G<T> = s: seq<T> | |s| > 0 witness * type H = g: G<A> | |g| < 9 witness * predicate PA(a: A) { true } predicate PB(a: B) { true } predicate PN(n: nat) { true } predicate PE(e: Em) { true } predicate PG(g: G<A>) { true } predicate PGI(g: G<int>) { true } predicate PSA(s: seq<A>) { true } predicate PSB(s: seq<B>) { true }";
    for src in [
        "method M(b: B) { var a: A := b; var r := PA(b); }",
        "method M(c: C) { var a: A := c; var b: B := c; var r := PA(c) && PB(c); }",
        "method M(n: N) { var a: nat := n; var r := PN(n); }",
        "method M(e: Em2) { var x: Em := e; }",
        "method M(h: H) { var r := PG(h) && PGI(h) && PSA(h); }",
    ] {
        let (exit, out) = verify_src(&format!("{decls}\n{src}"));
        assert_eq!(exit, ExitValue::Success, "{src}\n{out}");
    }
    for src in [
        "method M(a: A) { var b: B := a; }",
        "method M(a: A) { var b := PB(a); }",
        "method M(n: nat) { var b: N := n; }",
        "method M(h: H) { var r := PSB(h); }",
        "method M(b: B) { var r := PA(b - 50); }",
        "method M(s: seq<A>) { var r := PSB(s); }",
    ] {
        let (exit, out) = verify_src(&format!("{decls}\n{src}"));
        assert_eq!(exit, ExitValue::VerificationError, "{src}\n{out}");
    }
}

/// The members that a refining module inherits use the consts and the functions that it defines.
#[test]
#[allow(clippy::too_many_lines)]
fn inherited_members_use_the_definitions_of_the_refinement() {
    let base = "abstract module A { const k: int method M() ensures k == k { } function F(): int { k } lemma L() ensures F() == k { } method P() returns (r: int) ensures r == k { r := k; } }";
    for (src, exit_value, count) in [
        (
            "module B refines A { const k := 5 method T() { L(); assert F() == 5; } }",
            ExitValue::Success,
            "4 verified, 0 errors",
        ),
        (
            "module B refines A { const k := 5 method T() { var r := P(); assert r == 5; } }",
            ExitValue::Success,
            "4 verified, 0 errors",
        ),
        (
            "module B refines A { const k := 5 method T() { var r := P(); assert r == k; } }",
            ExitValue::Success,
            "4 verified, 0 errors",
        ),
        (
            "module B refines A { const k: int := 5 method T() { var r := P(); assert r == 5; } }",
            ExitValue::Success,
            "4 verified, 0 errors",
        ),
        (
            "module B refines A { const k := 5 } method T() { var r := B.P(); assert r == 5; }",
            ExitValue::Success,
            "4 verified, 0 errors",
        ),
        (
            "module B refines A { } method T() { var r := B.P(); assert r == B.k; }",
            ExitValue::Success,
            "4 verified, 0 errors",
        ),
        (
            "abstract module D refines A { method Z() { assert F() == k; } } module E refines D { const k := 7 method T() { assert F() == 7; } }",
            ExitValue::Success,
            "5 verified, 0 errors",
        ),
        (
            "module B refines A { const k := 5 method T() { assert F() == 6; } }",
            ExitValue::VerificationError,
            "3 verified, 1 error",
        ),
        (
            "abstract module D refines A { method Z() { assert F() == k; } } module E refines D { const k := 7 method T() { assert F() == 8; } }",
            ExitValue::VerificationError,
            "4 verified, 1 error",
        ),
    ] {
        let (exit, out) = verify_src(&format!("{base}\n{src}"));
        assert_eq!(exit, exit_value, "{src}\n{out}");
        assert!(out.contains(count), "{src}\n{out}");
    }
    let base = "module I { function V(): int { 1 } } module I2 { function V(): int { 1 } } abstract module A { import J = I function G(): int function F(): int { G() + 1 } method M() returns (r: int) ensures r == F() { r := F(); } lemma L() ensures F() == G() + 1 { assert G() == G(); } function Y(): int { J.V() } method YY() { assert Y() == J.V(); } }";
    for (src, exit_value, count) in [
        (
            "module B refines A { function G(): int { 4 } method T() { assert F() == 5; } }",
            ExitValue::Success,
            "4 verified, 0 errors",
        ),
        (
            "module B refines A { function G(): int { 4 } method T() { var r := M(); assert r == 5; } }",
            ExitValue::Success,
            "4 verified, 0 errors",
        ),
        (
            "module B refines A { function G(): int ensures G() > 3 { 4 } method T() { L(); assert F() == 5; } }",
            ExitValue::Success,
            "5 verified, 0 errors",
        ),
        (
            "module B refines A { function G(): int { 4 } } method T() { assert B.F() == 5; }",
            ExitValue::Success,
            "4 verified, 0 errors",
        ),
        (
            "module B refines A { function G(): int { 4 } } module C refines B { } method T() { assert C.F() == 5; }",
            ExitValue::Success,
            "4 verified, 0 errors",
        ),
        (
            "module B refines A { function G(): int { 4 } method T() { L(); assert F() == 6; } }",
            ExitValue::VerificationError,
            "3 verified, 1 error",
        ),
    ] {
        let (exit, out) = verify_src(&format!("{base}\n{src}"));
        assert_eq!(exit, exit_value, "{src}\n{out}");
        assert!(out.contains(count), "{src}\n{out}");
    }
    let base = "module I { function V(): int { 1 } } module I2 { function V(): int { 1 } } abstract module A { import J = I const k: int method M() returns (r: int) ensures r == k { r := k; assert r == k; } function F(n: nat): int decreases n { if n == 0 then k else F(n - 1) } lemma L(n: nat) ensures F(n) == k { if n > 0 { L(n - 1); } } method H(x: int) requires x > 0 { } method K() { H(3); } class C { method Q() { H(4); } method R() ensures 1 < 2 { assert F(0) == k; } } }";
    for (src, exit_value, count) in [
        (
            "module B refines A { const k := 5 method T() { assert F(0) == 5; } }",
            ExitValue::Success,
            "7 verified, 0 errors",
        ),
        (
            "module B refines A { const k := 5 method T() { L(3); assert F(3) == 5; } }",
            ExitValue::Success,
            "7 verified, 0 errors",
        ),
        (
            "module B refines A { const k := 5 method T() { L(3); assert F(3) == 6; } }",
            ExitValue::VerificationError,
            "6 verified, 1 error",
        ),
    ] {
        let (exit, out) = verify_src(&format!("{base}\n{src}"));
        assert_eq!(exit, exit_value, "{src}\n{out}");
        assert!(out.contains(count), "{src}\n{out}");
    }
}

/// The count of verified procedures: Boogie counts the check of a literal of a type with a
/// constraint, and Dafny makes no check for a field that a pattern reads or for a value that
/// already has a base type.
#[allow(clippy::too_many_lines)]
#[test]
fn the_count_includes_the_checks_that_dafny_makes() {
    let base = "newtype u8 = x: int | 0 <= x < 256 newtype I = int newtype R = x: real | x > 1.0 witness 2.0 newtype RR = real type E = x: int | x > 3 witness 4 datatype O = N | S(n: int) type OO = o: O | o.S? witness S(1)";
    for (src, exit_value, count) in [
        (
            "method M(n: I) { if n == 0 { } }",
            ExitValue::Success,
            "with 4 verified, 0 errors",
        ),
        (
            "method M(n: R) { if n == 2.0 { } }",
            ExitValue::Success,
            "with 5 verified, 0 errors",
        ),
        (
            "method M(n: RR) { if n == 2.0 { } }",
            ExitValue::Success,
            "with 4 verified, 0 errors",
        ),
        (
            "method M(n: E) { if n == 5 { } }",
            ExitValue::Success,
            "with 4 verified, 0 errors",
        ),
        (
            "method M(n: E) { match n case 5 => case _ => }",
            ExitValue::Success,
            "with 5 verified, 0 errors",
        ),
        (
            "method M(n: E) { var x := match n case 5 => 1 case _ => 2; }",
            ExitValue::Success,
            "with 5 verified, 0 errors",
        ),
        (
            "function F(n: nat): int { match n case 5 => 1 case _ => 2 }",
            ExitValue::Success,
            "with 5 verified, 0 errors",
        ),
        (
            "function F(n: u8): int { match n case 5 => 1 case _ => 2 }",
            ExitValue::Success,
            "with 5 verified, 0 errors",
        ),
        (
            "function F(p: O): int { match p case N => 1 case S(k) => k }",
            ExitValue::Success,
            "with 4 verified, 0 errors",
        ),
        (
            "function F(p: O): int { if p.S? then p.n else 3 }",
            ExitValue::Success,
            "with 5 verified, 0 errors",
        ),
        (
            "method M(p: O) { var x := match p case N => 1 case S(k) => k; }",
            ExitValue::Success,
            "with 4 verified, 0 errors",
        ),
        (
            "method M(p: O) { if p.S? { var x := p.n; } }",
            ExitValue::Success,
            "with 5 verified, 0 errors",
        ),
        (
            "method M(p: seq<O>) { if |p| > 0 { match p[0] case N => case S(k) => print k; } }",
            ExitValue::Success,
            "with 5 verified, 0 errors",
        ),
        (
            "method M(p: (O, O)) { match p case (S(1), S(k)) => print k; case _ => }",
            ExitValue::Success,
            "with 4 verified, 0 errors",
        ),
        (
            "method M(n: u8) { var b := n < 5 || n == 7; }",
            ExitValue::Success,
            "with 5 verified, 0 errors",
        ),
        (
            "method M() { var a := 5 as u8; }",
            ExitValue::Success,
            "with 5 verified, 0 errors",
        ),
        (
            "method M(n: bv8) { match n case 5 => case _ => }",
            ExitValue::Success,
            "with 4 verified, 0 errors",
        ),
        (
            "method M(n: u8) requires n == 1 { }",
            ExitValue::Success,
            "with 5 verified, 0 errors",
        ),
        (
            "function F(n: u8): bool { n == 1 }",
            ExitValue::Success,
            "with 5 verified, 0 errors",
        ),
        (
            "function F(n: u8): bool requires n != 1 { true }",
            ExitValue::Success,
            "with 5 verified, 0 errors",
        ),
        (
            "const K: nat := 3 method M(n: nat) { match n case K => case _ => }",
            ExitValue::Success,
            "with 6 verified, 0 errors",
        ),
        (
            "const K: u8 := 3 method M(n: u8) { match n case K => case _ => }",
            ExitValue::Success,
            "with 6 verified, 0 errors",
        ),
        (
            "const K := 3 method M(n: int) { match n case K => case _ => }",
            ExitValue::Success,
            "with 4 verified, 0 errors",
        ),
        (
            "method M(p: O) { var S(k) := p; }",
            ExitValue::VerificationError,
            "with 4 verified, 1 error",
        ),
        (
            "method M(p: O) { var x := match p case S(k) => k; }",
            ExitValue::VerificationError,
            "with 4 verified, 1 error",
        ),
        (
            "method M(p: O) { match p case N => print p.n; case S(k) => print k; }",
            ExitValue::VerificationError,
            "with 4 verified, 1 error",
        ),
    ] {
        let (exit, out) = verify_src(&format!("{base}\n{src}"));
        assert_eq!(exit, exit_value, "{src}\n{out}");
        assert!(out.contains(count), "{src}\n{out}");
    }
    let base = "type A = x: int | 0 <= x witness 1 type B = y: A | y < 100 witness 2 type C = z: B | z % 2 == 0 witness 4 type N = n: nat | n < 9 type Em = x: int | false witness * type Em2 = x: Em | true witness * type G<T> = s: seq<T> | |s| > 0 witness * type H = g: G<A> | |g| < 9 witness * predicate PA(a: A) { true } predicate PB(a: B) { true } predicate PN(n: nat) { true } predicate PE(e: Em) { true } predicate PG(g: G<A>) { true } predicate PGI(g: G<int>) { true } predicate PSA(s: seq<A>) { true } predicate PSB(s: seq<B>) { true }";
    for (src, exit_value, count) in [
        (
            "method M(b: B) { var a: A := b; var r := PA(b); }",
            ExitValue::Success,
            "with 4 verified, 0 errors",
        ),
        (
            "method M(c: C) { var a: A := c; var b: B := c; var r := PA(c) && PB(c); }",
            ExitValue::Success,
            "with 4 verified, 0 errors",
        ),
        (
            "method M(n: N) { var a: nat := n; var r := PN(n); }",
            ExitValue::Success,
            "with 4 verified, 0 errors",
        ),
        (
            "method M(a: A) { var b: B := a; }",
            ExitValue::VerificationError,
            "with 4 verified, 1 error",
        ),
        (
            "method M(e: Em2) { var x: Em := e; }",
            ExitValue::Success,
            "with 4 verified, 0 errors",
        ),
        (
            "method M(s: seq<C>) { var r := PSA(s) && PSB(s); }",
            ExitValue::Success,
            "with 4 verified, 0 errors",
        ),
    ] {
        let (exit, out) = verify_src(&format!("{base}\n{src}"));
        assert_eq!(exit, exit_value, "{src}\n{out}");
        assert!(out.contains(count), "{src}\n{out}");
    }
}
