//! Implicit type checks, type tests and other obligations of expressions. The expected errors are
//! those of Dafny 4.11.0.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

/// Verifies `src` and returns the line and text of each error, sorted, without duplicates.
fn errors(options: &[&str], src: &str) -> (ExitValue, Vec<(usize, String)>) {
    let mut args = vec!["verify", "--no-cache"];
    args.extend_from_slice(options);
    args.push("--stdin");
    let opts = parse_cli_args(args).expect("parse options");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, Some(src.to_owned()), &mut out);
    let out = String::from_utf8_lossy(&out).into_owned();
    let mut found: Vec<(usize, String)> = out
        .lines()
        .filter_map(|l| {
            let (position, text) = l.split_once("): Error: ")?;
            let (_, position) = position.rsplit_once('(')?;
            let (line, _) = position.split_once(',')?;
            Some((line.parse().ok()?, text.to_owned()))
        })
        .collect();
    found.sort();
    found.dedup();
    (exit, found)
}

fn check(options: &[&str], src: &str, expected: &[(usize, &str)]) {
    let (exit, found) = errors(options, src);
    let found: Vec<(usize, &str)> = found.iter().map(|(l, t)| (*l, t.as_str())).collect();
    assert_eq!(found, expected);
    let is_verified = expected.is_empty();
    assert_eq!(exit == ExitValue::Success, is_verified, "{exit:?}");
}

/// Each implicit or explicit downcast needs a proof of the dynamic type.
#[test]
fn reference_downcasts_need_the_dynamic_type() {
    let src = r"
trait T extends object { }
trait U extends T { }
class K extends U { var n: int }
class G<A> extends T { var a: A constructor(a: A) { this.a := a; } }
method P(k: K) {}
function FO(o: object): C { o }
class C { var f: K constructor(f: K) { this.f := f; } }
method M1(o: object) { P(o); }
method M2(o: object) returns (k: K) { k := o; }
method M3(o: object) returns (k: K) { return o; }
method M4(o: object) requires o is K { var k: K := o; }
method M5(o: object?) { var k: K? := o; }
method M6(o: object?) requires o == null { var k: K? := o; }
method M7(o: object, c: C) modifies c { c.f := o; }
method M8(o: object, a: array<K>) requires a.Length > 0 modifies a { a[0] := o; }
method M9(t: T) { var u: U := t; }
method N1(t: T) requires t is U { var u: U := t; var t2: T := u; var o: object := t; }
method N2(k: K) { var o: object := k; var l: K := o; var m := o as K; }
method N3(o: object) { var a := o as array<int>; }
method N4(o: object) { var g := o as G<int>; }
method N5(g: G<int>) { var t: T := g; var h: G<int> := t; }
method N6(t: T) { if t is K { var k := t as K; } else { var k := t as K; } }
function N7(o: object): K { var k: K := o; k }
method N8(s: set<object>) { var t: set<K> := s; }
method N9(s: seq<object>) requires forall o <- s :: o is K { var t: seq<K> := s; }
method O1(o: object?) { var k: K? := o as K?; }
method O2(o: object) { if o is K && (o as K).n == 3 { } assert o is K ==> (o as K).n == (o as K).n; }
";
    check(
        &[],
        src,
        &[
            (
                7,
                "value of expression (of type 'object') is not known to be an instance of type 'C'",
            ),
            (
                9,
                "value of expression (of type 'object') is not known to be an instance of type 'K'",
            ),
            (
                10,
                "value of expression (of type 'object') is not known to be an instance of type 'K'",
            ),
            (
                11,
                "value of expression (of type 'object') is not known to be an instance of type 'K'",
            ),
            (
                13,
                "value of expression (of type 'object?') is not known to be an instance of type 'K?'",
            ),
            (
                15,
                "value of expression (of type 'object') is not known to be an instance of type 'K'",
            ),
            (
                16,
                "value of expression (of type 'object') is not known to be an instance of type 'K'",
            ),
            (
                17,
                "value of expression (of type 'T') is not known to be an instance of type 'U'",
            ),
            (
                20,
                "value of expression (of type 'object') is not known to be an instance of type 'array<int>'",
            ),
            (
                21,
                "value of expression (of type 'object') is not known to be an instance of type 'G<int>'",
            ),
            (
                23,
                "value of expression (of type 'T') is not known to be an instance of type 'K'",
            ),
            (
                24,
                "value of expression (of type 'object') is not known to be an instance of type 'K'",
            ),
            (
                25,
                "value of expression (of type 'set<object>') is not known to be an instance of type 'set<K>'",
            ),
            (
                26,
                "value of expression (of type 'seq<object>') is not known to be an instance of type 'seq<K>'",
            ),
            (
                27,
                "value of expression (of type 'object?') is not known to be an instance of type 'K?'",
            ),
        ],
    );
}

/// A type test includes the type arguments, and a trait has no known set of classes.
#[test]
fn type_tests_compare_type_arguments() {
    let src = r"
trait T extends object { }
trait U extends T { }
class K extends U { }
class G<A> { }
trait GT<A> extends object { }
class GK<B> extends GT<seq<B>> { }
method X1(o: object) requires o is K { var t: T := o; }
method X2(o: object) requires o is U { var t: T := o; }
method X3(o: object) requires o is K { var u: U := o; }
method X4(o: object, u: U) requires o == u { var t: T := o; }
method X5<A>(g: G<int>) { var o: object := g; var h := o as G<A>; }
method X6<A>(g: G<A>) { var o: object := g; var h := o as G<A>; }
method X7(g: G<int>) { var o: object := g; var h := o as G<bool>; }
method X8(g: GK<int>) { var o: object := g; var h := o as GT<seq<int>>; }
method X9(g: GK<int>) { var o: object := g; var h := o as GT<seq<bool>>; }
method Y1(g: G<nat>) { var o: object := g; var h := o as G<int>; }
method Y2(t: T) ensures t is K || !(t is K) { }
method Y3(t: T) { assert t is K; }
method Y4(k: K) { var o: object := k; assert o is T; assert o is U; }
method Y5(s: seq<K>) { var t: seq<object> := s; var u: seq<K> := t; }
method Y6(a: array<K>) { var o: object := a; var b := o as array<K>; }
method Y7(a: array<K>) { var o: object := a; var b := o as array<T>; }
";
    check(
        &[],
        src,
        &[
            (
                12,
                "value of expression (of type 'object') is not known to be an instance of type 'G<A>'",
            ),
            (
                14,
                "value of expression (of type 'object') is not known to be an instance of type 'G<bool>'",
            ),
            (
                16,
                "value of expression (of type 'object') is not known to be an instance of type 'GT<seq<bool>>'",
            ),
            (
                17,
                "value of expression (of type 'object') is not known to be an instance of type 'G<int>'",
            ),
            (19, "assertion might not hold"),
            (
                23,
                "value of expression (of type 'object') is not known to be an instance of type 'array<T>'",
            ),
        ],
    );
}

/// Fields, elements, bound variables and results keep the dynamic type of their value.
#[test]
fn values_carry_their_dynamic_type() {
    let src = r"
trait T extends object { }
class K extends T { var n: int }
class K2 extends T { }
class G<A> { var a: A  var g: G?<A>  var arr: array<A> constructor(a: A) { this.a := a; g := null; arr := new A[0]; } }
class H { var g: G<int> constructor(g: G<int>) { this.g := g; } }
method A1() { var t: T := new K2; assert t is K; }
method A2() { var t: T := new K2; assert !(t is K); }
method A3() { var t: T? := null; assert t is K?; assert !(t is K); }
method A4() { ghost var b := forall k: K :: (k as object) is K; assert b; }
lemma L1() ensures forall k: K :: (k as object) is K { }
method A5(o: object) { L1(); assert o is K; }
function F1(k: K): int ensures (k as object) is K { 1 }
method A6(o: object) requires o is K2 { assert F1(o as K) == 1; assert false; }
method A7(g: G<int>) { var o: object := g.arr; var a := o as array<int>; var p: object? := g.g; var h := p as G?<int>; }
method A8(g: G<int>) { var o: object := g.arr; var a := o as array<bool>; }
method A9(h: H) { var o: object := h.g; var g := o as G<int>; }
method B1<X>(g: G<X>) { var o: object := g.arr; var a := o as array<X>; }
method B2<X, Y>(g: G<X>) { var o: object := g; var a := o as G<Y>; }
ghost function F2<X>(o: object): bool { o is G<X> }
method B3(g: G<int>, h: G<nat>) { assert F2<int>(g); assert F2<nat>(h); }
method B4(g: G<int>) { assert F2<nat>(g); }
method B5(g: G<int>) { assert F2<bool>(g); }
method B6(s: seq<K>, i: nat) requires i < |s| { var o: object := s[i]; var k := o as K; }
method B7(m: map<int, K>) requires 1 in m { var o: object := m[1]; var k: K := o; }
method B8(a: array<K>) requires a.Length > 0 { var o: object := a[0]; var k: K := o; }
method B9(s: set<K>) requires s != {} { var o :| o in s; var p: object := o; assert p is K; }
datatype DT = DT(k: K, t: T)
method C1(d: DT) { var o: object := d.k; var k: K := o; var x: object := d.t; assert x is T; }
method C2(d: DT) { var k: K := d.t; }
function F3(o: object): K requires o is K { o }
function F4(t: T): int { 0 }
method C3(o: object) { var x := F4(o); }
method C4(k: K) { var x := F4(k); }
method C5() returns (k: K) { k := new K; var o: object := k; assert o is K; }
method C6(ts: seq<T>) requires forall t <- ts :: t is K { ghost var ks: seq<K> := ts; }
method C7(f: K -> int, t: T) { var x := f(t); }
method C8(p: (K, int)) { var o: object := p.0; assert o is K; }
method C9(m: map<int, object>) { var n: map<int, K> := m; }
method D1(m: multiset<K>, k: K) { var n: multiset<object> := m; }
iterator It(n: int) yields (y: int) { }
method D2(i: It) { var o: object := i; var j := o as It; }
class S { static function Id(s: S): S { s } method Me() returns (o: object) ensures o is S { o := this; } }
";
    check(
        &[],
        src,
        &[
            (7, "assertion might not hold"),
            (12, "assertion might not hold"),
            (
                14,
                "value of expression (of type 'object') is not known to be an instance of type 'K'",
            ),
            (
                16,
                "value of expression (of type 'object') is not known to be an instance of type 'array<bool>'",
            ),
            (
                19,
                "value of expression (of type 'object') is not known to be an instance of type 'G<Y>'",
            ),
            (22, "assertion might not hold"),
            (23, "assertion might not hold"),
            (
                30,
                "value of expression (of type 'T') is not known to be an instance of type 'K'",
            ),
            (
                33,
                "value of expression (of type 'object') is not known to be an instance of type 'T'",
            ),
            (
                36,
                "value of expression (of type 'seq<T>') is not known to be an instance of type 'seq<K>'",
            ),
            (
                37,
                "value of expression (of type 'T') is not known to be an instance of type 'K'",
            ),
            (
                39,
                "value of expression (of type 'map<int, object>') is not known to be an instance of type 'map<int, K>'",
            ),
        ],
    );
}

/// All forms of assignment check the type of the value.
#[test]
#[allow(clippy::too_many_lines)]
fn assignments_check_the_dynamic_type() {
    let src = r"
trait T extends object { method Get() returns (o: object)  function FO(): object { this } }
class K extends T { var n: int  method Get() returns (o: object) { o := this; } }
class B<A> { var v: A  constructor(v: A) { this.v := v; } }
method MO() returns (o: object) { o := new K; }
method MK() returns (k: K) { k := new K; }
method P1() { var k: K := MO(); }
method P2() returns (k: K) { k := MO(); }
method P3(c: K) { var k: K; k := c.Get(); }
method P4(c: K) { var k: K; k := MO(); }
method P5() { var o: object := MK(); var k: K := o; }
method P6(s: set<object>) requires s != {} { var k: K :| k in s; }
method P7(s: set<object>) { ghost var t := set k: K | k in s; assert forall k <- t :: k in s; }
method P8(o: object, p: object) { var k: K, l: T := o, p; }
method P9(o: object, p: object) { var k: K; var l: T; k, l := o, p; }
method Q1(b: B<K>, o: object) modifies b { b.v := o; }
method Q2(o: object) { var b := new B<K>(o); }
method Q4(o: object) { }
method Q5(o: object) returns (k: K, i: int) { return o, 1; }
method Q6(o: object) returns (k: K, i: int) { i := 1; k := o; if i == 1 { return; } }
function Q7(o: object): K { o }
function Q8(o: object, b: bool): K requires b ==> o is K { if b then o else new_K() }
function {:axiom} new_K(): K
method R2(f: () -> object) { var k: K := f(); }
method R5(o: object?) { var t: object := o; }
method R6(o: object?) requires o != null { var t: object := o; }
method R7(k: K) { var o: object := k.FO(); var l: K := o; }
method R9(o: object, n: nat) { var i := 0; var x: object := o; while i < n { i := i + 1; x := o; } var k: K := x; }
method S1(o: object) requires o is K { var i := 0; var x: object := o; while i < 10 invariant x is K { i := i + 1; x := o; } var k: K := x; }
method S2(o: object, i: int) requires i > 0 ==> o is K { if i > 0 { var k: K := o; } else { var k: K := o; } }
method S3(k: K) modifies k { k.n := 1; var o: object := k; label L: k.n := 2; assert old@L(k.n) == 1; assert o is K; }
method S4() { var k := new K; var o: object := k; k.n := 3; assert (o as K).n == 3; }
lemma S5(o: object) requires o is K ensures (o as K).n == (o as K).n { }
method S6(o: object, c: K) { if o == c { var k: K := o; } }
";
    check(
        &[],
        src,
        &[
            (
                7,
                "value of expression (of type 'object') is not known to be an instance of type 'K'",
            ),
            (
                8,
                "value of expression (of type 'object') is not known to be an instance of type 'K'",
            ),
            (
                9,
                "value of expression (of type 'object') is not known to be an instance of type 'K'",
            ),
            (
                10,
                "value of expression (of type 'object') is not known to be an instance of type 'K'",
            ),
            (
                12,
                "cannot establish the existence of LHS values that satisfy the such-that predicate",
            ),
            (
                14,
                "value of expression (of type 'object') is not known to be an instance of type 'K'",
            ),
            (
                14,
                "value of expression (of type 'object') is not known to be an instance of type 'T'",
            ),
            (
                15,
                "value of expression (of type 'object') is not known to be an instance of type 'K'",
            ),
            (
                15,
                "value of expression (of type 'object') is not known to be an instance of type 'T'",
            ),
            (
                16,
                "value of expression (of type 'object') is not known to be an instance of type 'K'",
            ),
            (
                17,
                "value of expression (of type 'object') is not known to be an instance of type 'K'",
            ),
            (
                19,
                "value of expression (of type 'object') is not known to be an instance of type 'K'",
            ),
            (
                20,
                "value of expression (of type 'object') is not known to be an instance of type 'K'",
            ),
            (
                21,
                "value of expression (of type 'object') is not known to be an instance of type 'K'",
            ),
            (
                24,
                "value of expression (of type 'object') is not known to be an instance of type 'K'",
            ),
            (
                25,
                "value of expression (of type 'object?') is not known to be an instance of type 'object', because it might be null",
            ),
            (
                28,
                "value of expression (of type 'object') is not known to be an instance of type 'K'",
            ),
            (
                30,
                "value of expression (of type 'object') is not known to be an instance of type 'K'",
            ),
        ],
    );
}

/// A trait that does not extend `object` can hold a datatype value.
#[test]
fn non_reference_traits_need_a_type_test() {
    let src = r"
trait V { const n: int }
datatype D extends V = D1 | D2
class C extends V { }
trait R extends V, object { }
method Z1(v: V) { var d := v as D; }
method Z2(d: D) { var v: V := d; var e := v as D; }
method Z3(c: C) { var v: V := c as V; var e := v as C; }
method Z5(v: V) requires v is D { var d: D := v as D; }
method Z6(d: D) { assert (d as V) is D; assert (d as V) is C; }
";
    check(
        &["--general-traits=datatype", "--type-system-refresh"],
        src,
        &[
            (
                6,
                "value of expression (of type 'V') is not known to be an instance of type 'D'",
            ),
            (10, "assertion might not hold"),
        ],
    );
}

/// Out-parameters, arguments of generic members, displays and array initializers.
#[test]
fn call_results_and_generic_arguments_are_checked() {
    let src = r"
method MI() returns (r: int) ensures r == -1 { r := -1; }
method Y1() { var n: nat := MI(); assert false; }
method Y2() { var n: nat; n := MI(); assert false; }
class N { var f: nat }
method Y3(c: N) modifies c { c.f := MI(); assert false; }
method Y4(a: array<nat>) requires a.Length > 0 modifies a { a[0] := MI(); }
method Id<A>(x: A) returns (y: A) ensures x == y { y := x; }
method Y5() { var n: nat := Id(-1); assert false; }
method Y6(k: nat) { var n: nat := Id(k); }
method Y7() { var n := Id<nat>(-1); }
function FI<A>(x: A): A { x }
method Y8() { var n: nat := FI(-1); }
method Y9() { var n := FI<nat>(-1); }
class Box<A> { var v: A  constructor(v: A) ensures this.v == v { this.v := v; }  method Set(v: A) modifies this ensures this.v == v { this.v := v; }  function Same(a: A): A { a }  method Get() returns (r: A) ensures r == v { r := v; } }
method Z1() { var b := new Box<nat>(-1); }
method Z2(b: Box<nat>) modifies b { b.Set(-1); }
method Z3(b: Box<nat>) { var x := b.Same(-1); }
method Z4(b: Box<int>) { var n: nat := b.Get(); }
method Z5(b: Box<nat>) { var n: nat := b.Get(); assert n >= 0; }
trait Tr<X> extends object { method Put(x: X)  }
class Cl extends Tr<nat> { method Put(x: nat) { } }
method Z6(c: Cl, t: Tr<nat>) { t.Put(-1); }
method Z7(c: Cl) { c.Put(-1); }
lemma LG<A>(x: A) { }
function Z8(): int { LG<nat>(-1); 0 }
datatype Opt<A> = None | Some(v: A)
method Z9() { var o: Opt<nat> := Some(-1); }
method ZA(i: int) { var o := Some(i); var p: Opt<nat> := o; }
method ZB() { var s: seq<nat> := [-1]; }
method ZC() { var a := new nat[1] [-1]; }
method ZD() { }
";
    check(
        &[],
        src,
        &[
            (3, "value does not satisfy the subset constraints of 'nat'"),
            (4, "value does not satisfy the subset constraints of 'nat'"),
            (6, "value does not satisfy the subset constraints of 'nat'"),
            (7, "value does not satisfy the subset constraints of 'nat'"),
            (9, "value does not satisfy the subset constraints of 'nat'"),
            (11, "value does not satisfy the subset constraints of 'nat'"),
            (13, "value does not satisfy the subset constraints of 'nat'"),
            (14, "value does not satisfy the subset constraints of 'nat'"),
            (16, "value does not satisfy the subset constraints of 'nat'"),
            (17, "value does not satisfy the subset constraints of 'nat'"),
            (18, "value does not satisfy the subset constraints of 'nat'"),
            (19, "value does not satisfy the subset constraints of 'nat'"),
            (23, "value does not satisfy the subset constraints of 'nat'"),
            (24, "value does not satisfy the subset constraints of 'nat'"),
            (26, "value does not satisfy the subset constraints of 'nat'"),
            (28, "value does not satisfy the subset constraints of 'nat'"),
            (
                29,
                "value of expression (of type 'Opt<int>') is not known to be an instance of type 'Opt<nat>'",
            ),
            (30, "value does not satisfy the subset constraints of 'nat'"),
            (31, "value does not satisfy the subset constraints of 'nat'"),
        ],
    );
}

/// Shift amounts, multiset counts, arguments of function values and constructors, and lemma calls.
#[test]
fn partial_operators_have_obligations() {
    let src = r"
method S1(x: bv8) { var y := x << 9; }
method S3(x: bv8) { var y := x << 300; }
method S4(x: bv8, n: nat) requires n <= 8 { var y := x << n; }
method S6(x: bv8, s: bv4) { var y := x << s; }
method S8(x: bv8) ensures x << 256 == x { }
method S9(x: bv4, n: nat) requires n <= 4 { var y := x >> n; }
method SA(x: bv0, n: int) { var y := x << n; }
method T1(m: multiset<int>) { var n := m[3 := -1]; }
method T2(m: multiset<int>, k: nat) { var n := m[3 := k]; }
method T3(m: multiset<int>, k: int) { var n := m[3 := k]; assert n[3] == k; }
method U1(f: nat -> nat) { var x := f(-1); }
method U2(f: nat --> int) { var x := f(-1); }
method U3(f: nat -> nat, n: nat) { var x := f(n); }
datatype D = D(n: nat, g: seq<nat>)
method V1() { assert D(-1, []).n < 0; }
method V2(d: D) { assert d.(n := -1).n < 0; }
method V3() { var d := D(-1, [-2]); }
method V4(s: seq<int>) { var d := D(1, s); }
method V5(d: D) { var e := d.(g := [3], n := 2); }
lemma P(n: nat) ensures n >= 0 { }
function F(): int ensures false { P(-1); 0 }
function F2(k: nat): int { P(k); 0 }
";
    check(
        &[],
        src,
        &[
            (
                2,
                "shift amount must not exceed the width of the result (8)",
            ),
            (
                3,
                "when converting shift amount to a bit vector, the value to be converted might not fit in bv4",
            ),
            (
                5,
                "shift amount must not exceed the width of the result (8)",
            ),
            (
                6,
                "when converting shift amount to a bit vector, the value to be converted might not fit in bv4",
            ),
            (
                8,
                "when converting shift amount to a bit vector, the value to be converted might not fit in bv0",
            ),
            (9, "new number of occurrences might be negative"),
            (11, "new number of occurrences might be negative"),
            (12, "value does not satisfy the subset constraints of 'nat'"),
            (13, "value does not satisfy the subset constraints of 'nat'"),
            (16, "value does not satisfy the subset constraints of 'nat'"),
            (17, "value does not satisfy the subset constraints of 'nat'"),
            (18, "value does not satisfy the subset constraints of 'nat'"),
            (
                19,
                "value of expression (of type 'seq<int>') is not known to be an instance of type 'seq<nat>'",
            ),
            (22, "value does not satisfy the subset constraints of 'nat'"),
        ],
    );
}

/// The conditions and texts of casts between number types.
#[test]
#[allow(clippy::too_many_lines)]
fn numeric_casts_report_each_condition() {
    let src = r"
newtype byte = x: int | 0 <= x < 256
newtype big = int
newtype unit = r: real | 0.0 <= r <= 1.0
type even = x: int | x % 2 == 0 witness 0
method A1(i: int) { var c := i as char; }
method A2(i: int) { ghost var o := i as ORDINAL; }
method A3(b: bv32) { var c := b as char; }
method A4(b: bv16) { var c := b as bv8; }
method A5(i: int) { var c := i as byte; }
method A6(i: int) { var c := i as even; }
method A7(o: ORDINAL) { ghost var i := o as int; }
method A8(o: ORDINAL) { ghost var i := o as nat; }
method A9(r: real) { var c := r as byte; }
method B1(b: bv8) { var c := b as nat; }
method B2(b: bv8) { var c := b as even; }
method B3(c: char) { var n := c as nat; var o := c as byte; }
method B4(b: byte) { var c := b as bv4; var i := b as int; var n := b as nat; }
method B5(b: big) { var c := b as nat; }
method B6(r: real) { var c := r as unit; }
method B7(u: unit) { var c := u as int; }
method B8(r: real) { var c := r as char; }
method B9(b: bv8) { var c := b as byte; }
method C1(i: int) { var c := i as bv0; }
method C2(i: int) { var c := i as bv8; }
method C3(b: bv64) { var c := b as char; }
method C4(b: byte) { var c := b as char; }
method C5(e: even) { var c := e as byte; }
method C6(n: nat) { ghost var o := n as ORDINAL; var c := n as real; }
method C7(b: bv16) { ghost var o := b as ORDINAL; assert o == (b as int) as ORDINAL; }
method W2() { var c := 65.5 as char; }
method W3() { var y := 1.5 as int; }
method W5() { var c := 65.0 as char; assert c == 'A'; }
method W6(b: bv8) { ghost var o: ORDINAL := b as ORDINAL; assert o.IsNat; }
method W7() { ghost var o: ORDINAL := 'A' as ORDINAL; assert o.IsNat; }
method W9(o: ORDINAL) { ghost var r := o as real; }
method WC(i: int) { var n := i as nat; }
method WE(c: char) { var r := c as real; var b := c as bv4; }
type SC = c: char | c != 'x'
type SB = b: bv8 | b <= 255 witness 0
method X1(i: int) requires 0 <= i <= 0x1_0000 { var x := i as SB; }
method X2(b: bv32) { var x := b as SB; }
method X3(r: real) requires r == 100000000.0 { var x := r as SC; }
";
    check(
        &[],
        src,
        &[
            (6, "value to be converted might not fit in char"),
            (7, "a negative integer cannot be converted to an ORDINAL"),
            (8, "bit-vector value to be converted might not fit in char"),
            (9, "value to be converted might not fit in bv8"),
            (
                10,
                "result of operation might violate newtype constraint for 'byte'",
            ),
            (
                11,
                "result of operation might violate subset type constraint for 'even'",
            ),
            (
                12,
                "value to be converted might be bigger than every natural number",
            ),
            (
                13,
                "value to be converted might be bigger than every natural number",
            ),
            (
                14,
                "result of operation might violate newtype constraint for 'byte'",
            ),
            (
                14,
                "the real-based number must be an integer (if you want truncation, apply .Floor to the real-based number)",
            ),
            (
                16,
                "result of operation might violate subset type constraint for 'even'",
            ),
            (
                17,
                "result of operation might violate newtype constraint for 'byte'",
            ),
            (18, "value to be converted might not fit in bv4"),
            (
                19,
                "result of operation might violate subset type constraint for 'nat'",
            ),
            (
                20,
                "result of operation might violate newtype constraint for 'unit'",
            ),
            (
                21,
                "the real-based number must be an integer (if you want truncation, apply .Floor to the real-based number)",
            ),
            (22, "real value to be converted might not fit in char"),
            (
                22,
                "the real-based number must be an integer (if you want truncation, apply .Floor to the real-based number)",
            ),
            (24, "value to be converted might not fit in bv0"),
            (25, "value to be converted might not fit in bv8"),
            (26, "bit-vector value to be converted might not fit in char"),
            (
                28,
                "result of operation might violate newtype constraint for 'byte'",
            ),
            (
                31,
                "the real-based number must be an integer (if you want truncation, apply .Floor to the real-based number)",
            ),
            (
                32,
                "the real-based number must be an integer (if you want truncation, apply .Floor to the real-based number)",
            ),
            (
                36,
                "value to be converted might be bigger than every natural number",
            ),
            (
                37,
                "result of operation might violate subset type constraint for 'nat'",
            ),
            (38, "value to be converted might not fit in bv4"),
            (41, "value to be converted might not fit in SB"),
            (42, "value to be converted might not fit in SB"),
            (43, "real value to be converted might not fit in SC"),
        ],
    );
}

/// `G<T>` can be `G<int>`, but `G<int>` is not `G<bool>`.
#[test]
fn type_parameters_can_be_equal_to_other_types() {
    let src = r"
class G<T> { constructor () { } }
method Q1<T>(o: G<T>) { var x: object := o; assert !(x is G<int>); }
method Q2<T, U>(o: G<T>) { var x: object := o; assert !(x is G<U>); }
method Q3<T>(o: G<seq<T>>) { var x: object := o; assert !(x is G<seq<int>>); }
method Q4<T>(o: G<seq<T>>) { var x: object := o; assert !(x is G<set<int>>); }
method Q5<T>(o: G<T>) { var x: object := o; assert x is G<T>; }
method Q6(o: G<int>) { var x: object := o; assert !(x is G<bool>); }
type Op
method Q7(o: G<Op>) { var x: object := o; assert !(x is G<int>); }
method Q8(o: G<array<int>>) { var x: object := o; assert !(x is G<array?<int>>); }
method Q9(o: G<int -> int>) { var x: object := o; assert !(x is G<int ~> int>); }
";
    check(
        &[],
        src,
        &[
            (3, "assertion might not hold"),
            (4, "assertion might not hold"),
            (5, "assertion might not hold"),
            (10, "assertion might not hold"),
        ],
    );
}

/// Element types are inferred from all elements, and an update keeps the type.
#[test]
fn displays_and_updates_check_their_elements() {
    let src = r"
method A1(s: seq<nat>) requires |s| > 0 { var t := s[0 := -1]; }
method A2(m: map<nat, nat>) { var t := m[-1 := 3]; }
method A3(m: map<nat, nat>) { var t := m[1 := -3]; }
method A4(s: seq<nat>, i: nat) { var t := s + [i]; }
method A5(s: seq<nat>, u: seq<nat>) { var t := s + u; }
method A6(s: seq<nat>, u: seq<int>) { var t: seq<int> := u + s; }
method A7(m: map<nat, nat>, k: map<nat, nat>) { var t := m + k; }
method A8(m: map<int, int>) { var t := m[-1 := 3]; }
method A9(s: set<nat>, u: set<nat>) { var t := s + u; var v := s * u; var w := s - u; }
method B1(n: nat) { var t := [n][0 := -1]; }
method B3(n: nat, i: int) { var t: set<int> := {n, i}; var u: seq<int> := [i, n]; }
method B4(n: nat, i: int) { var t: seq<int> := [n, i]; }
method B5(n: nat, i: int, b: bool) { var t: seq<int> := if b then [n] else [i]; }
method B6(n: nat, i: int) { var t := map[n := 1, i := 2]; }
method B7(n: nat, i: int) { var t := (n, i); var p: seq<(int, int)> := [(n, i), (i, n)]; }
method B8(n: nat, i: int) { var p: seq<(int, int)> := [(n, i), (i, n)]; }
method B9(s: seq<nat>, m: multiset<nat>, i: int) { var y := m[-1 := 2]; }
datatype Pr<A> = Pr(a: A, b: A)
method C1(n: nat, i: int) { var x := Pr(n, i); }
method C2(n: nat, i: int) { var x := Pr(i, n); }
function Pk<A>(a: A, b: A): A { a }
method C3(n: nat, i: int) { var x := Pk(n, i); }
";
    check(
        &[],
        src,
        &[
            (2, "value does not satisfy the subset constraints of 'nat'"),
            (3, "value does not satisfy the subset constraints of 'nat'"),
            (4, "value does not satisfy the subset constraints of 'nat'"),
            (11, "value does not satisfy the subset constraints of 'nat'"),
            (18, "value does not satisfy the subset constraints of 'nat'"),
        ],
    );
}

/// Results of calls and arguments of type parameters are checked against the necessary type.
#[test]
fn inferred_type_arguments_do_not_hide_checks() {
    let src = r"
type Pos = x: int | x > 0 witness 1
method G<X>(x: X, y: X) returns (z: X)
function F<X>(x: X, y: X): X
class K<X> { var f: X constructor(x: X) { f := x; } }
method N1(p: Pos, i: int) { var y: Pos := G<int>(p, i); }
method N2(p: Pos, i: int) { var y: Pos := G<Pos>(p, i); }
method N3(p: Pos, i: int) { var y := G<Pos>(p, i); }
method N4(p: Pos, i: int) { var y := G(p, i); }
method N5(p: Pos, i: int) { var y: Pos := G(i, i); }
method N6(p: Pos, i: int) { var y: Pos := F<int>(p, i); }
method N7(p: Pos, i: int) { var y: Pos := F(p, i); }
method N8(p: Pos, i: int) { var y := F<Pos>(p, i); }
method N9(p: Pos, i: int) { var y: Pos; y := G<int>(p, i); }
method N10(p: Pos, i: int) returns (y: Pos) { y := G(p, i); }
method I() returns (z: int)
method N11() returns (y: Pos) { y := I(); }
method N12() { var y: Pos := I(); }
method N13() { var y: nat := I(); }
method N14(p: Pos, i: int) { var y: K<Pos> := new K(i); }
method N15(p: Pos, i: int) { var y := new K<Pos>(i); }
method N16(p: Pos, i: int) { var y: nat := G(p, i); }
method N17(i: int) { var y: nat := G(i, i); }
method N18(i: int) returns (y: nat) { y := G(i, i); }
";
    check(
        &[],
        src,
        &[
            (6, "value does not satisfy the subset constraints of 'Pos'"),
            (7, "value does not satisfy the subset constraints of 'Pos'"),
            (8, "value does not satisfy the subset constraints of 'Pos'"),
            (10, "value does not satisfy the subset constraints of 'Pos'"),
            (11, "value does not satisfy the subset constraints of 'Pos'"),
            (12, "value does not satisfy the subset constraints of 'Pos'"),
            (13, "value does not satisfy the subset constraints of 'Pos'"),
            (14, "value does not satisfy the subset constraints of 'Pos'"),
            (15, "value does not satisfy the subset constraints of 'Pos'"),
            (17, "value does not satisfy the subset constraints of 'Pos'"),
            (18, "value does not satisfy the subset constraints of 'Pos'"),
            (19, "value does not satisfy the subset constraints of 'nat'"),
            (20, "value does not satisfy the subset constraints of 'Pos'"),
            (21, "value does not satisfy the subset constraints of 'Pos'"),
            (22, "value does not satisfy the subset constraints of 'nat'"),
            (23, "value does not satisfy the subset constraints of 'nat'"),
            (24, "value does not satisfy the subset constraints of 'nat'"),
        ],
    );
}

/// A value of a trait type can be an instance of any class.
#[test]
fn type_tests_of_trait_values() {
    let src = r"
trait T extends object { var v: int }
class A extends T { constructor() {} }
class G<X> { constructor() {} }
method C1(t: T) { var a: A := t as A; }
method C2(t: T) { var a: A := t; }
method C3(o: object) { assert o is T; }
method C4(o: object) { assert o is G<int>; }
method C5(o: object) { assert o is array<int>; }
method C6(o: object?) { assert o is A?; }
method C7(t: T, a: A) requires t == a { assert t is A; }
method C8(t: T) requires t is A { var a := t as A; }
method C9(t: T) { if t is A { var a := t as A; } else { assert !(t is A); assert false; } }
";
    check(
        &[],
        src,
        &[
            (
                5,
                "value of expression (of type 'T') is not known to be an instance of type 'A'",
            ),
            (
                6,
                "value of expression (of type 'T') is not known to be an instance of type 'A'",
            ),
            (7, "assertion might not hold"),
            (8, "assertion might not hold"),
            (9, "assertion might not hold"),
            (10, "assertion might not hold"),
            (13, "assertion might not hold"),
        ],
    );
}

/// A literal has no subset type, also when its context has one.
#[test]
fn witnesses_and_patterns_name_the_failed_constraint() {
    let src = r"
type Pos = x: int | 0 < x witness 1
type Q1 = x: Pos | x < 9 witness 0
type Q2 = x: Pos | x < 9 witness -1
type Q3 = x: Pos | x < 9 witness 3 - 4
type Q4 = x: Pos | x < 9 witness Z()
type Q5 = x: Pos | x < 9 witness 10
type Q6 = x: Pos | x < 9 ghost witness 10
type Q7 = s: seq<Pos> | |s| < 9 witness [0]
newtype NQ = x: Pos | x < 9 witness 0
function Z(): int { 0 }
function ZS(): seq<int> { [0] }
method A1() { var x: Pos := -1; }
method A2(a: int) { var x: Pos := a - 1; }
method A3(a: int) { var x: Pos; x := a + 1; }
method A4(a: Pos) { var (x: Pos, y: int) := (0, 1); }
method A5(a: (int, int)) { var (x: Pos, y: int) := a; }
method A6(a: (int, int)) { var (x: Pos, y: Pos) := a; }
function A7(a: (int, int)): int { var (x: Pos, y: Pos) := a; x }
method A8(a: (int, int)) { var x: (Pos, int) := a; }
method A9(a: (int, int)) { var x: (Pos, int) := (0, 1); }
";
    check(
        &[],
        src,
        &[
            (
                3,
                "result of operation might violate subset type constraint for 'Pos'",
            ),
            (
                4,
                "result of operation might violate subset type constraint for 'Pos'",
            ),
            (
                5,
                "result of operation might violate subset type constraint for 'Pos'",
            ),
            (
                6,
                "result of operation might violate subset type constraint for 'Pos'",
            ),
            (
                7,
                "the given witness expression might not satisfy constraint",
            ),
            (
                8,
                "the given witness expression might not satisfy constraint",
            ),
            (9, "value does not satisfy the subset constraints of 'Pos'"),
            (
                10,
                "result of operation might violate subset type constraint for 'Pos'",
            ),
            (13, "value does not satisfy the subset constraints of 'Pos'"),
            (14, "value does not satisfy the subset constraints of 'Pos'"),
            (15, "value does not satisfy the subset constraints of 'Pos'"),
            (16, "value does not satisfy the subset constraints of 'Pos'"),
            (17, "value does not satisfy the subset constraints of 'Pos'"),
            (18, "value does not satisfy the subset constraints of 'Pos'"),
            (19, "value does not satisfy the subset constraints of 'Pos'"),
            (
                20,
                "value of expression (of type '(int, int)') is not known to be an instance of type '(Pos, int)'",
            ),
            (21, "value does not satisfy the subset constraints of 'Pos'"),
        ],
    );
}

/// Dafny treats `->` as a subset type of `~>`.
#[test]
fn arrow_targets_have_their_own_text() {
    let src = r"
class C { var x: int }
method A4(f: int -> int) { var g: int -> nat := f; }
method A7(f: object -> int) { var g: C -> int := f; }
method A8(f: int -> object) { var g: int -> C := f; }
";
    check(
        &[],
        src,
        &[
            (
                3,
                "value does not satisfy the subset constraints of 'int -> nat' (possible cause: it may be partial or have read effects)",
            ),
            (
                5,
                "value does not satisfy the subset constraints of 'int -> C' (possible cause: it may be partial or have read effects)",
            ),
        ],
    );
}

/// A copy of a class in a refining module is the class that the inherited functions take.
#[test]
fn refined_classes_keep_their_identity() {
    let src = r"
abstract module M0 {
  class Node { var next: Node? }
  ghost predicate Reach(from: Node, to: Node, S: set<Node>) reads S { from in S && to in S }
}
module M1 refines M0 {
  method B(root: Node, S: set<Node>, o: object) requires root in S {
    var t: Node? := root;
    assert Reach(root, t, S);
    var u: Node := o;
  }
}
";
    check(
        &[],
        src,
        &[(
            10,
            "value of expression (of type 'object') is not known to be an instance of type 'Node'",
        )],
    );
}

/// Each type has the well-founded order of Dafny.
#[test]
fn decreases_uses_the_order_of_each_type() {
    let src = r"
ghost function R1(r: real): nat decreases r { if r <= 0.0 then 0 else 1 + R1(r / 2.0) }
ghost function R2(r: real): nat decreases r { if r <= 1.0 then 0 else 1 + R2(r - 1.0) }
ghost function R3(s: iset<int>): nat decreases s { if exists x :: x in s then var x :| x in s; 1 + R3(s - iset{x}) else 0 }
function R4(s: seq<int>): int decreases s { if |s| < 2 then 0 else R4([7]) }
function R5(s: seq<int>): int decreases s { if |s| < 2 then 0 else R5(s[1..]) }
function R6(m: map<int,int>, n: map<int,int>): int decreases m { if |n| < |m| then R6(n, m) else 0 }
ghost function R7(m: map<int,int>): int decreases m { if k :| k in m then R7(m - {k}) else 0 }
class C { }
function R8(c: C?): int decreases c { if c == null then 0 else R8(null) }
method M8(c: C?) decreases c { if c != null { M8(null); } }
function R9(c: char): int decreases c { if c > 'a' then R9('a') else 0 }
function RA(b: bool): int decreases b { if b then RA(false) else 0 }
ghost function RB(m: imap<int,int>, k: int): int decreases m { if k in m then RB(m - {k}, k) else 0 }
ghost function RC<A>(a: A, b: A, n: nat): int decreases a, n { if n > 0 then RC(a, b, n - 1) else 0 }
ghost function RD<A>(a: A, b: A, n: nat): int decreases a, n { if n > 0 then RD(b, b, n) else 0 }
datatype T = L | N(seq<T>)
function RE(t: T): int decreases t { match t case L => 0 case N(s) => RF(s) }
function RF(s: seq<T>): int decreases s { if |s| == 0 then 0 else RE(s[0]) + RF(s[1..]) }
function RG(s: set<int>): int decreases s, 0 { if |s| > 0 then RH(map[]) else 0 }
function RH(m: map<int,int>): int decreases m, 0 { if |m| > 0 then RG({}) else 0 }
method L1(x: real) { var r := x; while r > 0.0 decreases r { r := r / 2.0; } }
method L2(x: real) { var r := x; while r > 0.0 decreases r { r := r - 1.0; } }
ghost function RI(f: int -> int, n: nat): int decreases f, n { if n > 0 then RI(f, n - 1) else 0 }
function RJ(s: multiset<int>): int decreases s { if 3 in s then RJ(s - multiset{3}) else 0 }
function RK(b: bv8): int decreases b { if b > 0 then RK(b - 1) else 0 }
type Op(==)
function A1(o: Op, n: nat): int decreases o, n { if n == 0 then 0 else A1(o, n - 1) }
function A2(o: Op, n: nat): int decreases n, o { if n == 0 then 0 else A2(o, n - 1) }
method A3(o: Op, n: nat) decreases o, n { if n > 0 { A3(o, n - 1); } }
method A4<T>(o: T, n: nat) decreases n, o { if n > 0 { A4(o, n - 1); } }
abstract module M { type Q  function C1(q: Q, n: nat): int decreases q, n { if n == 0 then 0 else C1(q, n - 1) } }
";
    check(
        &[],
        src,
        &[
            (2, "decreases clause might not decrease"),
            (4, "decreases clause might not decrease"),
            (5, "decreases clause might not decrease"),
            (7, "decreases clause might not decrease"),
            (14, "decreases clause might not decrease"),
            (15, "decreases clause might not decrease"),
            (16, "decreases clause might not decrease"),
            (20, "decreases clause might not decrease"),
            (21, "decreases clause might not decrease"),
            (22, "decreases expression might not decrease"),
            (28, "decreases clause might not decrease"),
            (30, "decreases clause might not decrease"),
            (32, "decreases clause might not decrease"),
        ],
    );
}

/// Lambdas, sequence comprehensions and let-such-that expressions can read an old heap.
#[test]
fn lifted_expressions_keep_the_old_heap() {
    let src = r"
class K { var x: int }
method M1(a: array<int>) modifies a { ghost var s := seq(a.Length, i requires 0 <= i < a.Length => old(a[i])); }
method M2(k: K) modifies k { var w := k.x; k.x := 1; assert (var z :| z == old(k.x); z) == w; }
method M3(k: K) modifies k { label L: k.x := 1; ghost var f := () reads k => old@L(k.x); assert f() == f(); }
method M4(k: K) modifies k { k.x := 1; ghost var f := (i: int) => old(k.x) + i; assert f(2) == old(k.x) + 2; }
method M5(k: K) modifies k { label A: k.x := 1; label B: k.x := 2; ghost var f := (i: int) => old@A(k.x) + old@B(k.x) + i; assert f(0) == old(k.x) + 1; }
method M6(k: K) modifies k { k.x := 5; ghost var s := seq(3, i => old(k.x) + i); assert s[1] == old(k.x) + 1; }
method M7(k: K) modifies k { k.x := 5; ghost var s := seq(3, i => old(k.x) + i); assert s[1] == k.x + 1; }
twostate function T(k: K): int reads k { old(k.x) + k.x }
";
    check(&[], src, &[(9, "assertion might not hold")]);
}

/// A value of a class gives the omitted type arguments of a parent trait.
#[test]
fn omitted_type_arguments_come_from_the_parent_of_the_value() {
    let src = r"
trait Tr<X> { }
class Cl<Y> extends Tr<Y> {
  method Explicit() { var u: Tr<Y> := this; }
  method Omitted() { var u: Tr := this; }
}
class Fixed<Y> extends Tr<string> {
  method Omitted() { var u: Tr := this; }
}
class Pair<A, B> extends Tr<seq<A>> { }
method Fresh() { var p: Tr := new Pair<nat, bool>; }
method Bar<E>(t: Tr<seq<E>>) returns (r: E)
method Call(f: Fixed<int>) { var c: char := Bar(f); }
method Later(c: Cl<real>) { var u: Tr; u := c; }
method Get() returns (c: Cl<real>)
method Results() { var u: Tr := Get(); var v: Tr; v := Get(); }
method Wrong(o: object) { var u: Tr<int> := o as Tr<int>; }
";
    check(
        &[],
        src,
        &[(
            17,
            "value of expression (of type 'object') is not known to be an instance of type 'Tr<int>'",
        )],
    );
}

/// The numbers of a display have the base type when they are compared with values of a subset type.
/// The operand of `<=` has the type of the other operand.
#[test]
fn numbers_of_a_display_do_not_get_the_constraint_of_the_other_operand() {
    let src = r"
type Even = x: int | x % 2 == 0
method Sets(i: int) { assert forall k: nat | k in {-3, 4} && k <= i :: k == 4; }
method Tuples(i: nat) { assert (i, 1) !in {(-3, 1)}; }
method Seqs(i: nat) { assert i !in [-1, -2]; assert i !in multiset{-5}; }
method Maps(i: nat) { assert i !in map[-1 := true]; }
method Evens(e: Even) requires e != 4 { assert e !in {3, 5}; }
method EqualSets(s: set<nat>) { assert s != {-3} || |s| == 1; }
method Values(i: nat) { var s := {-3, 4}; assert i in s ==> i == 4; }
method Comp() { var c := set k: nat | k in [-1, 2, 3]; assert 2 in c; }
method Subset(s: set<nat>) { assert !({-3} <= s); }
";
    check(
        &["--allow-warnings"],
        src,
        &[(11, "value does not satisfy the subset constraints of 'nat'")],
    );
}

/// Each program has one form per line in which a value `$BAD` can go to a place of type `$T`. The names
/// of the forms without an error start with `good`. `true` stands for a form with the usual text.
const FORMS: &[(bool, &str)] = &[
    (
        true,
        "method match_bool($SIG) returns (r: $T) { r := match b case true => g case false => $BAD; }",
    ),
    (
        true,
        "method match_dt($SIG) returns (r: $T) { r := match p case P => g case Q => $BAD; }",
    ),
    (
        true,
        "method let_body($SIG) returns (r: $T) { r := var z := 1; $IF; }",
    ),
    (
        false,
        "method seq_display($SIG) returns (r: seq<$T>) { r := [g, $BAD]; }",
    ),
    (
        false,
        "method set_display($SIG) returns (r: set<$T>) { r := {g, $BAD}; }",
    ),
    (
        false,
        "method seq_if($SIG) returns (r: seq<$T>) { r := [$IF]; }",
    ),
    (
        true,
        "method index($SIG) returns (r: $T) { r := [g, $BAD][1]; }",
    ),
    (
        true,
        "method map_index($SIG) returns (r: $T) { r := map[1 := g, 2 := $BAD][2]; }",
    ),
    (
        false,
        "method map_display($SIG) returns (r: map<int, $T>) { r := map[1 := g, 2 := $BAD]; }",
    ),
    (
        true,
        "method fst_bad($SIG) returns (r: $T) { r := Fst($BAD, g); }",
    ),
    (
        true,
        "method fst_if($SIG) returns (r: $T) { r := Fst($IF, g); }",
    ),
    (true, "method if_($SIG) returns (r: $T) { r := $IF; }"),
    (
        true,
        "method if_rev($SIG) returns (r: $T) { r := if b then $BAD else g; }",
    ),
    (
        true,
        "method nested_if($SIG) returns (r: $T) { r := if b then if q then g else $BAD else g; }",
    ),
    (
        false,
        "method tuple($SIG) returns (r: ($T, int)) { r := ($IF, 1); }",
    ),
    (true, "method id_if($SIG) returns (r: $T) { r := Id($IF); }"),
    (
        true,
        "method let_var($SIG) returns (r: $T) { r := var w := $IF; w; }",
    ),
    (
        true,
        "method let_tuple($SIG) returns (r: $T) { r := var (w, _) := ($IF, 1); w; }",
    ),
    (
        true,
        "method match_tuple($SIG) returns (r: $T) { r := match ($IF, 1) case (w, _) => w; }",
    ),
    (
        true,
        "method match_box($SIG) returns (r: $T) { r := match Box($IF) case Box(w) => w; }",
    ),
    (
        false,
        "method box($SIG) returns (r: Box<$T>) { r := Box($IF); }",
    ),
    (
        true,
        "method box_field($SIG) returns (r: $T) { r := Box($IF).x; }",
    ),
    (
        true,
        "method tuple_index($SIG) returns (r: $T) { r := ($IF, 1).0; }",
    ),
    (
        false,
        "method concat($SIG) returns (r: seq<$T>) { r := [g] + [$BAD]; }",
    ),
    (
        false,
        "method comprehension($SIG) returns (r: seq<$T>) { r := seq(2, i => $IF); }",
    ),
    (
        false,
        "ghost method map_comp($SIG) returns (r: map<int, $T>) { r := map i | 0 <= i < 2 :: $IF; }",
    ),
    (
        false,
        "method lambda($SIG) returns (r: int -> $T) { r := (i: int) => $IF; }",
    ),
    (
        true,
        "method apply($SIG) returns (r: $T) { r := ((i: int) => $IF)(1); }",
    ),
    (
        true,
        "method stmt_expr($SIG) returns (r: $T) { r := assert true; $IF; }",
    ),
    (
        false,
        "method slice($SIG) returns (r: seq<$T>) { r := [g, $BAD][1..]; }",
    ),
    (
        false,
        "method values($SIG) returns (r: set<$T>) { r := map[1 := g, 2 := $BAD].Values; }",
    ),
    (
        false,
        "method update($SIG) returns (r: seq<$T>) { r := [g][0 := $BAD]; }",
    ),
    (
        true,
        "ghost method old_($SIG) returns (r: $T) { r := old($IF); }",
    ),
    (true, "method bare($SIG) returns (r: $T) { r := $BAD; }"),
    (
        true,
        "method var_($SIG) returns (r: $T) { var w := $IF; r := w; }",
    ),
    (
        true,
        "method var_typed($SIG) returns (r: $T) { var w: $T := $IF; r := w; }",
    ),
    (
        true,
        "method var_pair($SIG) returns (r: $T) { var (w, _) := ($IF, 1); r := w; }",
    ),
    (true, "function func_($SIG): $T { $IF }"),
    (
        true,
        "method elem($SIG, a: array<$T>) requires a.Length > 0 modifies a { a[0] := $IF; }",
    ),
    (
        true,
        "method new_elems($SIG) { var a := new $T[] [g, $BAD]; }",
    ),
    (
        true,
        "method new_func($SIG) { var a := new $T[2](i => $IF); }",
    ),
    (
        false,
        "method suchthat($SIG) returns (r: $T) { r :| r == $IF; }",
    ),
    (true, "method ret($SIG) returns (r: $T) { return $IF; }"),
    (
        true,
        "method generic_call($SIG) returns (r: $T) { r := MId($IF); }",
    ),
    (true, "method arg($SIG) { param($IF); }"),
    (
        false,
        "method cast_($SIG) returns (r: $T) { r := ($IF) as $T; }",
    ),
    (false, "method test_($SIG) { assert ($IF) is $T; }"),
    (
        true,
        "method match_stmt($SIG) returns (r: $T) { match ($IF, 1) { case (w, _) => r := w; } }",
    ),
    (
        true,
        "method multi($SIG) returns (r: $T, s: int) { r, s := $IF, 1; }",
    ),
    (
        false,
        "method good($SIG) returns (r: $T) requires b { r := $IF; }",
    ),
    (
        false,
        "method good_match($SIG) returns (r: $T) requires b { r := match b case true => g case false => $BAD; }",
    ),
    (
        false,
        "method good_same($SIG) returns (r: $T, s: seq<$T>, m: map<int, $T>) { r := if b then g else g; s := [g, g]; m := map[1 := g]; }",
    ),
];

const FORM_DECLS: &str = "class C { constructor () { } } trait Tr extends object { } \
type Even = x: int | x % 2 == 0 newtype Small = x: int | 0 <= x < 100 \
datatype O = P | Q datatype Box<+X> = Box(x: X) \
function Id<X>(x: X): X { x } function Fst<X>(x: X, y: X): X { x } \
method MId<X>(x: X) returns (y: X) { y := x; } method param(x: $T) { }\n";

/// Checks all forms, except those in `ill_typed`, for the type `ty` and the value `bad`.
fn check_forms(ty: &str, bad: &str, extra: &str, ill_typed: &[&str], text: &str) {
    let signature = format!("b: bool, q: bool, p: O, g: {ty}{extra}");
    let mut src = FORM_DECLS.replace("$T", ty);
    let mut expected = Vec::new();
    let mut line = 1;
    for (has_text, form) in FORMS {
        let name = form.split('(').next().unwrap_or_default();
        let name = name.rsplit(' ').next().unwrap_or_default();
        if ill_typed.contains(&name) {
            continue;
        }
        line += 1;
        let form = form
            .replace("$SIG", &signature)
            .replace("$IF", "if b then g else $BAD")
            .replace("$BAD", bad)
            .replace("$T", ty);
        src.push_str(&form);
        src.push('\n');
        if !name.starts_with("good") {
            expected.push((line, name, *has_text));
        }
    }
    let (_, found) = errors(&[], &src);
    let mut lines: Vec<usize> = found.iter().map(|(line, _)| *line).collect();
    lines.dedup();
    let wanted: Vec<usize> = expected.iter().map(|(line, ..)| *line).collect();
    assert_eq!(lines, wanted, "{src}\n{found:?}");
    for (line, name, has_text) in expected {
        let has_usual = found.iter().any(|(l, t)| *l == line && t == text);
        assert!(
            !has_text || text.is_empty() || has_usual,
            "{name}: {found:?}"
        );
    }
}

#[test]
fn each_form_checks_a_class() {
    let text = "value of expression (of type 'C?') is not known to be an instance of type 'C', because it might be null";
    // Dafny does not check `[g] + [null]`.
    check_forms("C", "null", "", &["concat"], text);
}

#[test]
fn each_form_checks_an_array() {
    let text = "value of expression (of type 'array?<int>') is not known to be an instance of type 'array<int>' (possible cause: it may be null)";
    check_forms("array<int>", "null", "", &["concat"], text);
}

#[test]
fn each_form_checks_a_trait() {
    // Dafny does not accept `object?` for `Tr` in these forms.
    let ill_typed = [
        "fst_bad",
        "fst_if",
        "tuple",
        "id_if",
        "let_tuple",
        "match_box",
        "box",
        "box_field",
        "tuple_index",
        "var_",
        "var_pair",
        "generic_call",
    ];
    // The text of some forms names `Tr` and not `object?` as the type of the value.
    check_forms("Tr", "o", ", o: object?", &ill_typed, "");
}

#[test]
fn each_form_checks_nat() {
    let text = "value does not satisfy the subset constraints of 'nat'";
    check_forms("nat", "-1", "", &["test_"], text);
}

#[test]
fn each_form_checks_a_subset_type() {
    let text = "value does not satisfy the subset constraints of 'Even'";
    check_forms("Even", "3", "", &["test_"], text);
}

#[test]
fn each_form_checks_a_newtype() {
    let text = "result of operation might violate newtype constraint for 'Small'";
    check_forms("Small", "-1", "", &[], text);
}

/// A returned value and the first value of an array element have a check, as an assigned value has.
#[test]
fn returned_values_and_array_elements_have_a_check() {
    let src = r"
class C { constructor () { } }
method A(b: bool, g: C) returns (r: C) { r := if b then g else null; }
method B(b: bool, g: C) returns (r: C) { return if b then g else null; }
method N(b: bool, g: nat) returns (r: nat) { return if b then g else -1; }
method N2(b: bool, g: nat) returns (r: nat) { return -1; }
method N3(b: bool, g: nat) returns (r: nat) { return g - 1; }
method L1(g: C) returns (r: C) { var x := g; x := null; r := x; }
method L2(g: C) returns (r: C) { var x := g; if * { x := null; } r := x; }
method L3(g: C, h: C?) returns (r: C) { var x := g; x := h; r := x; }
method Two(b: bool, g: nat) returns (r: nat, s: C?) { return g - 1, null; }
method Call(g: nat) { var r, s := Two(true, g); assert r >= 0; }
class G<X> { var x: X constructor (y: X) { x := y; } }
method G1(b: bool, g: G<C>, h: G<C?>) returns (r: G<C>) { r := if b then g else null; }
method G2(b: bool, a: array<C>, f: int -> C?) { var x := new C[2](f); }
method G3(b: bool, a: array<C>, f: int -> C) { var x := new C[2](f); }
method G4(f: int -> int) { var x := new nat[2](f); }
method N4(x: int) { var a := new nat[] [1, x]; }
method N5(x: int) requires x > 0 { var a := new nat[] [1, x]; assert a[1] > 0; assert a.Length == 2; }
method N6(x: int) { var a := new nat[2](i => x); }
";
    let expected = [
        (
            3,
            "value of expression (of type 'C?') is not known to be an instance of type 'C', because it might be null",
        ),
        (
            4,
            "value of expression (of type 'C?') is not known to be an instance of type 'C', because it might be null",
        ),
        (5, "value does not satisfy the subset constraints of 'nat'"),
        (6, "value does not satisfy the subset constraints of 'nat'"),
        (7, "value does not satisfy the subset constraints of 'nat'"),
        (
            8,
            "value of expression (of type 'C?') is not known to be an instance of type 'C', because it might be null",
        ),
        (
            9,
            "value of expression (of type 'C?') is not known to be an instance of type 'C', because it might be null",
        ),
        (
            10,
            "value of expression (of type 'C?') is not known to be an instance of type 'C', because it might be null",
        ),
        (11, "value does not satisfy the subset constraints of 'nat'"),
        (
            14,
            "value of expression (of type 'G?<C>') is not known to be an instance of type 'G<C>' (possible cause: it may be null)",
        ),
        (
            15,
            "value of expression (of type 'C?') is not known to be an instance of type 'C', because it might be null",
        ),
        (17, "value does not satisfy the subset constraints of 'nat'"),
        (18, "value does not satisfy the subset constraints of 'nat'"),
        (20, "value does not satisfy the subset constraints of 'nat'"),
    ];
    check(&[], src, &expected);
}

/// A datatype or an abstract type with other type arguments is another type, unless its declared
/// variance allows them or the constructor has no such field.
#[test]
fn type_arguments_have_a_check() {
    let src = r"
datatype L<A> = Nil | Cons(h: A, t: L<A>)
datatype Inv<!A> = Iv(f: A -> bool) | I0
datatype Con<-A> = Co(f: A -> bool)
datatype Ph<!A> = P0
type Ab<!A>
type Aq<A>
method D1(a: L<nat>) returns (b: L<int>) { b := a; }
method D2(a: L<int>) returns (b: L<nat>) { b := a; }
method D3(a: L<int>) returns (b: L<nat>) requires a.Nil? { b := a; }
method D4(a: L<int>) returns (b: L<nat>) requires a.Cons? && a.h >= 0 && a.t.Nil? { b := a; }
method D5(a: Inv<int>) returns (b: Inv<nat>) requires a.I0? { b := a; }
method D6(a: Inv<nat>) returns (b: Inv<int>) requires a.I0? { b := a; }
method D7(a: Ph<int>) returns (b: Ph<nat>) { b := a; }
method D8(a: Ph<int>) returns (b: Ph<nat>) requires a.P0? { b := a; }
method D9(a: Con<int>) returns (b: Con<nat>) { b := a; }
method D10(a: Con<nat>) returns (b: Con<int>) { b := a; }
method D11(a: Ab<int>) returns (b: Ab<nat>) { b := a; }
method D12(a: Aq<int>) returns (b: Aq<nat>) { b := a; }
method D13(a: Aq<nat>) returns (b: Aq<int>) { b := a; }
method D14() returns (b: Inv<nat>) { b := I0; }
method D15() returns (b: Inv<nat>) { b := Iv(x => true); }
method D16() returns (b: Inv<nat>) { var c := I0; b := c; }
method D18(a: seq<Inv<int>>) returns (b: seq<Inv<nat>>) { b := a; }
method D19(a: seq<Inv<int>>) returns (b: seq<Inv<nat>>) requires a == [] { b := a; }
method D21(a: (Inv<int>, int)) returns (b: (Inv<nat>, int)) { b := a; }
method D22(a: Inv<nat>) returns (b: Inv<nat>) { b := match a case I0 => I0 case Iv(f) => Iv(f); }
method P1(b: Inv<nat>) { }
method D23(a: Inv<int>) { P1(a); }
method D24(a: Inv<int>) { P1(I0); P1(Iv(x => x > 0)); }
function F1(b: Inv<nat>): int { 1 }
method D25(a: Inv<int>) { var x := F1(a); }
method D26(a: Inv<Inv<int>>) returns (b: Inv<Inv<nat>>) { b := a; }
method D27(a: L<L<nat>>) returns (b: L<L<int>>) { b := a; }
";
    let expected = [
        (
            8,
            "value of expression (of type 'L<nat>') is not known to be an instance of type 'L<int>'",
        ),
        (
            9,
            "value of expression (of type 'L<int>') is not known to be an instance of type 'L<nat>'",
        ),
        (
            17,
            "value of expression (of type 'Con<nat>') is not known to be an instance of type 'Con<int>'",
        ),
        (
            18,
            "value of expression (of type 'Ab<int>') is not known to be an instance of type 'Ab<nat>'",
        ),
        (
            19,
            "value of expression (of type 'Aq<int>') is not known to be an instance of type 'Aq<nat>'",
        ),
        (
            20,
            "value of expression (of type 'Aq<nat>') is not known to be an instance of type 'Aq<int>'",
        ),
        (
            24,
            "value of expression (of type 'seq<Inv<int>>') is not known to be an instance of type 'seq<Inv<nat>>'",
        ),
        (
            26,
            "value of expression (of type '(Inv<int>, int)') is not known to be an instance of type '(Inv<nat>, int)'",
        ),
        (
            29,
            "value of expression (of type 'Inv<int>') is not known to be an instance of type 'Inv<nat>'",
        ),
        (
            32,
            "value of expression (of type 'Inv<int>') is not known to be an instance of type 'Inv<nat>'",
        ),
        (
            33,
            "value of expression (of type 'Inv<Inv<int>>') is not known to be an instance of type 'Inv<Inv<nat>>'",
        ),
        (
            34,
            "value of expression (of type 'L<L<nat>>') is not known to be an instance of type 'L<L<int>>'",
        ),
    ];
    check(&[], src, &expected);
}

/// A comparison with a display gives numbers their base type, but not in the arguments of a class.
#[test]
fn displays_keep_the_type_arguments_of_a_class() {
    let src = r"
class G<X> { var x: X constructor (y: X) { x := y; } }
datatype Inv<A> = Iv(a: A)
datatype Cov<+A> = Cv(a: A)
method A1(s: seq<G<nat>>, g: G<nat>) requires s == [g] { }
method A2(s: set<G<nat>>, g: G<nat>) requires s != {g} { }
method A3(s: seq<array<nat>>, a: array<nat>) requires s == [a] { }
method A4(s: seq<seq<G<nat>>>, g: G<nat>) requires s == [[g]] { }
method A5(m: map<nat, G<nat>>, g: G<nat>) requires m == map[1 := g] { assert m == map[-1 := g]; }
method A6(s: seq<Inv<nat>>, g: Inv<nat>) requires s == [g] { }
method A7(s: seq<Cov<nat>>, i: int) { assert s != [Cv(-1)]; assert s != [Cv(i)]; }
method A8(s: seq<nat>, i: int) { assert s != [-1]; assert s != [i]; }
";
    let expected = [
        (9, "assertion might not hold"),
        (11, "assertion might not hold"),
        (12, "assertion might not hold"),
    ];
    check(&[], src, &expected);
}

/// A cast cannot make a partial function total.
#[test]
fn casts_to_an_arrow_type_have_a_check() {
    let src = r"
method A35(f: int ~> int) { var g := f as int -> int; }
method A36(f: int --> int) { ghost var g := f as int -> int; }
method A37(f: int --> int) requires !f.requires(1) ensures false { ghost var g := f as int -> int; assert g.requires(1); assert g == f; }
method A38(f: int --> int) { var g: int -> int := f; }
method A39(f: int ~> int) { var g := f as int --> int; }
method A40(f: int --> int) { ghost var g := (f as int -> int)(1); }
ghost function A41(f: int --> int): int -> int { f as int -> int }
";
    let expected = [
        (
            2,
            "value does not satisfy the subset constraints of 'int -> int' (possible cause: it may be partial or have read effects)",
        ),
        (
            3,
            "value does not satisfy the subset constraints of 'int -> int' (possible cause: it may be partial or have read effects)",
        ),
        (
            4,
            "value does not satisfy the subset constraints of 'int -> int' (possible cause: it may be partial or have read effects)",
        ),
        (
            5,
            "value does not satisfy the subset constraints of 'int -> int' (possible cause: it may be partial or have read effects)",
        ),
        (
            6,
            "value does not satisfy the subset constraints of 'int --> int' (possible cause: it may have read effects)",
        ),
        (
            7,
            "value does not satisfy the subset constraints of 'int -> int' (possible cause: it may be partial or have read effects)",
        ),
        (
            8,
            "value does not satisfy the subset constraints of 'int -> int' (possible cause: it may be partial or have read effects)",
        ),
    ];
    check(&["--type-system-refresh"], src, &expected);
}

/// Only a value whose type is the target type with `?` has the reason "null" in its text.
#[test]
fn only_a_type_without_null_has_that_reason() {
    let src = r"
class G<X> { var x: X constructor (y: X) { x := y; } }
trait Tr<X> extends object { }
trait T0 extends object { }
class K extends T0 { constructor () {} }
method A(a: array?<int>) returns (r: array<int>) { r := a; }
method B(a: G?<int>) returns (r: G<int>) { r := a; }
method C(a: Tr?<int>) returns (r: Tr<int>) { r := a; }
method D(a: T0?) returns (r: T0) { r := a; }
method E(a: object?) returns (r: object) { r := a; }
method F(a: K?) returns (r: T0) { r := a; }
method H(a: G?<int>) returns (r: object) { r := a; }
method I(a: K?) returns (r: object) { r := a; }
method J(a: array2?<int>) returns (r: array2<int>) { r := a; }
method L(a: seq<K?>) returns (r: seq<K>) { r := a; }
";
    let expected = [
        (
            6,
            "value of expression (of type 'array?<int>') is not known to be an instance of type 'array<int>' (possible cause: it may be null)",
        ),
        (
            7,
            "value of expression (of type 'G?<int>') is not known to be an instance of type 'G<int>' (possible cause: it may be null)",
        ),
        (
            8,
            "value of expression (of type 'Tr?<int>') is not known to be an instance of type 'Tr<int>' (possible cause: it may be null)",
        ),
        (
            9,
            "value of expression (of type 'T0?') is not known to be an instance of type 'T0', because it might be null",
        ),
        (
            10,
            "value of expression (of type 'object?') is not known to be an instance of type 'object', because it might be null",
        ),
        (
            11,
            "value of expression (of type 'K?') is not known to be an instance of type 'T0'",
        ),
        (
            12,
            "value of expression (of type 'G?<int>') is not known to be an instance of type 'object'",
        ),
        (
            13,
            "value of expression (of type 'K?') is not known to be an instance of type 'object'",
        ),
        (
            14,
            "value of expression (of type 'array2?<int>') is not known to be an instance of type 'array2<int>' (possible cause: it may be null)",
        ),
        (
            15,
            "value of expression (of type 'seq<K?>') is not known to be an instance of type 'seq<K>'",
        ),
    ];
    check(&[], src, &expected);
}

/// Dafny accepts a display with only `null` for each element type. See `KNOWN_BUGS.md`. A value of
/// another type next to `null`, and each other constructor, has a check.
#[test]
fn a_display_with_only_null_has_no_check() {
    let src = r"
class C { constructor () { } }
method A(g: C) returns (r: seq<C>) { r := [null]; }
method B(g: C) returns (r: seq<C>) { r := [g] + [null]; }
method D(g: C) returns (r: set<C>) { r := {g} + {null}; }
method E(g: C) returns (r: map<int, C>) { r := map[1 := null]; }
method F(g: C) returns (r: seq<C>) { r := [g, null]; }
method G(g: C) returns (r: seq<C>) { r := ([g] + [null])[0 := g]; }
method H(g: C) returns (r: map<int, C>) { r := map[1 := g] + map[2 := null]; }
method I(g: C, n: seq<C?>) returns (r: seq<C>) { r := [null] + n; }
method J(g: C) returns (r: (C, int)) { r := (null, 1); }
method K() { var a := new C[] [null]; }
";
    let (_, found) = errors(&[], src);
    let lines: Vec<usize> = found.iter().map(|(line, _)| *line).collect();
    assert_eq!(lines, [7, 8, 9, 10, 11, 12]);
}

/// Each value of a `return` statement has a check, with one and with several results.
#[test]
fn each_returned_value_has_a_check() {
    let src = r"
class C { constructor () { } }
type Even = x: int | x % 2 == 0
newtype Small = x: int | 0 <= x < 100
method A1() returns (r: nat) { return -1; }
method A2() returns (r: C) { return null; }
method A3() returns (r: Even) { return 3; }
method A4(x: int) returns (r: Small) { return x as Small; }
method A5(c: C?) returns (r: C) { return c; }
method B1() returns (r: nat, s: int) { return -1, 2; }
method B2() returns (s: int, r: nat) { return 2, -1; }
method B3() returns (s: int, r: C) { return 2, null; }
method B4(x: int) returns (r: Even, s: nat, t: int) { return 4, x, 1; }
method B5(x: int) returns (r: Even, s: nat, t: int) { return x, 1, x; }
method B6(c: C?) returns (r: C?, s: C) { return c, c; }
method Good(x: int, c: C?) returns (r: nat, s: C, t: Even) requires x > 0 && c != null { return x, c, 2 * x; }
method Good2(x: int) returns (r: nat) { if x < 0 { return -x; } return x; }
";
    let expected = [
        (5, "value does not satisfy the subset constraints of 'nat'"),
        (
            6,
            "value of expression (of type 'C?') is not known to be an instance of type 'C', because it might be null",
        ),
        (7, "value does not satisfy the subset constraints of 'Even'"),
        (
            8,
            "result of operation might violate newtype constraint for 'Small'",
        ),
        (
            9,
            "value of expression (of type 'C?') is not known to be an instance of type 'C', because it might be null",
        ),
        (10, "value does not satisfy the subset constraints of 'nat'"),
        (11, "value does not satisfy the subset constraints of 'nat'"),
        (
            12,
            "value of expression (of type 'C?') is not known to be an instance of type 'C', because it might be null",
        ),
        (13, "value does not satisfy the subset constraints of 'nat'"),
        (
            14,
            "value does not satisfy the subset constraints of 'Even'",
        ),
        (
            15,
            "value of expression (of type 'C?') is not known to be an instance of type 'C', because it might be null",
        ),
    ];
    check(&[], src, &expected);
}

/// A value with a function inside fits only if the function fits, for each pair of arrow kinds.
#[test]
fn arrow_types_as_type_arguments_have_a_check() {
    let src = r"
datatype Pack<T> = Pack(ghost c: T)
datatype Cov<+T> = Cov(c: T)
method PackPP(x: Pack<()->bool>) returns (y: Pack<()->bool>) { y := x; }
method PackPQ(x: Pack<()->bool>) returns (y: Pack<()-->bool>) { y := x; }
method PackPR(x: Pack<()->bool>) returns (y: Pack<()~>bool>) { y := x; }
method PackQP(x: Pack<()-->bool>) returns (y: Pack<()->bool>) { y := x; }
method PackQQ(x: Pack<()-->bool>) returns (y: Pack<()-->bool>) { y := x; }
method PackQR(x: Pack<()-->bool>) returns (y: Pack<()~>bool>) { y := x; }
method PackRP(x: Pack<()~>bool>) returns (y: Pack<()->bool>) { y := x; }
method PackRQ(x: Pack<()~>bool>) returns (y: Pack<()-->bool>) { y := x; }
method PackRR(x: Pack<()~>bool>) returns (y: Pack<()~>bool>) { y := x; }
method CovPP(x: Cov<()->bool>) returns (y: Cov<()->bool>) { y := x; }
method CovPQ(x: Cov<()->bool>) returns (y: Cov<()-->bool>) { y := x; }
method CovPR(x: Cov<()->bool>) returns (y: Cov<()~>bool>) { y := x; }
method CovQP(x: Cov<()-->bool>) returns (y: Cov<()->bool>) { y := x; }
method CovQQ(x: Cov<()-->bool>) returns (y: Cov<()-->bool>) { y := x; }
method CovQR(x: Cov<()-->bool>) returns (y: Cov<()~>bool>) { y := x; }
method CovRP(x: Cov<()~>bool>) returns (y: Cov<()->bool>) { y := x; }
method CovRQ(x: Cov<()~>bool>) returns (y: Cov<()-->bool>) { y := x; }
method CovRR(x: Cov<()~>bool>) returns (y: Cov<()~>bool>) { y := x; }
method Vintmgboolnatmgbool(x: Pack<int->bool>) returns (y: Pack<nat->bool>) { y := x; }
method Vnatmgboolintmgbool(x: Pack<nat->bool>) returns (y: Pack<int->bool>) { y := x; }
method Vintmgnatintmgint(x: Pack<int->nat>) returns (y: Pack<int->int>) { y := x; }
method Vintmgnatintmmgint(x: Pack<int->nat>) returns (y: Pack<int-->int>) { y := x; }
method Vintmgnatnattgint(x: Pack<int->nat>) returns (y: Pack<nat~>int>) { y := x; }
method Vintmgintintmgnat(x: Pack<int->int>) returns (y: Pack<int->nat>) { y := x; }
method Vintmgintintmmgint(x: Pack<int->int>) returns (y: Pack<int-->int>) { y := x; }
method Vintmgintnattgint(x: Pack<int->int>) returns (y: Pack<nat~>int>) { y := x; }
method K1(r: array<Pack<() ~> bool>>) requires r.Length != 0 modifies r { var p: Pack<() -> bool> := Pack(() reads {} => false); r[0] := p; }
";
    let expected = [
        (
            7,
            "value of expression (of type 'Pack<() --> bool>') is not known to be an instance of type 'Pack<() -> bool>'",
        ),
        (
            10,
            "value of expression (of type 'Pack<() ~> bool>') is not known to be an instance of type 'Pack<() -> bool>'",
        ),
        (
            11,
            "value of expression (of type 'Pack<() ~> bool>') is not known to be an instance of type 'Pack<() --> bool>'",
        ),
        (
            16,
            "value of expression (of type 'Cov<() --> bool>') is not known to be an instance of type 'Cov<() -> bool>'",
        ),
        (
            19,
            "value of expression (of type 'Cov<() ~> bool>') is not known to be an instance of type 'Cov<() -> bool>'",
        ),
        (
            20,
            "value of expression (of type 'Cov<() ~> bool>') is not known to be an instance of type 'Cov<() --> bool>'",
        ),
        (
            22,
            "value of expression (of type 'Pack<int -> bool>') is not known to be an instance of type 'Pack<nat -> bool>'",
        ),
        (
            23,
            "value of expression (of type 'Pack<nat -> bool>') is not known to be an instance of type 'Pack<int -> bool>'",
        ),
        (
            24,
            "value of expression (of type 'Pack<int -> nat>') is not known to be an instance of type 'Pack<int -> int>'",
        ),
        (
            25,
            "value of expression (of type 'Pack<int -> nat>') is not known to be an instance of type 'Pack<int --> int>'",
        ),
        (
            27,
            "value of expression (of type 'Pack<int -> int>') is not known to be an instance of type 'Pack<int -> nat>'",
        ),
    ];
    check(&[], src, &expected);
}

/// A literal, a variable and a result have a check in each place.
#[test]
fn values_of_a_subset_type_of_string_have_a_check() {
    let src = r#"
type Str = s: string | |s| < 3
function F(): string { "abcd" }
function G(): Str { "ab" }
const K: string := "abcd"
method M() returns (r: string) { r := "abcd"; }
method P(x: Str) { }
method A1() { var x: Str := "abcd"; }
method A2() { var x: Str; x := "abcd"; }
method A3(s: string) { var x: Str := s; }
method A4(s: string) { var x: Str; x := s; }
method A5() { var x: Str := F(); }
method A6() { var x: Str; x := F(); }
method A7() { var x: Str; x := M(); }
method A8() { var x: Str := M(); }
method A9() { var x: Str := K; }
method B1() { P("abcd"); }
method B2(s: string) { P(s); }
method B3() { P(F()); }
method B4() returns (r: Str) { return "abcd"; }
method B5(s: string) returns (r: Str) { return s; }
method B6() { var x := "abcd"; var y: Str := x; }
method B7() { var x: Str := @"abcd"; }
method Good(s: string) requires |s| < 2 { var x: Str := "ab"; x := s; x := G(); var y: string := x; P(""); }
"#;
    let expected = [
        (8, "value does not satisfy the subset constraints of 'Str'"),
        (9, "value does not satisfy the subset constraints of 'Str'"),
        (10, "value does not satisfy the subset constraints of 'Str'"),
        (11, "value does not satisfy the subset constraints of 'Str'"),
        (12, "value does not satisfy the subset constraints of 'Str'"),
        (13, "value does not satisfy the subset constraints of 'Str'"),
        (14, "value does not satisfy the subset constraints of 'Str'"),
        (15, "value does not satisfy the subset constraints of 'Str'"),
        (16, "value does not satisfy the subset constraints of 'Str'"),
        (17, "value does not satisfy the subset constraints of 'Str'"),
        (18, "value does not satisfy the subset constraints of 'Str'"),
        (19, "value does not satisfy the subset constraints of 'Str'"),
        (20, "value does not satisfy the subset constraints of 'Str'"),
        (21, "value does not satisfy the subset constraints of 'Str'"),
        (22, "value does not satisfy the subset constraints of 'Str'"),
        (23, "value does not satisfy the subset constraints of 'Str'"),
    ];
    check(&[], src, &expected);
}

/// The context gives its type to a display or an operation, but the value can be outside of it.
#[test]
fn new_values_have_a_check_for_a_subset_type() {
    let src = r#"
type Str = s: string | |s| < 3
type Sq = s: seq<int> | |s| < 3
type St = s: set<int> | 3 !in s
type Mp = m: map<int, int> | 3 !in m
type Ms = m: multiset<int> | 3 !in m
datatype P = P(a: int, b: int)
type Pp = p: P | p.a < p.b witness P(0, 1)
type Tp = p: (int, int) | p.0 < p.1 witness (0, 1)
type Fn = f: int -> int | f(0) == 0 witness x => x
method A1() { var x: Str := "abcd"; }
method A2() { var x: Str := "ab" + "cd"; }
method A3() { var x: Sq := [1, 2, 3, 4]; }
method A4() { var x: St := {1, 3}; }
method A5() { var x: Mp := map[3 := 1]; }
method A6() { var x: Ms := multiset{3}; }
method A7() { var x: Pp := P(2, 1); }
method A8() { var x: Tp := (2, 1); }
method A9() { var x: Fn := y => y + 1; }
method B1(s: Sq) { var x: Sq := s + s; }
method B2(s: Sq) { var x: Sq := s[0..]; }
method B3(s: St) { var x: St := s + {3}; }
method B4(s: Mp) { var x: Mp := s[3 := 1]; }
method B5(s: Sq) { var x: Sq := s + [1]; }
method B6(p: Pp) { var x: Pp := p.(a := 9); }
method B7(b: bool) { var x: Sq := if b then [1] else [1, 2, 3]; }
method B8() { var x: Sq := seq(5, i => i); }
method C1() returns (r: Sq) { return [1, 2, 3]; }
method C2() returns (r: Str) { return "abc"; }
function C3(): Sq { [1, 2, 3] }
function C4(): Str { "abc" }
method C5(x: Sq) { }
method C6() { C5([1, 2, 3]); }
method C7() { var x: seq<Sq> := [[1, 2, 3]]; }
method C8() { var x: seq<Str> := ["abc"]; }
method C9() { var x := new Str[] ["abc"]; }
method D1(m: Mp) { var x: St := m.Keys; }
method D2(m: Mp) { var x: St := m.Values; }
method D3(s: seq<int>) { var x: Ms := multiset(s); }
method D5(a: array<int>) { var x: Sq := a[..]; }
method Good() { var x: Str := "ab"; var y: Sq := [1]; var z: St := {1}; var p: Pp := P(1, 2); }
"#;
    let expected = [
        (11, "value does not satisfy the subset constraints of 'Str'"),
        (12, "value does not satisfy the subset constraints of 'Str'"),
        (13, "value does not satisfy the subset constraints of 'Sq'"),
        (14, "value does not satisfy the subset constraints of 'St'"),
        (15, "value does not satisfy the subset constraints of 'Mp'"),
        (16, "value does not satisfy the subset constraints of 'Ms'"),
        (17, "value does not satisfy the subset constraints of 'Pp'"),
        (18, "value does not satisfy the subset constraints of 'Tp'"),
        (19, "value does not satisfy the subset constraints of 'Fn'"),
        (20, "value does not satisfy the subset constraints of 'Sq'"),
        (22, "value does not satisfy the subset constraints of 'St'"),
        (23, "value does not satisfy the subset constraints of 'Mp'"),
        (24, "value does not satisfy the subset constraints of 'Sq'"),
        (25, "value does not satisfy the subset constraints of 'Pp'"),
        (26, "value does not satisfy the subset constraints of 'Sq'"),
        (27, "value does not satisfy the subset constraints of 'Sq'"),
        (28, "value does not satisfy the subset constraints of 'Sq'"),
        (29, "value does not satisfy the subset constraints of 'Str'"),
        (30, "value does not satisfy the subset constraints of 'Sq'"),
        (31, "value does not satisfy the subset constraints of 'Str'"),
        (33, "value does not satisfy the subset constraints of 'Sq'"),
        (
            34,
            "value of expression (of type 'seq<seq<int>>') is not known to be an instance of type 'seq<Sq>'",
        ),
        (
            35,
            "value of expression (of type 'seq<seq<char>>') is not known to be an instance of type 'seq<Str>'",
        ),
        (36, "value does not satisfy the subset constraints of 'Str'"),
        (38, "value does not satisfy the subset constraints of 'St'"),
        (39, "value does not satisfy the subset constraints of 'Ms'"),
        (40, "value does not satisfy the subset constraints of 'Sq'"),
    ];
    check(&[], src, &expected);
}

/// A branch of type `object` lets the target decide the type.
#[test]
fn a_branch_of_type_object_has_a_check() {
    let src = r"
trait Tr extends object { }
class D extends Tr { constructor () { } }
class K { constructor () { } }
method C4(b: bool, d: D, k: K) returns (r: object) { r := if b then d else k; }
method C5(b: bool, d: D, o: object) returns (r: Tr) { r := if b then d else if b then o else d; }
method C6(b: bool, d: D, k: K, o: object) returns (r: Tr) { r := if b then d else if b then k else o; }
method C8(b: bool, d: D, o: object) returns (r: Tr) { r := match b case true => d case false => o; }
method C9(b: bool, d: D, o: object) returns (r: Tr) requires !b ==> o is Tr { r := if b then d else o; }
";
    let expected = [7, 8];
    let (exit, found) = errors(&[], src);
    // The text names another type for the value than Dafny.
    let lines: Vec<usize> = found.iter().map(|(line, _)| *line).collect();
    assert_eq!(lines, expected);
    assert_eq!(exit, ExitValue::VerificationError);
}

/// The display has the wrong type, and not its element. An array has a check for each element.
#[test]
fn a_display_gets_its_type_from_its_elements() {
    let src = r"
type Even = x: int | x % 2 == 0
method P(s: seq<nat>) { }
method A1(x: int) { var s: seq<nat> := [1, x]; }
method A2(x: int) { var s: seq<Even> := [2, x, 4]; }
method A3(x: int) { var s: set<nat> := {1, x}; }
method A4(x: int) { var s: multiset<nat> := multiset{1, x}; }
method A5(x: int) { var s: map<int, nat> := map[1 := x]; }
method A6(x: int) { var s: map<nat, int> := map[x := 1]; }
method A7(x: int) { P([x]); }
method A8(x: int, y: int) { var s: seq<nat> := [x, y]; }
method A9(x: int) returns (r: seq<nat>) { return [x]; }
method B1(x: int) { var s: (nat, int) := (x, x); }
method B2(x: int) { var s := new nat[] [1, x]; }
method B3(x: int) { var s := new nat[2] [1, x]; }
method B4(x: int) { var s := new Even[] [2, x]; }
method B5(f: int ~> int) { var g: seq<int -> int> := [f]; }
method B6(f: int --> int) { var g: seq<int -> int> := [x => x, f]; }
method B7(x: int) requires x >= 0 { var s: seq<nat> := [1, x]; var t: map<nat, nat> := map[x := x]; var u := new nat[] [x]; }
method B8(x: int) { var s: seq<nat> := [10 / x]; }
method B9(x: int) requires x != 0 { var s: seq<nat> := [10 / x, x]; assert s[0] >= 0; }
class C { var n: nat constructor () { } }
method C1(c: C?) { var s := new C[] [c]; }
method C2(c: C?) { var s := new C[] [null]; }
";
    let expected = [
        (
            4,
            "value of expression (of type 'seq<int>') is not known to be an instance of type 'seq<nat>'",
        ),
        (
            5,
            "value of expression (of type 'seq<int>') is not known to be an instance of type 'seq<Even>'",
        ),
        (
            6,
            "value of expression (of type 'set<int>') is not known to be an instance of type 'set<nat>'",
        ),
        (
            7,
            "value of expression (of type 'multiset<int>') is not known to be an instance of type 'multiset<nat>'",
        ),
        (
            8,
            "value of expression (of type 'map<int, int>') is not known to be an instance of type 'map<int, nat>'",
        ),
        (
            9,
            "value of expression (of type 'map<int, int>') is not known to be an instance of type 'map<nat, int>'",
        ),
        (
            10,
            "value of expression (of type 'seq<int>') is not known to be an instance of type 'seq<nat>'",
        ),
        (
            11,
            "value of expression (of type 'seq<int>') is not known to be an instance of type 'seq<nat>'",
        ),
        (
            12,
            "value of expression (of type 'seq<int>') is not known to be an instance of type 'seq<nat>'",
        ),
        (
            13,
            "value of expression (of type '(int, int)') is not known to be an instance of type '(nat, int)'",
        ),
        (14, "value does not satisfy the subset constraints of 'nat'"),
        (15, "value does not satisfy the subset constraints of 'nat'"),
        (
            16,
            "value does not satisfy the subset constraints of 'Even'",
        ),
        (
            17,
            "value of expression (of type 'seq<int ~> int>') is not known to be an instance of type 'seq<int -> int>'",
        ),
        (
            18,
            "value of expression (of type 'seq<int --> int>') is not known to be an instance of type 'seq<int -> int>'",
        ),
        (20, "possible division by zero"),
        (
            20,
            "value of expression (of type 'seq<int>') is not known to be an instance of type 'seq<nat>'",
        ),
        (
            21,
            "value of expression (of type 'seq<int>') is not known to be an instance of type 'seq<nat>'",
        ),
        (
            23,
            "value of expression (of type 'C?') is not known to be an instance of type 'C', because it might be null",
        ),
        (
            24,
            "value of expression (of type 'C?') is not known to be an instance of type 'C', because it might be null",
        ),
    ];
    check(&[], src, &expected);
}

/// The module does not show that the type is a subset type. Its values have no new check.
#[test]
fn a_provided_type_is_the_same_type_in_each_import() {
    let src = r"
module ValueType {
  export S provides Value, Gimmie
  type Value = s: seq<bool> | |s| <= 10
  function Gimmie(): Value { [true, true, false] }
}
module UI {
  import ValueType`S
  datatype Op = GetOp(value: ValueType.Value)
  datatype Op2 = GetOps(v: ValueType.Value, v': ValueType.Value)
}
import V = ValueType`S
method M() {
  var op := UI.GetOp(V.Gimmie());
  var op2 := UI.GetOps(V.Gimmie(), V.Gimmie());
}
";
    check(&[], src, &[]);
}

/// A value of the type `Pack<() -> bool>` is one of `Pack<() ~> bool>`: `Landin/Knot18.dfy`.
#[test]
fn a_total_function_in_a_datatype_fits_a_wider_arrow_type() {
    let src = r"
datatype Pack<T> = Pack(ghost c: T)
method R0(r: array<Pack<() ~> bool>>) requires r.Length != 0 modifies r
{
  var p: Pack<() -> bool> := Pack(() reads {} => false);
  r[0] := p;
}
";
    check(&[], src, &[]);
}
