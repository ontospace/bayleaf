//! Regression tests for work package WP-25 of the bug audit. Each test names its finding.
//! Expected results come from Dafny 4.11.0.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn verify_src(src: &str) -> (ExitValue, String) {
    let opts = parse_cli_args(vec!["verify", "--no-cache", "--stdin"]).expect("parse opts");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, Some(src.to_owned()), &mut out);
    (exit, String::from_utf8_lossy(&out).into_owned())
}

/// The sorted `line,column` positions of the errors in `out`.
fn error_positions(out: &str) -> Vec<(u32, u32)> {
    let mut found: Vec<(u32, u32)> = out
        .lines()
        .filter_map(|line| {
            let (head, _) = line.split_once("): Error")?;
            let (_, pos) = head.rsplit_once('(')?;
            let (l, c) = pos.split_once(',')?;
            Some((l.parse().ok()?, c.parse().ok()?))
        })
        .collect();
    found.sort_unstable();
    found
}

/// Checks that Dafny's verification errors for `src`, and no others, are reported.
fn assert_errors(src: &str, expected: &[(u32, u32)]) {
    let (exit, out) = verify_src(src);
    assert_eq!(error_positions(&out), expected, "{out}");
    let expected_exit = if expected.is_empty() {
        ExitValue::Success
    } else {
        ExitValue::VerificationError
    };
    assert_eq!(exit, expected_exit, "{out}");
}

#[test]
fn bug_a_055_two_receivers_do_not_share_an_instance_const() {
    assert_errors(
        r"class C { const k: int  constructor(x: int) { k := x; } }
method M(a: C, b: C) { assert a.k == b.k; }
trait T { const z: int }
method N(a: T, b: T) { assert a.z == b.z; }
datatype D = D(x: int) { const c: int := x }
method P(a: D, b: D) { assert a.c == b.c; }
",
        &[(2, 23), (4, 23), (6, 23)],
    );
}

#[test]
fn bug_a_055_ext_22_constructor_and_definition_give_the_const_value() {
    assert_errors(
        r"class C { const k: int  constructor(x: int) ensures k == x { k := x; } }
method M(a: C) { assert a.k == a.k; var c := new C(3); assert c.k == 3; }
datatype D = D(x: int) { const c: int := x }
method P(a: D) { assert a.c == a.x; }
",
        &[],
    );
}

/// All forms of a const declaration in one valid program.
#[test]
fn bug_a_055_valid_uses_of_consts_verify() {
    assert_errors(
        r"trait T extends object { const z: nat  const w: int := z + 1 }
trait V<X(0)> { const vv: X  const n: nat }
class C<X(0)> extends T, V<X> {
  const k: int
  const d: int := k + 1
  static const x: X
  static const y: int := 5
  ghost const g: X
  opaque const o: int := 3
  var f: int
  constructor(a: nat, v: X) ensures k == a {
    k := a; z := a; vv := v;
    if a > 3 { n := 2; }
    new;
    assert k == a;
    f := k;
  }
  method Q() { assert d == k + 1; reveal o; assert o == 3; }
}
datatype D<A> = D(x: A, q: int) { const c: int := q  const u: A := x const nob: int  static const sg: int := 4 }
newtype N = i: int | 0 <= i < 100 { const h: int := (this as int) + 1 }
type Op<A(0)> { const oc: A }
class E { const arr: array<int>  const e: E?  constructor() { arr := new int[3]; e := null; } }
method P(d: D<bool>, n: N, op: Op<int>, c: C<nat>, e: E) {
  assert d.c == d.q; assert d.u == d.x; assert n.h == n as int + 1;
  assert op.oc == op.oc; assert c.x >= 0; assert C<nat>.x == c.x; assert c.vv >= 0; assert c.n >= 0; assert c.w == c.z + 1;
  assert e.arr == e.arr; assert allocated(e.arr);
  assert forall c1: C<nat> :: c1.k == c1.k;
}
",
        &[],
    );
}

#[test]
fn bug_a_055_static_const_depends_on_the_type_arguments() {
    assert_errors(
        r"class C<X(0)> { static const x: X }
method S() { assert C<int>.x == (C<nat>.x as int); }
method S1() { assert C<int>.x == C<int>.x; }
method S2() { assert C<seq<int>>.x == C<seq<nat>>.x; }
method S3() { assert C<bool>.x ==> C<bool>.x; assert C<nat>.x >= 0; }
method S4(c: C<nat>) { assert c.x == C<nat>.x; }
method S5(c: C<nat>, d: C<int>) { assert c.x == d.x; }
class G<Y(0)> { static const s: seq<Y> := []  static const n: int := 5  static const u: int }
method S6() { assert G<int>.n == G<bool>.n; assert G<int>.s == []; }
method S7() { assert G<int>.u == G<bool>.u; }
",
        &[(2, 13), (4, 14), (7, 34), (10, 14)],
    );
}

#[test]
fn bug_a_055_trait_consts_depend_on_the_receiver() {
    assert_errors(
        r"trait T extends object { const z: int  const w: int := z + 1 }
class C extends T { constructor(a: int) ensures z == a { z := a; } }
class D extends T { constructor() { } }
method M() { var c := new C(3); assert c.z == 3; assert c.w == 4; var t: T := c; assert t.z == 3; }
method N(a: T, b: T) { assert a.z == b.z; }
method O(a: C, b: C) { assert a.w == a.z + 1; assert a.w == b.w; }
trait V<X(0)> { const v: X  const m: nat }
class E<Y(0)> extends V<seq<Y>> { constructor(y: Y) ensures v == [y] { v := [y]; m := 2; } }
method P() { var e := new E<int>(3); assert e.v == [3]; assert e.m >= 0; assert e.m == 2; }
method Q(e: E<nat>, f: E<nat>) { assert e.v == f.v; }
",
        &[(5, 23), (6, 46), (9, 73), (10, 33)],
    );
}

#[test]
fn bug_a_055_datatype_newtype_and_abstract_type_consts_depend_on_the_receiver() {
    assert_errors(
        r"datatype D<+A> = D(x: int, y: A) { const c: int := x  const nob: int  const u: A := y  const cc: int := c + 1
  function F(): int { nob }  function G(): A { u }  static const st: int  function H(): int { st } lemma L() ensures cc == x + 1 {} }
method M1(d: D<int>) { assert d.F() == d.nob; }
method M2(d: D<int>) { assert d.G() == d.y; assert d.cc == d.x + 1; }
method M3(d: D<nat>) { var e: D<int> := d; assert e.nob == d.nob; }
method M4(d: D<int>, e: D<int>) { assert d.nob == e.nob; }
method M5(d: D<int>) { assert d.H() == D<int>.st; }
method M6(d: D<int>, e: D<int>) { if d == e { assert d.nob == e.nob; } }
newtype N = i: int | 0 <= i < 100 { const h: int := (this as int) + 1  const q: int }
method N1(n: N, m: N) { assert n.h == n as int + 1; assert n.h == m.h; }
method N2(n: N, m: N) { assert n.q == m.q; }
type Op<A(0)> { const oc: int }
method O1(n: Op<int>, m: Op<int>) { assert n.oc == n.oc; assert n.oc == m.oc; }
",
        &[(5, 43), (6, 34), (10, 52), (11, 24), (13, 57)],
    );
}

#[test]
fn bug_a_055_reveal_of_an_opaque_const_is_for_one_receiver() {
    assert_errors(
        r"class C { opaque const o: int := 3
  method M(c: C) { reveal o; assert o == 3; assert c.o == 3; }
  method N(c: C) { assert o == 3; } }
method P(c: C, d: C) { reveal c.o; assert c.o == 3; assert d.o == 3; }
method R(c: C) { assert c.o == 3; }
datatype D = D(x: int) { opaque const p: int := x  static opaque const q: int := 4 }
method Q(d: D, e: D) { reveal d.p; assert d.p == d.x; assert e.p == e.x; }
method S() { reveal D.q; assert D.q == 4; }
method T() { assert D.q == 4; }
",
        &[(2, 44), (3, 19), (4, 52), (5, 17), (7, 54), (9, 13)],
    );
}

#[test]
fn bug_a_055_the_const_value_of_an_allocated_object_is_allocated() {
    assert_errors(
        r"class Node { constructor() {} }
class C {
  const n: Node
  const s: set<Node>
  constructor(x: Node) ensures n == x && s == {x} && fresh(this) {
    n := x; s := {x};
    new;
    assert allocated(n);
  }
  method Q() { var z := new Node(); assert z != n; assert forall o <- s :: o != z; }
}
method M(c: C) { var z := new Node(); assert z != c.n; var d := new C(z); assert d.n == z; }
method Bad(c: C) { var z := new Node(); var d := new C(z); assert d.n != z; }
",
        &[(13, 59)],
    );
}

#[test]
fn bug_a_055_old_const_of_a_new_object_is_an_error() {
    let (exit, out) = verify_src(
        r"class C { const m: int }
method Good(c: C) { var x := old(c.m); assert x == c.m; }
method Bad() {
  var d := new C;
  var x := old(d.m);
}
",
    );
    // Dafny reports column 17, the member name; bayleaf reports the receiver, as for a field.
    let lines: Vec<u32> = error_positions(&out).iter().map(|p| p.0).collect();
    assert_eq!(lines, [5], "{out}");
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
}

/// `is` tests only for null (BUG-A-035). The declared type of a const must not turn that into a
/// proof of `false`.
#[test]
fn bug_a_055_a_const_of_an_empty_type_does_not_prove_false() {
    for owner in [
        "trait T extends object { const c: Empty }",
        "class T { const c: Empty constructor(e: Empty) { c := e; } }",
    ] {
        let src = format!(
            r"type Empty = x: int | false witness *
{owner}
method M(o: object) ensures false {{
  if o is T {{ var u := o as T; var x := u.c; }}
}}
"
        );
        let (exit, out) = verify_src(&src);
        assert_eq!(exit, ExitValue::VerificationError, "{out}");
    }
}

#[test]
fn bug_a_055_constructor_does_not_have_to_assign_an_array_const() {
    assert_errors(
        r"trait T<Y> extends object { const y: Y }
class A extends T<array<bv8>> { var f: array<int> constructor() {} }
class K { constructor() {} }
class B { const a: array<int> const m: array2<int> constructor() {} }
",
        &[],
    );
    let (exit, out) = verify_src("class K {}\nclass C { const a: K\n  constructor() {} }\n");
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    assert!(out.contains("field 'a', which is subject to"), "{out}");
}

#[test]
fn bug_a_055_trait_const_of_a_datatype_has_its_declared_type() {
    assert_errors(
        r"codatatype Stream<X> = Next(head: X, tail: Stream<X>)
trait T<W> extends object { const k: Stream<W> const n: K }
class K { constructor() {} }
function Head<X>(s: Stream<X>): X { s.head }
method M(t: T<K>) { var x := Head(t.k); assert t.n == t.n; var y: K := t.n; }
",
        &[],
    );
}
