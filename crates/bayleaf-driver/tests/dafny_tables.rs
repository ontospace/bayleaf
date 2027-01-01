//! Tables of small programs with the exit code and the number of errors of `dafny verify` 4.11.0.
//! The second review of the verifier found most of the wrong results in near variants of a fixed
//! program, so each table covers one rule with many variants.

// The functions are tables of Dafny programs, and `{:axiom}` is an attribute of Dafny.
#![allow(clippy::too_many_lines, clippy::literal_string_with_formatting_args)]

use bayleaf_core::parse_cli_args;
use bayleaf_driver::run_with_options;

/// The number of errors of a program with an error before the verifier.
const NOT_VERIFIED: usize = usize::MAX;

/// Each row has the exit code, the number of errors, and a program.
fn same_as_dafny(prelude: &str, rows: &[(i32, usize, &str)]) {
    let mut different = Vec::new();
    for (exit, errors, program) in rows {
        let (got, out) = verify(&format!("{prelude}\n{program}"));
        let noun = if *errors == 1 { "error" } else { "errors" };
        let count = format!(" verified, {errors} {noun}");
        let is_same = if *errors == NOT_VERIFIED {
            !out.contains(" verified, ")
        } else {
            out.contains(&count)
        };
        if got != *exit || !is_same {
            different.push(format!(
                "{program}\n  Dafny: exit {exit}, {count}\n  exit {got}: {out}"
            ));
        }
    }
    assert!(different.is_empty(), "{}", different.join("\n"));
}

fn verify(src: &str) -> (i32, String) {
    let opts = parse_cli_args([
        "verify",
        "--no-cache",
        "--type-system-refresh=false",
        "--general-newtypes=false",
        "--general-traits=legacy",
        "--stdin",
    ])
    .expect("parse opts");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, Some(src.to_owned()), &mut out);
    (exit as i32, String::from_utf8_lossy(&out).into_owned())
}

/// A field or constant of a type that can be empty has its type only after the constructor assigns it.
#[test]
fn fields_have_their_type_after_the_assignment_checks() {
    same_as_dafny(
        "type Empty = x: int | false witness * type E2 = x: int | x > 3 && x < 2 witness * type Ow = x: int | x > 3 witness * type EC = c: C | false witness * type ES = s: seq<int> | false witness * datatype DE = DE(e: Empty) datatype O = N | S(int) class C { var f: int constructor () { } } trait Tr { const tk: Empty }",
        &[
            (
                4,
                1,
                "class D { const k: Empty var z: int constructor K() ensures z == 1 && z == 2 { z := 1; } }",
            ),
            (
                4,
                1,
                "class D { const k: Empty var z: int constructor K() ensures false { } }",
            ),
            (
                4,
                1,
                "class D { const k: Empty var z: int constructor K() ensures k == k && false { new; } }",
            ),
            (
                4,
                1,
                "class D { const k: Empty var z: int constructor K() ensures k > 3 { z := 1; } }",
            ),
            (
                4,
                1,
                "class D { const k: Empty var z: int constructor K() ensures z == 2 { z := 1; new; z := 1; } }",
            ),
            (
                4,
                1,
                "class D { const k: Empty var z: int constructor K() ensures z == 2 { new; assert z == 7; } }",
            ),
            (
                4,
                2,
                "class D { const k: Ow var z: int constructor K() ensures z == 2 { z := 1; } }",
            ),
            (
                4,
                1,
                "class D { const k: Ow var z: int constructor K() ensures k > 3 { z := 1; } }",
            ),
            (
                0,
                0,
                "class D { const k: Ow var z: int constructor K() ensures k > 3 { k := 5; } }",
            ),
            (
                4,
                1,
                "class D { const k: Ow var z: int constructor K() ensures k > 7 { k := 5; } }",
            ),
            (
                4,
                1,
                "class D { const k: Ow constructor K(b: bool) ensures b ==> k == 5 { if b { k := 5; } } }",
            ),
            (
                4,
                1,
                "class D { const k: EC constructor K() ensures false { } }",
            ),
            (
                4,
                1,
                "class D { const k: ES constructor K() ensures false { } }",
            ),
            (
                4,
                1,
                "class D { const k: E2 constructor K() ensures false { } }",
            ),
            (
                4,
                1,
                "class D { const k: seq<Empty> constructor K() ensures false { } }",
            ),
            (
                0,
                0,
                "class D { const k: seq<Empty> constructor K() ensures |k| == 0 { k := []; } }",
            ),
            (
                4,
                1,
                "class D { ghost const k: Empty constructor K() ensures false { } }",
            ),
            (
                4,
                1,
                "class D { const k: Empty constructor K() ensures false { this.k := *; } }",
            ),
            (
                0,
                0,
                "class D { const k: Empty constructor K(e: Empty) ensures false { k := e; } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "class D { const k: Empty constructor K(e: Empty) { k := e; } } method B() ensures false { var d := new D.K(*); }",
            ),
            (
                0,
                0,
                "class D { const k: Empty constructor K() } method B(d: D) ensures false { var y := d.k; }",
            ),
            (
                4,
                1,
                "class D { var k: Empty constructor K() ensures false { } }",
            ),
            (
                4,
                1,
                "class D { var k: Empty var z: int constructor K() ensures z == 2 { new; z := 1; } }",
            ),
            (
                4,
                1,
                "class D { var k: Empty var z: int constructor K() ensures z == 2 { z := 1; assert 1 == 2; new; } }",
            ),
            (
                4,
                1,
                "class D { const k: Empty var z: int constructor K() ensures z == 2 { z := 1; assert 1 == 2; new; } }",
            ),
            (
                4,
                1,
                "class D { const k: Empty const m: int constructor K() ensures m == 2 { m := 1; } }",
            ),
            (
                4,
                1,
                "class D { const k: Empty const m: int := 3 constructor K() ensures m == 2 { } }",
            ),
            (
                4,
                1,
                "class D { const k: Empty const j: Ow constructor K() ensures j == 9 { j := 8; } }",
            ),
            (
                4,
                1,
                "class D extends Tr { constructor K() ensures false { } }",
            ),
            (
                4,
                1,
                "class D extends Tr { constructor K() ensures tk == tk && 1 == 2 { new; } }",
            ),
            (
                4,
                1,
                "class D { const k: Empty constructor K() ensures false { new; var q := k; } }",
            ),
            (
                4,
                2,
                "class D<T> { const k: T var z: int constructor K() ensures z == 2 { z := 1; } }",
            ),
            (
                0,
                0,
                "class D<T> { const k: T constructor K(t: T) ensures k == t { k := t; } }",
            ),
        ],
    );
}

/// A local variable or out-parameter has its type only when it has a value.
#[test]
fn locals_have_their_type_only_when_assigned() {
    same_as_dafny(
        "type Empty = x: int | false witness * type E2 = x: int | x > 3 && x < 2 witness * type Ow = x: int | x > 3 witness * type EC = c: C | false witness * datatype DE = DE(e: Empty) datatype O = N | S(int) class C { var f: int constructor () { } } type Op method Use(x: int) method Out() returns (r: Empty) method Two() returns (r: Empty, i: int)",
        &[
            (4, 1, "method M() { var x: Empty; assert 1 == 2; }"),
            (4, 1, "method M() ensures false { var x: Empty; }"),
            (4, 1, "method M() { ghost var x: Empty; assert 1 == 2; }"),
            (4, 1, "method M() { var x: E2; assert 1 == 2; }"),
            (4, 1, "method M() { var x: EC; assert 1 == 2; }"),
            (4, 1, "method M() { var x: DE; assert 1 == 2; }"),
            (4, 1, "method M() { var x: Op; assert 1 == 2; }"),
            (4, 1, "method M() { var x: seq<Empty>; assert 1 == 2; }"),
            (
                4,
                1,
                "method M() { var x: Empty, y: int; y := 3; assert y == 4; }",
            ),
            (4, 1, "method M() { var x: Empty := *; assert 1 == 2; }"),
            (4, 1, "method M() { var x: Empty; x := *; assert 1 == 2; }"),
            (4, 1, "method M() { var x: Empty; x := *; Use(x); }"),
            (
                4,
                1,
                "method M() { var x: Empty; var y; x, y := *, 3; assert y == 4; }",
            ),
            (
                4,
                1,
                "method M() { var x: Empty, y: int := *, 3; assert y == 4; }",
            ),
            (4, 1, "method M() returns (r: Empty) { assert 1 == 2; }"),
            (4, 1, "method M() returns (r: Empty) ensures false { }"),
            (
                4,
                1,
                "method M() returns (r: Empty) ensures r == r { return *; }",
            ),
            (
                4,
                1,
                "method M() returns (ghost r: Empty) { assert 1 == 2; }",
            ),
            (
                4,
                1,
                "method M(b: bool) { var x: Empty; if b { x := *; } assert 1 == 2; }",
            ),
            (
                4,
                1,
                "method M(n: nat) { var x: Empty; var i := 0; while i < n { x := *; i := i + 1; } assert 1 == 2; }",
            ),
            (
                4,
                1,
                "method M(n: nat) { var x: Empty; for i := 0 to n { x := *; } assert 1 == 2; }",
            ),
            (
                4,
                1,
                "method M(n: nat) { var x: Ow; var i := 0; while i < n { x := 4; i := i + 1; } assert x > 3; }",
            ),
            (
                4,
                1,
                "method M(n: nat) { var x: Ow; var i := 0; while i < n invariant assigned(x) ==> x > 3 { x := 4; i := i + 1; } assert i < 0; }",
            ),
            (
                0,
                0,
                "method M(n: nat) { var x: Ow := 5; var i := 0; while i < n { x := 4; i := i + 1; } assert x > 3; }",
            ),
            (
                4,
                1,
                "method M(n: nat) returns (x: Empty) { var i := 0; while i < n { x := *; i := i + 1; } assert 1 == 2; }",
            ),
            (
                4,
                1,
                "method M(n: nat) { var i := 0; while i < n { var x: Empty; i := i + 1; assert 1 == 2; } }",
            ),
            (
                4,
                2,
                "method M(n: nat) { var i := 0; while i < n { var x: Empty; i := i + 1; } assert i == n; assert 1 == 2; }",
            ),
            (
                4,
                1,
                "method M() { var x: Empty; label L: { x := *; break L; } assert 1 == 2; }",
            ),
            (0, 0, "method M() { var x: Ow; match x case _ => }"),
            (0, 0, "method M() { var x: Ow; match x case y => }"),
            (4, 1, "method M() { var x: Ow; match x case y => Use(y); }"),
            (
                4,
                1,
                "method M() { var x: Ow; match x { case _ => assert 1 == 2; } }",
            ),
            (
                4,
                1,
                "method M() { var x: Ow; match x case 4 => case _ => }",
            ),
            (
                0,
                0,
                "method M() { var x: Ow; var z := match x case _ => 3; }",
            ),
            (
                4,
                1,
                "method M() { var x: Ow; var z := match x case y => 3; }",
            ),
            (4, 1, "method M() { var x: DE; match x case DE(_) => }"),
            (4, 1, "method M() { var x: DE; match x case DE(e) => }"),
            (4, 1, "method M() { var x: Ow; ghost var y := x; }"),
        ],
    );
    same_as_dafny(
        "type Empty = x: int | false witness * type E2 = x: int | x > 3 && x < 2 witness * type Ow = x: int | x > 3 witness * type EC = c: C | false witness * datatype DE = DE(e: Empty) datatype O = N | S(int) class C { var f: int constructor () { } } type Op method Use(x: int) method Out() returns (r: Empty) method Two() returns (r: Empty, i: int)",
        &[
            (4, 1, "method M() { var x: Ow; ghost var f := () => x; }"),
            (
                0,
                0,
                "method M() { var x: Ow; assert assigned(x) ==> x > 3; }",
            ),
            (
                0,
                0,
                "method M() { var x: Ow; assume {:axiom} assigned(x); assert x > 3; }",
            ),
            (
                0,
                0,
                "method M() { var x: Empty; assume {:axiom} assigned(x); assert false; }",
            ),
            (
                4,
                1,
                "method M() { var x: Empty; forall i: int ensures i == i { } assert 1 == 2; }",
            ),
            (4, 1, "method M() { var x: Empty :| true; }"),
            (0, 0, "method M() { var x := Out(); assert false; }"),
            (
                0,
                0,
                "method M() { var x: Empty; x := Out(); assert false; }",
            ),
            (
                4,
                1,
                "method M() { var x: Empty; var y := 1; if y == 2 { x := Out(); } assert 1 == 2; }",
            ),
            (
                0,
                0,
                "method M() { var x: Empty; var i: int; x, i := Two(); assert false; }",
            ),
            (4, 1, "method M() { var a: array<Empty>; assert 1 == 2; }"),
            (4, 1, "method M() { var a := new Empty[0]; assert 1 == 2; }"),
            (4, 1, "method M() { var a := new Empty[3]; assert 1 == 2; }"),
            (4, 1, "method M() { var x: (Empty, int); assert 1 == 2; }"),
            (4, 1, "method M() { var x: C; assert 1 == 2; }"),
            (
                4,
                1,
                "method M() { var x: Empty; assert true by { assert 1 == 2; } }",
            ),
            (
                4,
                1,
                "method M() { opaque ensures 1 == 1 { var x: Empty; } assert 1 == 2; }",
            ),
            (
                4,
                2,
                "method M(n: nat) { var x: Empty; while n > 3 modifies {} decreases x { } }",
            ),
            (
                4,
                1,
                "method M() { var x: map<int, Empty>; assert 1 == 2; }",
            ),
            (4, 1, "method M() { var x: C?; assert 1 == 2; }"),
            (4, 1, "method M<T>() { var x: T; assert 1 == 2; }"),
            (
                4,
                1,
                "method M() { var x: Empty, y: Empty; y := *; assert 1 == 2; }",
            ),
        ],
    );
    same_as_dafny(
        "type G = x: int | x > 3 ghost witness 5 type Ow = x: int | x > 3 witness * class C { var x: int }",
        &[
            (
                4,
                1,
                "method M() returns (r: nat) ensures r >= 0 { r := *; }",
            ),
            (
                4,
                1,
                "method M() returns (r: nat) { r := *; assert r >= 0; }",
            ),
            (4, 1, "method M() { var r: nat; r := *; assert r >= 0; }"),
            (4, 1, "method M() { var r: nat := *; assert r >= 0; }"),
            (
                0,
                0,
                "method M() returns (r: nat, s: nat) { r, s := *, *; assert r >= 0; }",
            ),
            (
                0,
                0,
                "method M() returns (r: nat) ensures r >= 0 { r := 4; r := *; }",
            ),
            (
                4,
                1,
                "method M() returns (r: nat) ensures r >= 0 { while true { r := *; break; } }",
            ),
            (4, 1, "method M() { var x: G; x := *; ghost var y := x; }"),
            (4, 1, "method M() { var x: G; x := *; print x; }"),
            (4, 1, "method M() { var x: G; assert x > 3; }"),
            (0, 0, "method M() { var x: G; }"),
            (4, 1, "method M() { var x: G; ghost var z; z := x; }"),
            (4, 1, "method M() { var x: G := *; assert x > 3; }"),
            (
                4,
                2,
                "method M() { var x: G; var y: G; y := 5; assert y == x; }",
            ),
            (
                0,
                0,
                "method M(c: C) requires c.x == 1 modifies c ensures c.x == 1 ==> 10 / c.x == 10 { c.x := 1; }",
            ),
            (
                0,
                0,
                "method M(c: C) requires c.x == 1 modifies c ensures old(10 / c.x) == 10 { c.x := 1; }",
            ),
            (
                0,
                0,
                "method M(c: C, d: C) requires d.x == 1 modifies c ensures d != c ==> 10 / d.x == 10 { c.x := 1; }",
            ),
        ],
    );
}

/// The same for `return *`, opaque blocks and postconditions.
#[test]
fn returns_have_their_type_only_when_assigned() {
    same_as_dafny(
        "type Empty = x: int | false witness * type Ow = x: int | x > 3 witness * type G = x: int | x > 3 ghost witness 5 type A = x: nat | x < 9 trait Tr extends object { var q: int } class C { var x: int }",
        &[
            (
                4,
                1,
                "method M() { var x: Ow; var y; x, y := *, 3; assert x > 3; }",
            ),
            (
                0,
                0,
                "method M() { var x: Ow; var y; x, y := *, 3; assert assigned(x) ==> x > 3; }",
            ),
            (
                4,
                1,
                "method M() { var x: Ow; var y: Ow; x, y := *, *; assert assigned(x); }",
            ),
            (
                0,
                0,
                "method M() { var x: A; var y; x, y := *, 3; assert x < 9; }",
            ),
            (
                4,
                1,
                "method M() { ghost var x: Ow; var y; x, y := *, 3; assert x > 3; }",
            ),
            (
                0,
                0,
                "method M() { ghost var x: G; var y; x, y := *, 3; assert x > 3; }",
            ),
            (4, 1, "method M() { var x: G; x := *; assert x > 3; }"),
            (
                0,
                0,
                "method M() { var x: Ow := 7; var y; x, y := *, 3; assert x > 3; }",
            ),
            (0, 0, "method M() { var x: Ow := 7; x := *; assert x > 3; }"),
            (0, 0, "method M() { var x: Ow; x :| x < 9; assert x > 3; }"),
            (0, 0, "method M() { var x: Ow :| x < 9; assert x > 3; }"),
            (
                0,
                0,
                "method M() { var x: Ow; x :| assume {:axiom} x < 9; assert x > 3; }",
            ),
            (
                4,
                1,
                "method M() { var x: Ow; opaque ensures true { x := 4; } assert x > 3; }",
            ),
            (
                4,
                1,
                "method M() { var x: Empty; opaque ensures true { x := *; } assert 1 == 2; }",
            ),
            (
                4,
                1,
                "method M() { var c := new C; opaque ensures fresh(c) { c := new C; } assert 1 == 2; }",
            ),
            (
                4,
                1,
                "method M() { var c := new C; opaque ensures true { c := new C; } assert 1 == 2; }",
            ),
            (4, 1, "method M() returns (r: Empty) { return *; }"),
            (
                4,
                1,
                "method M() returns (r: Ow) ensures r > 3 { return *; }",
            ),
            (
                4,
                1,
                "method M() returns (r: nat) ensures r >= 0 { return *; }",
            ),
            (
                4,
                1,
                "method M() returns (r: nat, s: int) ensures s == 4 { return *, 3; }",
            ),
            (
                4,
                1,
                "method M() returns (r: int) ensures r == 0 { return *; }",
            ),
            (
                4,
                1,
                "method M() returns (r: Empty) ensures false { r := *; }",
            ),
            (4, 1, "method M(c: Tr) ensures false { }"),
            (
                4,
                2,
                "class D { const k: Tr constructor () ensures false { } }",
            ),
            (
                4,
                1,
                "class D { const k: Tr constructor (t: Tr) ensures false { k := t; } }",
            ),
            (
                0,
                0,
                "class D { const k: Ow constructor () ensures 1 / k == 0 { k := 5; } }",
            ),
            (
                0,
                0,
                "class D { var k: Ow constructor () ensures 1 / k == 0 { k := 5; } }",
            ),
            (
                0,
                0,
                "class D { var k: Ow constructor () ensures 1 / k == 0 { k := 5; new; } method Q() modifies this { k := 7; assert k > 3; } }",
            ),
            (
                0,
                0,
                "class D { var k: Ow var z: Ow constructor () ensures z > 3 { k := 5; z := k; new; assert k > 3 && z == 5; } }",
            ),
            (
                0,
                0,
                "class D { const k: Ow const z: Ow constructor () ensures z > 3 { k := 5; z := k; new; assert k > 3 && z == 5; } }",
            ),
            (
                0,
                0,
                "class D { const k: Ow constructor (j: Ow) ensures k > 3 { k := j; new; var i := 0; while i < 5 { i := i + 1; } assert k > 3; } }",
            ),
            (
                0,
                0,
                "class D { var k: Ow constructor (j: Ow) ensures k > 3 { k := j; new; var i := 0; while i < 5 modifies this { i := i + 1; } assert k > 3; } }",
            ),
            (
                0,
                0,
                "class D { var n: D constructor (j: D) ensures n == n { n := j; new; assert n is D; } }",
            ),
            (
                0,
                0,
                "class D { var n: D const m: D constructor (j: D) ensures allocated(n) && allocated(m) { n := j; m := n; new; } }",
            ),
            (
                4,
                1,
                "class D { const k: Ow constructor K() ensures k > 4 { k := 5; } } method U() { var d := new D.K(); assert d.k > 4; assert d.k > 5; }",
            ),
            (
                0,
                0,
                "class D { const k: Ow function F(): int ensures F() > 3 { k } constructor K() ensures F() > 3 { k := 5; } }",
            ),
            (
                0,
                0,
                "class D { var c: C const n: nat constructor K(x: C) { c := x; n := 1; new; c := new C; assert n == 1; c.x := 4; } }",
            ),
            (
                4,
                1,
                "method M(c: C) requires c.x == 1 modifies c ensures 10 / c.x == 10 { }",
            ),
            (
                4,
                1,
                "method M(c: C) requires c.x == 1 modifies c ensures 10 / c.x == 10 { c.x := 1; }",
            ),
            (
                0,
                0,
                "method M(c: C) requires c.x == 1 ensures 10 / c.x == 10 { }",
            ),
        ],
    );
}

/// A loop without a body changes its frame, also when an outer loop, a branch or a block contains it.
#[test]
fn loops_without_a_body_change_their_frame() {
    same_as_dafny(
        "class C { var x: int var y: int } type Ow = x: int | x > 3 witness * method Set(c: C) modifies c",
        &[
            (
                4,
                1,
                "method A(n: nat) requires n > 2 ensures false { var j := 0; for i := 0 to n invariant i > 0 ==> j >= 5 { while j < 5 } }",
            ),
            (
                4,
                1,
                "method A(n: nat) { var j := 0; for i := 0 to n { while j < 5 } assert j == 0; }",
            ),
            (
                4,
                3,
                "method A(n: nat) { var j := 0; for i := 0 to n { for k := j to 9 invariant j < 4 } assert j == 0; }",
            ),
            (
                4,
                2,
                "method A(n: nat) { var j := 0; for i := 0 to n { for k := 0 to 9 invariant j < 4 } assert j == 0; }",
            ),
            (
                2,
                0,
                "method A(n: nat) { var j := 0; var k := 0; for i := 0 to n { while j < 5 } assert k == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat, b: bool) { var j := 0; for i := 0 to n { if b { while j < 5 } } assert j == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat, b: bool) { var j := 0; for i := 0 to n { if b { } else { while j < 5 } } assert j == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat, b: bool) { var j := 0; for i := 0 to n { if { case b => while j < 5 case !b => } } assert j == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat, b: bool) { var j := 0; for i := 0 to n { match b { case true => while j < 5 case false => } } assert j == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat) { var j := 0; for i := 0 to n { label L: { while j < 5 } } assert j == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat) { var j := 0; for i := 0 to n { label L: while j < 5 } assert j == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat) { var j := 0; for i := 0 to n { { while j < 5 } } assert j == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat) { var j := 0; for i := 0 to n { for m := 0 to 3 { while j < 5 } } assert j == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat) { var j := 0; for i := 0 to n { var m := 0; while m < 3 { m := m + 1; while j < 5 } } assert j == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat) { var j := 0; for i := 0 to n { while j < 5 break; } assert j == 0; }",
            ),
            (
                2,
                0,
                "method A(n: nat, b: bool) { var j := 0; while true { if b { while j < 5 return; } if !b { break; } } assert j == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat, b: bool) { var j := 0; for i := 0 to n { if b { while j < 5 break; } } assert j == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat, c: C) modifies c { c.x := 0; for i := 0 to n { while c.x < 5 } assert c.x == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat, c: C) modifies c { c.x := 0; for i := 0 to n { while n < 5 modifies c } assert c.x == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat, c: C) modifies c { c.x := 0; for i := 0 to n { while n < 5 modifies {} } assert c.x == 0; }",
            ),
            (
                2,
                0,
                "method A(n: nat, c: C) modifies c { c.x := 0; for i := 0 to n { while n < 5 } assert c.x == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat, c: C) modifies c { c.x := 0; for i := 0 to n { while n < 5 invariant c.x == c.x } assert c.x == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat, c: C) modifies c { c.x := 0; var j := 0; for i := 0 to n { if j == 0 { while c.x < 5 } } assert c.x == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat, c: C) modifies c { c.x := 0; for i := 0 to n { match n { case 0 => case _ => while c.x < 5 } } assert c.x == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat, c: C) modifies c { c.x := 0; for i := 0 to n { label L: { while c.x < 5 } } assert c.x == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat, c: C, d: C) modifies c { d.x := d.x; for i := 0 to n { while c.x < 5 } }",
            ),
            (
                2,
                0,
                "method A(n: nat, c: C, d: C) requires c != d modifies c { var v := d.x; for i := 0 to n { while c.x < 5 } assert d.x == v; }",
            ),
            (
                4,
                1,
                "method A(n: nat, c: C) modifies c { c.x := 0; while c.x < 5 assert c.x == 0; }",
            ),
            (
                2,
                0,
                "method A(n: nat, c: C) modifies c { c.x := 0; for i := 0 to n modifies {} { while c.x < 5 } assert c.x == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat, c: C) modifies c { c.x := 0; for i := 0 to n modifies {} { while c.x < 5 modifies c } }",
            ),
            (
                4,
                1,
                "method A(n: nat) returns (r: int) { r := 0; for i := 0 to n { while r < 5 } assert r == 0; }",
            ),
            (
                4,
                2,
                "method A(n: nat) { var x: Ow; for i := 0 to n { while x < 5 } }",
            ),
            (
                2,
                0,
                "method A(n: nat) { var x: Ow := 4; for i := 0 to n { while x < 5 } assert x > 3; }",
            ),
            (
                2,
                0,
                "method A(n: nat) { var j := 0; for i := 0 to n { var k := 0; while k < 5 } assert j == 0; }",
            ),
            (
                2,
                0,
                "method A(n: nat) { var j := 0; for i := 0 to n { forall k: int | k > j ensures k > 0 } assert j == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat) { var j := 0; for i := 0 to n { ghost var k := 0; assert k == 0 by { while k < 5 } } assert j == 0; }",
            ),
            (
                2,
                0,
                "method A(n: nat) { var j := 0; for i := 0 to n { j := 0; while j < 5 j := 0; } assert j == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat) { var j := 0; var g := 0; for i := 0 to n { while j < 5 decreases g } assert g == 0; }",
            ),
            (
                2,
                0,
                "method A(n: nat) { var j := 0; for i := 0 to n { while * } assert j == 0; }",
            ),
            (
                4,
                2,
                "method A(n: nat) { var j := 0; for i := 0 to n { while * invariant j == 0 } assert j == 0; }",
            ),
            (
                2,
                0,
                "method A(n: nat) { var j := 0; for i := 0 to n { opaque ensures j == 0 { while j < 5 invariant j == 0 } } assert j == 0; }",
            ),
            (
                4,
                1,
                "class D { var j: int constructor (n: nat) ensures j == 0 { j := 0; new; for i := 0 to n { while j < 5 } } }",
            ),
            (
                4,
                1,
                "function F(n: nat): int { 3 } by method { var j := 0; for i := 0 to n { while j < 5 } assert j == 0; return 3; }",
            ),
            (
                4,
                1,
                "lemma A(n: nat) { var j := 0; for i := 0 to n { while j < 5 } assert j == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat) { var j := 0; for i := n downto 0 { while j < 5 } assert j == 0; }",
            ),
            (
                2,
                0,
                "method A(n: nat) { var j := 0; for i := 0 to n { calc { 1; { while j < 5 } 1; } } assert j == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat, c: C) modifies c { c.x := 0; for i := 0 to n { var k := 0; while k < 3 modifies c { k := k + 1; while k < 2 modifies c } } assert c.x == 0; }",
            ),
            (
                4,
                1,
                "method A(n: nat, c: C) modifies c { c.x := 0; var k := 0; while k < 3 { k := k + 1; if k == 2 { Set(c); } } assert c.x == 0; }",
            ),
        ],
    );
}

/// A `match` with one case for all values does not use its scrutinee, or uses it at the binding.
#[test]
fn match_with_one_case_uses_the_scrutinee_with_the_variable() {
    same_as_dafny(
        "type Ow = x: int | x > 3 witness * datatype O = N | S(v: int) datatype DW = DW(o: Ow) method Use(x: int) class C { var f: int } type T0(!new)",
        &[
            (4, 1, "method M() { var x: Ow; match x case y => Use(3); }"),
            (4, 1, "method M() { var x: Ow; match x case y => { } }"),
            (0, 0, "method M() { var x: Ow; match x case _ => Use(3); }"),
            (
                4,
                1,
                "method M() { var x: Ow; match x case y => assert y > 3; }",
            ),
            (
                4,
                1,
                "method M() { var x: Ow; match x { case y => var z := 3; } }",
            ),
            (0, 0, "method M() { var x: O; match x case _ => }"),
            (0, 0, "method M() { var x: O; match x case y => }"),
            (
                4,
                1,
                "method M() { var x: O; match x case N => case S(_) => }",
            ),
            (4, 1, "method M() { var x: O; match x case N => case _ => }"),
            (4, 1, "method M() { var x: O; match x case _ => case N => }"),
            (
                0,
                0,
                "method M(n: int) { var x: Ow; match n case 3 => match x { case _ => } case _ => }",
            ),
            (0, 0, "method M() { var x: Ow; match (x, 3) case _ => }"),
            (
                4,
                1,
                "method M() { var x: Ow; match (x, 3) case (_, _) => }",
            ),
            (
                4,
                1,
                "method M() { var x: Ow; match (x, 3) case (a, b) => }",
            ),
            (
                4,
                1,
                "method M() { var x: Ow; match (x, 3) case (a, b) => Use(b); }",
            ),
            (0, 0, "method M() { var x: Ow; match x + 1 case _ => }"),
            (0, 0, "method M(n: int) { match 1 / n case _ => }"),
            (0, 0, "method M(n: int) { match 1 / n case y => }"),
            (4, 1, "method M(n: int) { match 1 / n case y => Use(3); }"),
            (0, 0, "method M(n: int) { match 1 / n case _ => Use(3); }"),
            (
                0,
                0,
                "method M(n: int) { var z := match 1 / n case _ => 3; }",
            ),
            (
                4,
                1,
                "method M(n: int) { var z := match 1 / n case y => 3; }",
            ),
            (4, 1, "method M(n: int) { match 1 / n case 3 => case _ => }"),
            (0, 0, "method M(c: C?) { match c.f case _ => Use(3); }"),
            (4, 1, "method M(c: C?) { match c.f case y => Use(y); }"),
            (
                4,
                1,
                "method M(c: C?) { match c.f case 0 => case y => Use(y); }",
            ),
            (
                0,
                0,
                "method M() { var x: Ow; ghost var z := match x case _ => 3; }",
            ),
            (
                0,
                0,
                "method M() { var x: Ow; assert match x case _ => true; }",
            ),
            (
                4,
                1,
                "method M() { var x: Ow; assert match x case y => true; }",
            ),
            (
                0,
                0,
                "method M() { var x: Ow; match x case _ => match x case _ => }",
            ),
            (
                4,
                1,
                "method M() { var x: Ow; match x case _ => assert false; }",
            ),
            (
                4,
                1,
                "method M(n: int) { match S(1 / n) case S(_) => Use(3); }",
            ),
            (
                0,
                0,
                "method M(n: int) { match S(1 / n) case _ => Use(3); }",
            ),
            (0, 0, "function F(n: int): int { match 1 / n case _ => 3 }"),
            (4, 1, "function F(n: int): int { match 1 / n case y => 3 }"),
            (
                0,
                0,
                "lemma F(n: int) { match 1 / n case _ => assert n == n; }",
            ),
        ],
    );
}

/// A `modify` statement is checked against the frame of its context, and changes its own frame.
#[test]
fn modify_statements_change_their_frame() {
    same_as_dafny(
        "class C { var x: int var y: int const k: int var n: C? } trait T extends object { var t: int } class CT extends T { }",
        &[
            (
                4,
                1,
                "method M(c: C) modifies c ensures c.x == old(c.x) { modify c; }",
            ),
            (
                0,
                0,
                "method M(c: C, d: C) requires c != d modifies c ensures d.x == old(d.x) { modify c; }",
            ),
            (
                4,
                1,
                "method M(c: C, d: C) modifies c, d ensures d.x == old(d.x) { modify c; }",
            ),
            (4, 1, "method M(c: C, d: C) modifies c { modify c, d; }"),
            (0, 0, "method M(c: C, d: C) modifies c, d { modify c, d; }"),
            (
                4,
                1,
                "method M(c: C) modifies c { c.x := 3; modify c; assert c.x == 3; }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c { c.x := 3; modify c`x; assert c.x == 3; }",
            ),
            (
                0,
                0,
                "method M(c: C) modifies c { c.x := 3; modify c`y; assert c.x == 3; }",
            ),
            (0, 0, "method M(c: C) modifies c`x { modify c`x; }"),
            (4, 1, "method M(c: C) modifies c`x { modify c`y; }"),
            (4, 1, "method M(c: C) modifies c`x { modify c; }"),
            (0, 0, "method M(c: C) modifies c { modify c`x; }"),
            (
                0,
                0,
                "method M(c: C) modifies c { c.x := 3; modify {}; assert c.x == 3; }",
            ),
            (0, 0, "method M(c: C) { modify {}; }"),
            (0, 0, "method M(s: set<C>) modifies s { modify s; }"),
            (
                4,
                1,
                "method M(s: set<C>, c: C) requires c in s modifies s { c.x := 2; modify s; assert c.x == 2; }",
            ),
            (
                0,
                0,
                "method M(s: set<C>, c: C) requires c !in s modifies s, c { c.x := 2; modify s; assert c.x == 2; }",
            ),
            (
                4,
                1,
                "method M(s: seq<C>, c: C) requires c in s modifies s { c.x := 2; modify s; assert c.x == 2; }",
            ),
            (
                0,
                0,
                "method M(s: set<C>, c: C) requires c in s modifies s { modify c; }",
            ),
            (
                2,
                0,
                "method M(c: C) modifies c { c.x := 3; modify c { c.x := 4; } assert c.x == 4; }",
            ),
            (
                2,
                0,
                "method M(c: C) modifies c { c.x := 3; modify c { c.y := 4; } assert c.x == 3; }",
            ),
            (
                4,
                1,
                "method M(c: C, d: C) modifies c, d { modify c { d.x := 4; } }",
            ),
            (4, 1, "method M(c: C, d: C) modifies c { modify d { } }"),
            (
                4,
                1,
                "method M(c: C, d: C) modifies c, d { modify c { modify d; } }",
            ),
            (
                2,
                0,
                "method M(c: C, d: C) modifies c, d { modify c { modify c; } }",
            ),
            (
                2,
                0,
                "method M(c: C, d: C) modifies c, d { modify c { modify c`x; } }",
            ),
            (
                4,
                1,
                "method M(c: C, d: C) modifies c, d { modify c`x { c.y := 3; } }",
            ),
            (
                2,
                0,
                "method M(c: C, d: C) modifies c, d { modify c`x { c.x := 3; } }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c { c.x := 3; for i := 0 to 5 { modify c; } assert c.x == 3; }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c { c.x := 3; for i := 0 to 5 modifies {} { modify c; } }",
            ),
            (
                4,
                1,
                "method M(c: C, d: C) modifies c, d { for i := 0 to 5 modifies d { modify c; } }",
            ),
            (
                0,
                0,
                "method M(c: C, d: C) modifies c, d { for i := 0 to 5 modifies d { modify d; } }",
            ),
            (
                4,
                1,
                "method M(c: C, d: C) requires c != d modifies c, d { c.x := 3; for i := 0 to 5 { modify d; } assert c.x == 3; }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c { c.x := 3; for i := 0 to 5 { if i == 2 { modify c; } } assert c.x == 3; }",
            ),
            (
                2,
                0,
                "method M(c: C) modifies c { c.x := 3; for i := 0 to 5 { modify c { } } assert c.x == 3; }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c { c.x := 3; for i := 0 to 5 { modify c { c.x := i; } } assert c.x == 3; }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c { c.x := 3; var i := 0; while i < 5 modifies c { modify c; i := i + 1; } assert c.x == 3; }",
            ),
            (
                2,
                0,
                "method M(c: C) modifies c { var i := 0; modify c { i := 5; } assert i == 5; }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c { var i := 0; for j := 0 to 3 { modify c { i := 5; } } assert i == 0; }",
            ),
            (0, 0, "method M(c: C?) modifies c { modify c; }"),
            (
                4,
                1,
                "method M(a: array<int>) requires a.Length > 2 modifies a { a[0] := 3; modify a; assert a[0] == 3; }",
            ),
            (
                0,
                0,
                "method M(a: array<int>, c: C) requires a.Length > 2 modifies a, c { a[0] := 3; modify c; assert a[0] == 3; }",
            ),
            (
                0,
                0,
                "method M(a: array<int>) requires a.Length > 2 modifies a { var l := a.Length; modify a; assert a.Length == l; }",
            ),
            (
                4,
                1,
                "method M() { var c := new C; modify c; assert c.x == 0; }",
            ),
            (0, 0, "method M() { var c := new C; modify c; }"),
            (4, 1, "method M(c: C) modifies c { modify c.n; }"),
            (0, 0, "method M(c: C) modifies c, c.n { modify c.n; }"),
            (
                4,
                1,
                "method M(c: C) modifies c requires c.n != null && c.n != c { var v := c.n.x; modify c; assert c.n == old(c.n); }",
            ),
            (4, 2, "method M(c: C) modifies c { modify c.n`x; }"),
            (
                4,
                1,
                "method M(i: int) modifies if i == 0 then {} else {} { modify if 1 / i == 0 then {} else {}; }",
            ),
            (
                4,
                1,
                "method M(t: T) modifies t ensures t.t == old(t.t) { modify t; }",
            ),
            (
                4,
                1,
                "method M(t: T) modifies t ensures t.t == old(t.t) { modify t`t; }",
            ),
            (
                0,
                0,
                "method M(c: C) modifies c { ghost var v := c.x; modify c; assert v == old(c.x); }",
            ),
            (
                0,
                0,
                "method M(c: C) modifies c { label L: modify c; assert old@L(c.x) == old(c.x); }",
            ),
            (
                0,
                0,
                "method M(c: C) modifies c { modify c; assert allocated(c); assert c.n == null || c.n is C; }",
            ),
            (
                4,
                1,
                "method M(c: C) requires c.n == null modifies c { modify c; assert c.n == null; }",
            ),
            (2, NOT_VERIFIED, "lemma M(c: C) { modify c; }"),
            (2, NOT_VERIFIED, "twostate lemma M(c: C) { modify c; }"),
            (
                4,
                1,
                "class D { var j: int constructor () ensures j == 0 { j := 0; new; modify this; } }",
            ),
            (
                0,
                0,
                "class D { var j: int constructor () { j := 0; new; modify this; } }",
            ),
            (
                0,
                0,
                "class D { var j: int constructor () { j := 0; new; modify this`j; } }",
            ),
            (
                4,
                1,
                "class D { var j: int method M() modifies this { j := 0; modify `j; assert j == 0; } }",
            ),
            (4, 1, "class D { var j: int method M() { modify `j; } }"),
            (4, 1, "class D { var j: int method M() { modify this; } }"),
            (0, 0, "iterator It(c: C) modifies c { modify c; }"),
            (
                2,
                NOT_VERIFIED,
                "method M(c: C) modifies c { assert true by { modify c; } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method M(c: C) modifies c { forall i: int ensures i == i { modify c; } }",
            ),
            (
                0,
                0,
                "method M(c: C) modifies c { opaque ensures true { modify c; } }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c { c.x := 3; opaque modifies c { modify c; } assert c.x == 3; }",
            ),
            (
                4,
                1,
                "method M(c: C, b: bool) modifies c { c.x := 3; if b { modify c; } else { } assert c.x == 3; }",
            ),
            (
                4,
                1,
                "method M(c: C, b: bool) modifies c { c.x := 3; match b { case true => modify c; case _ => } assert c.x == 3; }",
            ),
            (
                0,
                0,
                "method M(c: C) modifies c { ghost var i := 3; if i == 3 { modify c; } }",
            ),
            (2, 0, "method M(c: C) modifies c { modify c { return; } }"),
            (
                2,
                0,
                "method M(c: C) modifies c { for i := 0 to 5 { modify c { break; } } }",
            ),
            (0, 0, "method M(o: object) modifies o { modify o; }"),
            (
                0,
                0,
                "method M(c: C) modifies {c} + {c} { modify c; modify c; }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies {c}, c { c.x := 1; modify c, {}; assert c.x == 1; }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method M(c: C) modifies *  decreases * { modify c; }",
            ),
            (2, NOT_VERIFIED, "method M(c: C) modifies c { modify *; }"),
            (2, NOT_VERIFIED, "method M(c: C) modifies c { modify 3; }"),
        ],
    );
}

/// A frame can have only one field of an object. Proofs cannot have a frame.
#[test]
fn frames_can_have_only_one_field() {
    same_as_dafny(
        "class C { var x: int var y: int ghost var g: int }",
        &[
            (
                2,
                NOT_VERIFIED,
                "lemma M(c: C) { while false modifies c { } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method M(c: C) modifies c { forall i: int ensures i == i { while false modifies c { } } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method M(c: C) modifies c { assert true by { while false modifies c { } } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method M(c: C) modifies c { calc { 1; { modify c; } 1; } }",
            ),
            (
                0,
                0,
                "method M(c: C) modifies c { ghost var b := true; if b { modify c; } }",
            ),
            (
                0,
                0,
                "method M(c: C) modifies c { ghost var b := true; if b { modify c`g; } }",
            ),
            (
                2,
                0,
                "method M(c: C) modifies c { ghost var b := true; if b { modify c { } } }",
            ),
            (0, 0, "ghost method M(c: C) modifies c { modify c; }"),
            (
                4,
                1,
                "function F(c: C): int { 3 } by method { modify c; return 3; }",
            ),
            (
                0,
                0,
                "method M(c: C, ghost d: C) modifies c, d { modify d; }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method M(c: C) modifies c { modify c, 3; }",
            ),
            (2, NOT_VERIFIED, "method M(c: C) modifies c { modify c`z; }"),
            (0, 0, "method M(c: C) modifies c { modify c, null; }"),
            (4, 1, "method M(c: C?) modifies c { modify c`x; }"),
            (0, 0, "method M(s: seq<C?>) modifies s { modify s; }"),
            (
                4,
                1,
                "method M(s: seq<C>, i: int) modifies s { modify s[i]; }",
            ),
            (0, 0, "method M(s: multiset<C>) modifies s { modify s; }"),
            (0, 0, "method M(s: iset<C>) modifies s { modify s; }"),
            (
                0,
                0,
                "method M(c: C) modifies c { c.x := 1; modify {c}`y; assert c.x == 1; }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c { c.x := 1; modify {c}`y; assert c.y == old(c.y); }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c { c.x := 1; modify c`y, c`x; assert c.x == 1; }",
            ),
            (
                0,
                0,
                "method M(c: C, d: C) requires c != d modifies c, d { c.x := 1; modify c`y, d; assert c.x == 1; }",
            ),
            (
                4,
                1,
                "method M(c: C, d: C) requires c != d modifies c, d { d.x := 1; modify c`y, d; assert d.x == 1; }",
            ),
            (4, 1, "method M(c: C) modifies c`x { c.y := 1; }"),
            (0, 0, "method M(c: C) modifies c`x { c.x := 1; }"),
            (
                4,
                1,
                "method M(c: C) modifies c { while true modifies c`x { c.y := 1; break; } }",
            ),
            (
                0,
                0,
                "method N(c: C) modifies c`x method M(c: C) modifies c`x { N(c); }",
            ),
            (
                4,
                1,
                "method N(c: C) modifies c`x method M(c: C) modifies c`y { N(c); }",
            ),
            (
                4,
                1,
                "method N(c: C) modifies c method M(c: C) modifies c`y { N(c); }",
            ),
            (
                0,
                0,
                "method N(c: C) modifies c`x method M(c: C) modifies c { c.y := 1; N(c); assert c.y == 1; }",
            ),
            (
                4,
                1,
                "method N(c: C) modifies c`x method M(c: C) modifies c { c.x := 1; N(c); assert c.x == 1; }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c`x { while true modifies c`y { break; } }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c`x { while true modifies c { break; } }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c { c.y := 1; while * modifies c`x { c.x := 1; } assert c.y == 1; }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c { modify c { while * modifies c { c.x := 3; } } }",
            ),
            (
                4,
                2,
                "method M(c: C, d: C) modifies c, d { modify c { while * modifies d { d.x := 3; } } }",
            ),
            (
                4,
                1,
                "method N(c: C) modifies c method M(c: C, d: C) modifies c, d { modify c { N(c); N(d); } }",
            ),
            (
                2,
                0,
                "method M(c: C, d: C) modifies c, d { modify c { } d.x := 4; }",
            ),
            (
                2,
                0,
                "method M(c: C) modifies c { modify c { var d := new C; d.x := 4; } }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c { var d := new C; modify c { d.x := 4; } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method M(c: C) modifies c { modify { var d := c; } }",
            ),
            (
                2,
                0,
                "method M(c: C) modifies c { for i := 0 to 3 { modify {} { var d := new C; } } }",
            ),
            (
                2,
                0,
                "method M(c: C) modifies c { modify c { c.x := 3; return; } }",
            ),
            (
                2,
                0,
                "method M(c: C, d: C) modifies c, d { for i := 0 to 3 { modify c { break; } d.x := 4; } d.x := 4; }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c ensures unchanged(c) { modify c; }",
            ),
            (
                0,
                0,
                "method M(c: C) modifies c ensures unchanged(c`y) { modify c`x; }",
            ),
            (
                0,
                0,
                "method M(c: C) modifies c ensures allocated(c) { modify c; var d := new C; assert d != c; }",
            ),
            (
                0,
                0,
                "method M(c: C) modifies c { var d := new C; modify c; assert fresh(d) && allocated(d); }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c { modify c; ghost var a := c.x; modify c; assert a == c.x; }",
            ),
            (
                0,
                0,
                "class E { var j: int const k: int method M() modifies this { ghost var a := k; j := 1; modify this`j; assert k == a; } }",
            ),
            (
                0,
                0,
                "class E { var j: int var i: int method M() modifies this { j := 1; modify `i; assert j == 1; } }",
            ),
            (
                0,
                0,
                "class E { var j: int var i: int method M() modifies `i { modify `i; } }",
            ),
            (
                4,
                1,
                "class E { var j: int var i: int method M() modifies `i { modify `j; } }",
            ),
            (
                0,
                0,
                "class E { var j: int var i: int method M() modifies `i { i := 3; } }",
            ),
            (
                4,
                1,
                "class E { var j: int var i: int method M() modifies `i { j := 3; } }",
            ),
        ],
    );
    same_as_dafny(
        "class C { var x: int var a: array<int> }",
        &[
            (
                2,
                NOT_VERIFIED,
                "lemma M(c: C) { calc { 1; { modify c; } 1; } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "lemma M(c: C) { assert true by { modify c; } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "lemma M(c: C) { forall i: int ensures i == i { modify c; } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method M(c: C) modifies c { assert true by { calc { 1; { modify c; } 1; } } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method M(c: C) modifies c { forall i: int ensures i == i { assert true by { modify c; } } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method M(c: C) modifies c { calc { 1; { while false modifies c { } } 1; } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "lemma M(c: C) { while false modifies {} { } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "lemma M(c: C) { while false modifies c, c { } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "lemma M(c: C) { for i := 0 to 3 modifies c { } }",
            ),
            (2, NOT_VERIFIED, "lemma M(c: C) { modify {}; }"),
            (2, NOT_VERIFIED, "lemma M(c: C) { modify c { } }"),
            (2, NOT_VERIFIED, "method M(c: C) { modify c.x; }"),
            (2, NOT_VERIFIED, "method M(c: C) { modify true, 3; }"),
            (2, NOT_VERIFIED, "method M(c: C) { modify {1}; }"),
            (
                4,
                1,
                "method M(c: C) { modify {c}, [c], multiset{c}, iset{c}, null, {}; }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method M(c: C, m: map<int, C>) { modify m; }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method M(c: C, f: C -> set<C>) { modify f; }",
            ),
            (4, 1, "method M(c: C) { modify c.a; }"),
            (2, NOT_VERIFIED, "method M<T>(c: T) { modify c; }"),
            (
                2,
                NOT_VERIFIED,
                "method M(c: C) { while false modifies 3 { } }",
            ),
            (2, NOT_VERIFIED, "method M(c: C) modifies 3 { }"),
            (2, NOT_VERIFIED, "method M(c: C) modifies {1} { }"),
            (
                2,
                NOT_VERIFIED,
                "ghost function F(c: C): int { var x := (modify c; 3); x }",
            ),
            (
                2,
                NOT_VERIFIED,
                "ghost function F(c: C): int { assert true by { modify c; } 3 }",
            ),
            (2, NOT_VERIFIED, "least lemma M(c: C) { modify c; }"),
            (
                0,
                0,
                "method M(c: C) modifies c { modify c; } ghost method N(c: C) modifies c { modify c; }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method M(c: C) modifies c { ghost var b := true; if b { modify c { c.x := 1; } } }",
            ),
            (
                0,
                0,
                "method M(c: C) modifies c { ghost var b := c; modify b; }",
            ),
            (
                2,
                0,
                "method M(c: C) modifies c { ghost var b := c; modify b { } }",
            ),
            (
                0,
                0,
                "method M(s: seq<C>) modifies s { modify s; modify set x | x in s; }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method M(c: C) { while false modifies c.x { } }",
            ),
        ],
    );
    same_as_dafny(
        "class C { var x: int var y: int const k: int }",
        &[
            (
                0,
                0,
                "method M(c: C) modifies c ensures unchanged(c`y) { c.x := 1; }",
            ),
            (
                0,
                0,
                "method M(c: C) modifies c ensures unchanged(c`y) { modify c`x; }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c ensures unchanged(c`y) { c.y := 1; }",
            ),
            (
                0,
                0,
                "method N(c: C) modifies c`x method M(c: C) modifies c ensures unchanged(c`y) { N(c); }",
            ),
            (
                0,
                0,
                "method N(c: C) modifies c`x method M(c: C) modifies c ensures c.y == old(c.y) { N(c); }",
            ),
            (2, NOT_VERIFIED, "method M(c: C) modifies c`z { }"),
            (
                2,
                NOT_VERIFIED,
                "method M(c: C) modifies c ensures unchanged(c`z) { }",
            ),
            (2, NOT_VERIFIED, "method M(c: C) modifies {c}`z { }"),
            (2, NOT_VERIFIED, "method M(c: C) modifies c`k { }"),
            (2, NOT_VERIFIED, "function F(c: C): int reads c`z { 3 }"),
            (
                4,
                1,
                "method M(c: C) modifies c decreases * { c.x := 1; while * modifies c`x decreases * { c.x := 1; } assert c.x == 1; }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c decreases * { c.x := 1; while * modifies c decreases * { c.x := 1; } assert c.x == 1; }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c { c.x := 1; var i := 0; while i < 3 modifies c`x { c.x := 1; i := i + 1; } assert c.x == 1; }",
            ),
            (0, 0, "method M(c: C) modifies {c}`x { c.x := 1; }"),
            (4, 1, "method M(c: C) modifies {c}`x { c.y := 1; }"),
            (
                0,
                0,
                "method M(s: seq<C>) requires |s| > 0 modifies s`x { s[0].x := 1; }",
            ),
            (
                4,
                1,
                "method M(s: seq<C>) requires |s| > 0 modifies s`x { s[0].y := 1; }",
            ),
            (
                0,
                0,
                "method M(s: set<C>) modifies s`x { while true modifies s`x decreases 3 { break; } }",
            ),
            (
                0,
                0,
                "method M(s: multiset<C>) modifies s { while true modifies s decreases 3 { break; } }",
            ),
            (
                0,
                0,
                "method M(s: multiset<C>) modifies s { N(s); } method N(s: multiset<C>) modifies s",
            ),
            (
                4,
                1,
                "method M(s: multiset<C>) { N(s); } method N(s: multiset<C>) modifies s",
            ),
            (
                0,
                0,
                "method M(s: iset<C>) modifies s { N(s); } method N(s: iset<C>) modifies s",
            ),
        ],
    );
    same_as_dafny(
        "class C { var x: int const k: int static const s: int function F(): int { 3 } method P() ensures unchanged(`x) { } }",
        &[
            (
                2,
                NOT_VERIFIED,
                "class D { var x: int const k: int method P() modifies `k { } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "class D { var x: int const k: int method P() modifies `z { } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "class D { var x: int const k: int function P(): int reads `k { 3 } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "class D { var x: int const k: int method P() ensures unchanged(`k) { } }",
            ),
            (
                4,
                1,
                "class D { var x: int const k: int method P() modifies this ensures unchanged(`x) { this.x := 1; } }",
            ),
            (
                0,
                0,
                "class D { var x: int var y: int method P() modifies this ensures unchanged(`x) { this.y := 1; } }",
            ),
            (
                4,
                1,
                "class D { var x: int var y: int method P() modifies this ensures unchanged(`x, `y) { this.y := 1; } }",
            ),
            (2, NOT_VERIFIED, "method M(c: C) modifies c`s { }"),
            (2, NOT_VERIFIED, "method M(c: C) modifies c`F { }"),
            (2, NOT_VERIFIED, "method M(c: C) ensures unchanged(c`k) { }"),
            (2, NOT_VERIFIED, "method M(s: seq<C>) modifies s`k { }"),
            (
                4,
                1,
                "method M(s: seq<C>) modifies s`x ensures unchanged(s`x) { if |s| > 0 { s[0].x := 1; } }",
            ),
            (
                0,
                0,
                "method M(s: seq<C>) modifies s ensures unchanged(s`x) { }",
            ),
            (
                4,
                1,
                "method M(s: set<C>, c: C) requires c in s modifies s ensures unchanged(s`x) { c.x := 1; }",
            ),
            (
                0,
                0,
                "method M(s: set<C>, c: C) requires c !in s modifies s, c ensures unchanged(s`x) { c.x := 1; }",
            ),
            (
                0,
                0,
                "trait T extends object { var t: int } class E extends T { } method M(e: E) modifies e`t { e.t := 3; }",
            ),
            (
                4,
                1,
                "trait T extends object { var t: int } class E extends T { } method M(e: E) modifies e ensures unchanged(e`t) { e.t := 3; }",
            ),
            (
                0,
                0,
                "trait T extends object { var t: int method P() modifies `t } class E extends T { var u: int method P() modifies `t { t := 1; } }",
            ),
            (
                4,
                1,
                "trait T extends object { var t: int method P() modifies `t } class E extends T { var u: int method P() modifies `t { u := 1; } }",
            ),
            (0, 0, "method M(a: array<int>) modifies a`Length { }"),
            (2, NOT_VERIFIED, "method M(o: object) modifies o`x { }"),
            (0, 0, "method M(c: C) modifies c, c`x { c.x := 1; }"),
        ],
    );
}

/// Ghost methods, loops and `modify` statements do not change compiled fields.
#[test]
fn ghost_code_changes_only_ghost_fields() {
    same_as_dafny(
        "class C { var x: int ghost var g: int const k: int }",
        &[
            (
                4,
                1,
                "ghost method M(c: C) requires c.g == 1 modifies c ensures 1 / c.g == 1 { }",
            ),
            (
                0,
                0,
                "ghost method M(c: C) requires c.x == 1 modifies c ensures 1 / c.x == 1 { }",
            ),
            (
                0,
                0,
                "ghost method N(c: C) modifies c method M(c: C) requires c.x == 1 && c.g == 1 modifies c { N(c); assert c.x == 1; }",
            ),
            (
                4,
                1,
                "ghost method N(c: C) modifies c method M(c: C) requires c.x == 1 && c.g == 1 modifies c { N(c); assert c.g == 1; }",
            ),
            (
                0,
                0,
                "ghost method M(c: C) requires c.x == 1 modifies c { modify c; assert c.x == 1; }",
            ),
            (
                4,
                1,
                "ghost method M(c: C) requires c.g == 1 modifies c { modify c; assert c.g == 1; }",
            ),
            (
                0,
                0,
                "method M(c: C) requires c.x == 1 modifies c { ghost var b := true; if b { modify c; } assert c.x == 1; }",
            ),
            (
                4,
                1,
                "method M(c: C) requires c.g == 1 modifies c { ghost var b := true; if b { modify c; } assert c.g == 1; }",
            ),
            (
                4,
                1,
                "method M(c: C) requires c.x == 1 modifies c { modify c; assert c.x == 1; }",
            ),
            (
                4,
                1,
                "ghost method M(c: C) requires c.x == 1 modifies c { while * modifies c { c.g := 1; } assert c.x == 1; }",
            ),
            (
                2,
                NOT_VERIFIED,
                "ghost method M(c: C) requires c.x == 1 modifies c { while * decreases * modifies c assert c.x == 1; }",
            ),
            (
                4,
                1,
                "ghost method M(c: C) requires c.x == 1 modifies c { opaque ensures true { c.g := 1; } assert c.x == 1; }",
            ),
            (
                4,
                1,
                "method M(c: C) requires c.x == 1 modifies c { ghost var b := *; while b modifies c { c.g := 1; } assert c.x == 1; }",
            ),
            (
                4,
                2,
                "twostate lemma L(c: C) requires old(c.x) == 1 ensures 1 / c.x == 1 { }",
            ),
            (
                0,
                0,
                "lemma L(c: C) requires c.x == 1 ensures 1 / c.x == 1 { }",
            ),
            (
                0,
                0,
                "method M(c: C) requires c.x == 1 ensures 1 / c.x == 1 { }",
            ),
            (
                4,
                1,
                "method M(c: C) returns (r: C) ensures fresh(r) && 1 / r.x == 1 { r := new C; assume {:axiom} false; }",
            ),
            (
                0,
                0,
                "method M(c: C) modifies c ensures c.x != 0 ensures 1 / c.x == 1 || true { c.x := 1; }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method M(c: C) modifies c ensures c.x != 0 && 1 / c.x == 1 || true { }",
            ),
            (
                0,
                0,
                "method M(c: C) requires c.x == 1 modifies c ensures 1 / old(c.x) == 1 { }",
            ),
            (
                0,
                0,
                "method M(a: array<int>, i: int) requires 0 <= i < a.Length modifies a ensures a[i] == a[i] { }",
            ),
            (
                4,
                1,
                "class D { var j: int var c: C constructor (c: C) requires c.x == 1 ensures 1 / this.c.x == 1 { this.c := c; } }",
            ),
            (
                4,
                1,
                "class D { var j: int constructor () ensures 1 / j == 1 { j := 1; } }",
            ),
            (
                0,
                0,
                "class D { var j: int constructor () ensures j == 1 ensures 1 / j == 1 { j := 1; } }",
            ),
            (
                0,
                0,
                "class D { ghost var R: set<object> method M() requires this in R modifies R ensures this in R { } }",
            ),
            (
                0,
                0,
                "class D { ghost var R: set<object> var n: int method M() requires n == 1 && this !in R modifies R ensures 1 / n == 1 { } }",
            ),
        ],
    );
    same_as_dafny(
        "class C { var x: int ghost var g: int ghost const k: int var a: array<int> ghost var a2: array<int> }",
        &[
            (
                2,
                NOT_VERIFIED,
                "method M(c: C) requires c.x == 1 modifies c { while * modifies c decreases * { } assert c.x == 1; }",
            ),
            (
                0,
                0,
                "method M(c: C) requires c.x == 1 modifies c decreases * { while * modifies c decreases * { } assert c.x == 1; }",
            ),
            (
                0,
                0,
                "method M(c: C) requires c.x == 1 modifies c { var i := 0; while i < 3 modifies c { i := i + 1; } assert c.x == 1; }",
            ),
            (
                0,
                0,
                "method M(c: C) requires c.x == 1 modifies c { ghost var i := 0; while i < 3 modifies c { i := i + 1; } assert c.x == 1; }",
            ),
            (
                4,
                1,
                "method M(c: C) requires c.x == 1 modifies c { var i := 0; while i < 3 modifies c { } assert c.x == 1; }",
            ),
            (
                4,
                1,
                "method M(c: C) requires c.x == 1 modifies c { var i := 0; while i < 3 invariant true modifies c { c.g := 1; } assert c.x == 1; }",
            ),
            (
                0,
                0,
                "method M(c: C) requires c.x == 1 modifies c { for i := 0 to 3 modifies c { c.g := 1; } assert c.x == 1; }",
            ),
            (
                4,
                1,
                "method M(c: C) requires c.g == 1 modifies c { for i := 0 to 3 modifies c { c.g := 1; } assert c.g == 1; }",
            ),
            (
                0,
                0,
                "method M(c: C) requires c.x == 1 modifies c { for i := 0 to 3 modifies c { } assert c.x == 1; }",
            ),
            (
                0,
                0,
                "method M(c: C) requires c.x == 1 modifies c { for i := 0 to 3 { c.g := 1; } assert c.x == 1; }",
            ),
            (
                0,
                0,
                "method M(c: C) requires c.x == 1 modifies c { for i := 0 to 3 { } assert c.x == 1; }",
            ),
            (
                4,
                1,
                "method M(c: C) requires c.x == 1 modifies c { for i := 0 to 3 { c.x := 1; } assert c.x == 1; }",
            ),
            (
                0,
                0,
                "method M(c: C) requires c.x == 1 modifies c { ghost var b := 1; for i := 0 to 3 { for j := 0 to b modifies c { } } assert c.x == 1; }",
            ),
            (
                4,
                1,
                "ghost method N(a: array<int>) modifies a method M(a: array<int>) requires a.Length > 1 && a[0] == 1 modifies a { N(a); assert a[0] == 1; }",
            ),
            (
                4,
                1,
                "ghost method M(a: array<int>) requires a.Length > 1 && a[0] == 1 modifies a { modify a; assert a[0] == 1; }",
            ),
            (
                4,
                1,
                "ghost method M(a: array<int>) requires a.Length > 1 && a[0] == 1 modifies a ensures 1 / a[0] == 1 { }",
            ),
            (
                2,
                NOT_VERIFIED,
                "ghost method N(c: C) modifies c returns (r: C) method M(c: C) modifies c { ghost var r := N(c); assert !fresh(r); }",
            ),
            (
                4,
                1,
                "ghost method N(c: C) returns (r: C) ensures fresh(r) method M(c: C) { ghost var r := N(c); assert false; }",
            ),
            (
                0,
                0,
                "ghost method N(c: C) returns (r: C) ensures fresh(r) { r := new C; }",
            ),
            (
                0,
                0,
                "trait T extends object { ghost var q: int var r: int ghost method N() modifies this } method M(t: T) requires t.r == 1 modifies t { t.N(); assert t.r == 1; }",
            ),
            (
                4,
                1,
                "trait T extends object { ghost var q: int var r: int ghost method N() modifies this } method M(t: T) requires t.q == 1 modifies t { t.N(); assert t.q == 1; }",
            ),
            (
                4,
                1,
                "ghost method N(c: C) modifies c, c.a method M(c: C) requires c.a.Length == 1 && c.a[0] == 1 modifies c, c.a { var a := c.a; N(c); assert c.a == a; assert c.a[0] == 1; }",
            ),
            (
                4,
                1,
                "ghost method N(a: array2<int>) modifies a method M(a: array2<int>) requires a.Length0 > 1 && a.Length1 > 1 && a[0,0] == 1 modifies a { N(a); assert a[0,0] == 1; }",
            ),
            (
                0,
                0,
                "method M(c: C) requires c.x == 1 modifies c { if c.g == 1 { modify c; } else { modify c; } assert c.x == 1; }",
            ),
            (
                0,
                0,
                "method M(c: C) requires c.x == 1 modifies c { if case c.g == 1 => modify c; case true => modify c; assert c.x == 1; }",
            ),
            (
                0,
                0,
                "method M(c: C) requires c.x == 1 modifies c { ghost var b := 0; while b < 3 { modify c; b := b + 1; } assert c.x == 1; }",
            ),
            (
                4,
                1,
                "method M(c: C) requires c.x == 1 modifies c { if c.x == 1 { modify c; } assert c.x == 1; }",
            ),
        ],
    );
}

/// The resolver rejects a ghost method that changes compiled state.
#[test]
fn ghost_methods_cannot_change_compiled_state() {
    same_as_dafny(
        "class C { var x: int ghost var g: int method N() modifies this ghost method GN() modifies this constructor () { } constructor K() ensures true } class P { var x: int }",
        &[
            (
                2,
                NOT_VERIFIED,
                "ghost method M(c: C) modifies c { c.x := 1; }",
            ),
            (
                2,
                NOT_VERIFIED,
                "ghost method M(a: array<int>) requires a.Length > 1 modifies a { a[0] := 1; }",
            ),
            (
                2,
                NOT_VERIFIED,
                "ghost method M(a: array2<int>) requires a.Length0 > 1 && a.Length1 > 1 modifies a { a[0, 0] := 1; }",
            ),
            (
                2,
                NOT_VERIFIED,
                "ghost method M(c: C) modifies c { c.N(); }",
            ),
            (
                2,
                NOT_VERIFIED,
                "ghost method M(c: C) modifies c { c.x, c.g := 1, 2; }",
            ),
            (
                2,
                NOT_VERIFIED,
                "ghost method M(c: C) modifies c { c.x := *; }",
            ),
            (
                2,
                NOT_VERIFIED,
                "ghost method M(c: set<C>) modifies c { forall d | d in c { d.x := 1; } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "ghost method M(a: array<int>) modifies a { forall i | 0 <= i < a.Length { a[i] := 1; } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "ghost method M(c: C) modifies c { if * { c.x := 1; } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "ghost method M(c: C) returns (r: int) modifies c { r := 1; c.x := r; }",
            ),
            (
                2,
                NOT_VERIFIED,
                "class D { var x: int ghost method M() modifies this { x := 1; } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "class D { var x: int ghost method M() modifies this { this.x := 1; } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "class D { var x: int method M() modifies this { ghost var b := true; if b { x := 1; } } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "class D { var x: int var a: array<int> method M() requires a.Length > 1 modifies a { ghost var b := true; if b { a[0] := 1; } } }",
            ),
            (2, NOT_VERIFIED, "lemma M(c: C) { c.x := 1; }"),
            (2, NOT_VERIFIED, "lemma M(c: C) { c.g := 1; }"),
            (
                2,
                NOT_VERIFIED,
                "trait T extends object { var x: int ghost method M() modifies this { x := 1; } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method H() returns (r: int) ghost method M() { var r := H(); }",
            ),
            (
                2,
                NOT_VERIFIED,
                "ghost method H() returns (r: int) ghost method M() { var r := H(); print r; }",
            ),
            (
                2,
                NOT_VERIFIED,
                "ghost method M(c: C) modifies c { while * decreases 3 { c.x := 1; } }",
            ),
        ],
    );
    same_as_dafny(
        "class C { var x: int ghost var g: int constructor () { } constructor K() }",
        &[
            (2, NOT_VERIFIED, "ghost method M() { expect 1 == 1; }"),
            (2, NOT_VERIFIED, "lemma M() { expect 1 == 1; }"),
            (2, NOT_VERIFIED, "lemma M() { print 3; }"),
            (
                2,
                NOT_VERIFIED,
                "lemma M(a: array<int>) requires a.Length > 1 { a[0] := 1; }",
            ),
            (2, NOT_VERIFIED, "lemma M(c: C) { var d := c; d.x := 1; }"),
            (0, 0, "ghost method M() returns (c: C) { c := new C.K(); }"),
            (
                2,
                NOT_VERIFIED,
                "ghost method M() { var c := new C(); c.x := 1; }",
            ),
            (2, NOT_VERIFIED, "lemma M() { var c := new C(); }"),
            (2, NOT_VERIFIED, "lemma M() { var a := new int[3]; }"),
            (
                2,
                NOT_VERIFIED,
                "method H() ensures true { } lemma M() { H(); }",
            ),
            (
                0,
                0,
                "ghost function F(): int { var x := (assert 1 == 1; 3); x } ghost method M() { var y := F(); }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method N(c: C) modifies c { c.x := 1; assert true by { c.x := 2; } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "trait T extends object { var x: int ghost method M() modifies this } class D extends T { ghost method M() modifies this { x := 3; } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "abstract module A { class E { ghost var g: int ghost method M() modifies this { g := 1; } } } module B refines A { class E ... { ghost method M() { ... } } }",
            ),
            (2, NOT_VERIFIED, "twostate lemma L(c: C) { c.g := 1; }"),
            (2, NOT_VERIFIED, "least lemma L(c: C) { c.g := 1; }"),
            (
                0,
                0,
                "ghost method M(a: array<int>) returns (r: int) { r := 0; var b := a; for i := 0 to a.Length { r := r + a[i]; } }",
            ),
        ],
    );
}

/// The locals of the block of a `modify` statement stay visible, and `modify ...` has the frame of the refined statement.
#[test]
fn the_block_of_a_modify_statement_has_no_scope() {
    same_as_dafny(
        "class C { var x: int }",
        &[
            (
                2,
                0,
                "method M(c: C) modifies c { modify c { var d := 3; } assert d == 3; }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c { modify c { var d := 3; } assert d == 4; }",
            ),
            (
                2,
                0,
                "method M(c: C) modifies c { modify c { var d := new C; c.x := 1; } assert fresh(d) && c.x == 1; }",
            ),
            (
                2,
                0,
                "method M(c: C, d: int) modifies c { modify c { var d := 3; } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method M(c: C, b: bool) modifies c { if b { modify c { var d := 3; } } assert d == 3; }",
            ),
            (2, 0, "method M(c: C) modifies assume true; {} { }"),
            (4, 1, "method M(c: C) modifies assert c.x == 1; {} { }"),
            (
                0,
                0,
                "method M(x: int) modifies match x { case 0 => {} case _ => {} } { }",
            ),
            (
                0,
                0,
                "method M(x: int) modifies if x == 0 then {} else {} { }",
            ),
            (0, 0, "method M(x: int) modifies var y := x; {} { }"),
            (0, 0, "method M(x: int) modifies {} { }"),
            (2, NOT_VERIFIED, "method M(x: int) modifies {1} { }"),
            (
                2,
                NOT_VERIFIED,
                "method M(x: int) modifies assume true; {1} { }",
            ),
            (2, 0, "method M(x: int) modifies assume true; [] { }"),
            (0, 0, "method M(x: int) modifies [] { }"),
            (0, 0, "method M(x: int) modifies iset{} { }"),
            (
                2,
                0,
                "method M(x: int) modifies assume true; multiset{} { }",
            ),
            (0, 0, "method M(x: int) { modify {}; }"),
            (2, 0, "method M(x: int) { modify assume true; {}; }"),
            (
                0,
                0,
                "method M(c: C) modifies c { modify if c.x == 0 then {} else {c}; }",
            ),
            (
                2,
                0,
                "module A { class D { var x: int } method M(c: D) modifies c { modify c { c.x := 4; } } } module B refines A { method M... { modify ... { ...; assert c.x == 4; } } }",
            ),
            (
                4,
                1,
                "module A { class D { var x: int } method M(c: D) modifies c { modify c { c.x := 4; } } } module B refines A { method M... { modify ... { ...; assert c.x == 5; } } }",
            ),
            (
                2,
                0,
                "module A { class D { var x: int } method M(c: D) modifies c { modify c; assert true; } } module B refines A { method M... { modify ...; ...; } }",
            ),
        ],
    );
}

/// The `modifies` and `decreases` clauses are checked in the heap at the entry.
#[test]
fn modifies_and_decreases_are_well_formed() {
    same_as_dafny(
        "class C { var x: int const k: int var n: C? }",
        &[
            (
                4,
                1,
                "method M(c: C) modifies if 10 / c.x == 1 then {c} else {} { }",
            ),
            (
                0,
                0,
                "method M(c: C) requires c.x == 1 modifies if 10 / c.x == 1 then {c} else {} { }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies if 10 / c.x == 1 then {c} else {}",
            ),
            (
                4,
                1,
                "method M(c: C) modifies if 10 / c.x == 1 then {c} else {} ensures c.x == 0",
            ),
            (4, 1, "method M(c: C) modifies c.n.n { }"),
            (
                0,
                0,
                "method M(c: C) requires c.n != null modifies c.n.n { }",
            ),
            (4, 1, "method M(c: C?) modifies c`x { }"),
            (0, 0, "method M(c: C?) modifies c { }"),
            (4, 1, "method M(c: C) decreases 10 / c.x { }"),
            (
                0,
                0,
                "method M(c: C) requires c.x == 1 decreases 10 / c.x { }",
            ),
            (
                4,
                1,
                "method M(c: C) modifies c decreases 10 / c.x { c.x := 1; }",
            ),
            (
                0,
                0,
                "method M(c: C) modifies c requires c.x != 0 decreases 10 / c.x { c.x := 0; }",
            ),
            (4, 1, "lemma M(c: C) decreases 10 / c.x { }"),
            (4, 1, "lemma M(x: int) decreases 10 / x { }"),
            (0, 0, "lemma M(x: int) requires x > 0 decreases 10 / x { }"),
            (
                4,
                1,
                "lemma M(x: int) decreases x, 10 / x { if x > 0 { M(x - 1); } }",
            ),
            (
                4,
                1,
                "class D { var x: int constructor (y: int) decreases 10 / y { } }",
            ),
            (
                4,
                1,
                "trait T extends object { var x: int method M() modifies if 10 / x == 1 then {this} else {} }",
            ),
            (4, 1, "method M(s: seq<C>) modifies s[0] { }"),
            (
                0,
                0,
                "method M(s: seq<C>) requires |s| > 0 modifies s[0] { }",
            ),
            (
                4,
                1,
                "method M(s: seq<C>, i: int) modifies set j | 0 <= j < i :: s[j] { }",
            ),
            (4, 1, "method M(a: array<C>) modifies a[0] { }"),
            (
                0,
                0,
                "method M(a: array<C>) requires a.Length > 1 modifies a, a[0], a[1] { }",
            ),
            (
                0,
                0,
                "method M(a: array<C>) requires a.Length > 1 modifies a[..] { }",
            ),
            (
                0,
                0,
                "method M(c: C) returns (r: int) modifies if c.n != null then c.n else c decreases if c.n != null then c.n.x else 0 { r := 1; }",
            ),
            (
                4,
                1,
                "function F(c: C): int reads c requires c.x > 0 { c.x } method M(c: C) modifies if F(c) == 1 then {c} else {} { }",
            ),
            (
                4,
                1,
                "function F(c: C): int reads c requires c.x > 0 { c.x } method M(c: C) decreases F(c) { }",
            ),
            (0, 0, "method M(c: C) decreases * { }"),
            (4, 1, "method M(c: C) modifies assert c.x == 1; {} { }"),
            (0, 0, "method M(x: int) { modify {}; }"),
            (
                4,
                1,
                "method M(x: int) returns (r: int) { modify {}; r := 10 / x; }",
            ),
            (
                4,
                2,
                "method M(x: int) returns (r: int) { while r < x modifies {} { r := r + 1; } }",
            ),
            (
                2,
                0,
                "method M(x: int) returns (r: int) ensures r == 1 modifies {} { modify {} { r := 1; } }",
            ),
            (
                4,
                1,
                "ghost method M(x: int) returns (r: int) { modify {}; r := 10 / x; }",
            ),
        ],
    );
    same_as_dafny(
        "class C { var x: int const k: int var n: C? }",
        &[
            (
                4,
                1,
                "function F(c: C): int reads c, if 10 / c.x == 1 then {c} else {} { 1 }",
            ),
            (
                4,
                1,
                "function F(c: C): int reads c decreases 10 / c.x { 1 }",
            ),
            (
                0,
                0,
                "function F(c: C): int requires c.x == 1 reads c decreases 10 / c.x { 1 }",
            ),
            (4, 1, "function F(x: int): int decreases 10 / x { 1 }"),
            (
                0,
                0,
                "function F(x: int): int requires x > 0 decreases 10 / x { 1 }",
            ),
            (4, 1, "predicate P(s: seq<C>) reads s[0] { true }"),
            (
                4,
                2,
                "method M(x: int) { var i := 0; while i < 3 decreases 10 / x { i := i + 1; } }",
            ),
            (
                4,
                2,
                "method M(x: int) { var i := 0; while i < 3 invariant 10 / x == 1 { i := i + 1; } }",
            ),
            (
                4,
                1,
                "method M(c: C, x: int) modifies c { var i := 0; while i < 3 modifies if 10 / x == 1 then {c} else {} { i := i + 1; } }",
            ),
            (2, NOT_VERIFIED, "method M(c: C) reads c { }"),
            (2, NOT_VERIFIED, "method M(c: C) reads c.n.n { }"),
        ],
    );
    same_as_dafny(
        "class C { var x: int const k: int var n: C? }",
        &[
            (0, 0, "function F(c: C): int decreases c.x { 1 }"),
            (4, 1, "function F(c: C): int decreases 10 / c.x { 1 }"),
            (
                4,
                1,
                "function F(c: C): int requires c.x > 0 decreases 10 / c.x { 1 }",
            ),
            (
                0,
                0,
                "function F(c: C): int reads c requires c.x > 0 decreases 10 / c.x { 1 }",
            ),
            (
                4,
                1,
                "function F(s: seq<int>, i: int): int decreases s[i] { 1 }",
            ),
            (
                0,
                0,
                "function F(s: seq<int>, i: int): int requires 0 <= i < |s| decreases s[i] { 1 }",
            ),
            (
                4,
                1,
                "function F(x: nat): nat decreases x, 10 / x { if x > 0 then F(x - 1) else 0 }",
            ),
            (
                4,
                1,
                "function F(x: nat): nat decreases 10 / (x + 1), x { if x > 0 then F(x - 1) else 0 }",
            ),
            (4, 1, "function F(x: nat): nat decreases 10 / x"),
            (
                4,
                2,
                "trait T { function F(x: nat): nat decreases 10 / x } class D extends T { function F(x: nat): nat decreases 10 / x { 1 } }",
            ),
            (
                4,
                1,
                "opaque function F(x: nat): nat decreases 10 / x { 1 }",
            ),
            (4, 1, "ghost predicate F(x: nat) decreases 10 / x { true }"),
            (
                4,
                1,
                "twostate function F(c: C): int reads c decreases 10 / old(c.x) { 1 }",
            ),
            (0, 0, "least predicate F(x: nat) { x == 0 || F(x - 1) }"),
            (4, 1, "greatest lemma L(x: int) decreases 10 / x { }"),
            (4, 1, "twostate lemma L(c: C) decreases 10 / old(c.x) { }"),
            (
                4,
                1,
                "function F(c: C): int reads c ensures F(c) > 0 decreases 10 / c.x { 1 }",
            ),
            (0, 0, "function F(c: C): int reads * decreases c.x { 1 }"),
            (
                4,
                1,
                "const z: int := 0 function F(c: C): int decreases 10 / z { 1 }",
            ),
        ],
    );
}

/// The well-formedness of `ensures` is checked in the heap after the body.
#[test]
fn postconditions_are_well_formed_in_the_final_state() {
    same_as_dafny(
        "type G = x: int | x > 3 ghost witness 5 type Ow = x: int | x > 3 witness * class C { var x: int }",
        &[
            (
                4,
                1,
                "method M(c: C, d: C) requires d.x == 1 modifies c ensures 10 / d.x == 10 { c.x := 1; }",
            ),
            (
                4,
                1,
                "method M(c: C) requires c.x == 1 modifies c`x ensures 10 / c.x == 10 { }",
            ),
            (
                4,
                1,
                "method M(c: C, a: array<int>) requires a.Length == 1 && a[0] == 1 modifies a ensures 10 / a[0] == 10 { }",
            ),
            (
                0,
                0,
                "method M(c: C, a: array<int>) requires a.Length == 1 && a[0] == 1 modifies a ensures a[0] == 1 { }",
            ),
            (
                0,
                0,
                "ghost method M(c: C) requires c.x == 1 modifies c ensures 10 / c.x == 10 { }",
            ),
            (
                0,
                0,
                "lemma M(c: C) requires c.x == 1 ensures 10 / c.x == 10 { }",
            ),
            (
                4,
                2,
                "twostate lemma M(c: C) requires old(c.x) == 1 ensures 10 / c.x == 10 { }",
            ),
            (
                0,
                0,
                "twostate lemma M(c: C) requires c.x == 1 ensures 10 / c.x == 10 { }",
            ),
            (
                4,
                1,
                "method M(c: C) returns (r: C) requires c.x == 1 ensures fresh(r) ensures 10 / r.x == 10 ensures 10 / c.x == 10 { r := new C; r.x := 1; }",
            ),
            (
                0,
                0,
                "method M(c: C) returns (r: C) requires c.x == 1 ensures fresh(r) && r.x == 1 ensures 10 / r.x == 10 { r := new C; r.x := 1; }",
            ),
            (
                4,
                1,
                "class D { var k: int constructor () ensures 1 / k == 0 { k := 5; } }",
            ),
            (
                0,
                0,
                "class D { var k: int constructor (c: C) requires c.x == 1 ensures k == 1 && 1 / k == 1 && 1 / c.x == 1 { k := 1; } }",
            ),
            (
                4,
                1,
                "class D { var k: int constructor (c: C) requires c.x == 1 modifies c ensures 1 / c.x == 1 { k := 1; } }",
            ),
            (
                4,
                1,
                "class D { var k: int method U() requires k == 1 modifies this ensures 1 / k == 1 { } }",
            ),
        ],
    );
}

/// Dafny guesses witnesses for `:|`. The solver must not find others with quantifier elimination.
#[test]
fn such_that_uses_the_witnesses_of_dafny() {
    same_as_dafny(
        "type G = r: real | r > 3.0 witness 4.0
newtype R = r: real | r > 3.0 witness 4.0",
        &[
            (4, 1, "method M(r: real) { var t: real :| t < r; }"),
            (4, 1, "method M(r: real) { var t: real :| t > r; }"),
            (4, 1, "method M(r: real) { var t: real :| t <= r; }"),
            (4, 1, "method M(r: real) { var t: real :| r < t; }"),
            (0, 0, "method M(r: real) { var t: real :| t == r; }"),
            (0, 0, "method M(r: real) { var t: real :| t < 3.0; }"),
            (0, 0, "method M(r: int) { var t: int :| t < r; }"),
            (0, 0, "method M(r: int) { var t: int :| t > r; }"),
            (0, 0, "method M(r: int) { var t: int :| t > r + 1; }"),
            (0, 0, "method M(r: int) { var t: int :| t < 3; }"),
            (4, 1, "method M(r: int) { var t: int :| t * 2 < r; }"),
            (0, 0, "method M(r: int) { var t: nat :| t > r; }"),
            (
                4,
                1,
                "method M(r: real, s: real) requires r < s { var t: real :| r < t < s; }",
            ),
            (
                0,
                0,
                "method M(r: int, s: int) requires r + 1 < s { var t: int :| r < t < s; }",
            ),
            (
                4,
                1,
                "method M(r: real) { assert exists t: real :: t < r; }",
            ),
            (
                4,
                1,
                "method M(r: real) { assert exists t: real :: t > r; }",
            ),
            (4, 1, "method M(r: int) { assert exists t: int :: t < r; }"),
            (
                0,
                0,
                "function F(r: real): real { var t: real :| t == r; t }",
            ),
            (
                4,
                1,
                "ghost function F(r: real): real { var t: real :| t < r; t }",
            ),
            (
                0,
                0,
                "ghost function F(r: int): int { var t: int :| t < r; t }",
            ),
            (4, 1, "method M(r: real) { var t: real; t :| t < r; }"),
            (
                4,
                1,
                "method M(r: real) { var t: real, u: real :| t < r && u < t; }",
            ),
            (4, 1, "method M(r: real) { var t: real :| t != r; }"),
            (4, 1, "method M(r: int) { var t: int :| t != r; }"),
            (4, 1, "method M(r: int) { var t: int :| t >= r && t != 7; }"),
            (4, 1, "method M(r: real) { var t: G :| t > r; }"),
            (4, 1, "method M(r: R) { var t: R :| t > r; }"),
            (
                4,
                1,
                "method M(r: real) ensures exists t: real :: t < r { }",
            ),
            (4, 1, "method M(r: int) ensures exists t: int :: t < r { }"),
            (4, 1, "method M(r: real) { var t: real :| t < r + 1.0; }"),
            (4, 1, "method M(r: real) { var t: real :| t - 1.0 < r; }"),
            (4, 1, "method M(r: bv8) { var t: bv8 :| t < r; }"),
            (
                0,
                0,
                "method M(r: bv8) requires r > 0 { var t: bv8 :| t < r; }",
            ),
            (
                0,
                0,
                "method M(r: char) requires r > 'a' { var t: char :| t < r; }",
            ),
            (4, 1, "method M(r: ORDINAL) { var t: ORDINAL :| t > r; }"),
            (4, 1, "method M(r: real) { var t: int :| t as real < r; }"),
            (
                4,
                2,
                "method M(r: real) { var t: real :| t < r; assert false; }",
            ),
        ],
    );
    same_as_dafny(
        "class C { var x: int } datatype D = A | B(i: int) | E
datatype L = N | Co(h: int, t: L)",
        &[
            (0, 0, "method M() { var t: set<int> :| 3 !in t; }"),
            (0, 0, "method M() { var t: seq<int> :| |t| < 3; }"),
            (0, 0, "method M() { var t: multiset<int> :| 3 !in t; }"),
            (0, 0, "method M() { var t: map<int, int> :| 3 !in t; }"),
            (0, 0, "method M() { var t: iset<int> :| 3 !in t; }"),
            (0, 0, "method M() { var t: D :| t != B(3); }"),
            (0, 0, "method M() { var t: D :| t.E?; }"),
            (4, 1, "method M() { var t: D :| t.B?; }"),
            (0, 0, "method M() { var t: L :| t.N?; }"),
            (0, 0, "method M() { var t: C? :| t == null || t.x == 3; }"),
            (0, 0, "method M(c: C) { var t: C :| t != c || t == c; }"),
            (0, 0, r#"method M() { var t: string :| t != "abc"; }"#),
            (4, 1, "method M() { var t: char :| t != 'c'; }"),
            (4, 1, "method M() { var t: char :| t < 'c'; }"),
            (0, 0, "method M() { var t: bv8 :| t < 7; }"),
            (4, 1, "method M() { var t: bv8 :| t > 7; }"),
            (4, 1, "method M() { var t: bv8 :| t != 0; }"),
            (0, 0, "method M() { var t: real :| t < 7.0; }"),
            (4, 1, "method M() { var t: real :| t > 7.0; }"),
            (4, 1, "method M() { var t: real :| t >= 7.0; }"),
            (4, 1, "method M() { var t: (int, int) :| t.0 == t.1; }"),
            (0, 0, "method M() { var t: int, u: int :| t < u; }"),
            (0, 0, "method M() { var t: int, u: int :| t <= u; }"),
            (0, 0, "method M() { var t: real, u: real :| t == u; }"),
            (
                0,
                0,
                "method M() { var t: real, u: int :| t == 0.0 && u == 0; }",
            ),
            (0, 0, "method M() { var t: int, u: bool :| t == 0 && u; }"),
            (0, 0, "method M() { var t: bool :| t; }"),
            (
                0,
                0,
                "method M(x: int) { var t: int, u: int :| t > x && u > t; }",
            ),
            (
                0,
                0,
                "method M(x: int) { var t: int, u: int :| t > x && u > x; }",
            ),
            (
                0,
                0,
                "method M(s: set<int>) requires s != {} { var t :| t in s; }",
            ),
            (
                0,
                0,
                "method M(s: set<int>) requires |s| > 3 { var t :| t in s; }",
            ),
            (
                4,
                1,
                "method M(s: seq<real>) requires |s| > 3 { var t :| t in s; }",
            ),
            (
                4,
                1,
                "method M(s: seq<int>) requires |s| > 3 { var t, u :| t in s && u in s; }",
            ),
            (
                0,
                0,
                "method M() { var t: set<int> :| t <= {1, 2} && t != {}; }",
            ),
            (0, 0, "method M() { var t: set<int> :| {1, 2} <= t; }"),
            (4, 1, "method M(r: int) { assert exists t: int :: t > r; }"),
            (
                0,
                0,
                "method M(a: int, b: int) requires a > 0 && b > 0 { assert a * b > 0; }",
            ),
            (0, 0, "method M(a: int) { assert a * a >= 0; }"),
            (
                0,
                0,
                "method M(a: int, b: int) { assert a * a + b * b >= 2 * a * b; }",
            ),
            (
                0,
                0,
                "method M(a: real, b: real) { assert a * a + b * b >= 2.0 * a * b; }",
            ),
            (
                0,
                0,
                "method M(a: int) { assert a % 2 == 0 || a % 2 == 1; }",
            ),
            (
                4,
                0,
                "method M(a: int, n: int) requires n > 0 { assert (a * n) % n == 0; }",
            ),
            (
                0,
                0,
                "method M(a: int, n: int) requires n > 0 { assert a == (a / n) * n + a % n; }",
            ),
            (0, 0, "method M(a: bv8, b: bv8) { assert a & b == b & a; }"),
            (
                0,
                0,
                "method M(a: bv32, b: bv32) { assert (a ^ b) ^ b == a; }",
            ),
            (
                0,
                0,
                "method M(a: real) requires a > 0.0 { assert 1.0 / a > 0.0; }",
            ),
        ],
    );
    same_as_dafny(
        "datatype D = A | B(i: int) | E",
        &[
            (
                4,
                1,
                "method M(s: seq<int>) requires |s| > 3 { var t :| t in s; }",
            ),
            (
                4,
                1,
                "method M(s: seq<int>) requires |s| > 3 { var t: int :| t in s && t == t; }",
            ),
            (
                4,
                1,
                "method M(s: seq<D>) requires |s| > 3 { var t :| t in s; }",
            ),
            (0, 0, "method M() { var t: int :| t in [1, 2]; }"),
            (0, 0, "method M() { var t: int :| t in {1, 2} && t != 1; }"),
            (
                0,
                0,
                "method M() { var t: int :| t in multiset{1, 2} && t != 1; }",
            ),
            (
                0,
                0,
                "method M() { var t: int :| t in map[1 := 2, 3 := 4] && t != 1; }",
            ),
            (
                0,
                0,
                "method M() { var t: real :| t in [1.0, 2.0] && t != 1.0; }",
            ),
            (
                0,
                0,
                "method M(m: map<int, int>) requires m != map[] { var t: int :| t in m; }",
            ),
            (
                0,
                0,
                "method M(m: map<int, int>) requires 3 in m { var t: int :| t in m; }",
            ),
            (
                0,
                0,
                "method M(m: set<int>) requires 3 in m { var t: int, u: int :| t in m && u in m; }",
            ),
            (
                0,
                0,
                "method M(m: set<int>) requires 3 in m { var t: int, u: int :| t in m && u == t; }",
            ),
            (
                0,
                0,
                "method M(m: set<int>) requires 3 in m { var t: int, u: int :| t in m && u > t; }",
            ),
            (
                0,
                0,
                "method M(m: set<int>) requires 3 in m { var t: int, u: bool :| t in m && u; }",
            ),
            (
                0,
                0,
                "method M(x: int) { var t: int, u: int, v: int :| x < t < u < v; }",
            ),
            (
                0,
                0,
                "method M(x: int) { var t: int, u: int, v: int :| v < u < t < x; }",
            ),
            (
                0,
                0,
                "method M(x: int) { var t: int, u: int :| t + u == x; }",
            ),
            (
                0,
                0,
                "method M(x: int) { var t: nat, u: nat :| t - u == x; }",
            ),
            (
                0,
                0,
                "method M(x: nat) { var t: nat, u: nat :| t + u == x; }",
            ),
            (
                0,
                0,
                "method M(x: int) requires x > 9 { var t: int, u: int :| 0 < t < x && 0 < u < x && t != u; }",
            ),
            (0, 0, "method M() { var t: D, u: D :| t != u; }"),
            (0, 0, "method M() { var t: D, u: D :| t == u; }"),
            (
                0,
                0,
                "method M() { var s: seq<int>, t: set<int> :| |s| == |t|; }",
            ),
            (
                0,
                0,
                "method M(k: int) { var s: seq<int> :| |s| == 0 && k == k; }",
            ),
            (4, 1, "method M(k: nat) { var s: seq<int> :| |s| == k; }"),
            (
                0,
                0,
                "method M(r: real) { var t: real, u: int :| t == u as real; }",
            ),
            (
                0,
                0,
                "method M(r: real) { var t: real, u: real :| t == r && u == t; }",
            ),
            (
                4,
                1,
                "method M(r: real) { var t: real, u: real :| t == r && u != t; }",
            ),
            (
                4,
                1,
                "method M(r: int) { var t: int, u: int :| t == r && u != t; }",
            ),
            (4, 1, "method M(r: int) { var t: int :| t > r || t < r; }"),
            (
                4,
                1,
                "method M(r: int) { var t: int :| t > r && t % 2 == 0; }",
            ),
            (
                0,
                0,
                "method M(a: array<int>) requires a.Length > 0 { var i :| 0 <= i < a.Length; }",
            ),
            (
                0,
                0,
                "method M(a: array<int>) requires a.Length > 1 { var i, j :| 0 <= i < j < a.Length; }",
            ),
            (
                0,
                0,
                "method M(a: array<int>) requires a.Length > 1 { var i, j :| 0 <= i < a.Length && 0 <= j < a.Length && i != j; }",
            ),
        ],
    );
}

/// An inherited const uses the value that a refinement gives to another const.
#[test]
fn inherited_consts_use_the_values_of_a_refinement() {
    same_as_dafny(
        "",
        &[
            (
                0,
                0,
                "abstract module A { const k: int const m: int := k + 1 method P() ensures true { } } module B refines A { const k := 5 method Q() ensures m == 6 { } }",
            ),
            (
                0,
                0,
                "abstract module A { const k: int const m: int := k + 1 const n := m + k } module B refines A { const k := 5 lemma Q() ensures n == 11 { } }",
            ),
            (
                4,
                1,
                "abstract module A { const k: int const m: int := k + 1 } module B refines A { const k := 5 lemma Q() ensures m == 7 { } }",
            ),
            (
                0,
                0,
                "abstract module A { const k: int function F(): int { k + 1 } } module B refines A { const k := 5 lemma Q() ensures F() == 6 { } }",
            ),
            (
                0,
                0,
                "abstract module A { const k: int const m: int := k + 1 function F(): int { m } } module B refines A { const k := 5 lemma Q() ensures F() == 6 { } }",
            ),
            (
                4,
                1,
                "abstract module A { const k: int class C { method M() returns (r: int) ensures r == k { r := k; } } } module B refines A { const k := 5 method Q(c: C) { var r := c.M(); assert r == 6; } }",
            ),
            (
                0,
                0,
                "abstract module A { const k: nat const m: int := k + 1 } module B refines A { const k := 5 class E { const z: int := m } lemma Q(e: E) ensures e.z == 6 { } }",
            ),
            (
                0,
                0,
                "abstract module A { const k: int const m: int := k + 1 } module B refines A { const k := 5 } module U { import B lemma Q() ensures B.m == 6 { } }",
            ),
        ],
    );
}

/// A const has the type that the type arguments of its object give, also if this type can be empty.
#[test]
fn consts_have_the_type_argument_of_their_object() {
    same_as_dafny(
        "type W = x: int | x > 5 witness * type O(0) class C<T> { const k: T constructor (w: T) { k := w; } } trait Tr<T> extends object { const k: T } class Gs<T> { const k: T const s: seq<T> constructor (w: T) { k := w; s := [w]; } } class CW { const k: W constructor (w: W) { k := w; } }",
        &[
            (0, 0, "method A(c: C<W>) { assert c.k > 5; }"),
            (4, 1, "method A(c: C<W>) { assert c.k > 6; }"),
            (
                0,
                0,
                "method A(c: C?<W>) requires c != null { assert c.k > 5; }",
            ),
            (0, 0, "method A(c: C?<W>) { assert c != null ==> c.k > 5; }"),
            (0, 0, "method A(c: Tr<W>) { assert c.k > 5; }"),
            (4, 1, "method A(c: Tr<W>) { assert false; }"),
            (
                4,
                1,
                "method A() { var c := new C<W>(9); assert c.k > 5; assert c.k != 9; }",
            ),
            (0, 0, "method A() { var c := new C<W>(9); assert c.k > 5; }"),
            (
                0,
                0,
                "method A(c: Gs<W>) { assert |c.s| > 0 ==> c.s[0] > 5; }",
            ),
            (
                0,
                0,
                "method A(c: Gs<W>) { assert forall x | x in c.s :: x > 5; }",
            ),
            (0, 0, "method A(c: Gs<int -> W>) { assert c.k(3) > 5; }"),
            (0, 0, "method A(c: Gs<(W, O)>) { assert c.k.0 > 5; }"),
            (0, 0, "method A(c: CW) { assert c.k > 5; }"),
            (
                4,
                1,
                "method A<T>(c: C<T>, d: C<W>) { var x: T := c.k; var y: W := d.k; assert false; }",
            ),
            (0, 0, "method A(c: C<C<W>>) { assert c.k.k > 5; }"),
            (0, 0, "function F(c: C<W>): int ensures F(c) > 5 { c.k }"),
            (
                0,
                0,
                "class G { const c: C<W> constructor (d: C<W>) { c := d; } method A() { assert c.k > 5; } }",
            ),
            (
                0,
                0,
                "class G<U> { const c: C<U> constructor (d: C<U>) { c := d; } } method A(g: G<W>) { assert g.c.k > 5; }",
            ),
            (
                4,
                1,
                "method A(c: C<W>) { assert c.k > 5; var d := c; assert d.k == c.k; assert false; }",
            ),
        ],
    );
}

/// The value of a const has no `reads` clause.
#[test]
fn consts_do_not_read_the_heap() {
    same_as_dafny(
        "class K { var z: int const n: int constructor () { } function F(): int reads this { z } function G(): int { 3 } }",
        &[
            (
                4,
                1,
                "class Q { const k: K const s: int := k.z constructor () { k := new K(); } }",
            ),
            (
                0,
                0,
                "class Q { const k: K const s: int := k.n constructor () { k := new K(); } }",
            ),
            (
                4,
                1,
                "class Q { const k: K const s: int := k.F() constructor () { k := new K(); } }",
            ),
            (
                0,
                0,
                "class Q { const k: K const s: int := k.G() constructor () { k := new K(); } }",
            ),
            (
                0,
                0,
                "class Q { const a: array<int> const s: int := a.Length constructor () { a := new int[3]; } }",
            ),
            (
                4,
                1,
                "class Q { const a: array<int> const s: seq<int> := a[..] constructor () { a := new int[3]; } }",
            ),
            (4, 1, "datatype Dt = Dt(c: K) { const v: int := c.z }"),
            (0, 0, "datatype Dt = Dt(c: K) { const v: int := c.n }"),
            (
                4,
                1,
                "class Q { const k: K const s: int -> int := (x: int) => k.z constructor () { k := new K(); } }",
            ),
            (
                0,
                0,
                "class Q { const k: K const s: int ~> int := (x: int) reads k => k.z constructor () { k := new K(); } }",
            ),
            (
                4,
                1,
                "class Q { var z: int const s: int := z constructor () { } }",
            ),
            (
                0,
                0,
                "class Q { const k: K const s: bool := k == k constructor () { k := new K(); } }",
            ),
            (
                4,
                1,
                "trait Q extends object { const k: K const s: int := k.z }",
            ),
            (
                4,
                1,
                "class Q { const k: K ghost const s: int := k.z constructor () { k := new K(); } }",
            ),
        ],
    );
}

/// The object `this` of a trait is not null, and an opaque block does not change the frame of a loop without a body.
#[test]
fn this_of_a_trait_is_an_object() {
    same_as_dafny(
        "class C { var x: int }",
        &[
            (
                0,
                0,
                "trait S { var id: int method D() ensures id >= 0 || id < 0 { } }",
            ),
            (0, 0, "trait S { var id: nat method D() ensures id >= 0 }"),
            (0, 0, "trait S { var id: nat method D() requires id > 3 }"),
            (
                0,
                0,
                "trait S { var id: nat predicate P() reads this { id > 3 } }",
            ),
            (
                0,
                0,
                "trait S { var id: nat } class E extends S { } method D(s: E) modifies s { s.id := 4; var t: S := s; assert t.id == 4; }",
            ),
            (
                0,
                0,
                "trait S { const id: nat method D() ensures id >= 0 { } }",
            ),
            (0, 0, "trait S { method D() ensures this == this { } }"),
            (
                2,
                0,
                "method B() { var i := 0; opaque ensures true { while i < 5 } assert i == 0; }",
            ),
            (
                4,
                1,
                "method B() { var i := 0; opaque ensures true { i := 1; while i < 5 } assert i == 0; }",
            ),
            (
                4,
                1,
                "method B() { var i := 0; opaque ensures i == 0 { while i < 5 } assert i == 0; }",
            ),
            (
                4,
                1,
                "method B(c: C) modifies c { c.x := 1; opaque ensures true { while c.x < 5 modifies c } assert c.x == 1; }",
            ),
            (
                4,
                1,
                "method B() { var i := 0; while i < 1 { opaque ensures true { while i < 5 } i := i + 1; } assert i == 0; }",
            ),
            (
                0,
                0,
                "method M(m: map<int, int>) requires 3 in m { var y :| y in m.Keys; }",
            ),
        ],
    );
}

#[test]
fn specifications_are_checked_apart_from_the_body() {
    same_as_dafny(
        "class C { var x: int const k: int var n: C? } predicate P(x: int) { x > 0 } function F(x: int): int requires x > 0 { x }",
        &[
            (0, 0, "method M(x: int) { }"),
            (0, 0, "method M(x: int) requires x > 0 { }"),
            (0, 0, "method M(x: int) requires P(x) { }"),
            (4, 1, "method M(x: int) requires F(x) == 1 { }"),
            (0, 0, "method M(x: int) requires x > 0 && F(x) == 1 { }"),
            (
                0,
                0,
                "method M(x: int) requires x > 0 ensures F(x) == x { }",
            ),
            (0, 0, "method M(x: int) requires x > 0 { assert x > 0; }"),
            (0, 0, "method M(x: int) requires P(x) ensures P(x) { }"),
            (4, 1, "method M(x: int) requires 10 / x == 1 { }"),
            (
                0,
                0,
                "method M(x: int) requires x > 0 && 10 / x == 1 { assert x > 5; }",
            ),
            (
                0,
                0,
                "method M(x: int) requires x > 0 && 10 / x == 1 ensures 10 / x == 1 { }",
            ),
            (
                0,
                0,
                "method M(x: int) returns (r: int) ensures r == x { r := x; }",
            ),
            (
                0,
                0,
                "method M(x: int) returns (r: int) ensures r > 0 ==> 10 / r >= 0 { r := x; }",
            ),
            (
                4,
                1,
                "method M(x: int) returns (r: int) ensures 10 / r >= 0 { r := 3; }",
            ),
            (
                4,
                1,
                "method M(c: C) requires c.x == 1 modifies c ensures 10 / c.x == 10 { }",
            ),
            (
                0,
                0,
                "method M(c: C) requires c.x == 1 modifies c ensures c.x == 0 { c.x := 0; }",
            ),
            (
                0,
                0,
                "method M(c: C) requires c.n != null && c.n.x == 3 { assert c.n.x == 3; }",
            ),
            (
                0,
                0,
                "method M(s: seq<int>) requires |s| > 2 && s[1] == 3 ensures s[1] == 3 { }",
            ),
            (
                0,
                0,
                "method M(s: seq<int>) requires |s| > 2 && s[1] == 3 { var t := s[1]; }",
            ),
            (
                4,
                1,
                "method M(s: seq<int>, i: int) requires s[i] == 3 ensures s[i] == 3 { }",
            ),
            (
                0,
                0,
                "lemma L(x: int) requires x > 0 && 10 / x == 1 ensures 10 / x > 0 { }",
            ),
            (
                0,
                0,
                "lemma L(x: nat) requires P(x) decreases x { if x > 1 { L(x - 1); } }",
            ),
            (
                4,
                1,
                "class D { var y: int constructor (z: int) requires 10 / z == 1 ensures y == 10 / z { y := 1; } }",
            ),
            (
                0,
                0,
                "class D { const y: int constructor (z: int) requires z > 0 ensures y == 10 / z { y := 10 / z; } }",
            ),
            (
                0,
                0,
                "trait T extends object { method M(x: int) returns (r: int) requires x > 0 ensures 10 / x > r } class E extends T { method M(x: int) returns (r: int) requires x > 0 ensures 10 / x > r { r := -1; } }",
            ),
            (
                4,
                1,
                "trait T extends object { method M(x: int) returns (r: int) requires x > 0 ensures 10 / x > r } class E extends T { method M(x: int) returns (r: int) requires x > 1 ensures 10 / x > r { r := -1; } }",
            ),
            (
                0,
                0,
                "twostate lemma L(c: C) requires old(c.x) > 0 && 10 / old(c.x) == 1 ensures 10 / old(c.x) == 1 { }",
            ),
            (
                0,
                0,
                "least predicate Q(x: nat) { x == 0 || Q(x - 1) } least lemma L(x: nat) requires Q(x) && 10 / (x + 1) >= 0 ensures x >= 0 { }",
            ),
            (
                0,
                0,
                "ghost method M(x: int) requires lab: x > 0 requires 10 / x == 1 { reveal lab; assert x > 0; }",
            ),
            (
                4,
                1,
                "method M(x: int) requires lab: x > 0 { assert x > 0; }",
            ),
            (
                0,
                0,
                "method M(a: array<int>) requires a.Length > 0 modifies a ensures a[0] == 1 { a[0] := 1; }",
            ),
            (
                4,
                2,
                "method M(a: array<int>) modifies a ensures a[0] == 1 { }",
            ),
            (
                4,
                1,
                "method {:axiom} M(x: int) requires 10 / x == 1 ensures 10 / x == 1",
            ),
        ],
    );
}

#[test]
fn axioms_with_a_body_are_verified() {
    same_as_dafny(
        "class C { var x: int }",
        &[
            (
                4,
                1,
                "method {:axiom} M(x: int) requires 10 / x == 1 ensures 10 / x == 1",
            ),
            (
                0,
                0,
                "method {:axiom} M(x: int) requires x > 0 ensures 10 / x == 1",
            ),
            (0, 0, "method {:axiom} M(x: int) requires x > 0"),
            (4, 1, "method {:axiom} M(x: int) ensures false { }"),
            (4, 1, "lemma {:axiom} M(x: int) ensures false { }"),
            (4, 2, "lemma {:axiom} M(x: int) ensures 10 / x == 1 { }"),
            (4, 1, "lemma {:axiom} M(x: int) ensures 10 / x == 1"),
            (0, 0, "lemma {:axiom} M(x: int) ensures x == 1"),
            (4, 1, "lemma {:axiom} M(s: seq<int>) ensures s[0] == 1"),
            (
                4,
                1,
                "function {:axiom} F(x: int): int requires 10 / x == 1",
            ),
            (
                4,
                1,
                "function {:axiom} F(x: int): int requires x > 0 ensures 10 / F(x) == 1",
            ),
            (
                4,
                1,
                "function {:axiom} F(x: int): int requires x > 0 { 10 / (x - 1) }",
            ),
            (
                4,
                1,
                "trait T { method {:axiom} M(x: int) requires 10 / x == 1 }",
            ),
            (
                4,
                1,
                "class D { constructor {:axiom} K(x: int) requires 10 / x == 1 }",
            ),
            (
                0,
                0,
                "lemma {:axiom} M(x: int) ensures x == 1 method N(x: int) { M(x); assert x == 1; }",
            ),
            (4, 1, "least lemma {:axiom} L(x: int) ensures 10 / x == 1"),
            (4, 1, "lemma M(x: int) ensures {:axiom} 10 / x == 1"),
            (
                4,
                1,
                "method {:axiom} M(c: C) requires c.x > 0 modifies c ensures 10 / c.x == 1",
            ),
            (
                0,
                0,
                "method M(x: int) requires lab: x > 0 requires 10 / x == 1",
            ),
            (
                4,
                1,
                "method M(x: int) requires lab: x > 0 ensures 10 / x >= 0 { }",
            ),
            (
                0,
                0,
                "method M(x: int) requires lab: x > 0 ensures 10 / x >= 0 { reveal lab; }",
            ),
            (
                4,
                1,
                "method M(x: int) requires lab: x > 0 { assert x > 0; }",
            ),
            (
                4,
                1,
                "method M(x: int) requires lab: x > 0 ensures x > 0 { }",
            ),
            (
                4,
                1,
                "method M(x: int) requires lab: x > 0 { var y := 10 / x; }",
            ),
            (
                0,
                0,
                "method M(x: int) requires lab: x > 0 modifies if 10 / x == 1 then {} else {} { }",
            ),
        ],
    );
    same_as_dafny(
        "class C { var x: int }",
        &[
            (4, 1, "const {:axiom} c: int := 10 / 0"),
            (4, 1, "const {:axiom} c: nat := -1"),
            (
                4,
                1,
                "function {:axiom} F(x: int): int ensures F(x) == 1 { 2 }",
            ),
            (0, 0, "function {:axiom} F(x: int): int ensures F(x) == 1"),
            (4, 1, "function {:axiom} F(x: int): nat { -1 }"),
            (
                4,
                1,
                "function {:axiom} F(x: nat): nat { if x == 0 then 0 else F(x) }",
            ),
            (4, 1, "method {:axiom} M(c: C) { c.x := 1; }"),
            (
                4,
                1,
                "method {:axiom} M(x: int) returns (r: nat) { r := x; }",
            ),
            (4, 1, "method {:axiom} M(x: int) { M(x); }"),
            (4, 1, "method {:axiom} M() { while true { } }"),
            (
                4,
                1,
                "class D { constructor {:axiom} K() ensures false { } }",
            ),
            (
                0,
                0,
                "trait T extends object { method M() ensures true } class D extends T { method {:axiom} M() ensures false }",
            ),
            (
                4,
                1,
                "trait T extends object { method M() ensures 1 == 2 } class D extends T { method {:axiom} M() ensures true }",
            ),
            (
                0,
                0,
                "trait T extends object { method M() requires false } class D extends T { method {:axiom} M() requires false { } }",
            ),
            (
                4,
                1,
                "trait T extends object { function F(): int ensures F() == 2 } class D extends T { function {:axiom} F(): int }",
            ),
            (4, 1, "module {:axiom} X { method M() ensures false { } }"),
            (4, 1, "class {:axiom} X { method M() ensures false { } }"),
            (4, 1, "iterator {:axiom} It() ensures false { }"),
            (4, 1, "predicate {:axiom} P(x: int) { 10 / x == 1 }"),
            (4, 1, "ghost function {:axiom} F(x: int): int { 10 / x }"),
            (
                4,
                1,
                "function {:opaque} {:axiom} F(x: int): int { 10 / x }",
            ),
            (
                0,
                0,
                "lemma {:axiom} L(n: nat) ensures n * 2 == n + n { if n > 0 { L(n - 1); } }",
            ),
        ],
    );
}

#[test]
fn postconditions_of_functions_without_a_body_are_well_formed() {
    same_as_dafny(
        "class C { var x: int }",
        &[
            (
                4,
                1,
                "function {:axiom} F(x: int): int ensures 10 / F(x) == 1",
            ),
            (
                0,
                0,
                "function {:axiom} F(x: int): int ensures F(x) > 0 ensures 10 / F(x) == 1",
            ),
            (
                4,
                1,
                "function {:axiom} F(x: int): (r: int) ensures 10 / r == 1",
            ),
            (
                0,
                0,
                "function {:axiom} F(x: int): (r: nat) ensures 10 / (r + 1) >= 0",
            ),
            (
                4,
                1,
                "function {:axiom} F(s: seq<int>): (r: seq<int>) ensures |r| == |s| ensures r[0] == 1",
            ),
            (
                0,
                0,
                "function {:axiom} F(s: seq<int>): (r: seq<int>) ensures |r| == |s| > 0 && r[0] == 1",
            ),
            (
                4,
                1,
                "trait T extends object { function F(x: int): int ensures 10 / F(x) == 1 }",
            ),
            (
                0,
                0,
                "trait T extends object { var y: int function F(x: int): int reads this ensures F(x) == y }",
            ),
            (
                4,
                1,
                "trait T extends object { var y: int function F(x: int): int ensures F(x) == y }",
            ),
            (
                0,
                0,
                "function {:axiom} F(c: C): int reads c ensures F(c) == c.x",
            ),
            (
                4,
                1,
                "function {:axiom} F(c: C?): int reads c ensures F(c) == c.x",
            ),
            (
                4,
                1,
                "abstract module A { function F(x: int): int ensures 10 / F(x) == 1 }",
            ),
            (
                4,
                1,
                "abstract module A { predicate P(x: int) function F(x: int): int requires P(x) function G(x: int): int ensures F(G(x)) == 1 }",
            ),
            (0, 0, "function {:axiom} F<T>(x: T): T ensures F(x) == x"),
            (0, 0, "least predicate {:axiom} P(x: int)"),
            (
                0,
                0,
                "twostate function {:axiom} F(c: C): int reads c ensures F(c) == old(c.x)",
            ),
            (0, 0, "function {:axiom} F(x: int): int"),
        ],
    );
}

#[test]
fn invariants_are_well_formed_in_each_iteration() {
    same_as_dafny(
        "class C { var x: int var n: C? } predicate P(x: int) requires x != 0 { true } predicate Q(x: int) { true }",
        &[
            (
                0,
                0,
                "method M() { var i := 1; while i > -3 invariant i != 0 ==> 10 / i <= 10 { i := i - 1; } }",
            ),
            (
                0,
                0,
                "method M() { var i := 5; while i > 1 invariant i >= 1 invariant P(i) { i := i - 1; } }",
            ),
            (
                0,
                0,
                "method M() { var i := 5; while i > 1 invariant P(i) invariant i >= 1 { i := i - 1; } }",
            ),
            (
                0,
                0,
                "method M(s: seq<int>) { var i := 0; while i < |s| invariant i < |s| ==> s[i] == s[i] { i := i + 1; } }",
            ),
            (
                0,
                0,
                "method M(s: seq<int>) { var i := 0; while i < |s| invariant 0 <= i <= |s| invariant forall j :: 0 <= j < i ==> s[j] == s[j] { i := i + 1; } }",
            ),
            (
                4,
                2,
                "method M(s: seq<int>) { var i := 0; while i < |s| invariant forall j :: 0 <= j < i ==> s[j] == s[j] invariant 0 <= i <= |s| { i := i + 1; } }",
            ),
            (
                0,
                0,
                "method M(s: seq<int>) { for i := 0 to |s| invariant forall j :: 0 <= j < i ==> s[j] == s[j] { } }",
            ),
            (
                0,
                0,
                "method M(s: seq<int>) { for i := 0 to |s| invariant i < |s| ==> s[i] == s[i] { } }",
            ),
            (
                0,
                0,
                "method M(s: seq<int>) { for i := |s| downto 0 invariant i < |s| ==> s[i] == s[i] { } }",
            ),
            (
                0,
                0,
                "method M(c: C) requires c.n != null { var i := 0; while i < 3 invariant c.n.x == c.n.x { i := i + 1; } }",
            ),
            (
                0,
                0,
                "method M(a: array<int>) modifies a { var i := 0; while i < a.Length invariant 0 <= i <= a.Length invariant forall j :: 0 <= j < i ==> a[j] == 0 { a[i] := 0; i := i + 1; } }",
            ),
            (
                4,
                3,
                "method M() { var i := 0; while i < 3 invariant 10 / i == 1 { i := i + 1; } }",
            ),
            (
                4,
                2,
                "method M() { var i: int; while * invariant i == i { i := 1; } }",
            ),
            (
                4,
                1,
                "method M() { var i := 1; while * invariant 10 / i == 10 / i { i := *; } }",
            ),
            (
                0,
                0,
                "method M() { var i := 1; var k := 2; while i > -3 invariant 10 / k == 5 { i := i - 1; } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method M() { var i := 1; while true invariant Q(10 / i) decreases * { i := i - 1; } }",
            ),
            (
                4,
                1,
                "method M() decreases * { var i := 1; while true invariant Q(10 / i) decreases * { i := i - 1; } }",
            ),
            (
                4,
                2,
                "method M() { var i := 9; while i > 0 invariant i >= 0 decreases 10 / i { i := i - 1; } }",
            ),
            (
                4,
                1,
                "method M() { var i := 9; while i > 0 invariant i >= 0 invariant Q(10 / (i + 1)) decreases i { var j := 3; while j > 0 invariant Q(10 / j) { j := j - 1; } i := i - 1; } }",
            ),
            (
                0,
                0,
                "method M(n: nat) { var i, x := 0, 1; while i < n invariant 0 <= i <= n invariant x > 0 && 10 / x >= 0 { i, x := i + 1, x + 1; } assert 10 / x >= 0; }",
            ),
            (
                0,
                0,
                "method M(n: nat) { var i := 1; while i < n invariant Q(10 / i) { i := i + 1; } assert i >= 0; }",
            ),
            (
                2,
                0,
                "method M(n: nat) { var i := 1; while i < n invariant Q(10 / i) }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method M(n: nat) { var i := 0; while case i < n => i := i + 1; case i > n => i := i - 1; invariant Q(10 / (n - i + 1)) }",
            ),
        ],
    );
    same_as_dafny(
        "predicate Q(x: int) { true }",
        &[
            (
                4,
                1,
                "method M(n: nat) { var i := 1; while i < n decreases 10 / i }",
            ),
            (
                2,
                0,
                "method M(n: nat) { var i := 1; while i < n invariant i > 0 decreases 10 / i }",
            ),
            (
                4,
                1,
                "method M(n: nat) { var i := 0; while i < n invariant Q(10 / i) }",
            ),
            (
                4,
                1,
                "method M(n: nat) { var i := 0; while i < n decreases 10 / i }",
            ),
            (
                2,
                0,
                "method M(s: seq<int>) { var i := 0; while i < |s| invariant 0 <= i <= |s| invariant forall j :: 0 <= j < i ==> s[j] == s[j] }",
            ),
            (
                2,
                0,
                "method M(s: seq<int>) { for i := 0 to |s| invariant i < |s| ==> s[i] == s[i] }",
            ),
            (
                2,
                0,
                "method M(s: seq<int>) { for i := 0 to |s| invariant i == 0 || 10 / i >= 0 }",
            ),
            (
                2,
                0,
                "method M(a: array<int>) modifies a { var i := 0; while i < a.Length invariant a.Length > 0 ==> a[0] == a[0] modifies a }",
            ),
            (
                4,
                1,
                "trait T extends object { function F(): int ensures F() == 2 } class D extends T { function F(): int ensures F() == 3 }",
            ),
            (
                4,
                1,
                "trait T extends object { function F(): int ensures F() == 2 } class D extends T { function {:axiom} F(): int ensures F() == 3 }",
            ),
            (
                0,
                0,
                "trait T extends object { function F(): int ensures F() == 2 } class D extends T { function {:axiom} F(): int ensures F() == 2 }",
            ),
            (
                4,
                1,
                "trait T extends object { function F(): int ensures F() == 2 } class D extends T { function F(): int { 2 } }",
            ),
            (
                4,
                1,
                "trait T extends object { function F(): int ensures F() == 2 } class D extends T { function F(): int { 3 } }",
            ),
            (
                0,
                0,
                "trait T extends object { function F(): int ensures F() >= 2 } class D extends T { function {:axiom} F(): int ensures F() == 2 }",
            ),
            (
                4,
                1,
                "trait T extends object { function F(x: int): (r: int) ensures r >= x } class D extends T { function {:axiom} F(x: int): (r: int) }",
            ),
            (
                0,
                0,
                "trait T extends object { function F(x: int): (r: int) ensures r >= x } class D extends T { function {:axiom} F(x: int): (r: int) ensures r == x + 1 }",
            ),
            (
                4,
                1,
                "trait T extends object { function F(x: int): (r: int) requires x > 1 } class D extends T { function {:axiom} F(x: int): (r: int) requires x > 2 }",
            ),
        ],
    );
}

#[test]
fn invariants_know_the_bound_of_the_measure() {
    same_as_dafny(
        "predicate Q(x: int) { true }",
        &[
            (
                0,
                0,
                "method M(n: nat) { var i := 1; while i < n invariant 10 / i >= 0 { i := i + 1; } }",
            ),
            (
                0,
                0,
                "method M(n: nat) { var i := 1; while i < n invariant Q(10 / i) { i := i + 1; } }",
            ),
            (
                0,
                0,
                "method M(n: nat) { var i := 1; while i < n invariant Q(10 / i) decreases n - i { i := i + 1; } }",
            ),
            (
                0,
                0,
                "method M(n: nat) { var i := 1; while i < n invariant Q(10 / i) decreases n - i, 3 { i := i + 1; } }",
            ),
            (
                0,
                0,
                "method M(n: int) requires n != 0 { var i := n; while i > 0 invariant Q(10 / (n + 1 - i)) { i := i - 1; } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method M(n: nat) { var i := 1; while i != n invariant Q(10 / i) decreases * { i := i + 1; } }",
            ),
            (
                0,
                0,
                "method M(n: nat) decreases * { var i := 1; while i != n invariant Q(10 / i) decreases * { i := i + 1; } }",
            ),
            (
                4,
                1,
                "method M(s: seq<int>) { var t := s; while t != [] invariant Q(10 / (|s| + 1 - |t|)) { t := t[1..]; } }",
            ),
            (
                2,
                0,
                "method M(n: nat) { var i := 1; while i < n invariant Q(10 / i) }",
            ),
        ],
    );
}

#[test]
fn overrides_repeat_the_postcondition_of_the_trait() {
    same_as_dafny(
        "predicate Q(x: int) { x == 2 } predicate {:opaque} O(x: int) { x == 2 } trait T extends object { function F(): int ensures F() == 2 } trait U extends object { function F(x: int): (r: int) ensures r >= x } trait V extends object { function F(x: int): int requires x > 0 ensures F(x) >= x } trait W extends object { function F(n: nat): nat ensures F(n) >= n }",
        &[
            (4, 1, "class D extends T { function F(): int { 2 } }"),
            (4, 1, "class D extends T { function F(): int { 3 } }"),
            (
                0,
                0,
                "class D extends T { function F(): int ensures F() == 2 { 2 } }",
            ),
            (
                0,
                0,
                "class D extends T { function F(): (r: int) ensures r == 2 { 2 } }",
            ),
            (
                4,
                1,
                "class D extends T { function F(): int ensures F() > 1 { 2 } }",
            ),
            (
                0,
                0,
                "class D extends T { function F(): int ensures Q(F()) { 2 } }",
            ),
            (
                4,
                1,
                "class D extends U { function F(x: int): (r: int) { x } }",
            ),
            (
                4,
                1,
                "class D extends U { function F(x: int): (r: int) { x - 1 } }",
            ),
            (
                0,
                0,
                "class D extends U { function F(x: int): int ensures F(x) == x { x } }",
            ),
            (
                4,
                1,
                "class D extends U { function F(x: int): int ensures F(x) > 0 { 1 } }",
            ),
            (
                0,
                0,
                "class D extends U { function F(x: int): (q: int) ensures q == x { x } }",
            ),
            (
                4,
                1,
                "class D extends V { function F(x: int): int ensures x > 1 ==> F(x) >= x { x } }",
            ),
            (
                0,
                0,
                "class D extends V { function F(x: int): int ensures F(x) >= x { x } }",
            ),
            (
                4,
                1,
                "class D extends V { function F(x: int): int ensures F(x) >= x requires x > 1 { x } }",
            ),
            (
                4,
                1,
                "class D extends W { function F(n: nat): nat { if n == 0 then 0 else F(n - 1) + 1 } }",
            ),
            (
                0,
                0,
                "class D extends W { function F(n: nat): nat ensures F(n) >= n { if n == 0 then 0 else F(n - 1) + 1 } }",
            ),
            (
                0,
                0,
                "class D extends W { function F(n: nat): nat ensures F(n) == n { if n == 0 then 0 else F(n - 1) + 1 } }",
            ),
            (
                4,
                2,
                "class D extends T { function F(): int { 3 } } method M(d: D) { assert d.F() == 2; }",
            ),
            (
                0,
                0,
                "class D extends T { function {:opaque} F(): int ensures F() == 2 { 2 } }",
            ),
            (
                4,
                1,
                "trait X extends T { } class D extends X { function F(): int { 3 } }",
            ),
            (
                0,
                0,
                "trait X extends T { function F(): int ensures F() == 2 } class D extends X { function F(): int ensures F() == 2 { 2 } }",
            ),
            (
                0,
                0,
                "class D extends U { function F(x: int): (r: int) ensures r >= x && r == x { x } }",
            ),
            (
                0,
                0,
                "trait X<A> extends object { function F(a: A): A ensures F(a) == a } class D extends X<int> { function F(a: int): int ensures F(a) == a { a } }",
            ),
            (
                4,
                1,
                "trait X<A> extends object { function F(a: A): A ensures F(a) == a } class D extends X<int> { function F(a: int): int { a } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "trait X { function F(): int ensures F() == 2 } datatype D extends X = A | B { function F(): int ensures F() == 2 { 2 } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "trait X { function F(): int ensures F() == 2 } datatype D extends X = A | B { function F(): int { 2 } }",
            ),
            (
                0,
                0,
                "trait X { predicate F() ensures F() } class D extends X { predicate F() ensures F() { true } }",
            ),
            (
                0,
                0,
                "trait X { predicate F() ensures F() } class D extends X { predicate F() { true } }",
            ),
            (
                4,
                1,
                "trait X { predicate F() ensures F() } class D extends X { predicate F() { false } }",
            ),
            (
                0,
                0,
                "trait X { function F(): int ensures F() == 2 function G(): int ensures G() == F() } class D extends X { function F(): int ensures F() == 2 { 2 } function G(): int ensures G() == 2 { 2 } }",
            ),
        ],
    );
}

#[test]
fn recursive_calls_compare_measures_as_dafny() {
    same_as_dafny(
        "datatype L = N | C(h: int, t: L) codatatype S = Z(s: S) type E = seq<int> trait T extends object {} class K extends T {} newtype b8 = x: int | 0 <= x < 256 newtype ch = x: real | true",
        &[
            (
                0,
                0,
                "method M(s: seq<int>) decreases s { if |s| > 0 { M(s[1..]); } }",
            ),
            (
                4,
                1,
                "method M(s: seq<int>) decreases s { if |s| > 1 { M([1]); } }",
            ),
            (
                0,
                0,
                "method M(s: seq<int>) decreases s { if |s| > 1 { M(s[..1]); } }",
            ),
            (
                4,
                1,
                "method M(s: seq<int>, t: seq<int>) decreases s { if |t| < |s| { M(t, s); } }",
            ),
            (
                0,
                0,
                "method M(s: set<int>, t: set<int>) decreases s { if t < s { M(t, s); } }",
            ),
            (
                4,
                1,
                "method M(s: set<int>, t: set<int>) decreases s { if |t| < |s| { M(t, s); } }",
            ),
            (
                4,
                1,
                "method M(s: multiset<int>, t: multiset<int>) decreases s { if |t| < |s| { M(t, s); } }",
            ),
            (
                0,
                0,
                "method M(s: multiset<int>, t: multiset<int>) decreases s { if t < s { M(t, s); } }",
            ),
            (
                4,
                1,
                "method M(s: map<int, int>, t: map<int, int>) decreases s { if |t| < |s| { M(t, s); } }",
            ),
            (
                0,
                0,
                "method M(s: map<int, int>, t: map<int, int>) decreases s { if t.Keys < s.Keys { M(t, s); } }",
            ),
            (
                4,
                1,
                "method M(s: iset<int>, t: iset<int>) decreases s { if t < s { M(t, s); } }",
            ),
            (0, 0, "method M(s: bool) decreases s { if s { M(false); } }"),
            (
                0,
                0,
                "method M(s: char) decreases s { if s > 'a' { M('a'); } }",
            ),
            (
                0,
                0,
                "method M(s: bv8) decreases s { if s > 0 { M(s - 1); } }",
            ),
            (
                0,
                0,
                "method M(s: b8) decreases s { if s > 0 { M(s - 1); } }",
            ),
            (
                0,
                0,
                "method M(s: ch) decreases s { if s > 1.0 { M(s - 1.0); } }",
            ),
            (
                4,
                1,
                "method M(s: real) decreases s { if s > 1.0 { M(s - 0.5); } }",
            ),
            (
                0,
                0,
                "method M(s: int) decreases s { if s > 0 { M(s - 1); } }",
            ),
            (
                4,
                1,
                "method M(s: int) decreases s { if s > -5 { M(s - 1); } }",
            ),
            (
                0,
                0,
                "method M(s: ORDINAL) decreases s { if s > 0 { M(0); } }",
            ),
            (0, 0, "method M(s: L) decreases s { if s.C? { M(s.t); } }"),
            (
                4,
                1,
                "method M(s: (L, int)) decreases s { if s.0.C? { M((s.0.t, 3)); } }",
            ),
            (
                0,
                0,
                "method M(s: (L, int)) decreases s { if s.0.C? { M2(s.0); } } method M2(l: L) decreases l { }  method M3(l: L) decreases l { if l.C? { M((l, 3)); } }",
            ),
            (
                4,
                1,
                "method M(s: seq<L>) decreases s { if |s| > 0 { M2(s[0]); } } method M2(l: L) decreases l { if l.C? { M([l.t]); } }",
            ),
            (
                4,
                1,
                "method M(l: L) decreases l, 1 { M2([l]); } method M2(l: seq<L>) decreases l, 0 { if |l| > 0 { M(l[0]); } }",
            ),
            (
                4,
                2,
                "method M(s: set<L>) decreases s { if s != {} { var x :| x in s; M2(x); } } method M2(l: L) decreases l { if l.C? { M({}); } }",
            ),
            (
                4,
                2,
                "method M(x: int) decreases x { if x > 0 { N(true); } } method N(b: bool) decreases b { if b { M(0); } }",
            ),
            (
                4,
                1,
                "method M(x: int, y: int) decreases x, y { if x > 0 { N(x, true); } } method N(x: int, b: bool) decreases x, b { if x > 0 { M(x - 1, 0); } }",
            ),
            (
                4,
                1,
                "method M(x: int) decreases x, 1 { N(x); } method N(x: int) decreases x, true { if x > 0 { M(x - 1); } }",
            ),
            (
                4,
                1,
                "method M(x: int) decreases x, 1 { N(x); } method N(x: int) decreases x { if x > 0 { M(x - 1); } }",
            ),
            (
                0,
                0,
                "method M(x: int) decreases x { N(x); } method N(x: int) decreases x, 1 { if x > 0 { M(x - 1); } }",
            ),
            (
                0,
                0,
                "method M(k: K?) decreases k { if k != null { M(null); } }",
            ),
            (
                0,
                0,
                "method M(k: K, n: nat) decreases k, n { var j := new K; if n > 0 { M(j, n - 1); } }",
            ),
            (
                0,
                0,
                "method M(k: K, n: nat) decreases k, n { if n > 0 { N(k, n - 1); } } method N(t: T, n: nat) decreases t, n { if n > 0 { var j := new K; M(j, n - 1); } }",
            ),
            (4, 1, "method M(s: S) decreases s { M(s.s); }"),
            (
                0,
                0,
                "method M(s: S, n: nat) decreases s, n { if n > 0 { M(s, n - 1); } }",
            ),
            (
                4,
                1,
                "method M(s: seq<int>, n: nat) decreases s, n { if n > 0 && |s| == 2 { M([s[0], s[1]], n - 1); } }",
            ),
            (
                4,
                1,
                "method M(s: seq<int>, n: nat, t: seq<int>) decreases s, n { if n > 0 && |s| == |t| { M(t, n - 1, s); } }",
            ),
            (
                4,
                1,
                "method M(s: set<int>, t: set<int>, n: nat) decreases s, n { if n > 0 && |s| == |t| { M(t, s, n - 1); } }",
            ),
            (
                0,
                0,
                "method M(f: int -> int, n: nat) decreases f, n { if n > 0 { M(f, n - 1); } }",
            ),
            (
                4,
                1,
                "method M<A(!new)>(a: A, n: nat) decreases a, n { if n > 0 { M(a, n - 1); } }",
            ),
            (
                0,
                0,
                "method M(a: array<int>, n: nat) decreases a, n { if n > 0 { var b := new int[3]; M(b, n - 1); } }",
            ),
            (
                0,
                0,
                "method M(x: nat, y: b8) decreases x { if x > 5 { N(3); } } method N(y: b8) decreases y { if y > 0 { M(0, y); } }",
            ),
            (
                4,
                2,
                "method M(s: seq<int>) decreases s { if |s| > 0 { N(multiset(s)); } } method N(y: multiset<int>) decreases y { M([]); }",
            ),
            (
                4,
                1,
                "function F(s: seq<int>, t: seq<int>): int decreases s { if |t| < |s| then F(t, s) else 0 }",
            ),
            (
                4,
                1,
                "function F(s: set<int>, t: set<int>): int decreases s { if |t| < |s| then F(t, s) else 0 }",
            ),
            (
                4,
                1,
                "trait P { method M(s: set<int>, t: set<int>) decreases s } class Q extends P { method M(s: set<int>, t: set<int>) decreases t { } }",
            ),
            (
                4,
                1,
                "trait P { method M(s: seq<int>, t: seq<int>) requires |t| < |s| decreases s } class Q extends P { method M(s: seq<int>, t: seq<int>) requires |t| < |s| decreases t { } }",
            ),
            (
                4,
                1,
                "trait P { method M(s: set<int>, t: set<int>) requires |t| < |s| decreases s } class Q extends P { method M(s: set<int>, t: set<int>) requires |t| < |s| decreases t { } }",
            ),
            (
                4,
                1,
                "trait P { method M(k: K, n: nat) decreases k, n } class Q extends P { method M(k: K, n: nat) decreases n { } }",
            ),
            (
                4,
                1,
                "method M<A(!new)>(a: A, n: nat) decreases a, n { if n > 0 { M<int>(3, n - 1); } }",
            ),
            (
                0,
                0,
                "method M<A(!new)>(a: seq<A>, n: nat) decreases a, n { if n > 0 && |a| == 0 { M<int>([], n - 1); } }",
            ),
            (
                4,
                1,
                "function F<A(!new)>(a: A, n: nat): int decreases a, n { if n > 0 then F<A>(a, n - 1) else 0 }",
            ),
            (
                0,
                0,
                "method M(x: int, r: real) decreases x, r { if x > 0 { M(x - 1, r + 5.0); } }",
            ),
            (
                0,
                0,
                "method M(x: int, r: real) decreases r, x { if x > 0 { M(x - 1, r); } }",
            ),
            (
                4,
                1,
                "method M(x: int, r: real) decreases r, x { if x > 0 { M(x - 1, r - 1.0); } }",
            ),
            (0, 0, "method M(x: int) { if x > 0 { M(x - 1); } }"),
            (
                0,
                0,
                "method M(x: int, s: set<int>) { if x > 0 { M(x - 1, s); } }",
            ),
            (
                4,
                1,
                "lemma M(s: seq<int>) ensures |s| >= 0 { if |s| > 3 { M(s[2..] + []); } }",
            ),
            (
                0,
                0,
                "lemma M(s: map<int, int>) { if 3 in s { M(s - {3}); } }",
            ),
            (
                0,
                0,
                "lemma M(s: map<int, int>) { if 3 in s { M(map x | x in s && x != 3 :: s[x]); } }",
            ),
        ],
    );
    same_as_dafny(
        "type O(!new) type OE(!new,==) datatype Bx<A> = Bx(a: A)",
        &[
            (
                0,
                0,
                "least predicate P(x: int) { x == 0 || P(x - 1) } lemma L(x: int, s: seq<int>) requires P(x) decreases |s| { if |s| > 0 { L(x, s[1..]); } }",
            ),
            (
                0,
                0,
                "lemma {:induction s} L(s: seq<int>) ensures S(s) >= 0 { } function S(s: seq<int>): int { if s == [] then 0 else S(s[..|s|-1]) + 1 }",
            ),
            (
                0,
                0,
                "lemma L(s: seq<int>) ensures S(s) >= 0 { } function S(s: seq<int>): int { if s == [] then 0 else S(s[1..]) + 1 }",
            ),
            (
                4,
                1,
                "method M(a: O, n: nat) decreases a, n { if n > 0 { M(a, n - 1); } }",
            ),
            (
                0,
                0,
                "method M(a: OE, n: nat) { if n > 0 { M(a, n - 1); } }",
            ),
            (
                0,
                0,
                "method M<A>(a: A, n: nat) { if n > 0 { M(a, n - 1); } }",
            ),
            (
                0,
                0,
                "method M<A(!new)>(a: Bx<A>, n: nat) decreases a, n { if n > 0 { M(a, n - 1); } }",
            ),
            (
                0,
                0,
                "method M(a: iset<int>, n: nat) decreases a, n { if n > 0 { M(a, n - 1); } }",
            ),
            (
                0,
                0,
                "method M(a: imap<int, int>, n: nat) decreases a, n { if n > 0 { M(a, n - 1); } }",
            ),
            (
                0,
                0,
                "method M<A(!new)>(a: A, n: nat) { var i := n; while i > 0 decreases a, i { i := i - 1; } }",
            ),
            (
                4,
                1,
                "method M<A(!new)>(a: A, n: nat) { assert n > 3 ==> (a, n decreases to a, 3); }",
            ),
            (
                4,
                1,
                "method M(a: O, n: nat) { assert n > 3 ==> (a, n decreases to a, 3); }",
            ),
            (
                4,
                1,
                "trait T extends object { method M<A(!new)>(a: A, n: nat) decreases a, n } class C extends T { method M<A(!new)>(a: A, n: nat) decreases a, n { } }",
            ),
            (
                4,
                1,
                "trait T extends object { method M(a: O, n: nat) decreases a, n } class C extends T { method M(a: O, n: nat) decreases a, n { } }",
            ),
        ],
    );
}

#[test]
fn inherited_declarations_have_the_checks_of_dafny() {
    same_as_dafny(
        "",
        &[
            (
                0,
                0,
                "abstract module A { const n: nat method M() returns (r: int) ensures r >= 0 { r := n; } } module B refines A { const n: nat := 3 method P() { var x := M(); assert x >= 0; } }",
            ),
            (
                4,
                1,
                "abstract module A { method M(x: int) requires 10 / x == 1 { } } module B refines A { method N() { M(10); } }",
            ),
            (
                4,
                1,
                "abstract module A { method M(x: int) requires x > 0 { assert x > 5; } } module B refines A { method N() { M(1); } }",
            ),
            (
                4,
                1,
                "abstract module A { method M(x: int) requires x > 0 { } } module B refines A { method M(x: int) { assert x > 5; } }",
            ),
            (
                0,
                0,
                "abstract module A { method M(x: int) requires x > 0 ensures 10 / x >= 0 { } } module B refines A { method M(x: int) { } }",
            ),
            (
                4,
                2,
                "abstract module A { method M(x: int) requires x > 0 } module B refines A { method M(x: int) ensures 10 / (x - 1) >= 0 { } }",
            ),
            (
                4,
                1,
                "abstract module A { method M(n: nat) { var i := 1; while i < n invariant 10 / i == 10 / i { i := i - 1; } } } module B refines A { }",
            ),
            (
                2,
                0,
                "abstract module A { method M(n: nat) { var i := 0; while i < n { i := i + 1; } } } module B refines A { method M(n: nat) { ...; while ... invariant 0 <= i <= n { ...; } assert i == n; } }",
            ),
            (
                0,
                0,
                "abstract module A { class C { const c: nat constructor () { c := 3; } } } module B refines A { method N() { var o := new C(); assert o.c >= 0; } }",
            ),
            (
                0,
                0,
                "abstract module A { class C { const c: nat := 4 } } module B refines A { method N() { var o := new C; assert o.c == 4; } }",
            ),
            (
                4,
                1,
                "abstract module A { const c: int := 10 / 0 } module B refines A { }",
            ),
            (
                4,
                1,
                "abstract module A { const z: int const c: int := 10 / z } module B refines A { const z: int := 0 }",
            ),
            (
                0,
                0,
                "abstract module A { const z: int } module B refines A { const z: int := 3 const c: nat := z }",
            ),
            (
                0,
                0,
                "abstract module A { trait T extends object { function F(): int ensures F() == 2 } class D extends T { function F(): int ensures F() == 2 { 2 } } } module B refines A { method N(d: D) { assert d.F() == 2; } }",
            ),
            (
                4,
                1,
                "abstract module A { trait T extends object { function F(): int ensures F() == 2 } class D extends T { function F(): int { 3 } } } module B refines A { }",
            ),
            (
                4,
                1,
                "abstract module A { trait T extends object { function F(): int ensures F() == 2 } } module B refines A { class D extends T { function F(): int { 3 } } }",
            ),
            (
                0,
                0,
                "abstract module A { trait T extends object { function F(): int ensures F() == 2 } } module B refines A { class D extends T { function F(): int ensures F() == 2 { 2 } } }",
            ),
            (
                4,
                1,
                "abstract module A { trait T extends object { method M() returns (r: int) ensures r == 2 } } module B refines A { class D extends T { method M() returns (r: int) ensures r > 0 { r := 2; } } }",
            ),
            (
                4,
                1,
                "abstract module A { method {:axiom} M(x: int) requires x > 0 ensures false { } } module B refines A { }",
            ),
            (
                4,
                1,
                "abstract module A { class C { var x: int } method M(c: C) modifies c { c.x := 1; } } module B refines A { method N(c: C) modifies c { M(c); assert c.x == 1; } }",
            ),
            (
                4,
                1,
                "abstract module A { class C { var x: int } method M(c: C) { c.x := 1; } } module B refines A { }",
            ),
            (
                0,
                0,
                "abstract module A { type W const w: W } module B refines A { type W = nat const w: W := 3 method M() { assert w == 3; } }",
            ),
            (
                4,
                1,
                "abstract module A { function {:axiom} F(x: int): int ensures 10 / F(x) == 1 } module B refines A { }",
            ),
            (
                2,
                0,
                "abstract module A { method M(a: array<int>) modifies a { var i := 0; while i < a.Length modifies a { a[i] := 0; i := i + 1; } } } module B refines A { method M(a: array<int>) { ...; while ... invariant 0 <= i { ...; } } }",
            ),
        ],
    );
}

#[test]
fn objects_of_a_trait_have_the_same_rank() {
    same_as_dafny(
        "trait T { } class C extends T { } class D { }",
        &[
            (
                0,
                0,
                "method M(t: T, n: nat, u: T) { if n > 0 { M(u, n - 1, t); } }",
            ),
            (
                0,
                0,
                "method M(t: T, n: nat, u: T) decreases t, n { if n > 0 { M(u, n - 1, t); } }",
            ),
            (
                0,
                0,
                "method M(t: T, n: nat, u: T) { var i, x := n, t; while i > 0 decreases x, i { i := i - 1; x := u; } }",
            ),
            (
                0,
                0,
                "method M(t: T, n: nat, u: T) { assert n > 3 ==> (t, n decreases to u, 3); }",
            ),
            (
                4,
                1,
                "method M(t: T, n: nat, u: T) { assert (t decreases to u); }",
            ),
            (
                0,
                0,
                "method M(t: T, n: nat, d: D) decreases t, n { if n > 0 { N(d, n - 1, t); } } method N(d: D, n: nat, t: T) decreases d, n { if n > 0 { M(t, n - 1, d); } }",
            ),
            (
                0,
                0,
                "method M(t: T, n: nat, d: D?) decreases t, n { if n > 0 { N(null, n, t); } } method N(d: D?, n: nat, t: T) decreases d, n { }",
            ),
            (
                0,
                0,
                "method M(t: T, n: nat, d: D?) decreases t, n { } method N(d: D?, n: nat, t: T) decreases d, n { if n > 0 { M(t, n - 1, d); } }",
            ),
        ],
    );
}

#[test]
fn a_part_of_a_sequence_has_a_smaller_rank() {
    same_as_dafny(
        "datatype D = A | B(ds: seq<D>)",
        &[
            (
                0,
                0,
                "ghost function F(xs: seq<int>): int { if |xs| == 0 then 0 else var i :| 0 <= i < |xs|; i + F(xs[..i] + xs[i+1..]) }",
            ),
            (
                0,
                0,
                "method M(xs: seq<int>, i: nat) { if i < |xs| { M(xs[..i] + xs[i+1..], 0); } }",
            ),
            (
                4,
                1,
                "method M(xs: seq<int>, i: nat) { if i < |xs| { M(xs[..i] + xs[i..], 0); } }",
            ),
            (
                4,
                1,
                "method M(xs: seq<int>, i: nat) { if i < |xs| { M(xs[i+1..] + xs[..i], 0); } }",
            ),
            (
                0,
                0,
                "method M(xs: seq<D>, i: nat) decreases xs { if i < |xs| { M(xs[..i] + xs[i+1..], 0); } }",
            ),
            (
                0,
                0,
                "method M(d: D, i: nat) decreases d { if d.B? && i < |d.ds| { M(d.ds[i], 0); N(d.ds); N(d.ds[1..]); } } method N(s: seq<D>) decreases s { if s != [] { M(s[0], 0); } }",
            ),
            (
                4,
                1,
                "method M(xs: seq<int>, i: nat) decreases xs { if i < |xs| { M(xs[i := 3], 0); } }",
            ),
            (
                4,
                1,
                "function F(xs: seq<int>): int { if |xs| == 0 then 0 else F(seq(|xs| - 1, i requires 0 <= i < |xs| - 1 => xs[i])) }",
            ),
            (
                0,
                0,
                "trait T { method M(xs: seq<int>) requires |xs| > 2 decreases xs } class C extends T { method M(xs: seq<int>) requires |xs| > 2 decreases xs[..1] + xs[2..] { } }",
            ),
        ],
    );
}

/// A fact about a call is known only where the call is well-formed, and the postcondition of a
/// function only below its own termination check.
#[test]
fn calls_are_known_only_where_they_are_well_formed() {
    same_as_dafny(
        "",
        &[
            (4, 1, "function A(s: seq<int>): int ensures false { A([]) }"),
            (
                4,
                1,
                "function A(s: seq<int>): int ensures false { if |s| == 0 then 0 else A(s[1..]) }",
            ),
            (
                4,
                1,
                "function A(n: int): int ensures false decreases n { A(n) }",
            ),
            (
                0,
                0,
                "function A(n: nat): int ensures A(n) == 0 { if n == 0 then 0 else A(n - 1) }",
            ),
            (
                4,
                1,
                "function A(n: nat): int ensures A(n) == 1 { if n == 0 then 0 else A(n - 1) }",
            ),
            (4, 1, "function A(n: nat): int ensures A(n + 1) == 1 { 1 }"),
            (
                4,
                1,
                "function A(n: nat): int ensures forall m: nat :: A(m) == 1 { 1 }",
            ),
            (
                4,
                1,
                "function A(n: nat, m: nat): int ensures A(m, n) == 1 { 1 }",
            ),
            (
                4,
                1,
                "function F(): int requires false ensures false method M() { var x := F(); }",
            ),
            (
                4,
                1,
                "function F(): int requires false ensures false method M() { assert F() == 1; }",
            ),
            (
                4,
                1,
                "function F(): int requires false ensures false method M() { ghost var x := forall i: int :: F() == i; }",
            ),
            (
                4,
                1,
                "function F(): int requires false ensures false method M() { ghost var s := set x: int | 0 <= x < 3 :: F(); }",
            ),
            (
                4,
                1,
                "function F(): int requires false ensures false method M() { ghost var f := (x: int) => F(); }",
            ),
            (
                2,
                0,
                "function F(): int requires false ensures false method M() { ghost var f := (x: int) requires false => F(); }",
            ),
            (
                4,
                1,
                "function F(): int requires false ensures false method M() { ghost var f := (x: int) requires false => F(); assert false; }",
            ),
            (
                4,
                1,
                "function F(): int requires false ensures false method M() { var s := seq(3, i => F()); }",
            ),
            (
                4,
                1,
                "function F(): int requires false ensures false method M() { var s := seq(0, i requires 0 <= i < 0 => F()); assert false; }",
            ),
            (
                4,
                1,
                "function F(): int requires false ensures false method M() { var x: int :| x == F(); }",
            ),
            (
                4,
                1,
                "function F(): int requires false ensures false method M() requires F() == 1 { }",
            ),
            (
                4,
                1,
                "function F(): int requires false ensures false method M() ensures F() == 1 { assume false; }",
            ),
            (
                4,
                1,
                "function F(): int requires false ensures false method M() { while true invariant F() == 1 { } }",
            ),
            (
                4,
                1,
                "function F(): int requires false ensures false function G(): int { F() }",
            ),
            (
                4,
                1,
                "function F(): int requires false ensures false function G(): int { var x := F(); x }",
            ),
            (
                4,
                1,
                "function F(): int requires false ensures false type T = x: int | x == F() witness *",
            ),
            (
                4,
                1,
                "function F(): int requires false ensures false method M(b: bool) { assert b ==> F() == 1; }",
            ),
            (
                4,
                1,
                "function F(b: bool): int requires b ensures b method M(b: bool) { assert b ==> F(b) == 1 || true; assert b; }",
            ),
            (
                4,
                1,
                "function F(b: bool): int requires b ensures b method M(b: bool) { var x := if b then F(b) else 0; assert b; }",
            ),
            (
                0,
                0,
                "function P(x: int): bool requires x > 3 { x > 5 } method M(x: int) requires x > 3 && P(x) { assert x > 5; }",
            ),
            (
                0,
                0,
                "function P(x: int): bool requires x > 3 { x > 5 } method M(s: seq<int>) requires forall i :: 0 <= i < |s| ==> s[i] > 3 && P(s[i]) { if |s| > 2 { assert s[1] > 5; } }",
            ),
            (
                0,
                0,
                "function P(x: int): bool requires x > 3 { x > 5 } method M() { ghost var s := set x: int | 3 < x < 10 && P(x); assert 6 in s; assert 4 !in s; }",
            ),
            (
                0,
                0,
                "function P(x: int): bool requires x > 3 { x > 5 } method M() { ghost var s := map x: int | 3 < x < 10 :: P(x); assert s[6]; assert !s[4]; }",
            ),
            (
                0,
                0,
                "function P(x: int): bool requires x > 3 { x > 5 } method M() { ghost var f := (x: int) requires x > 3 => P(x); assert f(6); assert !f(4); }",
            ),
            (
                0,
                0,
                "function P(x: int): bool requires x > 3 { x > 5 } method M() { ghost var s := seq(9, i requires i >= 0 => P(i + 4)); assert s[3]; assert !s[0]; }",
            ),
            (
                4,
                1,
                "function P(x: int): bool requires x > 3 { x > 5 } method M() { var x :| x > 3 && P(x) && x < 7; assert x == 6; }",
            ),
            (
                0,
                0,
                "function P(x: int): bool requires x > 3 { x > 5 } function G(): int { assert P(6); var x :| x > 3 && P(x) && x < 7; x } method M() { assert G() == 6; }",
            ),
            (
                4,
                1,
                "function P(x: int): bool requires x > 3 { x > 5 } type T = x: int | x > 3 && P(x) witness 6 method M(t: T) { assert t > 5; var u: T := 7; }",
            ),
            (
                0,
                0,
                "function P(x: int): bool requires x > 3 { x > 5 } type T = x: int | x > 3 && P(x) witness 6 method M(t: seq<T>) { if |t| > 0 { assert t[0] > 5; } }",
            ),
            (
                0,
                0,
                "function P(x: int): bool requires x > 3 { x > 5 } type T = x: int | x > 3 && P(x) witness 6 datatype D = D(t: T) method M(d: D) { assert d.t > 5; }",
            ),
            (
                0,
                0,
                "function P(x: int): bool requires x > 3 { x > 5 } function Q(x: int): int requires x > 3 requires P(x) { x } method M() { var y := Q(6); assert y == 6; }",
            ),
            (
                0,
                0,
                "function P(x: int): bool requires x > 3 { x > 5 } const c: bool := P(6) method M() { assert c; }",
            ),
            (
                0,
                0,
                "function P(x: int): bool requires x > 3 { x > 5 } method M() { var f := P; assert f(6); assert !f(5); }",
            ),
            (
                0,
                0,
                "function P(x: int): bool { x > 5 } function A(f: int -> bool, x: int): bool { f(x) } method M() { assert A(P, 6); assert !A(P, 5); }",
            ),
            (
                0,
                0,
                "trait T { function F(x: int): int requires x > 3 ensures F(x) > 1 } class C extends T { constructor () { } function F(x: int): int requires x > 2 ensures F(x) > 1 { x } } method M() { var c := new C(); assert c.F(3) == 3; var t: T := c; assert t.F(5) == 5; }",
            ),
            (
                0,
                0,
                "class C { var x: int function F(): int reads this { x } method M() modifies this ensures F() == old(F()) + 1 { x := x + 1; } } method M(c: C) modifies c { c.M(); assert c.x == old(c.x) + 1; }",
            ),
            (
                0,
                0,
                "least predicate L(n: nat) { n == 0 || L(n - 1) } lemma M() { assert L(0); }",
            ),
            (
                0,
                0,
                "greatest predicate L(n: nat) { n == 0 || L(n - 1) } lemma M() { assert L(1); }",
            ),
            (
                0,
                0,
                "least predicate L(n: int) { n == 0 || (n > 0 && L(n - 1)) } least lemma M(n: int) requires L(n) ensures n >= 0 { }",
            ),
            (
                0,
                0,
                "function Sum(s: seq<int>): int { if |s| == 0 then 0 else s[0] + Sum(s[1..]) } method M() { assert Sum([1, 2, 3]) == 6; }",
            ),
            (
                0,
                0,
                "function Sum(s: seq<int>): int { if |s| == 0 then 0 else s[0] + Sum(s[1..]) } lemma M(a: seq<int>, b: seq<int>) ensures Sum(a + b) == Sum(a) + Sum(b) { if |a| == 0 { assert a + b == b; } else { assert (a + b)[1..] == a[1..] + b; } }",
            ),
            (
                0,
                0,
                "datatype N = Z | S(p: N) function D(n: N): nat { match n case Z => 0 case S(p) => 1 + D(p) } method M() { assert D(S(S(Z))) == 2; }",
            ),
            (
                0,
                0,
                "datatype N = Z | S(p: N) { function D(): nat { match this case Z => 0 case S(p) => 1 + p.D() } } method M() { assert S(S(Z)).D() == 2; }",
            ),
            (
                4,
                1,
                "opaque function O(x: int): int { x } method M() { assert O(3) == 3; }",
            ),
            (
                0,
                0,
                "opaque function O(x: int): int { x } method M() { reveal O(); assert O(3) == 3; }",
            ),
            (
                0,
                0,
                "twostate function T(c: C): int reads c { old(c.x) + c.x } class C { var x: int } method M(c: C) modifies c { c.x := 3; assert T(c) == old(c.x) + 3; }",
            ),
            (
                2,
                0,
                "function F(x: int): int requires x > 0 { 10 / x } method M(x: int) { calc { 1; == { assume x == 10; } F(10); == 1; } }",
            ),
            (
                0,
                0,
                "function F(x: int): int requires x > 0 { 10 / x } method M(a: array<int>) requires a.Length > 2 modifies a { forall i | 0 <= i < a.Length { a[i] := F(i + 1); } assert a[0] == 10; }",
            ),
            (
                0,
                0,
                "function F(x: int): int requires x > 0 { x } lemma L(x: int) requires x > 0 ensures F(x) > 0 { } method M() { forall x | x > 0 ensures F(x) > 0 { L(x); } assert forall x | x > 0 :: F(x) > 0; }",
            ),
        ],
    );
}

/// The same rule for calls in types, quantifiers, collections, and statements.
#[test]
fn calls_in_types_quantifiers_and_statements() {
    same_as_dafny(
        "",
        &[
            (
                4,
                1,
                "function F(n: nat): int ensures ((m: nat) requires m <= n => F(m))(n) == 5 { 3 }",
            ),
            (
                0,
                0,
                "function F(n: nat): int ensures ((m: nat) requires m <= n => F(m))(n) == 3 { 3 }",
            ),
            (
                4,
                1,
                "function F(n: nat): int ensures forall m: nat | m <= n :: F(m) == 5 { 3 }",
            ),
            (
                0,
                0,
                "function F(n: nat): int ensures forall m: nat | m <= n :: F(m) == 3 { 3 }",
            ),
            (
                4,
                1,
                "function F(n: nat): int ensures (set m: nat | m <= n :: F(m)) == {5} { 3 }",
            ),
            (
                4,
                1,
                "function F(n: nat): int ensures (map m: nat | m <= n :: F(m))[n] == 5 { 3 }",
            ),
            (
                4,
                1,
                "function F(n: nat): int ensures (var y := F(n); y) == 5 { 3 }",
            ),
            (4, 1, "function F(n: nat): (r: int) ensures F(n) == 5 { 3 }"),
            (0, 0, "function F(n: nat): (r: int) ensures r == F(n) { 3 }"),
            (
                0,
                0,
                "function F(n: nat): (r: int) ensures r == 3 ensures F(n) == 3 { if n == 0 then 3 else F(n - 1) }",
            ),
            (
                4,
                1,
                "function F(n: nat): int ensures F(n) == 5 method M() { assert false; }",
            ),
            (
                0,
                0,
                "function F(n: nat): int ensures n > 0 ==> F(n - 1) == 3 { 3 }",
            ),
            (
                4,
                1,
                "function F(n: nat): int ensures n > 0 ==> F(n - 1) == 4 { 3 }",
            ),
            (
                0,
                0,
                "function F(n: nat): int { if n == 0 then 0 else var f := (m: nat) requires m < n => F(m); f(n - 1) } method M() { assert F(0) == 0; assert F(1) == 0; }",
            ),
            (
                0,
                0,
                "function F(n: nat): int ensures F(n) == 0 { if n == 0 then 0 else var f := (m: nat) requires m < n => F(m); f(n - 1) }",
            ),
            (
                0,
                0,
                "function F(n: nat): int ensures F(n) == 0 { if n == 0 then 0 else seq(n, i requires 0 <= i < n => F(i))[n - 1] }",
            ),
            (
                4,
                1,
                "function F(n: nat): int ensures false { F(n) } by method { return 0; }",
            ),
            (
                0,
                0,
                "function F(n: nat): int ensures F(n) == 7 { 7 } by method { var i := 7; return i; }",
            ),
            (
                4,
                1,
                "function F(n: nat): int ensures F(n) == 8 { 7 } by method { var i := 7; return i; }",
            ),
            (
                0,
                0,
                "opaque function F(n: nat): int ensures F(n) == 7 { 7 } method M() { assert F(1) == 7; }",
            ),
            (
                4,
                1,
                "opaque function F(n: nat): int { if n == 0 then 7 else F(n - 1) } method M() { assert F(0) == 7; }",
            ),
            (
                0,
                0,
                "opaque function F(n: nat): int { if n == 0 then 7 else F(n - 1) } method M() { reveal F(); assert F(0) == 7; }",
            ),
            (
                0,
                0,
                "trait T { function F(n: nat): int ensures F(n) == 5 } class C extends T { constructor () {} function F(n: nat): int ensures F(n) == 5 { 5 } }",
            ),
            (
                4,
                1,
                "trait T { function F(n: nat): int ensures F(n) == 5 } class C extends T { constructor () {} function F(n: nat): int { 4 } }",
            ),
            (
                4,
                1,
                "trait T { function F(n: nat): int ensures F(n) == 5 } class C extends T { constructor () {} function F(n: nat): int { 5 } }",
            ),
            (
                4,
                1,
                "trait T { function F(n: nat): int ensures F(n) > 5 } method M(t: T) { assert t.F(1) > 4; assert t.F(1) == 6; }",
            ),
            (
                0,
                0,
                "type S = x: int | x > K() witness * function K(): int { 5 } method M(s: S) { var k := K(); assert s > 5; }",
            ),
            (
                0,
                0,
                "type S = x: int | x > K() witness * function K(): int { 5 } method M(s: seq<S>) requires |s| > 0 { assert s[0] > 5; }",
            ),
            (
                0,
                0,
                "type S = x: int | x > K() witness * function K(): int { 5 } class C { var s: S constructor () { s := 6; } } method M(c: C) { assert c.s > 5; }",
            ),
            (
                0,
                0,
                "type S = x: int | x > K() witness * function K(): int { 5 } const c: S := 7 method M() { assert c > 5; }",
            ),
            (
                4,
                1,
                "type S = x: int | x > K() witness * function K(): int { 5 } method P() returns (s: S) { s := 7; } method M() { var s := P(); assert s > 5; }",
            ),
            (
                4,
                1,
                "type S = x: int | x > K() witness * function K(): int { 5 } function P(): S { 7 } function Q(): S method M() { assert Q() > 5; }",
            ),
            (
                4,
                1,
                "type S = x: int | x > K() witness * function K(): int { 5 } method M() { assert forall s: S :: s > 5; }",
            ),
            (
                2,
                NOT_VERIFIED,
                "type S = x: int | x > K() witness * function K(): int { 5 } method M(x: int) requires x is S { assert x > 5; }",
            ),
            (
                4,
                2,
                "type S = x: int | x > K() witness * function K(): int { 5 } method M() { var s: S := *; assume s == s; assert s > 5; }",
            ),
            (
                4,
                1,
                "type S = x: int | x > K() witness * function K(): int { 5 } method M() { var s: S := 5; }",
            ),
            (
                0,
                0,
                "type S = x: int | x > K() witness * function K(): int { 5 } type U = s: S | s > 6 witness * method M(u: U) { assert u > 6; assert u > 5; }",
            ),
            (
                0,
                0,
                "type S = x: seq<int> | |x| > K() witness * function K(): int { 5 } method M(s: S) { assert |s| > 5; }",
            ),
            (
                0,
                0,
                "type S = x: char | x > K() witness * function K(): char { 'a' } method M(s: S) { assert s > 'a'; }",
            ),
            (
                4,
                1,
                "type S = x: bool | x == K() witness * function K(): bool { true } method M(s: S) { assert s; }",
            ),
            (
                4,
                1,
                "type S = x: real | x > K() witness * function K(): real { 1.0 } method M(s: S) { assert s > 0.5; }",
            ),
            (
                0,
                0,
                "type S = x: bv8 | x > K() witness * function K(): bv8 { 1 } method M(s: S) { assert s > 0; }",
            ),
            (4, 1, "type S = x: int | 10 / x == 1 witness 10"),
            (4, 1, "newtype S = x: int | 0 < 10 / x witness 10"),
            (0, 0, "newtype S = x: int | x != 0 && 0 < 10 / x witness 10"),
            (
                4,
                1,
                "type S = x: int | A(x) witness 10 predicate A(x: int) requires x > 0 { true }",
            ),
            (
                0,
                0,
                "type S<T> = x: seq<T> | |x| > K() witness * function K(): int { 5 } method M(s: S<int>) { assert |s| > 5; }",
            ),
        ],
    );
}

/// A function with a precondition or a `reads` clause is not a value of each arrow type.
#[test]
fn function_values_as_arguments() {
    same_as_dafny(
        "class C { var x: int } ghost function G(f: nat -> int, n: nat): int { f(n) } ghost function H(f: nat --> int, n: nat): int { 3 }",
        &[
            (
                4,
                1,
                "method M(c: C) { ghost var y := G((m: nat) reads c => c.x, 3); }",
            ),
            (
                4,
                1,
                "method M(c: C) { ghost var y := G((m: nat) requires m > 0 => m, 3); }",
            ),
            (
                4,
                1,
                "method M(c: C) { ghost var y := H((m: nat) reads c => c.x, 3); }",
            ),
            (
                0,
                0,
                "method M(c: C) { ghost var y := H((m: nat) requires m > 0 => m, 3); }",
            ),
            (
                4,
                1,
                "method M(c: C) { ghost var y := H((m: nat) requires m > 0 reads c => m, 3); }",
            ),
            (
                4,
                1,
                "method M(c: C) { ghost var f: nat ~> int := (m: nat) reads c => c.x; ghost var y := G(f, 3); }",
            ),
            (
                4,
                1,
                "method M(c: C) { ghost var f: nat -> int := (m: nat) reads c => c.x; }",
            ),
            (
                4,
                1,
                "method M(c: C) { ghost var f: nat --> int := (m: nat) reads c => c.x; }",
            ),
            (
                4,
                1,
                "method M(f: nat ~> int) { ghost var g: nat --> int := f; }",
            ),
            (
                4,
                1,
                "method M(f: nat ~> int) requires forall n :: f.reads(n) == {} { ghost var g: nat --> int := f; }",
            ),
            (
                4,
                1,
                "method M(f: nat --> int) { ghost var g: nat -> int := f; }",
            ),
            (
                0,
                0,
                "method M(f: nat --> int) requires forall n :: f.requires(n) { ghost var g: nat -> int := f; }",
            ),
            (
                4,
                1,
                "class D { var x: int ghost function F(n: nat): int reads this { x } ghost function K(n: nat): int reads this { G((m: nat) reads this => F(m), n) } }",
            ),
            (
                4,
                1,
                "class D { var x: int ghost function F(n: nat): int reads this { x } ghost function K(n: nat): int reads this { G(F, n) } }",
            ),
            (
                4,
                1,
                "class D { var x: int ghost function F(n: nat): int reads this { x } method K(n: nat) { ghost var y := G(F, n); } }",
            ),
        ],
    );
}

/// The clauses of a function value decide its arrow type.
#[test]
fn function_values_and_their_clauses() {
    same_as_dafny(
        "",
        &[
            (
                4,
                1,
                "method A(u: int) requires u == 1 { var f := () requires u == 0 => true; assert !f.requires(); }",
            ),
            (
                0,
                0,
                "method A(u: int) requires u == 0 { var f := () requires u == 0 => true; assert f.requires(); }",
            ),
            (
                4,
                1,
                "method A() { var f := (x: int) requires x > 0 => x; assert !f.requires(0); }",
            ),
            (
                0,
                0,
                "method A() { var f := (x: int) requires x > 0 => x; assert f.requires(1); }",
            ),
            (
                0,
                0,
                "method A(f: int --> int) requires !f.requires(0) { assert forall x :: f.requires(x) ==> x != 0; }",
            ),
            (
                4,
                1,
                "method A() { var f := (x: int) requires x > 0 => x; assert forall x :: f.requires(x) ==> x > 0; }",
            ),
            (
                0,
                0,
                "class C { var v: int } method A(c: C) { var f := (x: int) reads c => c.v; assert f.reads(0) == {c}; }",
            ),
            (
                4,
                1,
                "class C { var v: int } method A(c: C) { var f := (x: int) reads c => c.v; assert f.reads(0) == {}; }",
            ),
            (
                0,
                0,
                "class C { var v: int } method A(c: C) { var f := (x: int) reads c => c.v; assert c in f.reads(0); }",
            ),
            (
                0,
                0,
                "class C { var v: int } method A(c: C, d: C) requires c != d { var f := (x: int) reads c => c.v; assert d !in f.reads(0); }",
            ),
            (
                0,
                0,
                "method A() { var f := (x: int) => x; assert f.reads(0) == {}; assert f.requires(0); }",
            ),
            (
                0,
                0,
                "function P(x: int): int requires x > 0 { x } method A() { assert !P.requires(0); }",
            ),
            (
                0,
                0,
                "function P(x: int): int requires x > 0 { x } method A() { var f := P; assert !f.requires(0); }",
            ),
            (
                0,
                0,
                "function P(x: int): int requires x > 0 { x } method A() { assert P.requires(1); }",
            ),
            (
                4,
                1,
                "function P(x: int): int requires x > 0 { x } method A(g: int -> int) { var f: int -> int := P; }",
            ),
            (
                0,
                0,
                "function P(x: int): int requires x > 0 { x } method A(g: int -> int) { var f: int --> int := P; }",
            ),
            (
                4,
                1,
                "class C { var v: int function P(x: int): int reads this { v } } method A(c: C) { var f: int --> int := c.P; }",
            ),
            (
                0,
                0,
                "class C { var v: int function P(x: int): int reads this { v } } method A(c: C) { var f: int ~> int := c.P; assert f.reads(0) == {c}; }",
            ),
            (
                4,
                1,
                "method A(b: bool) { var f: int -> int := if b then x => x else (x: int) requires x > 0 => x; }",
            ),
            (
                0,
                0,
                "method A(b: bool) { var f: int -> int := if b then x => x else x => x + 1; }",
            ),
            (
                0,
                0,
                "method A(f: int --> int) requires forall x :: f.requires(x) { var g: int -> int := f; }",
            ),
            (
                4,
                1,
                "method A(f: int ~> int) requires forall x :: f.reads(x) == {} { var g: int --> int := f; }",
            ),
            (4, 1, "method A(f: int ~> int) { var g: int --> int := f; }"),
            (
                4,
                1,
                "method B(f: int -> int) { } method A() { var h := (x: int) requires x > 0 => x; B(h); }",
            ),
            (
                4,
                1,
                "method B(f: int -> int) { } method A(h: int --> int) { B(x requires h.requires(x) => h(x)); }",
            ),
            (
                0,
                0,
                "method B(f: nat --> nat) { } method A(h: int --> nat) { B(h); }",
            ),
            (
                4,
                1,
                "method B(f: int --> nat) { } method A(h: nat --> nat) { B(h); }",
            ),
            (4, 1, "function G(h: int --> int): int -> int { h }"),
            (
                2,
                NOT_VERIFIED,
                "function G(h: int --> int): int -> int { x => if h.requires(x) then h(x) else 0 }",
            ),
            (
                4,
                1,
                "datatype D = D(f: int -> int) method A(h: int --> int) { var d := D(h); }",
            ),
            (
                4,
                1,
                "method A(h: int --> int) { var s: seq<int -> int> := [h]; }",
            ),
            (
                4,
                1,
                "class C { var f: int -> int constructor(h: int --> int) { f := h; } }",
            ),
            (
                4,
                1,
                "method A(h: int --> int) returns (r: int -> int) { return h; }",
            ),
            (
                4,
                1,
                "method A(h: int ~> int) { assert h.requires(0) ==> h.reads(0) == h.reads(0); assert h.requires(0); }",
            ),
            (
                0,
                0,
                "predicate V(x: int) { x > 0 && x < 9 } method A(x: int) requires V(x) ensures V(x) { assert x > 0; }",
            ),
            (
                4,
                1,
                "predicate V(x: int) { x > 0 && x < 9 } method A(x: int) requires V(x) ensures V(x + 1) { }",
            ),
            (
                4,
                1,
                "opaque predicate V(x: int) { x > 0 } method A(x: int) requires V(x) { assert x > 0; }",
            ),
        ],
    );
}

/// `requires` and `reads` of a function value.
#[test]
fn requires_and_reads_of_function_values() {
    same_as_dafny(
        "",
        &[
            (
                4,
                1,
                "function P(x: int): int requires x > 0 { x } method A() { assert P.requires(0); }",
            ),
            (
                0,
                0,
                "function P(x: int): int requires x > 0 { x } method A() { var s := P.reads(0); }",
            ),
            (
                0,
                0,
                "function P(x: int): int requires x > 0 { x } method A() { ghost var s := P.reads(1); assert s == {}; }",
            ),
            (
                0,
                0,
                "method A(f: int --> int) { ghost var s := f.reads(1); }",
            ),
            (
                0,
                0,
                "method A(f: int --> int) requires f.requires(1) { ghost var s := f.reads(1); assert s == {}; }",
            ),
            (
                4,
                1,
                "method A(f: int ~> int) requires f.requires(1) { ghost var s := f.reads(1); assert s == {}; }",
            ),
            (
                0,
                0,
                "method A(f: int -> int) { ghost var s := f.reads(1); assert s == {}; }",
            ),
            (
                0,
                0,
                "method A(f: int ~> int) requires forall x :: f.requires(x) requires forall x :: f.reads(x) == {} { var g: int --> int := f; }",
            ),
            (
                0,
                0,
                "method A(f: int ~> int) requires forall x :: f.requires(x) requires forall x :: f.reads(x) == {} { var g: int -> int := f; }",
            ),
            (
                0,
                0,
                "function G(f: int ~> int): int requires f.requires(0) reads f.reads(0) { f(0) }",
            ),
            (
                4,
                1,
                "function G(f: int ~> int): int requires f.requires(0) { f(0) }",
            ),
            (
                0,
                0,
                "function G(f: int ~> int): int reads f.reads(0) requires f.requires(0) { f(0) }",
            ),
            (
                4,
                1,
                "method A(f: int ~> int) { var g := x requires f.requires(x) reads f.reads(x) => f(x); }",
            ),
            (
                4,
                1,
                "method A(f: int ~> int) { var g := x reads f.reads(x) requires f.requires(x) => f(x); }",
            ),
            (
                0,
                0,
                "class C { var v: int function P(x: int): int reads this { v } } method A(c: C) { assert c.P.reads(0) == {c}; }",
            ),
            (
                4,
                1,
                "class C { var v: int function P(x: int): int reads this { v } } method A(c: C) { assert c.P.reads(0) == {}; }",
            ),
            (
                4,
                1,
                "class C { var v: int function P(x: int): int reads this { v } } method A(c: C) { var f := c.P; assert f.reads(0) == {}; }",
            ),
            (
                4,
                1,
                "class C { var v: int } method A(c: C) { var f := (x: int) reads c => c.v; var g := f; assert g.reads(0) == {}; }",
            ),
            (
                4,
                1,
                "class C { var v: int } method A(c: C) { var f := (x: int) => x; f := x reads c => c.v; assert f.reads(0) == {}; }",
            ),
            (
                4,
                1,
                "method A() { var f := (x: int) => x; f := x requires x > 0 => x; assert f.requires(0); }",
            ),
            (
                4,
                1,
                "method A() { var f := (x: int) => x; var s := [f, (x: int) requires x > 0 => x]; assert s[1].requires(0); }",
            ),
            (
                2,
                NOT_VERIFIED,
                "function F(f: int -> int): int { var g := (x: int) requires x > 0 => f(x); if g.requires(0) then 1 else 2 } lemma L(f: int -> int) ensures F(f) == 1 { }",
            ),
            (
                0,
                0,
                "function F(c: C): int reads c { var g := (x: int) reads c => c.v; g(0) } class C { var v: int } lemma L(c: C) ensures F(c) == c.v { }",
            ),
            (
                0,
                0,
                "method A<T>(f: T ~> int, t: T) requires f.requires(t) { ghost var o := f.reads(t); assert f.requires(t); }",
            ),
        ],
    );
}

/// The `reads` clause of a function is checked below its preconditions.
#[test]
fn reads_clauses_know_the_preconditions() {
    same_as_dafny(
        "",
        &[
            (
                2,
                NOT_VERIFIED,
                "function G(a: array<int>, i: int): int reads a, {a[i]} as set<object> requires 0 <= i < a.Length { 0 }",
            ),
            (
                4,
                1,
                "class C { var n: C? var v: int } function G(c: C?): int reads c.n requires c != null { 0 }",
            ),
            (
                0,
                0,
                "class C { var n: C? var v: int } function G(c: C?): int reads c, c.n requires c != null { 0 }",
            ),
            (
                4,
                1,
                "class C { var n: C? var v: int } function G(c: C?): int reads c, c.n { 0 }",
            ),
            (
                0,
                0,
                "class C { var n: C? var v: int } function G(c: C): int requires c.n != null reads c, c.n, c.n.n { 0 }",
            ),
            (
                0,
                0,
                "class C { var n: C? var v: int } function G(c: C): int reads c, c.n, c.n.n requires c.n != null { 0 }",
            ),
            (
                4,
                1,
                "class C { var n: C? var v: int } function G(c: C): int reads c, c.n, c.n.n { 0 }",
            ),
            (
                0,
                0,
                "class C { var n: C? var v: int } function H(c: C): set<C> reads c requires c.v > 0 { {c} } function G(c: C): int reads c, H(c) requires c.v > 0 { 0 }",
            ),
            (
                4,
                1,
                "class C { var n: C? var v: int } function H(c: C): set<C> reads c requires c.v > 0 { {c} } function G(c: C): int reads c, H(c) { 0 }",
            ),
            (
                0,
                0,
                "class C { var n: C? var v: int } method G(c: C?) requires c != null modifies c.n { }",
            ),
            (
                4,
                1,
                "class C { var n: C? var v: int } method G(c: C?) modifies c.n { }",
            ),
        ],
    );
}

/// `requires` and `reads` of a function value are ghost functions.
#[test]
fn requires_and_reads_are_ghost() {
    same_as_dafny(
        "",
        &[
            (
                2,
                NOT_VERIFIED,
                "function F(f: int -> int): bool { f.requires(0) }",
            ),
            (
                2,
                NOT_VERIFIED,
                "function F(f: int -> int): set<object> { f.reads(0) }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method A(f: int -> int) { if f.requires(0) { print 1; } }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method A(f: int -> int) { var b := f.requires(0); print b; }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method A(f: int -> int) { print f.requires(0); }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method A(f: int -> int) returns (b: bool) { b := f.requires(0); }",
            ),
            (
                2,
                NOT_VERIFIED,
                "method A(f: int -> int) returns (b: bool) { return f.requires(0); }",
            ),
            (
                2,
                NOT_VERIFIED,
                "function P(x: int): int requires x > 0 { x } method A() { if P.requires(0) { print 1; } }",
            ),
        ],
    );
}

/// A function that calls itself in a lambda expression or in its own postcondition proves nothing.
#[test]
fn postconditions_do_not_prove_themselves() {
    same_as_dafny(
        "",
        &[
            (4, 1, "ghost function G(f: nat -> int, n: nat): int { f(n) }
ghost function F1(n: nat): int ensures false { G((m: nat) => F1(m), n) }"),
            (4, 1, "ghost function G(f: nat -> int, n: nat): int { f(n) }
ghost function F1(n: nat): int ensures false { var f := (m: nat) => F1(m); G(f, n) }"),
            (4, 1, "ghost function G(f: nat -> int, n: nat): int { f(n) }
ghost function F1(n: nat): int ensures F1(n) == 1 && F1(n) == 2 { G((m: nat) => F1(m), n) }"),
            (4, 1, "ghost function G(f: nat -> int, n: nat): int { f(n) }
ghost function F1(n: nat): int ensures false { seq(3, i requires 0 <= i < 3 => F1(i))[1] }"),
            (4, 2, "ghost function G(f: nat -> int, n: nat): int { f(n) }
ghost function F(n: nat): int ensures false { G((m: nat) => K(m), n) }
ghost function K(n: nat): int ensures false { F(n) }"),
            (4, 3, "ghost function G(f: nat -> int, n: nat): int { f(n) }
ghost function F(n: nat): int ensures false { G((m: nat) => K(m), n) }
lemma L(n: nat) ensures false { var x := F(n); }
ghost function K(n: nat): int ensures false { L(n); 1 }"),
            (4, 2, "ghost function G(f: nat -> int, n: nat): int { f(n) }
class C { var x: int ghost function F(n: nat): int reads this ensures false { G((m: nat) reads this => F(m), n) } }"),
            (4, 1, "ghost function G(f: nat -> int, n: nat): int { f(n) }
datatype D = D(x: nat) { ghost function F(n: nat): int ensures false { G((m: nat) => this.F(m), n) } }"),
            (4, 1, "ghost function G(f: nat -> int, n: nat): int { f(n) }
ghost function F(n: nat): int ensures n > 0 ==> F(n) == 1 && F(n) == 2 { if n == 0 then 0 else G((m: nat) => F(m), n) }"),
            (4, 1, "ghost function G(f: nat -> int, n: nat): int { f(n) }
ghost function F(n: nat): int decreases n ensures false { G((m: nat) => var y := F(m); y, n) }"),
            (4, 1, "function K(): int { 5 }
type S = x: int | x > K() witness *
lemma T(s: S) { assert s > 5; }"),
            (4, 1, "predicate K(x: int) { false }
type S = x: int | K(x) witness *
lemma T(s: S) ensures false { }"),
            (4, 1, "abstract module A {
  function K(): int
  type S = x: int | x > K() witness *
}
module B refines A {
  function K(): int { 5 }
  lemma T(s: S) { assert s > 5; }
}"),
            (4, 1, "abstract module A {
  predicate K(x: int)
  type S = x: int | K(x) witness *
}
module B refines A {
  predicate K(x: int) { false }
  lemma T(s: S) ensures false { }
}"),
        ],
    );
}

/// A declaration with a `hide` statement gets no inlined predicates.
#[test]
fn predicates_are_not_inlined_below_hide() {
    same_as_dafny(
        "",
        &[
            (
                4,
                1,
                "predicate V(x: int) { x > 0 } method A(x: int) requires V(x) { hide V; assert x > 0; }",
            ),
            (
                4,
                1,
                "predicate V(x: int) { x > 0 } method A(x: int) requires x > 0 { hide V; assert V(x); }",
            ),
            (
                4,
                1,
                "predicate V(x: int) { x > 0 } method A(x: int) requires x > 0 { hide *; assert V(x); }",
            ),
            (
                0,
                0,
                "predicate V(x: int) { x > 0 } method A(x: int) requires x > 0 { hide V; reveal V; assert V(x); }",
            ),
            (
                4,
                1,
                "predicate V(x: int) { x > 0 } method A(x: int) requires x > 0 { assert V(x) by { hide V; } }",
            ),
            (
                4,
                1,
                "predicate V(x: int) { x > 0 } method A(x: int) requires x > 0 ensures V(x) { hide V; }",
            ),
            (
                0,
                0,
                "predicate V(x: int) { x > 0 } method B(x: int) requires V(x) { } method A(x: int) requires x > 0 { hide V; B(x); }",
            ),
            (
                0,
                0,
                "predicate V(x: int) { x > 0 } method B(x: int) requires V(x) { } method A(x: int) requires x > 0 { B(x) by { hide V; } }",
            ),
            (
                0,
                0,
                "predicate V(x: int) { x > 0 } function G(x: int): int requires V(x) { assert x > 0; 3 }",
            ),
            (
                4,
                1,
                "predicate V(x: int) { x > 0 } predicate W(x: int) { V(x) && x < 9 } method A(x: int) requires W(x) { hide V; assert x < 9; assert x > 0; }",
            ),
            (
                4,
                1,
                "class C { var v: int predicate V() reads this { v > 0 } } method A(c: C) requires c.V() modifies c { hide C.V; c.v := c.v + 1; assert c.V(); }",
            ),
            (
                0,
                0,
                "class C { var v: int predicate V() reads this { v > 0 } } method A(c: C) requires c.V() modifies c ensures c.V() { c.v := c.v + 1; }",
            ),
            (
                4,
                1,
                "class C { var v: int predicate V() reads this { v > 0 } } method A(c: C) requires c.V() modifies c ensures c.V() { c.v := c.v - 1; }",
            ),
        ],
    );
}

/// `seq(n, f)` contains the call `f(i)` for each index `i`, also if `f` is not a lambda.
#[test]
fn sequences_from_function_values() {
    same_as_dafny(
        "function Inc(x: int): int { x + 1 } function P(x: int): int requires x < 2 { x + 5 } class C { var v: int function R(i: int): int reads this { v + i } }",
        &[
            (
                0,
                0,
                "method M() { var s := seq(3, Inc); assert s[2] == 3; }",
            ),
            (
                4,
                1,
                "method M() { var s := seq(3, Inc); assert s[2] == 4; }",
            ),
            (0, 0, "method M() { var s := seq(2, P); assert s[1] == 6; }"),
            (4, 1, "method M() { var s := seq(3, P); }"),
            (
                4,
                1,
                "method M(n: nat) { var s := seq(n, Inc); assert n > 5 ==> s[4] == 5; assert n > 5 ==> s[4] == 6; }",
            ),
            (
                0,
                0,
                "method M(c: C) { var s := seq(3, c.R); assert s[1] == c.v + 1; }",
            ),
            (
                0,
                0,
                "method M(f: int -> int) { var s := seq(3, f); assert s[1] == f(1); }",
            ),
            (4, 1, "method M(f: int --> int) { var s := seq(3, f); }"),
            (
                0,
                0,
                "function H(n: nat): seq<int> ensures |H(n)| == n { seq(n, Inc) } method M() { assert H(3)[1] == 2; }",
            ),
            (
                0,
                0,
                "method M() { assert seq(3, Inc)[2] == 3; assert seq(3, Inc) == [1, 2, 3]; }",
            ),
            (
                4,
                1,
                "method M() ensures false { var s := seq(3, Inc); var t := seq(0, Inc); }",
            ),
        ],
    );
}

/// The branches of `if *` are one verification condition.
#[test]
fn branches_without_a_condition_count_once() {
    for (program, summary) in [
        (
            "method A(x: int) requires x > 2 { if * { assert x > 1; } else { assert x > 2; } }",
            "1 verified, 0 errors",
        ),
        (
            "method A(x: int) requires x > 2 { if * { assert x > 1; } else { assert x > 3; } }",
            "0 verified, 1 error",
        ),
        (
            "method A(x: int) requires x > 2 { if * { assert x > 3; } else if * { assert x > 2; } else { assert x > 1; } }",
            "0 verified, 1 error",
        ),
    ] {
        let (_, out) = verify(program);
        assert!(out.contains(summary), "{program}\n{out}");
    }
}

/// Facts about the elements of an array, the frame of a function, multisets, and quantifiers without triggers.
#[test]
fn array_heap_and_multiset_facts_z2() {
    same_as_dafny(
        "class N {   var l: N?   var p: N?   var v: int   constructor() { }   ghost predicate Acyclic(S: set<N>) reads S { this in S && (p != null ==> p.Acyclic(S - {this})) }   function V(): int reads this`v { v }   function W(): int reads this { v } } ghost predicate Has<T>(a: array<T>, x: T) reads a { exists i :: 0 <= i < a.Length && a[i] == x } predicate Pre(x: int) requires x > 0 { x > 5 } method d1(S: set<N>) modifies S ensures forall c: N {:autotriggers false} :: c in S + S ==> c.v == 1 { forall c | c in S { c.v := 1; } }",
        &[
            (
                0,
                0,
                "lemma a1(a: array<int>, k: int) requires 0 <= k < a.Length ensures a[k] in a[..] { }",
            ),
            (
                0,
                0,
                "lemma a2(a: array<int>, k: int) requires 0 <= k < a.Length ensures a[k] in multiset(a[..]) { }",
            ),
            (
                4,
                1,
                "lemma a3(a: array<int>, k: int) requires 0 <= k < a.Length ensures a[k] in a[..k] { }",
            ),
            (
                0,
                0,
                "lemma a4(a: array<int>, x: int) requires Has(a, x) ensures x in multiset(a[..]) { }",
            ),
            (
                0,
                0,
                "lemma a5(a: array<int>, x: int) requires x in a[..] ensures Has(a, x) { }",
            ),
            (
                0,
                0,
                "lemma a6(a: array<int>, n: nat) requires n < a.Length ensures multiset(a[..n + 1]) == multiset(a[..n]) + multiset{a[n]} { }",
            ),
            (
                4,
                1,
                "lemma a7(a: array<int>, n: nat) requires n < a.Length ensures multiset(a[..n + 1]) == multiset(a[..n]) { }",
            ),
            (
                0,
                0,
                "method a8(a: array<int>, k: int) requires 0 <= k < a.Length modifies a ensures 3 in a[..] { a[k] := 3; }",
            ),
            (
                4,
                1,
                "method a9(a: array<int>, k: int) requires 0 <= k < a.Length modifies a ensures old(a[k]) in a[..] { a[k] := 3; }",
            ),
            (
                4,
                1,
                "lemma b2(ns: multiset<int>, i: int) requires forall x :: x in ns ==> 0 <= x <= i ensures ns[i] == 0 { }",
            ),
            (
                0,
                0,
                "lemma b3(ms: multiset<int>, ns: multiset<int>, i: int) requires i in ms && ns <= ms && forall x :: x in ns ==> x < i ensures ns + multiset{i} <= ms { }",
            ),
            (
                0,
                0,
                "method c1(o: N, S: set<N>) requires o.Acyclic(S) modifies o ensures o.Acyclic(S) { o.l := null; }",
            ),
            (
                4,
                1,
                "method c2(o: N, q: N, S: set<N>) requires o.Acyclic(S) modifies o ensures o.Acyclic(S) { o.p := q; }",
            ),
            (
                0,
                0,
                "method c3(o: N, q: N, S: set<N>) requires o.Acyclic(S) && q !in S modifies q ensures o.Acyclic(S) { q.l := null; q.p := o; }",
            ),
            (
                0,
                0,
                "method c4(o: N) modifies o ensures o.V() == old(o.V()) { o.l := null; }",
            ),
            (
                4,
                1,
                "method c5(o: N) modifies o ensures o.V() == old(o.V()) { o.v := 3; }",
            ),
            (
                0,
                0,
                "method c6(o: N) modifies o`l ensures o.V() == old(o.V()) { o.l := null; }",
            ),
            (
                0,
                0,
                "method c7(o: N) returns (n: N) ensures o.W() == old(o.W()) && o.V() == old(o.V()) { n := new N(); }",
            ),
            (
                0,
                0,
                "method c8(o: N) returns (n: array<int>) ensures o.W() == old(o.W()) { n := new int[3]; }",
            ),
            (
                0,
                0,
                "method d2(o: N, S: set<N>) requires o in S modifies S { d1(S); assert o.v == 1; }",
            ),
            (
                4,
                1,
                "method d3(o: N, S: set<N>) requires o in S modifies S { d1(S); assert o.v == 2; }",
            ),
            (
                0,
                0,
                "lemma e2(s: seq<int>) requires forall x :: x in s ==> x > 0 requires exists x :: x in s && Pre(x) ensures s != [] { }",
            ),
        ],
    );
}

/// Checks after `assume false`, checks of the `reads` clause in a quantifier, and chains of guards.
#[test]
fn checks_behind_guards_and_dead_code() {
    same_as_dafny(
        "class R { var i: R constructor() { i := this; } }",
        &[
            (
                0,
                0,
                "function f1(o: R): () requires false reads o.i { () }",
            ),
            (0, 0, "function f2(o: R): () requires false reads o { () }"),
            (4, 1, "function f3(o: R): () reads o.i { () }"),
            (
                0,
                0,
                "function f4(x: int): int requires false requires x != 0 && 5 / x == 1 { 3 }",
            ),
            (0, 0, "function f5(x: int): int requires false { 3 / x }"),
            (
                4,
                1,
                "function f6(x: int): int requires 5 / x == 1 requires false { 3 }",
            ),
            (
                0,
                0,
                "method m1(x: int) requires false requires 5 / x == 1 { }",
            ),
            (0, 0, "method m2(x: int) requires false { assert x == 1; }"),
            (
                0,
                0,
                "method m3(x: int) { assume {:axiom} false; assert x == 1; }",
            ),
            (0, 0, "method m4(x: int) requires false ensures x == 1 { }"),
            (
                4,
                1,
                "method m7(x: int) { while true { assert x == x; } assert x == 1; }",
            ),
            (
                0,
                0,
                "method m8(x: int) { if x == 1 { assume {:axiom} false; assert x == 2; } assert x != 1; }",
            ),
            (
                4,
                1,
                "method m9(x: int) { while x == 1 { assume {:axiom} false; assert x == 2; continue; } assert x == 1; }",
            ),
            (
                4,
                1,
                "function q1(): int requires exists f: int ~> int :: f.requires(10) && f(10) == 100 { 3 }",
            ),
            (
                0,
                0,
                "function q2(): int requires exists f: int ~> int :: f.requires(10) && f(10) == 100 && f(10) == 200 { 3 }",
            ),
            (
                4,
                2,
                "function q3(): int requires exists f: int ~> int :: f.requires(10) && f(10) == 100 && f.requires(11) && f(11) == 200 { 3 }",
            ),
            (
                4,
                2,
                "function q4(): int requires exists f: int ~> int :: f.requires(10) && f(10) == 100 requires exists f: int ~> int :: f.requires(10) && f(10) == 100 { 3 }",
            ),
            (
                4,
                2,
                "function q4f(): int requires forall f: int ~> int :: f.requires(10) && f(10) == 100 requires forall f: int ~> int :: f.requires(10) && f(10) == 100 { 3 }",
            ),
            (
                4,
                1,
                "function r1(f: int ~> int): int requires f.requires(10) && f(10) == 100 requires f.requires(10) && f(10) == 100 { 3 }",
            ),
            (4, 1, "function q5(o: R): int requires o.i == o { 3 }"),
            (
                0,
                0,
                "function q6(o: R): int requires o.i == o && o.i != o { 3 }",
            ),
            (
                0,
                0,
                "predicate P(x: int) { x > 0 } predicate c1(x: int) { && (x == 0 || P(10 / x)) && (x == 1 || P(10 / (x - 1))) && (x == 2 || P(10 / (x - 2))) && (P(x) ==> P(10 / x)) }",
            ),
            (
                4,
                1,
                "predicate P(x: int) { x > 0 } predicate c2(x: int) { && (x == 0 || P(10 / x)) && (x == 1 || P(10 / x)) && P(x) }",
            ),
            (
                4,
                2,
                "predicate P(x: int) requires x != 3 { x > 0 } predicate c3(x: int) { && (x == 3 || P(x)) && P(x) && (x == 1 || P(10 / (x - 1))) }",
            ),
        ],
    );
}

/// Dafny counts a procedure if its text has a check, also when no execution comes to the check.
#[test]
fn checks_after_assume_false_count_as_verified() {
    let (exit, out) = verify(
        "function F(x: int): int requires false requires x != 0 && 5 / x == 1 { 3 }
        function G(x: int): int requires false { 3 / x }
        function NoCheck(x: int): int requires false { 3 }
        method M(x: int) requires false requires 5 / x == 1 { }
        method N(x: int) requires false { assert x == 1; }
        method O(x: int) { assume {:axiom} false; assert x == 1; }
        method P(x: int) requires false ensures x == 1 { }",
    );
    assert!(
        out.contains("finished with 6 verified, 0 errors"),
        "exit {exit}: {out}"
    );
}

/// A closure's frame, termination, conversion and caller postcondition are separate obligations.
#[test]
fn lambda_conversion_and_function_read_frames() {
    same_as_dafny(
        "",
        &[
            (0, 0, "ghost function G(f: nat -> int, n: nat): int { f(n) }
ghost function C(n: nat): int ensures C(n) == n { G((m: nat) => m, n) }"),
            (0, 0, "ghost function G(f: nat -> int, n: nat): int { f(n) }
ghost function C(n: nat): int decreases n { if n==0 then 0 else G((m: nat) => C(n-1), n) }"),
            (4, 1, "ghost function G(f: int -> int, n: int): int { f(n) }
ghost function C(n: int): int { G(x requires x > 3 => x, n) }"),
            (4, 2, "ghost function G(f: nat -> int, n: nat): int { f(n) }
class C { var x: int ghost function F(n: nat): int reads this ensures false { G((m: nat) reads this => x, n) } }"),
            (4, 2, "ghost function G(f: nat -> int, n: nat): int { f(n) }
class C { var x: int ghost function F(n: nat): int reads this ensures false { G((m: nat) => F(m), n) } }"),
            (4, 1, "method A(f: int ~> int) { ghost var s := f.reads(1); }"),
            (4, 1, "method A(f: int ~> int) requires f.requires(1) { ghost var s: set<object> := f.reads(1); }"),
            (4, 1, "method A(f: int ~> int) requires f.requires(1) { ghost var s: set<object?> := f.reads(1); assert null !in s; }"),
        ],
    );
}
