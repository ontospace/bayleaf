//! Tables of small programs with the exit code and the number of errors of `dafny verify` 4.11.0. The second
//! review of the verifier found most of the wrong results in near variants of a fixed program, so
//! each table covers one rule with many variants.

use bayleaf_core::parse_cli_args;
use bayleaf_driver::run_with_options;

/// Each row has the exit code, the number of errors, and a program.
fn same_as_dafny(prelude: &str, rows: &[(i32, usize, &str)]) {
    let mut different = Vec::new();
    for (exit, errors, program) in rows {
        let (got, out) = verify(&format!("{prelude}\n{program}"));
        let noun = if *errors == 1 { "error" } else { "errors" };
        let count = format!(" verified, {errors} {noun}");
        if got != *exit || !out.contains(&count) {
            different.push(format!(
                "{program}\n  Dafny: exit {exit}, {count}\n  exit {got}: {out}"
            ));
        }
    }
    assert!(different.is_empty(), "{}", different.join("\n"));
}

fn verify(src: &str) -> (i32, String) {
    let opts = parse_cli_args(["verify", "--no-cache", "--stdin"]).expect("parse opts");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, Some(src.to_owned()), &mut out);
    (exit as i32, String::from_utf8_lossy(&out).into_owned())
}

/// A field or constant of a type that can be empty has its type only after the constructor assigns it.
#[test]
fn fields_have_their_type_after_the_assignment_checks() {
    same_as_dafny(
        r#"type Empty = x: int | false witness * type E2 = x: int | x > 3 && x < 2 witness * type Ow = x: int | x > 3 witness * type EC = c: C | false witness * type ES = s: seq<int> | false witness * datatype DE = DE(e: Empty) datatype O = N | S(int) class C { var f: int constructor () { } } trait Tr { const tk: Empty }"#,
        &[
            (
                4,
                1,
                r#"class D { const k: Empty var z: int constructor K() ensures z == 1 && z == 2 { z := 1; } }"#,
            ),
            (
                4,
                1,
                r#"class D { const k: Empty var z: int constructor K() ensures false { } }"#,
            ),
            (
                4,
                1,
                r#"class D { const k: Empty var z: int constructor K() ensures k == k && false { new; } }"#,
            ),
            (
                4,
                1,
                r#"class D { const k: Empty var z: int constructor K() ensures k > 3 { z := 1; } }"#,
            ),
            (
                4,
                1,
                r#"class D { const k: Empty var z: int constructor K() ensures z == 2 { z := 1; new; z := 1; } }"#,
            ),
            (
                4,
                1,
                r#"class D { const k: Empty var z: int constructor K() ensures z == 2 { new; assert z == 7; } }"#,
            ),
            (
                4,
                2,
                r#"class D { const k: Ow var z: int constructor K() ensures z == 2 { z := 1; } }"#,
            ),
            (
                4,
                1,
                r#"class D { const k: Ow var z: int constructor K() ensures k > 3 { z := 1; } }"#,
            ),
            (
                0,
                0,
                r#"class D { const k: Ow var z: int constructor K() ensures k > 3 { k := 5; } }"#,
            ),
            (
                4,
                1,
                r#"class D { const k: Ow var z: int constructor K() ensures k > 7 { k := 5; } }"#,
            ),
            (
                4,
                1,
                r#"class D { const k: Ow constructor K(b: bool) ensures b ==> k == 5 { if b { k := 5; } } }"#,
            ),
            (
                4,
                1,
                r#"class D { const k: EC constructor K() ensures false { } }"#,
            ),
            (
                4,
                1,
                r#"class D { const k: ES constructor K() ensures false { } }"#,
            ),
            (
                4,
                1,
                r#"class D { const k: E2 constructor K() ensures false { } }"#,
            ),
            (
                4,
                1,
                r#"class D { const k: seq<Empty> constructor K() ensures false { } }"#,
            ),
            (
                0,
                0,
                r#"class D { const k: seq<Empty> constructor K() ensures |k| == 0 { k := []; } }"#,
            ),
            (
                4,
                1,
                r#"class D { ghost const k: Empty constructor K() ensures false { } }"#,
            ),
            (
                4,
                1,
                r#"class D { const k: Empty constructor K() ensures false { this.k := *; } }"#,
            ),
            (
                0,
                0,
                r#"class D { const k: Empty constructor K(e: Empty) ensures false { k := e; } }"#,
            ),
            (
                0,
                0,
                r#"class D { const k: Empty constructor K() } method B(d: D) ensures false { var y := d.k; }"#,
            ),
            (
                4,
                1,
                r#"class D { var k: Empty constructor K() ensures false { } }"#,
            ),
            (
                4,
                1,
                r#"class D { var k: Empty var z: int constructor K() ensures z == 2 { new; z := 1; } }"#,
            ),
            (
                4,
                1,
                r#"class D { var k: Empty var z: int constructor K() ensures z == 2 { z := 1; assert 1 == 2; new; } }"#,
            ),
            (
                4,
                1,
                r#"class D { const k: Empty var z: int constructor K() ensures z == 2 { z := 1; assert 1 == 2; new; } }"#,
            ),
            (
                4,
                1,
                r#"class D { const k: Empty const m: int constructor K() ensures m == 2 { m := 1; } }"#,
            ),
            (
                4,
                1,
                r#"class D { const k: Empty const m: int := 3 constructor K() ensures m == 2 { } }"#,
            ),
            (
                4,
                1,
                r#"class D { const k: Empty const j: Ow constructor K() ensures j == 9 { j := 8; } }"#,
            ),
            (
                4,
                1,
                r#"class D extends Tr { constructor K() ensures false { } }"#,
            ),
            (
                4,
                1,
                r#"class D extends Tr { constructor K() ensures tk == tk && 1 == 2 { new; } }"#,
            ),
            (
                4,
                1,
                r#"class D { const k: Empty constructor K() ensures false { new; var q := k; } }"#,
            ),
            (
                4,
                2,
                r#"class D<T> { const k: T var z: int constructor K() ensures z == 2 { z := 1; } }"#,
            ),
            (
                0,
                0,
                r#"class D<T> { const k: T constructor K(t: T) ensures k == t { k := t; } }"#,
            ),
        ],
    );
}

/// A local variable or out-parameter has its type only when it has a value.
#[test]
fn locals_have_their_type_only_when_assigned() {
    same_as_dafny(
        r#"type Empty = x: int | false witness * type E2 = x: int | x > 3 && x < 2 witness * type Ow = x: int | x > 3 witness * type EC = c: C | false witness * datatype DE = DE(e: Empty) datatype O = N | S(int) class C { var f: int constructor () { } } type Op method Use(x: int) method Out() returns (r: Empty) method Two() returns (r: Empty, i: int)"#,
        &[
            (4, 1, r#"method M() { var x: Empty; assert 1 == 2; }"#),
            (4, 1, r#"method M() ensures false { var x: Empty; }"#),
            (4, 1, r#"method M() { ghost var x: Empty; assert 1 == 2; }"#),
            (4, 1, r#"method M() { var x: E2; assert 1 == 2; }"#),
            (4, 1, r#"method M() { var x: EC; assert 1 == 2; }"#),
            (4, 1, r#"method M() { var x: DE; assert 1 == 2; }"#),
            (4, 1, r#"method M() { var x: Op; assert 1 == 2; }"#),
            (4, 1, r#"method M() { var x: seq<Empty>; assert 1 == 2; }"#),
            (
                4,
                1,
                r#"method M() { var x: Empty, y: int; y := 3; assert y == 4; }"#,
            ),
            (4, 1, r#"method M() { var x: Empty := *; assert 1 == 2; }"#),
            (
                4,
                1,
                r#"method M() { var x: Empty; x := *; assert 1 == 2; }"#,
            ),
            (4, 1, r#"method M() { var x: Empty; x := *; Use(x); }"#),
            (
                4,
                1,
                r#"method M() { var x: Empty; var y; x, y := *, 3; assert y == 4; }"#,
            ),
            (
                4,
                1,
                r#"method M() { var x: Empty, y: int := *, 3; assert y == 4; }"#,
            ),
            (4, 1, r#"method M() returns (r: Empty) { assert 1 == 2; }"#),
            (4, 1, r#"method M() returns (r: Empty) ensures false { }"#),
            (
                4,
                1,
                r#"method M() returns (r: Empty) ensures r == r { return *; }"#,
            ),
            (
                4,
                1,
                r#"method M() returns (ghost r: Empty) { assert 1 == 2; }"#,
            ),
            (
                4,
                1,
                r#"method M(b: bool) { var x: Empty; if b { x := *; } assert 1 == 2; }"#,
            ),
            (
                4,
                1,
                r#"method M(n: nat) { var x: Empty; var i := 0; while i < n { x := *; i := i + 1; } assert 1 == 2; }"#,
            ),
            (
                4,
                1,
                r#"method M(n: nat) { var x: Empty; for i := 0 to n { x := *; } assert 1 == 2; }"#,
            ),
            (
                4,
                1,
                r#"method M(n: nat) { var x: Ow; var i := 0; while i < n { x := 4; i := i + 1; } assert x > 3; }"#,
            ),
            (
                4,
                1,
                r#"method M(n: nat) { var x: Ow; var i := 0; while i < n invariant assigned(x) ==> x > 3 { x := 4; i := i + 1; } assert i < 0; }"#,
            ),
            (
                0,
                0,
                r#"method M(n: nat) { var x: Ow := 5; var i := 0; while i < n { x := 4; i := i + 1; } assert x > 3; }"#,
            ),
            (
                4,
                1,
                r#"method M(n: nat) returns (x: Empty) { var i := 0; while i < n { x := *; i := i + 1; } assert 1 == 2; }"#,
            ),
            (
                4,
                1,
                r#"method M(n: nat) { var i := 0; while i < n { var x: Empty; i := i + 1; assert 1 == 2; } }"#,
            ),
            (
                4,
                2,
                r#"method M(n: nat) { var i := 0; while i < n { var x: Empty; i := i + 1; } assert i == n; assert 1 == 2; }"#,
            ),
            (
                4,
                1,
                r#"method M() { var x: Empty; label L: { x := *; break L; } assert 1 == 2; }"#,
            ),
            (0, 0, r#"method M() { var x: Ow; match x case _ => }"#),
            (0, 0, r#"method M() { var x: Ow; match x case y => }"#),
            (
                4,
                1,
                r#"method M() { var x: Ow; match x case y => Use(y); }"#,
            ),
            (
                4,
                1,
                r#"method M() { var x: Ow; match x { case _ => assert 1 == 2; } }"#,
            ),
            (
                4,
                1,
                r#"method M() { var x: Ow; match x case 4 => case _ => }"#,
            ),
            (
                0,
                0,
                r#"method M() { var x: Ow; var z := match x case _ => 3; }"#,
            ),
            (
                4,
                1,
                r#"method M() { var x: Ow; var z := match x case y => 3; }"#,
            ),
            (4, 1, r#"method M() { var x: DE; match x case DE(_) => }"#),
            (4, 1, r#"method M() { var x: DE; match x case DE(e) => }"#),
            (4, 1, r#"method M() { var x: Ow; ghost var y := x; }"#),
        ],
    );
    same_as_dafny(
        r#"type Empty = x: int | false witness * type E2 = x: int | x > 3 && x < 2 witness * type Ow = x: int | x > 3 witness * type EC = c: C | false witness * datatype DE = DE(e: Empty) datatype O = N | S(int) class C { var f: int constructor () { } } type Op method Use(x: int) method Out() returns (r: Empty) method Two() returns (r: Empty, i: int)"#,
        &[
            (4, 1, r#"method M() { var x: Ow; ghost var f := () => x; }"#),
            (
                0,
                0,
                r#"method M() { var x: Ow; assert assigned(x) ==> x > 3; }"#,
            ),
            (
                0,
                0,
                r#"method M() { var x: Ow; assume {:axiom} assigned(x); assert x > 3; }"#,
            ),
            (
                0,
                0,
                r#"method M() { var x: Empty; assume {:axiom} assigned(x); assert false; }"#,
            ),
            (
                4,
                1,
                r#"method M() { var x: Empty; forall i: int ensures i == i { } assert 1 == 2; }"#,
            ),
            (4, 1, r#"method M() { var x: Empty :| true; }"#),
            (0, 0, r#"method M() { var x := Out(); assert false; }"#),
            (
                0,
                0,
                r#"method M() { var x: Empty; x := Out(); assert false; }"#,
            ),
            (
                4,
                1,
                r#"method M() { var x: Empty; var y := 1; if y == 2 { x := Out(); } assert 1 == 2; }"#,
            ),
            (
                0,
                0,
                r#"method M() { var x: Empty; var i: int; x, i := Two(); assert false; }"#,
            ),
            (
                4,
                1,
                r#"method M() { var a: array<Empty>; assert 1 == 2; }"#,
            ),
            (
                4,
                1,
                r#"method M() { var a := new Empty[0]; assert 1 == 2; }"#,
            ),
            (
                4,
                1,
                r#"method M() { var a := new Empty[3]; assert 1 == 2; }"#,
            ),
            (
                4,
                1,
                r#"method M() { var x: (Empty, int); assert 1 == 2; }"#,
            ),
            (4, 1, r#"method M() { var x: C; assert 1 == 2; }"#),
            (
                4,
                1,
                r#"method M() { var x: Empty; assert true by { assert 1 == 2; } }"#,
            ),
            (
                4,
                1,
                r#"method M() { opaque ensures 1 == 1 { var x: Empty; } assert 1 == 2; }"#,
            ),
            (
                4,
                2,
                r#"method M(n: nat) { var x: Empty; while n > 3 modifies {} decreases x { } }"#,
            ),
            (
                4,
                1,
                r#"method M() { var x: map<int, Empty>; assert 1 == 2; }"#,
            ),
            (4, 1, r#"method M() { var x: C?; assert 1 == 2; }"#),
            (4, 1, r#"method M<T>() { var x: T; assert 1 == 2; }"#),
            (
                4,
                1,
                r#"method M() { var x: Empty, y: Empty; y := *; assert 1 == 2; }"#,
            ),
        ],
    );
    same_as_dafny(
        r#"type Empty = x: int | false witness * type Ow = x: int | x > 3 witness * type G = x: int | x > 3 ghost witness 5 type A = x: nat | x < 9 trait Tr extends object { var q: int } class C { var x: int }"#,
        &[
            (
                4,
                1,
                r#"method M() { var x: Ow; var y; x, y := *, 3; assert x > 3; }"#,
            ),
            (
                0,
                0,
                r#"method M() { var x: Ow; var y; x, y := *, 3; assert assigned(x) ==> x > 3; }"#,
            ),
            (
                4,
                1,
                r#"method M() { var x: Ow; var y: Ow; x, y := *, *; assert assigned(x); }"#,
            ),
            (
                0,
                0,
                r#"method M() { var x: A; var y; x, y := *, 3; assert x < 9; }"#,
            ),
            (
                4,
                1,
                r#"method M() { ghost var x: Ow; var y; x, y := *, 3; assert x > 3; }"#,
            ),
            (
                0,
                0,
                r#"method M() { ghost var x: G; var y; x, y := *, 3; assert x > 3; }"#,
            ),
            (4, 1, r#"method M() { var x: G; x := *; assert x > 3; }"#),
            (
                0,
                0,
                r#"method M() { var x: Ow := 7; var y; x, y := *, 3; assert x > 3; }"#,
            ),
            (
                0,
                0,
                r#"method M() { var x: Ow := 7; x := *; assert x > 3; }"#,
            ),
            (
                0,
                0,
                r#"method M() { var x: Ow; x :| x < 9; assert x > 3; }"#,
            ),
            (0, 0, r#"method M() { var x: Ow :| x < 9; assert x > 3; }"#),
            (
                0,
                0,
                r#"method M() { var x: Ow; x :| assume {:axiom} x < 9; assert x > 3; }"#,
            ),
            (
                4,
                1,
                r#"method M() { var x: Ow; opaque ensures true { x := 4; } assert x > 3; }"#,
            ),
            (
                4,
                1,
                r#"method M() { var x: Empty; opaque ensures true { x := *; } assert 1 == 2; }"#,
            ),
            (
                4,
                1,
                r#"method M() { var c := new C; opaque ensures fresh(c) { c := new C; } assert 1 == 2; }"#,
            ),
            (
                4,
                1,
                r#"method M() { var c := new C; opaque ensures true { c := new C; } assert 1 == 2; }"#,
            ),
            (4, 1, r#"method M() returns (r: Empty) { return *; }"#),
            (
                4,
                1,
                r#"method M() returns (r: Ow) ensures r > 3 { return *; }"#,
            ),
            (
                4,
                1,
                r#"method M() returns (r: nat) ensures r >= 0 { return *; }"#,
            ),
            (
                4,
                1,
                r#"method M() returns (r: nat, s: int) ensures s == 4 { return *, 3; }"#,
            ),
            (
                4,
                1,
                r#"method M() returns (r: int) ensures r == 0 { return *; }"#,
            ),
            (
                4,
                1,
                r#"method M() returns (r: Empty) ensures false { r := *; }"#,
            ),
            (4, 1, r#"method M(c: Tr) ensures false { }"#),
            (
                4,
                2,
                r#"class D { const k: Tr constructor () ensures false { } }"#,
            ),
            (
                4,
                1,
                r#"class D { const k: Tr constructor (t: Tr) ensures false { k := t; } }"#,
            ),
            (
                0,
                0,
                r#"class D { const k: Ow constructor () ensures 1 / k == 0 { k := 5; } }"#,
            ),
            (
                0,
                0,
                r#"class D { var k: Ow constructor () ensures 1 / k == 0 { k := 5; } }"#,
            ),
            (
                0,
                0,
                r#"class D { var k: Ow constructor () ensures 1 / k == 0 { k := 5; new; } method Q() modifies this { k := 7; assert k > 3; } }"#,
            ),
            (
                0,
                0,
                r#"class D { var k: Ow var z: Ow constructor () ensures z > 3 { k := 5; z := k; new; assert k > 3 && z == 5; } }"#,
            ),
            (
                0,
                0,
                r#"class D { const k: Ow const z: Ow constructor () ensures z > 3 { k := 5; z := k; new; assert k > 3 && z == 5; } }"#,
            ),
            (
                0,
                0,
                r#"class D { const k: Ow constructor (j: Ow) ensures k > 3 { k := j; new; var i := 0; while i < 5 { i := i + 1; } assert k > 3; } }"#,
            ),
            (
                0,
                0,
                r#"class D { var k: Ow constructor (j: Ow) ensures k > 3 { k := j; new; var i := 0; while i < 5 modifies this { i := i + 1; } assert k > 3; } }"#,
            ),
            (
                0,
                0,
                r#"class D { var n: D constructor (j: D) ensures n == n { n := j; new; assert n is D; } }"#,
            ),
            (
                0,
                0,
                r#"class D { var n: D const m: D constructor (j: D) ensures allocated(n) && allocated(m) { n := j; m := n; new; } }"#,
            ),
            (
                4,
                1,
                r#"class D { const k: Ow constructor K() ensures k > 4 { k := 5; } } method U() { var d := new D.K(); assert d.k > 4; assert d.k > 5; }"#,
            ),
            (
                0,
                0,
                r#"class D { const k: Ow function F(): int ensures F() > 3 { k } constructor K() ensures F() > 3 { k := 5; } }"#,
            ),
            (
                0,
                0,
                r#"class D { var c: C const n: nat constructor K(x: C) { c := x; n := 1; new; c := new C; assert n == 1; c.x := 4; } }"#,
            ),
            (
                0,
                0,
                r#"method M(c: C) requires c.x == 1 ensures 10 / c.x == 10 { }"#,
            ),
        ],
    );
    same_as_dafny(
        r#"type G = x: int | x > 3 ghost witness 5 type Ow = x: int | x > 3 witness * class C { var x: int }"#,
        &[
            (
                4,
                1,
                r#"method M() returns (r: nat) ensures r >= 0 { r := *; }"#,
            ),
            (
                4,
                1,
                r#"method M() returns (r: nat) { r := *; assert r >= 0; }"#,
            ),
            (4, 1, r#"method M() { var r: nat; r := *; assert r >= 0; }"#),
            (4, 1, r#"method M() { var r: nat := *; assert r >= 0; }"#),
            (
                0,
                0,
                r#"method M() returns (r: nat, s: nat) { r, s := *, *; assert r >= 0; }"#,
            ),
            (
                0,
                0,
                r#"method M() returns (r: nat) ensures r >= 0 { r := 4; r := *; }"#,
            ),
            (
                4,
                1,
                r#"method M() returns (r: nat) ensures r >= 0 { while true { r := *; break; } }"#,
            ),
            (
                4,
                1,
                r#"method M() { var x: G; x := *; ghost var y := x; }"#,
            ),
            (4, 1, r#"method M() { var x: G; x := *; print x; }"#),
            (4, 1, r#"method M() { var x: G; assert x > 3; }"#),
            (0, 0, r#"method M() { var x: G; }"#),
            (4, 1, r#"method M() { var x: G; ghost var z; z := x; }"#),
            (4, 1, r#"method M() { var x: G := *; assert x > 3; }"#),
            (
                4,
                2,
                r#"method M() { var x: G; var y: G; y := 5; assert y == x; }"#,
            ),
            (
                0,
                0,
                r#"method M(c: C) requires c.x == 1 modifies c ensures c.x == 1 ==> 10 / c.x == 10 { c.x := 1; }"#,
            ),
            (
                0,
                0,
                r#"method M(c: C) requires c.x == 1 modifies c ensures old(10 / c.x) == 10 { c.x := 1; }"#,
            ),
            (
                0,
                0,
                r#"method M(c: C, d: C) requires d.x == 1 modifies c ensures d != c ==> 10 / d.x == 10 { c.x := 1; }"#,
            ),
        ],
    );
}

/// A loop without a body changes its frame, also when an outer loop, a branch or a block contains it.
#[test]
fn loops_without_a_body_change_their_frame() {
    same_as_dafny(
        r#"class C { var x: int var y: int } type Ow = x: int | x > 3 witness * method Set(c: C) modifies c"#,
        &[
            (
                4,
                1,
                r#"method A(n: nat) requires n > 2 ensures false { var j := 0; for i := 0 to n invariant i > 0 ==> j >= 5 { while j < 5 } }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat) { var j := 0; for i := 0 to n { while j < 5 } assert j == 0; }"#,
            ),
            (
                4,
                3,
                r#"method A(n: nat) { var j := 0; for i := 0 to n { for k := j to 9 invariant j < 4 } assert j == 0; }"#,
            ),
            (
                4,
                2,
                r#"method A(n: nat) { var j := 0; for i := 0 to n { for k := 0 to 9 invariant j < 4 } assert j == 0; }"#,
            ),
            (
                2,
                0,
                r#"method A(n: nat) { var j := 0; var k := 0; for i := 0 to n { while j < 5 } assert k == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat, b: bool) { var j := 0; for i := 0 to n { if b { while j < 5 } } assert j == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat, b: bool) { var j := 0; for i := 0 to n { if b { } else { while j < 5 } } assert j == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat, b: bool) { var j := 0; for i := 0 to n { if { case b => while j < 5 case !b => } } assert j == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat, b: bool) { var j := 0; for i := 0 to n { match b { case true => while j < 5 case false => } } assert j == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat) { var j := 0; for i := 0 to n { label L: { while j < 5 } } assert j == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat) { var j := 0; for i := 0 to n { label L: while j < 5 } assert j == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat) { var j := 0; for i := 0 to n { { while j < 5 } } assert j == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat) { var j := 0; for i := 0 to n { for m := 0 to 3 { while j < 5 } } assert j == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat) { var j := 0; for i := 0 to n { var m := 0; while m < 3 { m := m + 1; while j < 5 } } assert j == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat) { var j := 0; for i := 0 to n { while j < 5 break; } assert j == 0; }"#,
            ),
            (
                2,
                0,
                r#"method A(n: nat, b: bool) { var j := 0; while true { if b { while j < 5 return; } if !b { break; } } assert j == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat, b: bool) { var j := 0; for i := 0 to n { if b { while j < 5 break; } } assert j == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat, c: C) modifies c { c.x := 0; for i := 0 to n { while c.x < 5 } assert c.x == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat, c: C) modifies c { c.x := 0; for i := 0 to n { while n < 5 modifies c } assert c.x == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat, c: C) modifies c { c.x := 0; for i := 0 to n { while n < 5 modifies {} } assert c.x == 0; }"#,
            ),
            (
                2,
                0,
                r#"method A(n: nat, c: C) modifies c { c.x := 0; for i := 0 to n { while n < 5 } assert c.x == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat, c: C) modifies c { c.x := 0; for i := 0 to n { while n < 5 invariant c.x == c.x } assert c.x == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat, c: C) modifies c { c.x := 0; var j := 0; for i := 0 to n { if j == 0 { while c.x < 5 } } assert c.x == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat, c: C) modifies c { c.x := 0; for i := 0 to n { match n { case 0 => case _ => while c.x < 5 } } assert c.x == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat, c: C) modifies c { c.x := 0; for i := 0 to n { label L: { while c.x < 5 } } assert c.x == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat, c: C, d: C) modifies c { d.x := d.x; for i := 0 to n { while c.x < 5 } }"#,
            ),
            (
                2,
                0,
                r#"method A(n: nat, c: C, d: C) requires c != d modifies c { var v := d.x; for i := 0 to n { while c.x < 5 } assert d.x == v; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat, c: C) modifies c { c.x := 0; while c.x < 5 assert c.x == 0; }"#,
            ),
            (
                2,
                0,
                r#"method A(n: nat, c: C) modifies c { c.x := 0; for i := 0 to n modifies {} { while c.x < 5 } assert c.x == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat, c: C) modifies c { c.x := 0; for i := 0 to n modifies {} { while c.x < 5 modifies c } }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat) returns (r: int) { r := 0; for i := 0 to n { while r < 5 } assert r == 0; }"#,
            ),
            (
                4,
                2,
                r#"method A(n: nat) { var x: Ow; for i := 0 to n { while x < 5 } }"#,
            ),
            (
                2,
                0,
                r#"method A(n: nat) { var x: Ow := 4; for i := 0 to n { while x < 5 } assert x > 3; }"#,
            ),
            (
                2,
                0,
                r#"method A(n: nat) { var j := 0; for i := 0 to n { var k := 0; while k < 5 } assert j == 0; }"#,
            ),
            (
                2,
                0,
                r#"method A(n: nat) { var j := 0; for i := 0 to n { forall k: int | k > j ensures k > 0 } assert j == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat) { var j := 0; for i := 0 to n { ghost var k := 0; assert k == 0 by { while k < 5 } } assert j == 0; }"#,
            ),
            (
                2,
                0,
                r#"method A(n: nat) { var j := 0; for i := 0 to n { j := 0; while j < 5 j := 0; } assert j == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat) { var j := 0; var g := 0; for i := 0 to n { while j < 5 decreases g } assert g == 0; }"#,
            ),
            (
                2,
                0,
                r#"method A(n: nat) { var j := 0; for i := 0 to n { while * } assert j == 0; }"#,
            ),
            (
                4,
                2,
                r#"method A(n: nat) { var j := 0; for i := 0 to n { while * invariant j == 0 } assert j == 0; }"#,
            ),
            (
                2,
                0,
                r#"method A(n: nat) { var j := 0; for i := 0 to n { opaque ensures j == 0 { while j < 5 invariant j == 0 } } assert j == 0; }"#,
            ),
            (
                4,
                1,
                r#"class D { var j: int constructor (n: nat) ensures j == 0 { j := 0; new; for i := 0 to n { while j < 5 } } }"#,
            ),
            (
                4,
                1,
                r#"function F(n: nat): int { 3 } by method { var j := 0; for i := 0 to n { while j < 5 } assert j == 0; return 3; }"#,
            ),
            (
                4,
                1,
                r#"lemma A(n: nat) { var j := 0; for i := 0 to n { while j < 5 } assert j == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat) { var j := 0; for i := n downto 0 { while j < 5 } assert j == 0; }"#,
            ),
            (
                2,
                0,
                r#"method A(n: nat) { var j := 0; for i := 0 to n { calc { 1; { while j < 5 } 1; } } assert j == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat, c: C) modifies c { c.x := 0; for i := 0 to n { var k := 0; while k < 3 modifies c { k := k + 1; while k < 2 modifies c } } assert c.x == 0; }"#,
            ),
            (
                4,
                1,
                r#"method A(n: nat, c: C) modifies c { c.x := 0; var k := 0; while k < 3 { k := k + 1; if k == 2 { Set(c); } } assert c.x == 0; }"#,
            ),
        ],
    );
}

/// A `match` with one case for all values does not use its scrutinee, or uses it at the binding.
#[test]
fn match_with_one_case_uses_the_scrutinee_with_the_variable() {
    same_as_dafny(
        r#"type Ow = x: int | x > 3 witness * datatype O = N | S(v: int) datatype DW = DW(o: Ow) method Use(x: int) class C { var f: int } type T0(!new)"#,
        &[
            (
                4,
                1,
                r#"method M() { var x: Ow; match x case y => Use(3); }"#,
            ),
            (4, 1, r#"method M() { var x: Ow; match x case y => { } }"#),
            (
                0,
                0,
                r#"method M() { var x: Ow; match x case _ => Use(3); }"#,
            ),
            (
                4,
                1,
                r#"method M() { var x: Ow; match x case y => assert y > 3; }"#,
            ),
            (
                4,
                1,
                r#"method M() { var x: Ow; match x { case y => var z := 3; } }"#,
            ),
            (0, 0, r#"method M() { var x: O; match x case _ => }"#),
            (0, 0, r#"method M() { var x: O; match x case y => }"#),
            (
                4,
                1,
                r#"method M() { var x: O; match x case N => case S(_) => }"#,
            ),
            (
                4,
                1,
                r#"method M() { var x: O; match x case N => case _ => }"#,
            ),
            (
                4,
                1,
                r#"method M() { var x: O; match x case _ => case N => }"#,
            ),
            (
                0,
                0,
                r#"method M(n: int) { var x: Ow; match n case 3 => match x { case _ => } case _ => }"#,
            ),
            (0, 0, r#"method M() { var x: Ow; match (x, 3) case _ => }"#),
            (
                4,
                1,
                r#"method M() { var x: Ow; match (x, 3) case (_, _) => }"#,
            ),
            (
                4,
                1,
                r#"method M() { var x: Ow; match (x, 3) case (a, b) => }"#,
            ),
            (
                4,
                1,
                r#"method M() { var x: Ow; match (x, 3) case (a, b) => Use(b); }"#,
            ),
            (0, 0, r#"method M() { var x: Ow; match x + 1 case _ => }"#),
            (0, 0, r#"method M(n: int) { match 1 / n case _ => }"#),
            (0, 0, r#"method M(n: int) { match 1 / n case y => }"#),
            (
                4,
                1,
                r#"method M(n: int) { match 1 / n case y => Use(3); }"#,
            ),
            (
                0,
                0,
                r#"method M(n: int) { match 1 / n case _ => Use(3); }"#,
            ),
            (
                0,
                0,
                r#"method M(n: int) { var z := match 1 / n case _ => 3; }"#,
            ),
            (
                4,
                1,
                r#"method M(n: int) { var z := match 1 / n case y => 3; }"#,
            ),
            (
                4,
                1,
                r#"method M(n: int) { match 1 / n case 3 => case _ => }"#,
            ),
            (0, 0, r#"method M(c: C?) { match c.f case _ => Use(3); }"#),
            (4, 1, r#"method M(c: C?) { match c.f case y => Use(y); }"#),
            (
                4,
                1,
                r#"method M(c: C?) { match c.f case 0 => case y => Use(y); }"#,
            ),
            (
                0,
                0,
                r#"method M() { var x: Ow; ghost var z := match x case _ => 3; }"#,
            ),
            (
                0,
                0,
                r#"method M() { var x: Ow; assert match x case _ => true; }"#,
            ),
            (
                4,
                1,
                r#"method M() { var x: Ow; assert match x case y => true; }"#,
            ),
            (
                0,
                0,
                r#"method M() { var x: Ow; match x case _ => match x case _ => }"#,
            ),
            (
                4,
                1,
                r#"method M() { var x: Ow; match x case _ => assert false; }"#,
            ),
            (
                4,
                1,
                r#"method M(n: int) { match S(1 / n) case S(_) => Use(3); }"#,
            ),
            (
                0,
                0,
                r#"method M(n: int) { match S(1 / n) case _ => Use(3); }"#,
            ),
            (
                0,
                0,
                r#"function F(n: int): int { match 1 / n case _ => 3 }"#,
            ),
            (
                4,
                1,
                r#"function F(n: int): int { match 1 / n case y => 3 }"#,
            ),
            (
                0,
                0,
                r#"lemma F(n: int) { match 1 / n case _ => assert n == n; }"#,
            ),
        ],
    );
}
