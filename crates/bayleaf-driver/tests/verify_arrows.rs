//! Function values: the heap of an application, frames, and the constraints of the arrow types.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn verify(src: &str) -> (ExitValue, String) {
    let opts = parse_cli_args([
        "verify",
        "--no-cache",
        "--type-system-refresh=false",
        "--general-newtypes=false",
        "--general-traits=legacy",
        "--stdin",
    ])
    .expect("parse verify args");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, Some(src.to_owned()), &mut out);
    (exit, String::from_utf8_lossy(&out).into_owned())
}

/// The source lines of the errors in `out`, in order.
fn error_lines(out: &str) -> Vec<usize> {
    let mut lines: Vec<usize> = out
        .lines()
        .filter(|l| l.contains(": Error"))
        .filter_map(|l| l.split_once('(')?.1.split_once(',')?.0.parse().ok())
        .collect();
    lines.sort_unstable();
    lines
}

/// Verifies `src` and compares the lines with errors with the lines marked `// error`.
fn check(src: &str) {
    let expected: Vec<usize> = src
        .lines()
        .enumerate()
        .filter(|(_, l)| l.contains("// error"))
        .map(|(i, _)| i + 1)
        .collect();
    let (exit, out) = verify(src);
    assert_eq!(error_lines(&out), expected, "out={out}");
    let want = if expected.is_empty() {
        ExitValue::Success
    } else {
        ExitValue::VerificationError
    };
    assert_eq!(exit, want, "out={out}");
}

#[test]
fn function_with_a_precondition_is_a_partial_function() {
    check(
        r"newtype uint64 = i: int | 0 <= i < 0x10000000000000000
method Caller(f: uint64 --> uint64, x: uint64) returns (r: uint64) requires f.requires(x) {
  r := f(x);
}
function AddOne(n: uint64): uint64 requires n < 100 { n + 1 }
method M() {
  var a := Caller(AddOne, 5);
  var b := Caller(AddOne, 100); // error
}
",
    );
}

#[test]
fn local_function_keeps_its_result_type() {
    check(
        r"function Pg(x: int): nat
function Pp(x: int): nat requires x > 0
method M() {
  var g := Pg;
  var id := (u: int) => u;
  g := id; // error
}
method N() {
  var g := Pg;
  g := Pp;
}
",
    );
}

#[test]
fn such_that_predicate_frames_its_own_reads() {
    check(
        r"class Cell { var d: int }
ghost function Choose(): int
  requires exists f: int ~> int :: f.requires(10) && f.reads(10) == {}
{
  var f: int ~> int :| f.requires(10) && f.reads(10) == {};
  f(10)
}
ghost function Field(c: Cell): int {
  var x :| x == c.d; // error
  0
}
",
    );
}

#[test]
fn base_type_of_a_subset_type_is_not_a_subset_type() {
    check(
        r"type Pos = x | 0 < x witness 1
const N: Pos
type Index = x | 0 <= x < N
type Matrix = Index -> Index -> int
function Copy(a: Matrix): Matrix { (x: Index) => (y: Index) => a(x)(y) }
method M(i: int) {
  if i == 0 {
    var j: Index := i;
  }
  var k: Index := -1; // error
}
",
    );
}

#[test]
fn lambda_precondition_matches_a_generic_precondition() {
    check(
        r"datatype List<T> = Nil | Cons(head: T, tail: List<T>)
datatype Expr = Add(es: List<Expr>) | Lit(n: int)
function Fold<A, B(!new)>(xs: List<A>, unit: B, f: (A, B) --> B): B
  requires forall x, y :: x < xs ==> f.requires(x, y)
{
  match xs
  case Nil => unit
  case Cons(h, t) => f(h, Fold(t, unit, f))
}
function Eval(e: Expr): int {
  match e
  case Add(es) => Fold(es, 0, (e: Expr, v: int) requires e < es => Eval(e) + v)
  case Lit(n) => n
}
function Bad(es: List<Expr>): int {
  Fold(es, 0, (e: Expr, v: int) requires e == Lit(0) => v) // error
}
",
    );
}

/// The body of a function is not a proof of a type with other type arguments.
#[test]
fn function_has_the_types_of_its_declaration() {
    check(
        r"function Nat(x: nat): nat { x }
function Int(x: int): int { x }
function Abs(x: int): int { if x < 0 then -x else x }
function Part(x: int): int requires x > 0 { x }
method Kn(f: nat -> nat) { }
method Kp(f: nat --> nat) { }
method Ki(f: nat -> int) { }
method M(f: int -> int) requires forall x: int :: f(x) >= 0 {
  var a: nat -> nat := Abs; // error
  var b: nat --> nat := Part; // error
  var c: nat -> int := Abs;
  Kn(f); // error
  Ki(f);
  Kn(Nat);
}
method Calls() { Kn(Abs); } // error
method Partial() { Kp(Part); } // error
method Result() returns (r: nat -> nat) { r := Abs; } // error
function F(): nat -> nat { Abs } // error
function G(b: bool): nat -> int { if b then Abs else Nat }
",
    );
}

/// A lambda expression has no declaration, so its body decides.
#[test]
fn lambda_expression_has_each_type_that_fits() {
    check(
        r"function Nat(x: nat): nat { x }
function Int(x: int): int { x }
function Abs(x: int): int { if x < 0 then -x else x }
function Part(x: int): int requires x > 0 { x }
method Kn(f: nat -> nat) { }
method Kp(f: nat --> nat) { }
method Ki(f: nat -> int) { }
method M() {
  Kn((x: int) => 5);
  Kp((x: int) => x);
  var c := (x: int) => x;
  var d := c;
  Kn(d);
  c := Int;
  Kn(c); // error
}
",
    );
}

/// A smaller argument or result type needs a proof for each function of the type.
#[test]
fn subset_types_of_arrow_arguments_are_kept() {
    check(
        r"type Big = x: int | x > 10 witness 20
type Mid = x: int | x > 5 witness 20
method Results(f: int -> Big) {
  var a: int -> Mid := f; // error
  var b: int -> nat := f; // error
  var c: int -> int := f;
}
method Arguments(f: Mid -> int) {
  var a: Big -> int := f; // error
  var b: int --> int := f; // error
}
",
    );
}

/// The type of a choice between functions.
#[test]
fn conditional_function_keeps_the_types_of_its_branches() {
    let (exit, out) = verify(
        r"function Nat(x: nat): nat { x }
function Int(x: int): int { x }
function Abs(x: int): int { if x < 0 then -x else x }
function Part(x: int): int requires x > 0 { x }
method Kn(f: nat -> nat) { }
method Kp(f: nat --> nat) { }
method Ki(f: nat -> int) { }
method M(b: bool, g: int -> int, nn: nat -> nat, np: nat --> nat, f: int --> int) {
  var a: int -> int := if b then g else Int;
  var e: int --> int := if b then g else f;
  var h: nat --> nat := if b then nn else np;
  var i: nat -> nat := if b then Nat else nn;
  var j: nat --> int := if b then Nat else Part; // error
  var c := if b then g else Int;
  var d: int -> int := c;
}
",
    );
    // Dafny reports the obligation at each failing branch, Nat and Part.
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    assert_eq!(error_lines(&out), [13, 13], "{out}");
    for col in [34, 43] {
        assert!(out.contains(&format!(
            "<stdin>(13,{col}): Error: value does not satisfy the subset constraints of 'nat --> int' (possible cause: it may have read effects)"
        )), "{out}");
    }
}

/// The parameter types whose values bayleaf can describe in full.
#[test]
fn total_function_has_no_precondition_as_a_partial_function() {
    check(
        r"datatype D = D(n: nat, c: seq<nat>)
datatype O<T> = N0 | S0(v: T)
datatype Ph<!T> = Ph(x: int)
newtype B9 = x: int | 0 <= x < 9
newtype NN = x: B9 | x > 2 witness 3
type Q
method M(g: D -> int, x: D) { var h: D --> int := g; assert h.requires(x); }
method N(g: NN -> int, x: NN) { var h: NN --> int := g; assert h.requires(x); }
method P(g: (Q, seq<O<D>>) -> int, x: Q, y: seq<O<D>>) { var h: (Q, seq<O<D>>) --> int := g; assert h.requires(x, y); }
method T<T>(g: seq<T> -> int, x: seq<T>) { var h: seq<T> ~> int := g; assert h.requires(x); }
method W(g: Ph<nat> -> int, x: Ph<int>) {
  var h: Ph<int> --> int := g; // error
}
",
    );
}
