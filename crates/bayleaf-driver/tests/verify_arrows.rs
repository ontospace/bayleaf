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
