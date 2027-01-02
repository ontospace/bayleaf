//! Recursion through every kind of declaration. The expected errors are those of Dafny.

#![allow(clippy::literal_string_with_formatting_args)] // `{:axiom}` is Dafny code.

mod audit_support;

use audit_support::cli;

fn run(src: &str) -> String {
    let args = [
        "verify",
        "--stdin",
        "--no-cache",
        "--allow-warnings",
        "--show-snippets:false",
        "--type-system-refresh=false",
        "--general-newtypes=false",
        "--general-traits=legacy",
    ];
    cli(&args, Some(src)).1
}

/// The lines of the errors in `out`, in order.
fn error_lines(out: &str) -> Vec<usize> {
    let mut lines: Vec<usize> = (out.lines())
        .filter_map(|l| {
            let (place, _) = l.split_once("): Error: ")?;
            let (line, _) = place.rsplit_once('(')?.1.split_once(',')?;
            line.parse().ok()
        })
        .collect();
    lines.sort_unstable();
    lines
}

/// A name, a program and the line of each error.
const TERMINATION: &[(&str, &str, &[usize])] = &[
    (
        "a function and a lemma that call each other",
        "ghost function F(n: int): int ensures false { L(n); 0 }
lemma L(n: int) ensures false { var y := F(n); }
",
        &[1, 2],
    ),
    (
        "a call that does not decrease, in a cycle with a valid lemma",
        "ghost function F(n: nat): int ensures F(n) >= 0 { if n == 0 then 0 else L(n - 1); F(n - 1) }
lemma L(n: nat) ensures F(n) >= 0 { var y := F(n); }
lemma P(n: nat) ensures F(n) >= 0 { if n > 0 { P(n - 1); } }
",
        &[2, 2],
    ),
    (
        "by-method bodies, also in cycles with methods",
        "function F(): int ensures F() == 1 { 1 } by method { var x := M(); return 1; }
method M() returns (r: int) ensures false { r := F(); }
function G(n: nat): int { n } by method { if n > 0 { var y := K(n - 1); } return n; }
method K(n: nat) returns (r: int) { r := G(n); }
",
        &[1, 2, 4],
    ),
    (
        "a by-method body that calls its function",
        "function F(n: nat): nat { n } by method { var x := F(n); return x; }
function G(n: nat): nat { if n == 0 then 0 else 1 + G(n - 1) } by method { if n == 0 { return 0; } var x := G(n - 1); return x + 1; }
",
        &[1],
    ),
    (
        "a cycle with a lemma has no co-recursive calls",
        "codatatype S = N(h: int, t: S)
function Up(n: int): S { N(n, Up(n + 1)) }
ghost function Bad(n: int): S { L(n); N(n, Bad(n + 1)) }
lemma L(n: int) { var s := Bad(n); }
",
        &[3, 4],
    ),
    (
        "constructors",
        "class C {
  constructor () ensures false { var c := new C(); }
  constructor N(n: nat) { if n > 0 { var c := new C.N(n - 1); } }
  constructor Z(n: nat) { var c := new C.Z(n); }
}
",
        &[2, 4],
    ),
    (
        "extreme lemmas",
        "greatest predicate P(x: int) { P(x + 1) }
greatest lemma GL(x: int) ensures P(x) { GL(x + 1); }
least predicate Q(x: int) { x == 0 || Q(x - 1) }
least lemma LL(x: int) requires Q(x) ensures x >= 0 { }
greatest lemma GM(x: int) ensures P(x) { GL(x); GN(x); }
greatest lemma GN(x: int) ensures P(x) { GM(x); }
",
        &[],
    ),
    (
        "calls in lambdas",
        "function F(n: nat): int { var f := (x: nat) requires x < n => F(x); 0 }
function G(n: nat): int { var f := (x: nat) => G(x); 0 }
function W(n: nat): int { var f := (x: nat) => X(x); 0 }
function X(n: nat): int { W(n) }
",
        &[2, 3, 4],
    ),
    (
        "lemma calls in statements in expressions",
        "ghost function F(n: nat): int ensures false { forall x: int ensures false { L(n); } 1 }
lemma L(n: nat) ensures false { var y := F(n); }
ghost function W(n: nat): int ensures false { assert false by { M(n); } 1 }
lemma M(n: nat) ensures false { var y := W(n); }
ghost function V(n: nat): int { calc { 1; { O(n); } 1; } 1 }
lemma O(n: nat) ensures false { var y := V(n); }
",
        &[1, 2, 3, 4, 5, 6],
    ),
    (
        "cycles through overrides",
        "trait T { function F(n: int): int  ghost function G(): int ensures false }
class C extends T { constructor () {} function F(n: int): int { U(this, n) } ghost function G(): int ensures false { V(this) } }
function U(t: T, n: int): int { t.F(n) }
ghost function V(t: T): int ensures false { t.G() }
",
        &[2, 3, 4],
    ),
    (
        "an argument without a part of the parameter",
        r#"function A(s: seq<int>): int { A([]) }
function E(s: string): int { E("") }
function H(): int { H() }
"#,
        &[1, 2, 3],
    ),
    (
        "default values in a cycle",
        "function F(x: int := G()): int { x }
function G(): int { F() }
function S(x: int := S(3)): int { x }
ghost method M(x: int := Q()) { }
ghost function Q(): int { L(); 1 }
lemma L(x: int := Q()) { }
",
        &[1, 3, 6],
    ),
    (
        "a default value of a constructor in a cycle",
        "datatype D = C(x: int := F())
function F(): int { match C() case C(y) => y }
",
        &[1],
    ),
    (
        "default values are checked once, at the parameter",
        "function G(x: nat := 0 - 1): int { 1 }
function H(x: int := 1 / 0): int { 1 }
method P(y: int, x: int := 1 / y) { }
function R(y: int, x: int := 1 / y): int requires y != 0 { 1 }
method M() { var a := H(); var b := G(); P(0); P(1); var c := R(2); }
function B(x: int := 1 / 0): int
datatype D = D(x: nat := 0 - 1)
function U(): D { D() }
method V(x: nat := 0 - 1) { }
",
        &[1, 2, 3, 4, 6, 7, 9],
    ),
];

#[test]
fn each_call_in_a_cycle_has_a_termination_check() {
    for (name, src, expected) in TERMINATION {
        let out = run(src);
        assert_eq!(&error_lines(&out), expected, "{name}\n{out}");
    }
}

/// A program and its errors.
const CYCLES: &[(&str, &[&str])] = &[
    (
        "greatest predicate P(x: int) { P(x + 1) }
greatest lemma GL(x: int) ensures P(x) { H(x); }
lemma H(x: int) ensures P(x) { GL(x); }
",
        &[
            "(2,42): Error: a recursive call from a greatest lemma can go only to other greatest lemmas and prefix lemmas",
        ],
    ),
    (
        "greatest predicate P(x: int) { P(x + 1) }
least lemma LL(x: int) requires false { H(x); }
lemma H(x: int) requires false { LL(x); }
function F(x: int): int ensures false { H2(x); 1 }
lemma H2(x: int) ensures false { var y := F(x); }
",
        &[
            "(2,41): Error: a recursive call from a least lemma can go only to other least lemmas and prefix lemmas",
        ],
    ),
    (
        "const c: int := H()
function H(): int { c }
",
        &["(1,6): Error: const definition contains a cycle: c -> H -> c"],
    ),
    (
        "abstract module A {
  const c: int
  function H(): int { c }
}
module B refines A {
  const c: int := H()
}

",
        &["(6,8): Error: const definition contains a cycle: c -> H -> c"],
    ),
    (
        "module M {
  class K { const a: int := L.f(1) }
  class L { static function f(x: int): int { new2(x) } }
  function new2(x: int): int { var k: K? := null; if k == null then 0 else k.a }
  const z: int := y + 1
  const y: int := w
  const w: int := z
}
",
        &[
            "(5,8): Error: const definition contains a cycle: z -> y -> w -> z",
            "(2,18): Error: const definition contains a cycle: K.a -> L.f -> new2 -> K.a",
        ],
    ),
    (
        "const c: int := c
const d: int := e
const e: int := d
",
        &["(1,6): Error: recursive dependency involving constant initialization: c -> c"],
    ),
    (
        "function H(x: nat): nat decreases H(x) { 0 }
",
        &["(1,35): Error: a decreases clause is not allowed to call the enclosing function"],
    ),
    (
        "type A = x: int | f(x) witness *
predicate f(x: int) { exists a: A :: a == x }
newtype N = x: int | g(x) witness *
predicate g(x: int) { forall a: N :: a as int == x }
class K { static const c: int := K.h() static function h(): int { c } }
",
        &[
            "(1,5): Error: recursive constraint dependency involving a subset type: A -> f -> A",
            "(3,8): Error: recursive constraint dependency involving a newtype: N -> g -> N",
        ],
    ),
    (
        "module Base { type A = x: A | true }
module Bound { type S = x: int | forall y: S :: y == y }
module Local { newtype N = x: int | var a: seq<N> := []; true }
module Witness { type A = x: int | true witness (var a: seq<A> := []; 0) }
module Argument { type S<T> = x: seq<S<T>> | true }
module Conversion { type S = x: int | (x as S) == x }
module Longer {
  type S = x: int | var a: S := 0; P(a)
  predicate P(x: S) { true }
}
module Datatype {
  datatype D = Nil | Cons(D, S)
  type S = x: int | x == x
}
",
        &[
            "(1,19): Error: recursive constraint dependency involving a subset type: A -> A",
            "(2,20): Error: recursive constraint dependency involving a subset type: S -> S",
            "(3,23): Error: recursive constraint dependency involving a newtype: N -> N",
            "(4,22): Error: recursive constraint dependency involving a subset type: A -> A",
            "(5,23): Error: recursive constraint dependency involving a subset type: S -> S",
            "(6,25): Error: recursive constraint dependency involving a subset type: S -> S",
            "(8,7): Error: recursive constraint dependency involving a subset type: S -> S",
        ],
    ),
    (
        "type A = x: int | x > 0 witness W()
function W(): int { var a: A := 5; a }
",
        &["(1,5): Error: recursive constraint dependency involving a subset type: A -> W -> A"],
    ),
    (
        "function F(n: nat): int { var f := (x: nat) requires x < n => F(x); 0 }
function G(n: nat): int { var f := (x: nat) => G(x); 0 }
function Id(f: int -> int): int { 0 }
function H(n: int): int { Id(H) }
",
        &[
            "(4,29): Error: cannot use naked function in recursive setting. Possible solution: eta expansion.",
        ],
    ),
];

#[test]
fn cycles_that_are_not_allowed() {
    for (src, expected) in CYCLES {
        let out = run(src);
        for error in *expected {
            assert!(out.contains(error), "{error}\n{src}\n{out}");
        }
        assert_eq!(error_lines(&out).len(), expected.len(), "{src}\n{out}");
    }
}

/// Mutual recursion through a `requires` clause.
#[test]
fn a_requires_clause_is_part_of_a_cycle() {
    let src = "ghost function R7(n: nat): int requires R8(n) { 1 }
ghost predicate R8(n: nat) { n == 0 || (R8(n - 1) && R7(n - 1) == 1) }
ghost function Q7(n: nat): int requires Q8(n) { 1 }
ghost predicate Q8(n: nat) { n == 0 || (Q8(n) && Q7(n) == 1) }
";
    let out = run(src);
    assert_eq!(error_lines(&out), REQUIRES, "{out}");
}

const REQUIRES: &[usize] = &[1, 3, 4];

/// The pinned verifier emits the bound and strict descent as independent
/// assertions. A single call can violate either or both on different paths.
#[test]
fn recursive_call_bounds_have_their_own_clauses() {
    let source = r"method Bad(n: nat)
  decreases -n
{
  if n > 0 { Bad(n-1); }
}
";
    // Legacy keeps n's subset for -n. The refreshed resolver widens it to int.
    // Both still have to check the lower bound at the same recursive call.
    let bound = "<stdin>(4,16): Error: decreases expression must be bounded below by 0
<stdin>(2,12): Related location: this decreases clause was not satisfied
";
    assert_eq!(
        run(source),
        format!(
            "<stdin>(2,12): Error: result of operation could not be proved to satisfy subset type constraint for 'nat'
{bound}
Dafny program verifier finished with 0 verified, 2 errors
"
        )
    );
    let (exit, out) = cli(
        &["verify", "--stdin", "--no-cache", "--show-snippets:false"],
        Some(source),
    );
    assert_eq!(exit, bayleaf_core::ExitValue::VerificationError);
    assert_eq!(
        out,
        format!("{bound}\nDafny program verifier finished with 0 verified, 1 error\n")
    );

    let out = run("function F(n: int): int decreases 0, -n { if n != 0 then F(n-1) else 0 }");
    assert!(
        out.contains("decreases expression at index 1 must be bounded below by 0"),
        "{out}"
    );
    assert!(
        out.contains("decreases clause could not be proved to decrease"),
        "{out}"
    );
    assert!(out.contains("0 verified, 2 errors"), "{out}");

    for (source, at) in [
        ("method A(amount: int) { A(amount-1); }", "(1,9)"),
        ("method A(n: int) decreases (n * 2) { A(n-1); }", "(1,27)"),
    ] {
        let out = run(source);
        assert!(
            out.contains(&format!(
                "{at}: Related location: this decreases clause was not satisfied"
            )),
            "{out}"
        );
    }
}

#[test]
fn earlier_decrease_discharges_a_later_unbounded_component() {
    let out = run("method M(n: int) decreases n, -n { if n > 1 { M(n-1); } }");
    assert!(out.contains("1 verified, 0 errors"), "{out}");
    let out = run("function F(n: int): int decreases n { if n <= 0 then 0 else F(n-1) }");
    assert!(out.contains("1 verified, 0 errors"), "{out}");
}

/// Exact self-calls still require a valid invocation. Only their values denote
/// the arbitrary result when checking the well-formedness of a postcondition.
fn check_own_post(source: &str, verified: usize, failure: Option<&str>) {
    use bayleaf_core::ExitValue;
    let args = [
        "verify",
        "--stdin",
        "--no-cache",
        "--cores:1",
        "--isolate-assertions",
        "--show-snippets:false",
    ];
    let (exit, output) = cli(&args, Some(source));
    let (expected, errors) = if failure.is_some() {
        (ExitValue::VerificationError, "1 error")
    } else {
        (ExitValue::Success, "0 errors")
    };
    assert_eq!(exit, expected, "{output}");
    assert_eq!(
        output,
        format!(
            "{}\nDafny program verifier finished with {verified} verified, {errors}\n",
            failure.unwrap_or_default()
        )
    );
}

#[test]
fn own_invocation_checks_the_argument_bound_and_recursion() {
    let source = "function Plus(x: int): int
  ensures Plus(x) == x + 1
{ x + 1 }
";
    check_own_post(source, 3, None);
    check_own_post(
        &source.replace("{ x + 1 }", "{ x }"),
        2,
        Some(
            "<stdin>(3,2): Error: a postcondition could not be proved on this return path\n\
              <stdin>(2,18): Related location: this is the postcondition that could not be proved\n",
        ),
    );
}

#[test]
fn own_invocation_also_checks_the_precondition() {
    let source = "class Limit {
  ghost predicate Check(x: int)
    requires x >= 0
    ensures Check(x) ==> x > 0
  { x > 0 }
}
";
    check_own_post(source, 4, None);
    check_own_post(
        &source.replace("{ x > 0 }", "{ x >= 0 }"),
        3,
        Some(
            "<stdin>(5,6): Error: a postcondition could not be proved on this return path\n\
              <stdin>(4,27): Related location: this is the postcondition that could not be proved\n",
        ),
    );
}

#[test]
fn own_invocation_does_not_assume_a_nonzero_result() {
    let source = "function Test(x: int): int
  ensures Test(x) != 0 ==> 4 / Test(x) == 4 / Test(x)
{ 1 }
";
    check_own_post(source, 9, None);
    check_own_post(
        &source.replace("Test(x) != 0 ==> ", ""),
        6,
        Some("<stdin>(2,12): Error: possible division by zero\n"),
    );
}
