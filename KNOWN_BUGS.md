# Known bugs of upstream Dafny

`bayleaf` now tracks the latest upstream Dafny nightly pinned in [`.dafny-version`](.dafny-version) (currently `nightly-2026-12-26-97b3bc0` / `4.11.1+97b3bc0` with Boogie `3.5.8`).

The entries below were originally reproduced against Dafny `4.11.0` (with Boogie `3.5.5`). Four entries were spot-checked on `nightly-2026-12-26-97b3bc0` (`4.11.1+97b3bc0`, Boogie `3.5.8`) on 2026-12-27; the rest have not yet been re-run on nightly. bayleaf gives the same result as Dafny 4.11.0 unless an entry says otherwise.

The column "Dafny main" is for [dafny-lang/dafny](https://github.com/dafny-lang/dafny) at commit `542d4f9cc`. No entry was run with that version. "fixed" comes from a fix commit, "still there (source, not run)" from the source code, and "not run, no fix found" means that the history shows no fix.

| Bug | Kind | bayleaf | Dafny main |
| --- | --- | --- | --- |
| [Upper bound for a product of reals](#upper-bound-for-a-product-of-reals) | unsound | different: rejects | still reproduces on nightly `4.11.1+97b3bc0` (2026-12-27) |
| [Recursive call inside `seq(n, i => F(i))`](#recursive-call-inside-seqn-i--fi) | unsound | different: rejects | fixed on nightly `4.11.1+97b3bc0` (2026-12-27: 1 error) |
| [Postcondition of an iterator whose body has no assertion](#postcondition-of-an-iterator-whose-body-has-no-assertion) | unsound | same: accepts | still reproduces on nightly `4.11.1+97b3bc0` (2026-12-27) |
| [Precondition of a two-state call at a label](#precondition-of-a-two-state-call-at-a-label) | unsound | different: rejects at `assert false` | still there (source, not run) |
| [Body of a refining iterator](#body-of-a-refining-iterator) | unsound | `verify` same; `run` different: runs the program | not run, no fix found |
| [Call of a method with `requires false` and an empty result type](#call-of-a-method-with-requires-false-and-an-empty-result-type) | unsound | different: rejects | not run, no fix found |
| [Display with only `null` elements for a non-null class type](#display-with-only-null-elements-for-a-non-null-class-type) | unsound | same: accepts | still there (source, not run) |
| [`null` for a function value with a non-null parameter type](#null-for-a-function-value-with-a-non-null-parameter-type) | unsound | same: accepts | not run, no fix found |
| [`assigned(x)` for an assigned local or in-parameter](#assignedx-for-an-assigned-local-or-in-parameter) | crash | different: verifies | fixed on nightly `4.11.1+97b3bc0` (2026-12-27: 0 errors) |
| [Loop without `decreases` whose guard mixes types](#loop-without-decreases-whose-guard-mixes-types) | crash | different: verifies | not run, no fix found; an internal error probably no longer crashes (d88f65c4) |
| [Quantifier over `field`](#quantifier-over-field) | crash | different: reports a solver error | not run, no fix found; an internal error probably no longer crashes (d88f65c4) |
| [`match` statement in an iterator](#match-statement-in-an-iterator) | crash | different: accepts | still there (source, not run) |
| [Refining iterator that adds `yield ensures`](#refining-iterator-that-adds-yield-ensures) | crash | different: accepts | not run, no fix found; an internal error probably no longer crashes (d88f65c4) |
| [`break` to the label of an `if`](#break-to-the-label-of-an-if) | rejects a correct program | different: compiles and runs | not run, no fix found |
| [Index of an array target after a call](#index-of-an-array-target-after-a-call) | wrong output | same | not run, no fix found |
| [Rust: array target of a call that changes the index](#rust-array-target-of-a-call-that-changes-the-index) | wrong output | same | not run, no fix found |
| [JavaScript: bit operations above 31 bits](#javascript-bit-operations-above-31-bits) | wrong output | same | not run, no fix found |
| [Java: shift count of a wide bit-vector](#java-shift-count-of-a-wide-bit-vector) | wrong output | same | not run, no fix found |
| [JavaScript: set comprehension over all characters](#javascript-set-comprehension-over-all-characters) | wrong output | same | not run, no fix found |
| [JavaScript: print of the arguments of `Main`](#javascript-print-of-the-arguments-of-main) | wrong output | same | not run, no fix found |
| [`dafny test`: failure value of a subset type](#dafny-test-failure-value-of-a-subset-type) | wrong output | same | not run, no fix found |
| [Go: rotation of `bv64`](#go-rotation-of-bv64) | crash | different: correct result | not run, no fix found |
| [Go: slice of an array of characters](#go-slice-of-an-array-of-characters) | crash | different: correct result | not run, no fix found |
| [Go: failed `expect` in an iterator](#go-failed-expect-in-an-iterator) | wrong output | different: normal halt | not run, no fix found |
| [Go: field with the name of its datatype](#go-field-with-the-name-of-its-datatype) | rejects a correct program | different: compiles and runs | not run, no fix found |
| [JavaScript: print of a default value of a datatype with a ghost constructor](#javascript-print-of-a-default-value-of-a-datatype-with-a-ghost-constructor) | crash | different: prints `null` | not run, no fix found |
| [Java: statement after an endless loop](#java-statement-after-an-endless-loop) | rejects a correct program | different: compiles and runs | not run, no fix found |
| [Rust: addition of reals](#rust-addition-of-reals) | rejects a correct program | different: compiles and runs | not run, no fix found |
| [C#: replaced abstract type](#c-replaced-abstract-type) | rejects a correct program | different: compiles and runs | not run, no fix found |
| [`find-dead-code`: labeled `break`](#find-dead-code-labeled-break) | rejects a correct program | same: fails | not run, no fix found |
| [`find-dead-code`: end of a loop body](#find-dead-code-end-of-a-loop-body) | wrong output | same | not run, no fix found |
| [`find-dead-code` with `--loop-unroll`](#find-dead-code-with---loop-unroll) | wrong output | same | not run, no fix found |

## Upper bound for a product of reals

```dafny
method Product(a: real, b: real) returns (p: real)
  requires -2.0 <= a && -2.0 <= b
  ensures p == a * b
  ensures p <= 4.0
{
  p := a * b;
  var i := 0;
  while i < 1 { i := i + 1; }
}

method Wrong()
  ensures false
{
  var p := Product(10.0, 10.0);
}
```

`dafny verify a.dfy`

- Dafny 4.11.0: No errors. It proves `p <= 4.0`, but `Wrong` passes 10.0 and 10.0, so `p` is 100.0. `Wrong` then proves `false`. The interval analysis of Boogie takes the product of two negative lower bounds as an upper bound (`IntervalDomain.cs`, also in Boogie 3.5.8).
- Correct: The postcondition `p <= 4.0` does not hold.

## Recursive call inside `seq(n, i => F(i))`

```dafny
function F(n: nat): int
  ensures seq(n + 1, i requires 0 <= i <= n => F(i))[n] == 5
{ 3 }

lemma Wrong()
  ensures false
{
  var x := F(0);
}
```

`dafny verify a.dfy`

- Dafny 4.11.0: No errors. `F` returns 3, and both its postcondition (the result is 5) and `false` are proved.
- Correct: An error: the postcondition of `F` does not hold. (Commit 557ae981 on main repairs a related false proof through the `requires` of a lambda, not this form.)

## Postcondition of an iterator whose body has no assertion

```dafny
iterator It() yields (y: int)
  ensures false
{
}

method Main() {
  var it := new It();
  var more := it.MoveNext();
  assert more;
  print more, "\n";
}
```

`dafny run a.dfy`

- Dafny 4.11.0: No errors, and the program prints `false` after it proved `assert more`. Dafny creates no proof task for a body without assertions (`EmitImplementation`), so the `ensures` is not checked. With `assert true;` in the body, Dafny reports it.
- Correct: An error: the postcondition of the iterator does not hold.

## Precondition of a two-state call at a label

```dafny
class C { var x: int }

twostate function TS(c: C): int
  requires c.x > old(c.x)
  reads c
  ensures TS(c) > 0
{
  c.x - old(c.x)
}

method M(c: C)
  modifies c
{
  c.x := c.x + 1;
  label L:
  var z := TS@L(c);
  assert false;
}
```

`dafny verify a.dfy`

- Dafny 4.11.0: No errors, so `assert false` is proved. The precondition of `TS@L(c)` is checked with `old` as the start of the method and not as label `L`.
- Correct: An error: the precondition of `TS@L(c)` does not hold, because `c.x` did not change after `L`.

## Body of a refining iterator

```dafny
abstract module A {
  iterator I() yields (x: int)
}

module B refines A {
  iterator I ...
  {
    assert 1 == 2;
    yield 5;
  }

  method Main() {
    var it := new I();
    var more := it.MoveNext();
    if more { print it.x, "\n"; }
  }
}
```

`dafny verify a.dfy`

- Dafny 4.11.0: No errors. `dafny run a.dfy` does report the assertion. `bayleaf run` prints 5.
- Correct: An error: `assert 1 == 2` does not hold.

## Call of a method with `requires false` and an empty result type

```dafny
type Empty = x: int | false witness *

method Get() returns (r: Empty)
  requires false

method Test() {
  var a := Get();
  assert false;
}
```

`dafny verify a.dfy`

- Dafny 4.11.0: No errors, so `assert false` is proved without a proof of the precondition of `Get`.
- Correct: An error: the precondition of `Get` does not hold.

## Display with only `null` elements for a non-null class type

```dafny
class C {
  constructor () { }
}

lemma N(c: C)
  ensures c != null
{ }

method M()
  ensures false
{
  var r: seq<C> := [null];
  var c: C := r[0];
  N(c);
}
```

`dafny verify a.dfy`

- Dafny 4.11.0: No errors (only the warning that `c != null` is always true), so `false` is proved. `[g] + [null]` with `g: C` is also accepted; `[g, null]` with `g: C?` is reported. Cause: the elements of a display are checked from their own type to the element type, and `null` gets the non-null type `C` here, so no check is made. A possible fix is to give the literal `null` the type `C?` always (`PreTypeToType.cs`, `PostVisitOneExpression`: use `SansPrintablePreType` for it), so that the element check applies.
- Correct: An error: `null` is not a `C`.

## `null` for a function value with a non-null parameter type

```dafny
class C { const x: int := 5 }

function F(c: C): int { c.x }

function Ap<A, B>(f: A -> B, a: A): B { f(a) }

method Main() {
  var r := Ap(F, null);
  print r, "\n";
}
```

`dafny run -t:py a.dfy`

- Dafny 4.11.0: No errors, then the program crashes (`AttributeError` in Python, `NullReferenceException` in C#). The argument `null` is not checked against the parameter type `C` of `F`. The direct call `F(null)` is an error. No proof of `false` is known.
- Correct: An error: `null` is not a `C`.

## `assigned(x)` for an assigned local or in-parameter

```dafny
method M() {
  var x := 1;
  assert assigned(x);
}
```

`dafny verify a.dfy`

- Dafny 4.11.0: Internal error (`NullReferenceException`), then a crash.
- Correct: No errors.

## Loop without `decreases` whose guard mixes types

```dafny
method M(t: set<int>, u: set<int>) {
  var i := 0;
  while i < 3 && t < u
  {
    i := i + 1;
  }
}
```

`dafny verify a.dfy`

- Dafny 4.11.0: Boogie type errors, then a crash. The guessed measure has branches of type `int` and `set`.
- Correct: No errors.

## Quantifier over `field`

```dafny
lemma L()
  ensures forall f: field :: f == f
{ }
```

`dafny verify --referrers --type-system-refresh a.dfy`

- Dafny 4.11.0: Internal error in the Boogie type check, then a crash.
- Correct: No errors.

## `match` statement in an iterator

```dafny
iterator It(n: int) yields (x: int)
{
  match n
  case _ =>
}
```

`dafny verify a.dfy`

- Dafny 4.11.0: Internal error (`NullReferenceException`), then a crash. The pass that compiles `match` statements does not visit the body of an iterator.
- Correct: No errors.

## Refining iterator that adds `yield ensures`

```dafny
abstract module A {
  iterator I() yields (x: int) { yield 1; }
}
module B refines A {
  iterator I ... yield ensures x == 2
}
```

`dafny verify a.dfy`

- Dafny 4.11.0: Internal error in the Boogie type check, then a crash.
- Correct: No crash. The program verifies, or gets a normal error.

## `break` to the label of an `if`

```dafny
method Main() {
  var x := 1;
  label L:
  if x == 1 {
    print "in ";
    break L;
  }
  print "after\n";
}
```

`dafny run -t:cs a.dfy`

- Dafny 4.11.0: The generated code does not compile in C#, Java and Go (undefined label). JavaScript reports a syntax error and Python an uncaught exception.
- Correct: Prints `in after`.

## Index of an array target after a call

```dafny
method M() returns (i: nat, v: int)
  ensures i == 1 && v == 7
{
  i, v := 1, 7;
}

method Main() {
  var a := new int[2](_ => 0);
  var i: nat := 0;
  i, a[i] := M();
  assert a[0] == 7;
  print a[0], " ", a[1], "\n";
}
```

`dafny run -t:cs a.dfy`

- Dafny 4.11.0: Proves `a[0] == 7`, then prints `0 7` (C#, Go, JavaScript, Java, Rust). The compiled code uses the new value of `i` as the index.
- Correct: Prints `7 0`.

## Rust: array target of a call that changes the index

```dafny
class C {
  var n: nat
  constructor () ensures n == 0 { n := 0; }
}

method Get(c: C) returns (r: int)
  modifies c
  ensures c.n == 1 && r == 7
{
  c.n := 1;
  r := 7;
}

method Main() {
  var c := new C();
  var arr := new int[2](_ => 0);
  arr[c.n] := Get(c);
  assert arr[0] == 7;
  print arr[0], " ", arr[1], "\n";
}
```

`dafny run -t:rs --enforce-determinism a.dfy`

- Dafny 4.11.0: Proves `arr[0] == 7`, then prints `0 7`. The C#, Go, JavaScript and Java targets print `7 0`.
- Correct: Prints `7 0`.

## JavaScript: bit operations above 31 bits

```dafny
method Main() {
  var a: bv40 := 0xFF_FFFF_FFFF;
  var b := a & a;
  assert b == 0xFF_FFFF_FFFF;
  print b, "\n";
  var c: bv32 := 0x8000_0000;
  var d := c | c;
  assert d == 0x8000_0000;
  print d, "\n";
}
```

`dafny run -t:js a.dfy`

- Dafny 4.11.0: Prints `-1` and `-2147483648`, after it proved the values.
- Correct: Prints `1099511627775` and `2147483648`.

## Java: shift count of a wide bit-vector

```dafny
method Main() {
  var x: bv200 := 1;
  var y := x << 150;
  assert y != 0;
  print y != 0, "\n";
}
```

`dafny run -t:java a.dfy`

- Dafny 4.11.0: Proves `y != 0`, then prints `false`.
- Correct: Prints `true`.

## JavaScript: set comprehension over all characters

```dafny
method Main() {
  var s := set c: char | c as int % 0x10000 == 0xE000 && c as int < 0x20000 :: c as int;
  assert 0xE000 in s by { assert ('\U{E000}' as int) == 0xE000; }
  print 0xE000 in s, " ", |s|, "\n";
}
```

`dafny run -t:js --allow-warnings a.dfy`

- Dafny 4.11.0: Proves `0xE000 in s`, then prints `false 0`.
- Correct: Prints `true 2`.

## JavaScript: print of the arguments of `Main`

```dafny
method Main(args: seq<string>) {
  if |args| >= 2 {
    print args[1..], "\n";
    print args, "\n";
  }
}
```

`dafny run -t:js a.dfy -- y z`

- Dafny 4.11.0: Prints `['y'],['z']`, without the outer brackets of a sequence.
- Correct: The form of the other targets; C# prints `[['y'], ['z']]`.

## `dafny test`: failure value of a subset type

```dafny
datatype Outcome = Success | Failure {
  predicate IsFailure() { Failure? }
  function PropagateFailure(): Outcome requires Failure? { this }
}

type Checked = o: Outcome | true witness Success

method {:test} Plain() returns (r: Outcome) {
  r := Failure;
}

method {:test} Subset() returns (r: Checked) {
  r := Failure;
}
```

`dafny test a.dfy`

- Dafny 4.11.0: `Plain: FAILED` but `Subset: PASSED`.
- Correct: Both tests fail.

## Go: rotation of `bv64`

```dafny
method Main() {
  var x: bv64 := 1;
  print x.RotateLeft(3), " ", x.RotateRight(3), "\n";
}
```

`dafny run -t:go a.dfy`

- Dafny 4.11.0: The program halts with `integer divide by zero`.
- Correct: Prints `8 2305843009213693952`.

## Go: slice of an array of characters

```dafny
method Main() {
  var a := new char[3];
  a[0], a[1], a[2] := 'a', 'b', 'c';
  var s := a[1..];
  print s, "\n";
}
```

`dafny run -t:go a.dfy`

- Dafny 4.11.0: The program halts with `index out of range`.
- Correct: Prints `bc`.

## Go: failed `expect` in an iterator

```dafny
iterator It() yields (y: int)
{
  expect false, "stop";
  yield 1;
}

method Main() {
  var it := new It();
  var m := it.MoveNext();
}
```

`dafny run -t:go a.dfy`

- Dafny 4.11.0: A Go panic with a stack trace.
- Correct: The halt message `[Program halted]` with the position and `stop`.

## Go: field with the name of its datatype

```dafny
datatype Id = Id(Id: int)

method Main() {
  var x := Id(3);
  print x.Id, "\n";
}
```

`dafny run -t:go a.dfy`

- Dafny 4.11.0: The generated code does not compile (`Id (parameter) is not a type`).
- Correct: Prints `3`.

## JavaScript: print of a default value of a datatype with a ghost constructor

```dafny
datatype D = ghost G | N(n: int)

method Main() {
  var d: D := *;
  print d, "\n";
}
```

`dafny run -t:js a.dfy`

- Dafny 4.11.0: The program stops with a `TypeError`.
- Correct: No crash. The program prints a value.

## Java: statement after an endless loop

```dafny
method Spin()
  decreases *
{
  while true
    decreases *
  {
  }
  print "never\n";
}

method Main()
  decreases *
{
  print "ok\n";
}
```

`dafny run -t:java a.dfy`

- Dafny 4.11.0: The generated code does not compile (`unreachable statement`).
- Correct: Prints `ok`.

## Rust: addition of reals

```dafny
method Main() {
  var x: real := 1.5;
  var y := x + x;
  print y, "\n";
}
```

`dafny run -t:rs --enforce-determinism a.dfy`

- Dafny 4.11.0: Exit code 3 with no message. The generated code does not compile (`unresolved import dafny_runtime::BigRational`). Commit 86f1ee48 on main prints such errors.
- Correct: Prints `3.0`.

## C#: replaced abstract type

```dafny
replaceable module A {
  type T(==)
  method Make() returns (t: T)
}

module B replaces A {
  newtype T = int
  method Make() returns (t: T) { t := 3; }
}

method Main() {
  var t := A.Make();
  print "ok\n";
}
```

`dafny run -t:cs a.dfy`

- Dafny 4.11.0: The generated code does not compile (`BigInteger` to `A.T`).
- Correct: Prints `ok`.

## `find-dead-code`: labeled `break`

```dafny
module M {
  method {:testEntry} Test(c: bool) returns (x: int)
    ensures x == 1
  {
    label L: {
      break L;
    }
    x := 1;
  }
}
```

`dafny find-dead-code a.dfy`

- Dafny 4.11.0: `Failed at resolving or translating the inlined Dafny code`, exit code 2.
- Correct: A report of the reachable blocks, as for the same method without a label.

## `find-dead-code`: end of a loop body

```dafny
module M {
  method {:testEntry} Test(x: int) {
    var i := 0;
    while i < 2 {
      i := i + 1;
    }
    if i == 5 {
      print "dead";
    }
    print "end";
  }
}
```

`dafny find-dead-code a.dfy`

- Dafny 4.11.0: Reports the end of the loop body (line 5) as potentially unreachable.
- Correct: Only the block in `if i == 5` (line 8) is unreachable.

## `find-dead-code` with `--loop-unroll`

```dafny
module M {
  method {:testEntry} Test(x: int) {
    var i := 0;
    while i < 2 {
      i := i + 1;
    }
    if i == 5 {
      print "dead";
    }
    print "end";
  }
}
```

`dafny find-dead-code --loop-unroll 2 a.dfy`

- Dafny 4.11.0: Reports all blocks as potentially unreachable, also the initial state.
- Correct: Only the block in `if i == 5` is unreachable.
