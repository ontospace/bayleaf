# Known bugs of upstream Dafny

`KNOWN_BUGS.md` tracks **open** bugs in upstream Dafny so we can file upstream tickets. Entries are removed once they are fixed upstream.

Every entry below was tested on 2026-12-27 against the pinned upstream Dafny nightly in [`.dafny-version`](.dafny-version) (`nightly-2026-12-26-97b3bc0` / `4.11.1+97b3bc0` with Boogie `3.5.8`). Five entries fixed on nightly were removed. The `bayleaf` column records the comparison noted when each entry was added unless re-checked. C# execution checks could not be re-run locally because only .NET 8 SDK is installed (`NETSDK1045` targeting `.NET 10.0`).

| Bug | Kind | bayleaf | Dafny nightly (`4.11.1+97b3bc0`) |
| --- | --- | --- | --- |
| [Upper bound for a product of reals](#upper-bound-for-a-product-of-reals) | unsound | different: rejects | reproduces (`2 verified, 0 errors`) |
| [Postcondition of an iterator whose body has no assertion](#postcondition-of-an-iterator-whose-body-has-no-assertion) | unsound | same: accepts | reproduces (`verify` accepts `ensures false`; C# run needs .NET 10 SDK) |
| [Precondition of a two-state call at a label](#precondition-of-a-two-state-call-at-a-label) | unsound | different: rejects at `assert false` | reproduces (`2 verified, 0 errors`) |
| [Body of a refining iterator](#body-of-a-refining-iterator) | unsound | `verify` same; `run` different: runs the program | reproduces (`verify`: `2 verified, 0 errors`; `run`: fails assertion) |
| [Call of a method with `requires false` and an empty result type](#call-of-a-method-with-requires-false-and-an-empty-result-type) | unsound | different: rejects | reproduces (`1 verified, 0 errors`) |
| [Loop without `decreases` whose guard mixes types](#loop-without-decreases-whose-guard-mixes-types) | crash | different: verifies | reproduces (internal error, exit 4: Boogie type errors) |
| [Quantifier over `field`](#quantifier-over-field) | crash | different: reports a solver error | reproduces (internal error, exit 4: `Cce+UnreachableException`) |
| [`match` statement in an iterator](#match-statement-in-an-iterator) | crash | different: accepts | reproduces (internal error, exit 4: `NullReferenceException`) |
| [Refining iterator that adds `yield ensures`](#refining-iterator-that-adds-yield-ensures) | crash | different: accepts | reproduces (internal error, exit 4: `Cce+UnreachableException`) |
| [`break` to the label of an `if`](#break-to-the-label-of-an-if) | rejects a correct program | different: compiles and runs | reproduces (JS/Py/Java fail; CS emits `goto after_0;`) |
| [Index of an array target after a call](#index-of-an-array-target-after-a-call) | wrong output | same | reproduces (Go/JS/Java print `0 7`; CS run needs .NET 10 SDK) |
| [Rust: array target of a call that changes the index](#rust-array-target-of-a-call-that-changes-the-index) | wrong output | same | reproduces (`4 verified, 0 errors`, prints `0 7`) |
| [JavaScript: bit operations above 31 bits](#javascript-bit-operations-above-31-bits) | wrong output | same | reproduces (prints `-1` and `-2147483648`) |
| [Java: shift count of a wide bit-vector](#java-shift-count-of-a-wide-bit-vector) | wrong output | same | reproduces (prints `false`) |
| [JavaScript: set comprehension over all characters](#javascript-set-comprehension-over-all-characters) | wrong output | same | reproduces (prints `false 0`) |
| [JavaScript: print of the arguments of `Main`](#javascript-print-of-the-arguments-of-main) | wrong output | same | reproduces (prints `['y'],['z']`) |
| [`dafny test`: failure value of a subset type](#dafny-test-failure-value-of-a-subset-type) | wrong output | same | reproduces on `-t:py`/`-t:java` (`Plain: FAILED`, `Subset: PASSED`; CS run needs .NET 10 SDK) |
| [Go: rotation of `bv64`](#go-rotation-of-bv64) | crash | different: correct result | reproduces (halts with `integer divide by zero`) |
| [Go: failed `expect` in an iterator](#go-failed-expect-in-an-iterator) | wrong output | different: normal halt | reproduces (panics with stack trace) |
| [Go: field with the name of its datatype](#go-field-with-the-name-of-its-datatype) | rejects a correct program | different: compiles and runs | reproduces (`Id (parameter) is not a type`) |
| [JavaScript: print of a default value of a datatype with a ghost constructor](#javascript-print-of-a-default-value-of-a-datatype-with-a-ghost-constructor) | crash | different: prints `null` | reproduces (`TypeError: Cannot read properties of undefined`) |
| [Java: statement after an endless loop](#java-statement-after-an-endless-loop) | rejects a correct program | different: compiles and runs | reproduces (`error: unreachable statement`) |
| [Rust: addition of reals](#rust-addition-of-reals) | rejects a correct program | different: compiles and runs | reproduces (exit 3: `unresolved import dafny_runtime::BigRational`) |
| [C#: replaced abstract type](#c-replaced-abstract-type) | rejects a correct program | different: compiles and runs | reproduces (`translate cs` assigns `BigInteger` to `A.T`; CS build needs .NET 10 SDK) |
| [`find-dead-code`: labeled `break`](#find-dead-code-labeled-break) | rejects a correct program | same: fails | reproduces (exit 2: failed at resolving/translating inlined Dafny code) |
| [`find-dead-code`: end of a loop body](#find-dead-code-end-of-a-loop-body) | wrong output | same | reproduces (line 5 reported potentially unreachable) |
| [`find-dead-code` with `--loop-unroll`](#find-dead-code-with---loop-unroll) | wrong output | same | reproduces (`Out of 7 basic blocks, 0 are reachable.`) |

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

- Dafny 4.11.1+97b3bc0: No errors (`2 verified, 0 errors`). It proves `p <= 4.0`, but `Wrong` passes 10.0 and 10.0, so `p` is 100.0. `Wrong` then proves `false`. The interval analysis of Boogie takes the product of two negative lower bounds as an upper bound (`IntervalDomain.cs`, also in Boogie 3.5.8).
- Correct: The postcondition `p <= 4.0` does not hold.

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

- Dafny 4.11.1+97b3bc0: Verifier reports `2 verified, 0 errors` (does not check `ensures false`). Dafny creates no proof task for a body without assertions (`EmitImplementation`). C# execution was not re-run locally because the .NET 10 SDK is not installed (`NETSDK1045`).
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

- Dafny 4.11.1+97b3bc0: No errors (`2 verified, 0 errors`), so `assert false` is proved. The precondition of `TS@L(c)` is checked with `old` as the start of the method and not as label `L`.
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

- Dafny 4.11.1+97b3bc0: `dafny verify` reports `2 verified, 0 errors`. `dafny run` reports the assertion failure at line 8 (`assert 1 == 2`, exit 4). `bayleaf run` prints 5.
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

- Dafny 4.11.1+97b3bc0: No errors (`1 verified, 0 errors`), so `assert false` is proved without a proof of the precondition of `Get`.
- Correct: An error: the precondition of `Get` does not hold.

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

- Dafny 4.11.1+97b3bc0: Internal error (exit 4): `Encountered internal compilation exception: Boogie program had 5 type errors` (branches of if-then-else have incompatible types `int` and `Set`, plus invalid argument types for `<`).
- Correct: No errors.

## Quantifier over `field`

```dafny
lemma L()
  ensures forall f: field :: f == f
{ }
```

`dafny verify --referrers --type-system-refresh a.dfy`

- Dafny 4.11.1+97b3bc0: Internal error (exit 4): `Encountered internal compilation exception: Exception of type 'Cce+UnreachableException' was thrown` in `BoogieGenerator.TrType`.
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

- Dafny 4.11.1+97b3bc0: Internal error (exit 4): `Encountered internal compilation exception: Object reference not set to an instance of an object` in `BoogieGenerator.TrStmt`.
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

- Dafny 4.11.1+97b3bc0: Internal error (exit 4): `Encountered internal compilation exception: Exception of type 'Cce+UnreachableException' was thrown` in `IdentifierExpr.Typecheck`.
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

- Dafny 4.11.1+97b3bc0: Verification passes (`0 verified, 0 errors`), then generated code fails on JavaScript (`SyntaxError: Undefined label 'L0'`), Python (runtime traceback after printing `in `), and Java (`error: undefined label: goto_0`). `dafny translate cs` emits `goto after_0;` (C# build was not re-run locally because the .NET 10 SDK is not installed).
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

- Dafny 4.11.1+97b3bc0: Proves `a[0] == 7` (`2 verified, 0 errors`), then prints `0 7` on Go, JavaScript, and Java. The compiled code uses the new value of `i` as the index. C# execution was not re-run locally because the .NET 10 SDK is not installed (`NETSDK1045`).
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

- Dafny 4.11.1+97b3bc0: Proves `arr[0] == 7` (`4 verified, 0 errors`), then prints `0 7`.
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

- Dafny 4.11.1+97b3bc0: Verifies (`1 verified, 0 errors`), then prints `-1` and `-2147483648`.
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

- Dafny 4.11.1+97b3bc0: Proves `y != 0` (`1 verified, 0 errors`), then prints `false`.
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

- Dafny 4.11.1+97b3bc0: Proves `0xE000 in s` (`1 verified, 0 errors`), then prints `false 0`.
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

- Dafny 4.11.1+97b3bc0: Verifies (`1 verified, 0 errors`), then prints `['y'],['z']`, without the outer brackets of a sequence.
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

- Dafny 4.11.1+97b3bc0: With `-t:py` and `-t:java`, `Plain: FAILED` but `Subset: PASSED` (exit 3). C# execution (`dafny test a.dfy`) was not re-run locally because the .NET 10 SDK is not installed (`NETSDK1045`).
- Correct: Both tests fail.

## Go: rotation of `bv64`

```dafny
method Main() {
  var x: bv64 := 1;
  print x.RotateLeft(3), " ", x.RotateRight(3), "\n";
}
```

`dafny run -t:go a.dfy`

- Dafny 4.11.1+97b3bc0: Verifies (`1 verified, 0 errors`), then halts with `[Program halted] runtime error: integer divide by zero` (exit 3).
- Correct: Prints `8 2305843009213693952`.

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

- Dafny 4.11.1+97b3bc0: Verifies (`3 verified, 0 errors`), then panics with `panic: a.dfy(3,2): stop` and a stack trace (exit 3).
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

- Dafny 4.11.1+97b3bc0: Generated Go code does not compile (`a-go/src/a.go:83:9: Id (parameter) is not a type`, exit 3).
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

- Dafny 4.11.1+97b3bc0: Verifies (`1 verified, 0 errors`), then throws `TypeError: Cannot read properties of undefined (reading '_tname')` (exit 3).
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

- Dafny 4.11.1+97b3bc0: Generated Java code does not compile (`error: unreachable statement`, exit 3).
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

- Dafny 4.11.1+97b3bc0: Exit code 3. The generated Rust code does not compile (`error[E0432]: unresolved import dafny_runtime::BigRational`).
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

- Dafny 4.11.1+97b3bc0: `dafny translate cs` still emits `public static BigInteger Make()` and assigns its result to `A.T _out0`. `dotnet build` was not re-run locally because the .NET 10 SDK is not installed (`NETSDK1045`).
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

- Dafny 4.11.1+97b3bc0: Exit code 2: `*** Error: Failed at resolving or translating the inlined Dafny code.`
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

- Dafny 4.11.1+97b3bc0: Reports `a.dfy(5,16)` (end of loop body) as potentially unreachable alongside `a.dfy(8,18)` (`Out of 7 basic blocks, 5 are reachable.`).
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

- Dafny 4.11.1+97b3bc0: Reports all 7 basic blocks (including `initialstate`) as potentially unreachable (`Out of 7 basic blocks, 0 are reachable.`).
- Correct: Only the block in `if i == 5` is unreachable.
