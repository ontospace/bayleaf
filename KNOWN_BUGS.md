# Known bugs of upstream Dafny

`KNOWN_BUGS.md` tracks **open** bugs in upstream Dafny so we can file upstream tickets. The empty-iterator example remains as a regression control for the current pin.

The [current pin](.dafny-version) is `nightly-2026-12-28-60a6cc8`. The January 2027 entries use that pin. Earlier entries were tested on 2026-12-27 against the previous Dafny nightly (`nightly-2026-12-26-97b3bc0` / `4.11.1+97b3bc0` with Boogie `3.5.8`) and audited against `dafny-lang/dafny` `origin/master` (`2f03ebe9`) and existing upstream issues, except the December entries marked `4.11.1+60a6cc8`, which were added and verified on 2026-12-31 against `nightly-2026-12-28-60a6cc8` (`4.11.1+60a6cc87c54eda7cdecd982ab7fb5ca1f8f7107e`). Six entries fixed upstream were removed (five fixed on nightly, plus `match` statement in an iterator fixed on `origin/master` by [#6886](https://github.com/dafny-lang/dafny/pull/6886) / [#6871](https://github.com/dafny-lang/dafny/issues/6871)). The `bayleaf` column records the comparison noted when each entry was added unless re-checked. C# execution checks could not be re-run locally because only .NET 8 SDK is installed (`NETSDK1045` targeting `.NET 10.0`), so the five C# entries were verified from `dafny translate cs` output and `origin/master` source.

| Bug | Kind | bayleaf | Dafny nightly (see pin above) | Upstream issue |
| --- | --- | --- | --- | --- |
| [Binding guard over an empty subtype](#binding-guard-over-an-empty-subtype) | unsound | rejects the reachable assertion | `4.11.1+60a6cc8` verifies both assertions | not filed |
| [Binding guard over a type parameter](#binding-guard-over-a-type-parameter) | unsound | rejects the assertion in the generic lemma | `4.11.1+60a6cc8` verifies a contradiction | not filed |
| [Read frame outside a function's domain](#read-frame-outside-a-functions-domain) | unsound | rejects the reachable `assert false` | `4.11.1+60a6cc8` verifies it | not filed |
| [Timeout on a floating-point maximum with arithmetic solver 6](#timeout-on-a-floating-point-maximum-with-arithmetic-solver-6) | timeout | proves the bound | `4.11.1+60a6cc8` times out | not filed |
| [An invalid candidate model for a real to fp32 cast](#an-invalid-candidate-model-for-a-real-to-fp32-cast) | incomplete solver model | does not report the invalid assignment as a witness | `4.11.1+60a6cc8` | not filed |
| [False proofs with wide integer constants](#false-proofs-with-wide-integer-constants) | unsound | rejects all 54 false assertions | 15 false assertions accepted in a batched run (`4.11.1+60a6cc8`) | unfiled, solver-sensitive |
| [Upper bound for a product of reals](#upper-bound-for-a-product-of-reals) | unsound | different: rejects | reproduces (`2 verified, 0 errors`) | not filed (verified valid) |
| [Postcondition of an iterator whose body has no assertion](#postcondition-of-an-iterator-whose-body-has-no-assertion) | historical false proof | rejects | `4.11.1+60a6cc8` rejects | [#6888](https://github.com/dafny-lang/dafny/issues/6888) |
| [Precondition of a two-state call at a label](#precondition-of-a-two-state-call-at-a-label) | unsound | different: rejects at precondition | reproduces (`2 verified, 0 errors`) | not filed (verified valid) |
| [Body of a refining iterator](#body-of-a-refining-iterator) | unsound | `verify` and `run` reject | `4.11.1+60a6cc8` accepts in `verify`, rejects in `run` | not filed (verified valid) |
| [Call of a method with `requires false` and an empty result type](#call-of-a-method-with-requires-false-and-an-empty-result-type) | unsound | different: rejects | reproduces (`1 verified, 0 errors`) | not filed (verified valid) |
| [Map subtraction with inferred operands](#map-subtraction-with-inferred-operands) | crash | reports a type error at the right operand (exit 2) | invalid Boogie call to `Map#Subtract` on `4.11.1+60a6cc8` (exit 4) | not filed |
| [Loop without `decreases` whose guard mixes types](#loop-without-decreases-whose-guard-mixes-types) | crash | different: verifies | reproduces (internal error, exit 4: Boogie type errors) | not filed (verified valid) |
| [Quantifier over `field`](#quantifier-over-field) | crash | different: reports a solver error | reproduces (internal error, exit 4: `Cce+UnreachableException`) | not filed (verified valid) |
| [Refining iterator that adds `yield ensures`](#refining-iterator-that-adds-yield-ensures) | crash | rejects the invalid clause | `4.11.1+60a6cc8` crashes on both controls | not filed (verified valid) |
| [`new int()` in a method body](#new-int-in-a-method-body) | crash | different: reports resolution error (exit 2) | reproduces on `4.11.1+60a6cc8` (exit 1: `System.NullReferenceException` in `PreTypeResolver.ResolveTypeRhs`) | not filed |
| [`forall` statement with `ensures` inside an iterator](#forall-statement-with-ensures-inside-an-iterator) | crash | different: verifies (`2 verified, 0 errors`, exit 0) | reproduces on `4.11.1+60a6cc8` (internal error, exit 4: `Object reference not set` in `BoogieGenerator.TrForallProof`) | not filed |
| [Lemma induction hypothesis trigger over bare parameter](#lemma-induction-hypothesis-trigger-over-bare-parameter) | crash | different: verifies (`14 verified, 0 errors` on corpus file, exit 0) | reproduces on `4.11.1+60a6cc8` (internal error, exit 4: Boogie resolution error `a matching pattern must be more than just a variable by itself`) | not filed |
| [`break` to the label of an `if`](#break-to-the-label-of-an-if) | rejects a correct program | different: compiles and runs | reproduces (JS/Py/Java fail; CS emits `goto after_0;`) | not filed (verified valid) |
| [Index of an array target after a call](#index-of-an-array-target-after-a-call) | wrong output | same | reproduces (Go/JS/Java print `0 7`; CS run needs .NET 10 SDK) | not filed (verified valid) |
| [Rust: array target of a call that changes the index](#rust-array-target-of-a-call-that-changes-the-index) | wrong output | same | reproduces (`4 verified, 0 errors`, prints `0 7`) | not filed (verified valid) |
| [JavaScript: bit operations above 31 bits](#javascript-bit-operations-above-31-bits) | wrong output | same | reproduces (prints `-1` and `-2147483648`) | [#6584](https://github.com/dafny-lang/dafny/issues/6584) |
| [Java: shift count of a wide bit-vector](#java-shift-count-of-a-wide-bit-vector) | wrong output | same | reproduces (prints `false`) | [#6589](https://github.com/dafny-lang/dafny/issues/6589) |
| [JavaScript: set comprehension over all characters](#javascript-set-comprehension-over-all-characters) | wrong output | same | reproduces (prints `false 0`) | [#6598](https://github.com/dafny-lang/dafny/issues/6598) |
| [JavaScript: print of the arguments of `Main`](#javascript-print-of-the-arguments-of-main) | wrong output | same | reproduces (prints `['y'],['z']`) | not filed (verified valid) |
| [`dafny test`: failure value of a subset type](#dafny-test-failure-value-of-a-subset-type) | wrong output | same | reproduces on `-t:py`/`-t:java` (`Plain: FAILED`, `Subset: PASSED`; CS run needs .NET 10 SDK) | not filed (verified valid) |
| [Go: rotation of `bv64`](#go-rotation-of-bv64) | crash | different: correct result | reproduces (halts with `integer divide by zero`) | [#6614](https://github.com/dafny-lang/dafny/issues/6614) |
| [Go: failed `expect` in an iterator](#go-failed-expect-in-an-iterator) | wrong output | different: normal halt | reproduces (panics with stack trace) | not filed (verified valid) |
| [Go: field with the name of its datatype](#go-field-with-the-name-of-its-datatype) | rejects a correct program | different: compiles and runs | reproduces (`Id (parameter) is not a type`) | [#6562](https://github.com/dafny-lang/dafny/issues/6562) |
| [JavaScript: print of a default value of a datatype with a ghost constructor](#javascript-print-of-a-default-value-of-a-datatype-with-a-ghost-constructor) | crash | different: prints `null` | reproduces (`TypeError: Cannot read properties of undefined`) | not filed (verified valid) |
| [Java: statement after an endless loop](#java-statement-after-an-endless-loop) | rejects a correct program | different: compiles and runs | reproduces (`error: unreachable statement`) | [#540](https://github.com/dafny-lang/dafny/issues/540) |
| [Rust: addition of reals](#rust-addition-of-reals) | rejects a correct program | different: compiles and runs | reproduces (exit 3: `unresolved import dafny_runtime::BigRational`) | [#6626](https://github.com/dafny-lang/dafny/issues/6626) |
| [C#: replaced abstract type](#c-replaced-abstract-type) | rejects a correct program | different: compiles and runs | reproduces (`translate cs` assigns `BigInteger` to `A.T`; CS build needs .NET 10 SDK) | not filed (verified valid) |
| [`find-dead-code`: labeled `break`](#find-dead-code-labeled-break) | rejects a correct program | same: fails | reproduces (exit 2: failed at resolving/translating inlined Dafny code) | not filed (verified valid) |
| [`find-dead-code`: end of a loop body](#find-dead-code-end-of-a-loop-body) | wrong output | same | reproduces (line 5 reported potentially unreachable) | not filed (verified valid) |
| [`find-dead-code` with `--loop-unroll`](#find-dead-code-with---loop-unroll) | wrong output | same | reproduces (`Out of 7 basic blocks, 0 are reachable.`) | not filed (verified valid) |

## Read frame outside a function's domain

**Observed 2027-01-02** with `nightly-2026-12-28-60a6cc8`. In the
[small reproducer](crates/bayleaf-driver/tests/fixtures/read_frame_domain.dfy),
`Main` calls `Test(false)` and reaches `if !b { assert false; }`.
The preceding assertion checks a read only when `f.requires(r,b)` holds.
That implication holds for both values of `b`.

```sh
src=crates/bayleaf-driver/tests/fixtures/read_frame_domain.dfy
.dafny-bin/dafny/dafny verify --cores:1 --show-snippets:false "$src"
bayleaf verify --no-cache --cores:1 --show-snippets:false "$src"
.dafny-bin/dafny/dafny verify --cores:1 --show-snippets:false --isolate-assertions "$src"
bayleaf verify --no-cache --cores:1 --show-snippets:false --isolate-assertions "$src"
```

The pin exits 0 with `4 verified, 0 errors`. Bayleaf exits 4 at (12,10)
with `3 verified, 1 error`. With isolation both report that location,
`9 verified, 1 error`, exit 4. Replace `assert false` with `assert q != r`
and both succeed. The objects come from two different allocations. The
pin also accepts `assert q == r` in the same branch without isolation.

The pin's solver input defines the read set for the handle even when
`b` is false. In that case it equates the set with `{r.x}`. Assigning
`r.x := q` changes this set from `{r}` to `{q}` without changing `q`.
This conflicts with the frame stability axiom. Bayleaf guards the
definition by the precondition and still checks the read at every call.

The same unguarded definition occurs in the pinned LitTest
`HigherOrderIntrinsicSpecification/ReadPreconditionBypass4.dfy`.
In the ordinary run the pin reports assertions at (30,2), (44,2)
and (45,2). With `--isolate-assertions` both report (31,2) as well,
with `12 verified, 4 errors`. Bayleaf reports all four in the ordinary
run, with `2 verified, 4 errors`. The compatibility harness compares
the [full corrected output](tools/compat-harness/oracles/read4.corrected),
empty stderr and exit 4 only if both the input and the upstream
`.expect` match their pinned bytes. A file name alone selects nothing.

## False proofs with wide integer constants

**Observed 2027-01-01** with the pinned nightly `nightly-2026-12-28-60a6cc8` and Boogie 3.5.8. This is a wrong verdict in the upstream verification pipeline. We have not isolated which component is responsible.

Run the [unmodified batch](crates/bayleaf-driver/tests/fixtures/wide_arithmetic.dfy) from the repository root. Preserve the order of the obligations. The solver result depends on batching.

```sh
.dafny-bin/dafny/dafny verify --allow-warnings crates/bayleaf-driver/tests/fixtures/wide_arithmetic.dfy
bayleaf verify --no-cache --allow-warnings crates/bayleaf-driver/tests/fixtures/wide_arithmetic.dfy
```

The batch has 12 valid helper obligations and 54 deliberately false assertions. Each test replaces the correct answer with zero, or with one when the correct answer is zero. Finite numbers are in units of `2^-1074`. For example, `Check2Add` on line 79 adds `-7 × 2^1073` and `2 × 2^1074`. The sum is exactly `-3 × 2^1073`, which needs no rounding. Its assertion that the sum is zero is false. The pinned verifier returned `27 verified, 39 errors` and did not report this line. An isolated run can give a different verdict. A timeout alone does not establish this bug.

Bayleaf also accepted incorrect assertions with the old arithmetic solver. As of 0.10.3, queries with very wide numerals select Z3 arithmetic solver 6 in both private and shared sessions. The same batch returned `12 verified, 54 errors`, including line 79. The assertions and preconditions are unchanged. Recheck this case when updating Dafny or Z3.

On 2027-01-02 we repeated the check with an explicit request for arithmetic solver 2.

```sh
.dafny-bin/dafny/dafny verify --allow-warnings --solver-option=O:smt.arith.solver=2 crates/bayleaf-driver/tests/fixtures/wide_arithmetic.dfy
bayleaf verify --no-cache --solver-log=wide.smt2 --allow-warnings --solver-option=O:smt.arith.solver=2 crates/bayleaf-driver/tests/fixtures/wide_arithmetic.dfy
```

The pinned nightly `4.11.1+60a6cc8` reported `28 verified, 37 errors, 1 time out` (exit 4). The timeout was in `SpRoundedRatio` at `(39,9)`. It omitted the false `Check2Add` assertion at `(79,20)`. Bayleaf reported `12 verified, 54 errors` (exit 4), including that assertion. The SMT log shows that Bayleaf overrides even an explicit request for solver 2 on the affected queries. This preserves the check against false proofs.

### Two additions with opposite claims

This smaller reproduction keeps the relevant helper definitions and the two additions from the batch. The first is a control with `1 + 2 = 3`. The second has `-3.5 + 2 = -1.5`. The false version claims both results are zero. The correct version gives the exact answers in units of `2^-1074`. Run the following from the repository root.

```sh
work=$(mktemp -d)
python3 - "$work" <<'PYTHON'
import sys
from pathlib import Path
rows = Path("crates/bayleaf-driver/tests/fixtures/wide_arithmetic.dfy").read_text().splitlines()
for mode in ("default", "2", "6"):
    body = rows[:14] + rows[22:38]
    if mode != "default":
        body[0] = f"module {{:z3ArithmeticSolver {mode}}} NativeFloat {{"
    for label, answers in (("false", (0, 0)), ("true", (3 << 1074, -3 << 1073))):
        checks = [rows[i].replace("== 0;", f"== {n};") for i, n in zip((74, 78), answers)]
        Path(sys.argv[1], f"wide-add-{label}-{mode}.dfy").write_text("\n".join(body + checks + ["}"]) + "\n")
PYTHON
for input in "$work"/wide-add-*.dfy; do
  echo "$input"
  .dafny-bin/dafny/dafny verify --allow-warnings --cores=1 "$input"
  bayleaf verify --no-cache --allow-warnings --cores=1 "$input"
done
```

The January 2 check used the pinned `4.11.1+60a6cc8`. Counts include four helper obligations. The first number is verified and the second is errors.

| Verifier and module arithmetic setting | Correct results | Both results zero |
| --- | --- | --- |
| Dafny default or 2 | 6, 0 (exit 0) | 5, 1 (exit 4) |
| Dafny 6 | 5, 1 (exit 4) | 4, 2 (exit 4) |
| Bayleaf default, 2 or 6 | 6, 0 (exit 0) | 4, 2 (exit 4) |

With default or 2, Dafny accepts both incompatible results for the second addition at `(32,20)`. Its one error in the false version is at `(31,20)`. With solver 6, Dafny rejects both wrong answers but cannot prove the second correct answer. Executing the original functions through the pinned Python backend produced both correct values.

Bayleaf can now unfold a closed integer call with a wide literal argument and a transparent, directly recursive definition. It checks the actual arguments, the preconditions of every call, and strict descent of a nonnegative integer measure. It reduces only the operand. The solver checks the original comparison and all well-formedness obligations. Hidden or fuel-controlled definitions, unsupported operations and reductions that run out of compiler resources retain the ordinary verification path.

The [driver regression](crates/bayleaf-driver/tests/ground_integer.rs) constructs the 54 correct results with native binary64 arithmetic and checks the unchanged 54 mutants. Run `cargo test --release -p bayleaf-driver --test ground_integer`. All 54 correct assertions and 12 helper obligations verify. Each mutant fails at its own assertion. On the correct batch the pinned nightly with module solver 6 left the same 17 calls unresolved as Bayleaf before reduction. Their spacing computations take 969 to 2,045 recursive steps. This incompleteness is separate from the wrong verdicts above.

Bayleaf selects solver 6 for arithmetic with a run of at least 128 decimal digits in a numeral in the retained declarations or local terms of a verification condition. This margin covers products that can exceed the range of finite binary64 values. An independent floating-point safety rule also uses solver 6. A numeric identifier suffix does not trigger the choice. Conditions that need the switch cannot share a batch or a solver preamble with ordinary conditions. The control tests in `bayleaf-vc` inspect both session types. The driver checks that adding an unrelated wide assertion preserves the pinned diagnostics for `ScaleAt` and `Chroma`.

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

- Dafny 4.11.1+97b3bc0: No errors (`2 verified, 0 errors`). It proves `p <= 4.0`, but `Wrong` passes 10.0 and 10.0, so `p` is 100.0. `Wrong` then proves `false`. The interval analysis of Boogie takes the product of two negative lower bounds as an upper bound (`Source/AbstractInterpretation/IntervalDomain.cs:1297-1300` in Boogie 3.5.8 sets `Hi = isReal ? lo0 * lo1 : lo0 * lo1 + 1` when `lo0 < 0 && lo1 < 0`). Not filed as a separate issue; [#488](https://github.com/dafny-lang/dafny/issues/488) tracks a different non-negative integer multiplication bug in `IntervalDomain.cs`.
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

**Rechecked 2027-01-01** with `nightly-2026-12-28-60a6cc8` (`4.11.1+60a6cc8`). Save the example as `a.dfy` and run these commands separately.

```sh
.dafny-bin/dafny/dafny verify a.dfy
bayleaf verify --no-cache a.dfy
.dafny-bin/dafny/dafny run --target:py a.dfy
bayleaf run --no-cache --target:py a.dfy
```

The earlier nightly `4.11.1+97b3bc0` accepted the postcondition ([#6888](https://github.com/dafny-lang/dafny/issues/6888)). Both commands now reject it in both tools at `(3,0)`, with the related clause at `(2,10)`, exit 4 and `2 verified, 1 error`. An empty body reaches its end immediately. Its first `MoveNext` returns `false`, so the iterator must establish its exit postcondition.

For a valid control, replace `ensures false` with `yield ensures false` followed by `ensures |ys| == 0`, and change `assert more;` to `assert !more;`. Both tools report `3 verified, 0 errors` and print `false` in the Python run. Keeping `assert more;` instead makes the caller fail. No differential exception applies.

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

- Dafny 4.11.1+97b3bc0: No errors (`2 verified, 0 errors`), so `assert false` is proved. In `BoogieGenerator.ExpressionWellformed.cs:827-830` on `origin/master`, the precondition of `TS@L(c)` is translated with `etran` without attaching `e.AtLabel` to `old(...)`, so `old` denotes the start of the method instead of label `L`. (Distinct from [#6884](https://github.com/dafny-lang/dafny/pull/6884), which fixes losing the method's old state when copying `etran` for another heap.)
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

**Rechecked 2027-01-01** with `nightly-2026-12-28-60a6cc8` (`4.11.1+60a6cc8`). Save this example as `a.dfy`.

```sh
.dafny-bin/dafny/dafny verify --log-format 'text;LogFileName=dafny.txt' a.dfy
bayleaf verify --no-cache --log-format 'text;LogFileName=bayleaf.txt' a.dfy
.dafny-bin/dafny/dafny run --target:py a.dfy
bayleaf run --no-cache --target:py a.dfy
```

The pinned `verify` exits 0 with `2 verified, 0 errors`. Its log contains only `A.I.Valid` and `B.Main`. Calling `MoveNext` reaches `assert 1 == 2` before the first yield. The same Dafny binary rejects the same file with `run`. Bayleaf rejects it with both commands at `(8,4)`, exit 4 and `2 verified, 1 error`.

Change `1 == 2` to `1 == 1`. Both verifiers report `2 verified, 0 errors`, or `5 verified, 0 errors` with `--isolate-assertions`. Both Python runs report `3 verified, 0 errors` and print `5`.

Bayleaf verifies the refining iterator's generated `Valid` check, its specification and the new body. The first body must also establish inherited exit and yield postconditions, as in [#6787](https://github.com/dafny-lang/dafny/issues/6787). Additional proof tasks appear in the log. The CLI counts successes using the source tasks of the corresponding Dafny command. Failures in any task are errors. The [driver regressions](crates/bayleaf-driver/tests/iterator_obligations.rs) check both outcomes, including the logged successful proof. These inline cases do not require an exception in the differential fixture lists.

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

## Map subtraction with inferred operands

**Observed 2027-01-01** with `nightly-2026-12-28-60a6cc8`. Run the two examples separately in [the fixture directory](crates/bayleaf-driver/tests/fixtures/unary/).

In [`map-open.dfy`](crates/bayleaf-driver/tests/fixtures/unary/map-open.dfy) the right operand has a declared map type.

```dafny
method Remove(m: map<int, bool>) {
  var left;
  var rest := left - m;
}
```

In [`map-late.dfy`](crates/bayleaf-driver/tests/fixtures/unary/map-late.dfy) the assignment after the subtraction determines the right operand's type.

```dafny
method Remove(m: map<int, bool>) {
  var left, right;
  var rest := left - right;
  right := m;
}
```

```sh
for file in map-open.dfy map-late.dfy; do
  dafny verify --use-basename-for-filename --bprint "$file.dafny.bpl" "$file"
  bayleaf verify --no-cache --use-basename-for-filename "$file"
done
```

Dafny exits with code 4 for each file. Both runs give the following output, with the stack trace and source excerpt omitted.

```text
Encountered internal compilation exception: Boogie program had 1 type errors:
Microsoft.Dafny.SourceOrigin: invalid type for argument 1 in application of Map#Subtract: Map (expected: Set)
Dafny program verifier finished with 0 verified, 0 errors
```

Bayleaf exits with code 2 for each file. Inference and the final operator check each reject the same operand. The first diagnostic from each run appears below. The tests compare the complete logs for [the declared operand](crates/bayleaf-driver/tests/fixtures/unary/map-open.expect) and [the inferred operand](crates/bayleaf-driver/tests/fixtures/unary/map-late.expect).

```text
map-open.dfy(3,21): Error: map subtraction expects right-hand operand to have type set<int> (instead got map<int, bool>)
map-late.dfy(3,21): Error: map subtraction expects right-hand operand to have type set<int> (instead got map<int, bool>)
```

The emitted Boogie calls are `Map#Subtract(left#0, m#0)` and `Map#Subtract(left#0, right#0)`. Both pass a map where the function requires a finite set of keys. The source also reads uninitialized locals. The verifier must reject the invalid operand before it sends a malformed program to Boogie. In [the control](crates/bayleaf-driver/tests/fixtures/unary/map-initialized.dfy) a map and a set initialize the locals before subtraction. Both verifiers prove the resulting domain assertion with `1 verified, 0 errors`.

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

## Refining iterator that adds `yield ensures`

```dafny
abstract module A {
  iterator I() yields (x: int) { yield 1; }
}
module B refines A {
  iterator I ... yield ensures x == 2
}
```

**Rechecked 2027-01-01** with `nightly-2026-12-28-60a6cc8` (`4.11.1+60a6cc8`).

```sh
.dafny-bin/dafny/dafny verify a.dfy
bayleaf verify --no-cache a.dfy
```

The pinned verifier crashes in `IdentifierExpr.Typecheck` with `Cce+UnreachableException`, exit 4. The inherited body yields 1. Bayleaf reports a failed yield postcondition at `(2,33)`, related to `(5,33)` in the new clause, with `2 verified, 1 error` and exit 4. Replacing `x == 2` with `x == 1` still crashes upstream. Bayleaf then reports `2 verified, 0 errors` and exits 0.

## `new int()` in a method body

```dafny
method N() { var n := new int(); }
```

`dafny verify --allow-warnings a.dfy`

- Dafny 4.11.1+60a6cc8: Exit code 1: `Unhandled exception: System.NullReferenceException: Object reference not set to an instance of an object.` in `Microsoft.Dafny.PreTypeResolver.ResolveTypeRhs`. (On the full `iterators/new_members.dfy` fixture, Dafny reports `Unhandled exception: Encountered internal compilation exception: Object reference not set to an instance of an object.` with the same stack trace.)
- `bayleaf`: Reports `Error: new can be applied only to class types (got int)` (exit 2).
- Correct: No crash. Reports a normal resolution/type error saying `new` can only be applied to class types.

## `forall` statement with `ensures` inside an iterator

```dafny
iterator I() { forall z: int ensures z == z {} }
```

`dafny verify --allow-warnings a.dfy`

- Dafny 4.11.1+60a6cc8: Internal error (exit 4): `Encountered internal compilation exception: Object reference not set to an instance of an object.` / `Error: Internal error occurred during verification: Object reference not set to an instance of an object.` in `Microsoft.Dafny.BoogieGenerator.TrForallProof` (called from `AddIteratorImpl`).
- `bayleaf`: Verifies cleanly (`Dafny program verifier finished with 2 verified, 0 errors`, exit 0).
- Correct: No crash. Verifies cleanly.

## Lemma induction hypothesis trigger over bare parameter

```dafny
function F(s: string): int {
  if s == "" then 0 else s[|s|-1] as int + F(s[..|s|-1])
}
lemma L(a: string, b: string, x: int, y: int)
  requires x != y && y == F(b) && x == F(a)
  ensures a[..] != b[..]
{}
```

`dafny verify --allow-warnings a.dfy`

- Dafny 4.11.1+60a6cc8: Internal error (exit 4): `Encountered internal compilation exception: Boogie program had 4 resolution errors: a matching pattern must be more than just a variable by itself: $ih#b0#0 / $ih#a0#0`. Reproduced from `DafnyBench` ground-truth file `Dafny-Practice_tmp_tmphnmt4ovh_Pattern Matching.dfy`.
- `bayleaf`: Verifies cleanly (`Dafny program verifier finished with 14 verified, 0 errors`, exit 0) on the corpus file.
- Correct: No crash. Generates valid Boogie triggers (or omits the bare-variable pattern).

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

- Dafny 4.11.1+97b3bc0: Verification passes (`0 verified, 0 errors`), then generated code fails on JavaScript (`SyntaxError: Undefined label 'L0'`), Python (runtime traceback after printing `in `), and Java (`error: undefined label: goto_0`). `dafny translate cs` emits `goto after_0;` with no `after_0:` label (`CsharpCodeGenerator.cs:2048` on `origin/master`; C# build was not re-run locally because the .NET 10 SDK is not installed).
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

- Dafny 4.11.1+97b3bc0: Proves `a[0] == 7` (`2 verified, 0 errors`), then prints `0 7` on Go, JavaScript, and Java. `dafny translate cs` emits `__default.M(out _out0, out _out1); _2_i = _out0; (_0_a)[(int)((_2_i))] = _out1;`, updating `i` before indexing `a`. C# execution was not re-run locally because the .NET 10 SDK is not installed (`NETSDK1045`).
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

- Dafny 4.11.1+97b3bc0: Verifies (`1 verified, 0 errors`), then prints `-1` and `-2147483648`. Tracked upstream in [#6584](https://github.com/dafny-lang/dafny/issues/6584) (see also [#6647](https://github.com/dafny-lang/dafny/issues/6647) for `bv32`).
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

- Dafny 4.11.1+97b3bc0: Proves `y != 0` (`1 verified, 0 errors`), then prints `false`. Tracked upstream in [#6589](https://github.com/dafny-lang/dafny/issues/6589).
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

- Dafny 4.11.1+97b3bc0: Proves `0xE000 in s` (`1 verified, 0 errors`), then prints `false 0` (`Source/DafnyRuntime/DafnyRuntimeJs/DafnyRuntime.js:1077` on `origin/master` loops from `0xE0000` instead of `0xE000`). Tracked upstream in [#6598](https://github.com/dafny-lang/dafny/issues/6598).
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

- Dafny 4.11.1+97b3bc0: With `-t:py` and `-t:java`, `Plain: FAILED` but `Subset: PASSED` (exit 3). `dafny translate cs --include-test-runner` likewise omits the `IsFailure()` check on `Subset()` and unconditionally prints `PASSED`: `RunAllTestsMainMethod.cs:198` on `origin/master` checks `udt.ResolvedClass is TopLevelDeclWithMembers` (false for `SubsetTypeDecl`, which extends `TypeSynonymDecl`), and `CsharpCodeGenerator.cs:3727` has the same `AsTopLevelTypeWithMembers` check. C# execution (`dafny test a.dfy`) was not re-run locally because the .NET 10 SDK is not installed (`NETSDK1045`).
- Correct: Both tests fail.

## Go: rotation of `bv64`

```dafny
method Main() {
  var x: bv64 := 1;
  print x.RotateLeft(3), " ", x.RotateRight(3), "\n";
}
```

`dafny run -t:go a.dfy`

- Dafny 4.11.1+97b3bc0: Verifies (`1 verified, 0 errors`), then halts with `[Program halted] runtime error: integer divide by zero` (exit 3). Tracked upstream in [#6614](https://github.com/dafny-lang/dafny/issues/6614).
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

- Dafny 4.11.1+97b3bc0: Generated Go code does not compile (`a-go/src/a.go:83:9: Id (parameter) is not a type`, exit 3). Tracked upstream in [#6562](https://github.com/dafny-lang/dafny/issues/6562).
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

- Dafny 4.11.1+97b3bc0: Verifies (`1 verified, 0 errors`), then throws `TypeError: Cannot read properties of undefined (reading '_tname')` (exit 3). On `origin/master`, `JavaScriptCodeGenerator.cs:543-544` emits `ForcePlaceboValue` (`undefined`) when `groundingCtor.IsGhost`, and `DafnyRuntime.js:37` reads `a._tname` without guarding `undefined`.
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

- Dafny 4.11.1+97b3bc0: Generated Java code does not compile (`error: unreachable statement`, exit 3). Tracked upstream in [#540](https://github.com/dafny-lang/dafny/issues/540).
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

- Dafny 4.11.1+97b3bc0: Exit code 3. The generated Rust code does not compile (`error[E0432]: unresolved import dafny_runtime::BigRational`). Tracked upstream in [#6626](https://github.com/dafny-lang/dafny/issues/6626).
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

## Timeout on a floating-point maximum with arithmetic solver 6

Observed on 2027-01-02 with `nightly-2026-12-28-60a6cc8`. This is a difference in solver time. The reference verifier gave no verdict on the valid function.

Save this file as `maximum.dfy`.

```dafny
function SpFpMaximum(x:fp64, y:fp64):fp64
  ensures !x.IsNaN && !y.IsNaN ==> fp64.GreaterOrEqual(SpFpMaximum(x,y),x) && fp64.GreaterOrEqual(SpFpMaximum(x,y),y)
{
  if x.IsNaN || fp64.Greater(x,y) || (fp64.Equal(x,y) && !x.IsNegative) then x else y }
```

```sh
.dafny-bin/dafny/dafny verify --unicode-char:false --allow-deprecation --solver-option=O:smt.arith.solver=6 maximum.dfy
bayleaf verify --no-cache --unicode-char:false --allow-deprecation --solver-option=O:smt.arith.solver=6 maximum.dfy
```

Dafny reported `Verification of 'SpFpMaximum' timed out after 30 seconds.` at `(1,9)` and `0 verified, 0 errors, 1 time out` (exit 4). Bayleaf reported `1 verified, 0 errors` (exit 0).

The postcondition excludes NaNs. For ordered values the function picks the greater operand, and either operand satisfies the bound on a tie, including opposite signed zeros. Bayleaf checks the weakest precondition with an order abstraction that admits every IEEE comparison. Only an unsatisfiable violation query proves the bound. All other answers require the complete IEEE query.

Replace `Greater(x,y)` with `Less(x,y)` in the body. Both verifiers report errors at `(4,74)` and `(4,81)` and finish with `0 verified, 2 errors` (exit 4). The [driver regression](crates/bayleaf-driver/tests/fp_order.rs) checks both variants and both SMT queries with solver 6.

## An invalid candidate model for a real to fp32 cast

Save the following as `sign.dfy`.

```dafny
method Zero() {
  var p := ((-0.0) as fp32);
  assert !p.IsNegative;
}
```

```sh
.dafny-bin/dafny/dafny verify --allow-warnings --unicode-char:false --allow-deprecation \
  --solver-option=O:smt.arith.solver=6 --verification-time-limit 9 --solver-log=sign.smt2 sign.dfy
```

Dafny 4.11.1+60a6cc8 reports `sign.dfy(3,2): Error: assertion could not be proved` with exit 4. Changing just the assertion to `assert p.IsNegative;` gives the same diagnostic. The final arithmetic solver setting in the log is 2. The first check returns `unknown` with reason `incomplete quantifiers`. The partial model sets `p` to negative zero in the first case and positive zero in the second case.

The assignment converts a mathematical real. Negating a real zero leaves zero, and the IEEE conversion produces positive zero. In contrast, negating the floating-point result of `0.0 as fp32` produces negative zero. The first model violates the assignment itself. Run this reduction of the logged query with the pinned Z3 4.16.0.

```sh
.dafny-bin/dafny/z3/bin/z3-4.16.0 -in -smt2 <<'SMT'
(set-option :auto_config false)
(set-option :smt.mbqi false)
(set-option :smt.arith.solver 2)
(set-option :timeout 9000)
(declare-fun LitReal (Real) Real)
(assert (forall ((x Real)) (! (= (LitReal x) x) :pattern ((LitReal x)))))
(push 1)
(declare-const p (_ FloatingPoint 8 24))
(assert (= p ((_ to_fp 8 24) RNE (LitReal 0.0))))
(assert (fp.isNegative p))
(check-sat)
(get-info :reason-unknown)
(get-value (p (= p ((_ to_fp 8 24) RNE (LitReal 0.0))) (fp.isNegative p)))
SMT
```

The three values are `(_ -zero 8 24)`, `false`, and `true`. Replace the declaration and axiom of `LitReal` with the equivalent definition `(define-fun LitReal ((x Real)) Real x)` and stop after `check-sat`. The result is `unsat`. Negating the final sign test gives `sat`.

This limitation concerns only a candidate model after an incomplete check. Dafny warns that extracted counterexamples may be invalid. Its normal diagnostic states that it could not prove the assertion. This example grants no exception to compatibility checks.

## Binding guard over an empty subtype

Observed on 2027-01-02 with `nightly-2026-12-28-60a6cc8`. Save this as `vacant.dfy`.

```dafny
type Empty = v: int | false witness *
lemma EmptyChoice() {
  if x: Empty :| x in [0] { assert false; }
  else { assert false; }
}
```

```sh
.dafny-bin/dafny/dafny verify vacant.dfy
bayleaf verify --no-cache vacant.dfy
```

Dafny exits 0 and prints the following summary.

```text
Dafny program verifier finished with 1 verified, 0 errors
```

The expected result is a verification failure on the reachable `else` branch. Bayleaf exits 4 and prints the following diagnostic.

```text
vacant.dfy(4,9): Error: assertion could not be proved
  |
4 |   else { assert false; }
  |          ^^^^^^


Dafny program verifier finished with 0 verified, 1 error
```

The constraint `false` excludes every integer. The declaration permits an empty type with `witness *`. No value can satisfy the guard, so the first assertion is unreachable and the second assertion always fails. The pinned Boogie output assumes the subtype constraint on a fresh variable before the choice, which makes both branches unreachable. Bayleaf checks the domain as part of the witness condition and requires absence of a witness on the false branch.

Change only the second assertion to `assert true;`. Both verifiers exit 0 with `1 verified, 0 errors`. The [binding guard tests](crates/bayleaf-driver/tests/binding_guards.rs) check both versions.

## Binding guard over a type parameter

Observed on 2027-01-02 with `nightly-2026-12-28-60a6cc8`. Save this as `only.dfy`.

```dafny
type Empty = v: int | false witness *
lemma NoChoice<T>()
  ensures exists x: T :: true
{
  if y: T :| true {} else { assert false; }
}
lemma Contradiction() {
  NoChoice<Empty>();
  assert false;
}
```

Run `dafny verify --allow-warnings --show-snippets:false only.dfy`. The option permits two missing-trigger warnings. The verifier exits 0 with `2 verified, 0 errors`. The caller has proved `false` without a precondition.

A type parameter without a nonemptiness requirement may denote an empty type. No value of `Empty` satisfies the choice, so execution reaches the failing assertion. Bayleaf exits 4 with `only.dfy(5,28): Error: assertion could not be proved` and `1 verified, 1 error`. It represents membership in each type parameter separately from the nonempty solver carrier.

The [binding guard tests](crates/bayleaf-driver/tests/binding_guards.rs) also cover mixed tuples and a possibly empty sequence. A value of `T`, a nonempty `seq<T>`, a nonemptiness premise, or the declaration `T(00)` supplies a witness. Both verifiers accept those four controls.
