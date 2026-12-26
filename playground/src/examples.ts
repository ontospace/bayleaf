import type { PlaygroundExample } from "./types"

export const PLAYGROUND_EXAMPLES: PlaygroundExample[] = [
  {
    id: "binary-search",
    title: "Binary Search",
    badge: "Z3",
    description: "Classic verified binary search with loop invariants and array bounds.",
    activeFile: "main.dfy",
    defaultTab: "verify",
    files: [
      {
        path: "main.dfy",
        content: `predicate Sorted(a: array<int>)
  reads a
{
  forall i, j :: 0 <= i < j < a.Length ==> a[i] <= a[j]
}

method BinarySearch(a: array<int>, target: int) returns (index: int)
  requires Sorted(a)
  ensures 0 <= index < a.Length ==> a[index] == target
  ensures index == -1 ==> forall k :: 0 <= k < a.Length ==> a[k] != target
{
  var lo := 0;
  var hi := a.Length;
  while lo < hi
    invariant 0 <= lo <= hi <= a.Length
    invariant forall k :: 0 <= k < a.Length && !(lo <= k < hi) ==> a[k] != target
    decreases hi - lo
  {
    var mid := lo + (hi - lo) / 2;
    if a[mid] < target {
      lo := mid + 1;
    } else if a[mid] > target {
      hi := mid;
    } else {
      return mid;
    }
  }
  return -1;
}
`,
      },
    ],
  },
  {
    id: "fast-path",
    title: "Fast-Path Arithmetic",
    badge: "Rust Prover",
    description: "Simple contracts discharged instantaneously in pure Rust before Z3 is called.",
    activeFile: "main.dfy",
    defaultTab: "verify",
    files: [
      {
        path: "main.dfy",
        content: `method Increment(x: int) returns (y: int)
  requires x >= 0
  ensures y >= 1
  ensures y > x
{
  y := x + 1;
}

method Clamp(x: int, lo: int, hi: int) returns (r: int)
  requires lo <= hi
  ensures lo <= r <= hi
{
  if x < lo {
    r := lo;
  } else if x > hi {
    r := hi;
  } else {
    r := x;
  }
}

method Abs(x: int) returns (r: int)
  ensures r >= 0
  ensures r == x || r == -x
{
  if x < 0 {
    r := -x;
  } else {
    r := x;
  }
}
`,
      },
    ],
  },
  {
    id: "counterexample",
    title: "Counterexample Demo",
    badge: "Fails",
    description: "Intentionally broken postcondition showing assertion localization and counterexample bindings.",
    activeFile: "main.dfy",
    defaultTab: "verify",
    files: [
      {
        path: "main.dfy",
        content: `// Try changing 'y > x + 1' to 'y > x' (or 'x >= 0' to 'x > 5') and re-verify.
method BrokenAdd(x: int) returns (y: int)
  requires x >= 0
  ensures y > 10
{
  y := x + 1;
}
`,
      },
    ],
  },
  {
    id: "datatypes-induction",
    title: "Datatypes & Induction",
    badge: "Lemma",
    description: "Recursive algebraic list with automatic structural induction.",
    activeFile: "main.dfy",
    defaultTab: "verify",
    files: [
      {
        path: "main.dfy",
        content: `datatype List<T> = Nil | Cons(head: T, tail: List<T>)

function Length<T>(xs: List<T>): nat {
  match xs
  case Nil => 0
  case Cons(_, tail) => 1 + Length(tail)
}

function Append<T>(xs: List<T>, ys: List<T>): List<T> {
  match xs
  case Nil => ys
  case Cons(h, t) => Cons(h, Append(t, ys))
}

function Reverse<T>(xs: List<T>): List<T> {
  match xs
  case Nil => Nil
  case Cons(h, t) => Append(Reverse(t), Cons(h, Nil))
}

lemma AppendNil<T>(xs: List<T>)
  ensures Append(xs, Nil) == xs
{
}

lemma AppendAssoc<T>(xs: List<T>, ys: List<T>, zs: List<T>)
  ensures Append(Append(xs, ys), zs) == Append(xs, Append(ys, zs))
{
}

lemma ReverseAppend<T>(xs: List<T>, ys: List<T>)
  ensures Reverse(Append(xs, ys)) == Append(Reverse(ys), Reverse(xs))
{
  match xs
  case Nil => AppendNil(Reverse(ys));
  case Cons(h, t) =>
    ReverseAppend(t, ys);
    AppendAssoc(Reverse(ys), Reverse(t), Cons(h, Nil));
}

lemma ReverseInvolutive<T>(xs: List<T>)
  ensures Reverse(Reverse(xs)) == xs
{
  match xs
  case Nil =>
  case Cons(h, t) =>
    ReverseAppend(Reverse(t), Cons(h, Nil));
    ReverseInvolutive(t);
}
`,
      },
    ],
  },
  {
    id: "standard-library",
    title: "Standard Library (Std.*)",
    badge: "Stdlib",
    description: "Uses the bundled Dafny nightly standard library directly in WebAssembly.",
    activeFile: "main.dfy",
    defaultTab: "verify",
    options: {
      standardLibraries: true,
    },
    files: [
      {
        path: "main.dfy",
        content: `import opened Std.Wrappers

method SafeDiv(a: int, b: int) returns (r: Result<int, string>)
  ensures b == 0 ==> r.Failure?
  ensures b != 0 ==> r == Success(a / b)
{
  if b == 0 {
    return Failure("division by zero");
  }
  return Success(a / b);
}

method Main() {
  var ok := SafeDiv(42, 6);
  var err := SafeDiv(1, 0);
  print "ok = ", ok, "\\n";
  print "err = ", err, "\\n";
}
`,
      },
    ],
  },
  {
    id: "runnable-tests",
    title: "Runnable + {:test}",
    badge: "Run / Codegen",
    description: "Verifies, compiles to all 6 targets, prints output in Run, and runs {:test} methods.",
    activeFile: "main.dfy",
    defaultTab: "run",
    files: [
      {
        path: "main.dfy",
        content: `function Fib(n: nat): nat
  decreases n
{
  if n <= 1 then n else Fib(n - 1) + Fib(n - 2)
}

method {:test} TestFibBase() {
  expect Fib(0) == 0;
  expect Fib(1) == 1;
  expect Fib(6) == 8;
}

method {:test} TestFibTen() {
  expect Fib(10) == 55;
}

method Main() {
  var i := 0;
  while i <= 10
    invariant 0 <= i <= 11
  {
    print "fib(", i, ") = ", Fib(i), "\\n";
    i := i + 1;
  }
}
`,
      },
    ],
  },
  {
    id: "multi-file",
    title: "Multi-File Project",
    badge: "include",
    description: "Demonstrates virtual multi-file include resolution across editor tabs.",
    activeFile: "main.dfy",
    defaultTab: "verify",
    files: [
      {
        path: "main.dfy",
        content: `include "math.dfy"
import Math

method UseHelpers(a: int, b: int) returns (s: int)
  requires a >= 0 && b >= 0
  ensures s >= a && s >= b
{
  s := Math.Max(a, b);
}

method Main() {
  var m := Math.Max(7, 12);
  print "Max(7, 12) = ", m, "\\n";
  print "Double(9) = ", Math.Double(9), "\\n";
}
`,
      },
      {
        path: "math.dfy",
        content: `module Math {
  function Double(x: int): int {
    x + x
  }

  method Max(a: int, b: int) returns (m: int)
    ensures m >= a && m >= b
    ensures m == a || m == b
  {
    if a >= b {
      m := a;
    } else {
      m := b;
    }
  }
}
`,
      },
    ],
  },
]
