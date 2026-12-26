//! The types that local variables get from their first values. The expected errors are those of
//! Dafny 4.11.0.

use bayleaf_core::parse_cli_args;
use bayleaf_driver::run_with_options;

/// A program, and the line and column of each error.
type Case = (&'static str, &'static [(usize, usize)]);

/// A bound variable without a declared type has the base type, unless a use needs the subset type.
const BOUND_VARIABLES: &[Case] = &[
    (
        "method M(s: set<nat>) requires s != {} { var y :| y in s; var z := y; z := *; assert z >= 0; }",
        &[(1, 78)],
    ),
    (
        "method M(s: set<nat>) { if y :| y in s { var z := y; z := *; assert z >= 0; } }",
        &[(1, 61)],
    ),
    (
        "method H() returns (r: int) { r := -5; }
method M(m: map<nat, bool>, n: nat) requires m.Keys != {} { var k :| k in m; var z := k; var i := 0; while i < n { z := *; i := i + 1; } assert z >= 0; }",
        &[(2, 137)],
    ),
    (
        "type E = x: int | x % 2 == 0
method M(s: set<E>) { if y :| y in s { var z := y; z := *; assert z % 2 == 0; } }",
        &[(2, 59)],
    ),
    (
        "method M(s: set<nat>) { forall y | y in s ensures y >= 0 { var z := y; z := *; assert z >= 0; } }",
        &[(1, 79)],
    ),
    (
        "method R() returns (x: int) { x := -1; }
method M(s: set<nat>) { if y :| y in s { var z := y; z := R(); } }",
        &[],
    ),
    (
        "method M(s: set<nat>) { for i := 0 to 3 { if y :| y in s { var z, w := y, i; z := z - 1; w := w - 1; } } }",
        &[],
    ),
    (
        "method M(m: map<nat, nat>) { if y :| y in m { var z := m[y]; z := *; assert z >= 0; var w := y; w := *; assert w >= 0; } }",
        &[(1, 104)],
    ),
    (
        "method M(s: iset<nat>, t: multiset<nat>) { if y :| y in s { var z := y; z := -1; } if y :| y in t { var z := y; z := -1; } }",
        &[],
    ),
    (
        "method M(s: set<nat>) { if y :| y in s && y > 3 { var z := y; z := -1; } if y :| y > 3 && y in s { var z := y; z := -1; } if y :| 3 < y < 9 && y in s { var z := y; z := -1; } }",
        &[],
    ),
    (
        "method M(s: set<nat>) { if y :| y in s && y < 8 { var z := y; z := *; assert z >= 0; } }",
        &[(1, 70)],
    ),
    (
        "method M(s: set<nat>) { forall y | y in s ensures y >= 0 { var z := y; z := -1; } }",
        &[],
    ),
    (
        "method M(s: set<nat>) { calc { 1; { if y :| y in s { var z := y; z := *; assert z >= 0; } } 1; } }",
        &[(1, 73)],
    ),
    (
        r#"method Main() { var s: set<nat> := {4}; var y :| y in s; var z := y; z := z - 10; print z, "\n"; }"#,
        &[],
    ),
    (
        "method M(s: set<nat>) requires s != {} { ghost var y :| y in s; ghost var z := y; z := *; assert z >= 0; }",
        &[(1, 90)],
    ),
    (
        "method M(s: set<nat>) { if y :| y in s { var z := y; z := -1; assert z < 0; } }",
        &[],
    ),
    (
        "method M(s: set<nat>) requires s != {} { var y :| y in s; var z := y; z := -1; assert z < 0; }",
        &[],
    ),
    (
        "method M(s: seq<nat>) { forall y | y in s ensures y >= 0 { } if case y :| y in s => var z := y; z := -1; case true => }",
        &[],
    ),
    (
        "method M(m: map<nat, nat>) { if y :| y in m { var z := m[y]; z := -1; } }",
        &[(1, 66)],
    ),
    (
        "method M(s: set<nat>) requires s != {} { var y :| y in s; var z := y; var w := z; w := -1; }",
        &[],
    ),
    (
        "class C {} trait T {} class D extends T {}
method M(s: set<C>) requires s != {} { var y :| y in s; var z := y; z := null; }",
        &[],
    ),
    (
        "method M(s: set<nat>) { ghost var b := forall y :: y in s ==> (var z := y; z >= 0); assert b; assert forall y | y in s :: y >= 0; }",
        &[],
    ),
    (
        "method M(s: seq<nat>) requires s != [] { var y :| 0 <= y < |s|; var z := s[y]; z := -1; }",
        &[(1, 84)],
    ),
    (
        "method P(n: nat) returns (r: nat) { r := n; } method M(s: set<nat>) requires s != {} { var y :| y in s; var z := P(y); z := -1; }",
        &[(1, 124)],
    ),
    (
        "function F(n: nat): nat { n } method M(s: set<nat>) requires s != {} { var y :| y in s && F(y) == y; var z := y; z := -1; }",
        &[(1, 118)],
    ),
    (
        "method M(n: nat) { var y :| y == n; var z := y; z := -1; }",
        &[],
    ),
    ("method M(n: nat) { var y :| y == n; y := -1; }", &[]),
    (
        "datatype O = N | S(v: nat)
method M(o: O) { match o { case N => case S(v) => var z := v; z := -1; } }",
        &[(2, 67)],
    ),
    (
        "type E = x: int | x % 2 == 0
method M(e: E) { var z := e; z := 1; }",
        &[(2, 34)],
    ),
    (
        "method M(s: set<nat>) requires s != {} { var y :| y in s; var z := if y > 3 then y else y; z := -1; }",
        &[],
    ),
    (
        "method M(s: set<nat>, n: nat) requires s != {} { var y :| y in s; var z := if y > 3 then y else n; z := -1; }",
        &[],
    ),
    (
        "method M(s: set<nat>) requires s != {} { var y :| y in s; var n: nat := y; var z := y; z := -1; }",
        &[(1, 92)],
    ),
    (
        "function F(n: nat): nat { n } method M(s: set<nat>) requires s != {} { var y :| y in s; var k := F(y); var z := y; z := -1; }",
        &[(1, 120)],
    ),
    (
        "function F(n: nat): nat { n } method M(s: set<nat>) { forall y | y in s ensures F(y) >= 0 { var z := y; z := -1; } }",
        &[(1, 109)],
    ),
    (
        "function F(n: nat): nat { n } method M(s: set<nat>) { forall y | y in s ensures F(y) >= 0 { } if y :| y in s { var z := y; z := -1; } }",
        &[],
    ),
    (
        "function F(n: nat): nat { n } method M(s: set<nat>) requires s != {} { var y :| y in s; var z := y; z := -1; var k := F(y); }",
        &[(1, 105)],
    ),
    (
        "function F(n: nat): nat { n } method M(s: set<nat>) requires s != {} { var y :| y in s; var z := y; z := -1; var k := F(y + 1); }",
        &[],
    ),
    (
        "method M(s: set<nat>, a: array<int>) requires s != {} { var y :| y in s; var z := y; if y < a.Length { var q := a[y]; } var x: int := y; z := -1; }",
        &[],
    ),
    (
        "type E = x: int | x % 2 == 0
function F(n: E): int { n } method M(s: set<E>) requires s != {} { var y :| y in s && F(y) == y; var z := y; z := 1; }",
        &[(2, 114)],
    ),
    (
        "method M(s: set<nat>) requires s != {} { ghost var q := var y :| y in s; y; q := *; assert q >= 0; }",
        &[(1, 84)],
    ),
    (
        "method M(s: set<nat>) requires s != {} { ghost var q := var y :| y in s; y; q := -1; }",
        &[],
    ),
    (
        "method M(f: int --> int, g: int -> int) { var s := [g, f]; }",
        &[],
    ),
    (
        "method M(s: set<nat>) requires s != {} { ghost var y :| y in s; var q := var y :| y == 3; y; q := -1; ghost var r := (var y :| y in s; y); r := -1; }",
        &[],
    ),
    (
        "method M(s: set<nat>) requires s != {} { var q := var y :| y in s && y == y; y; q := *; assert q >= 0; }",
        &[(1, 50), (1, 88)],
    ),
    (
        "method M(f: int --> int, g: int -> int, b: bool) { var s := [g, f]; assert s[0].requires(1); var t := [g]; t := *; assert |t| > 0 ==> t[0].requires(1); }",
        &[],
    ),
    (
        "type E = x: int | x % 2 == 0
method U(n: nat) {} method V(n: E) {}
method M() { var y :| y == 4; U(y); V(y); var z := y; z := *; assert z >= 0; }",
        &[(3, 62)],
    ),
    (
        "method M(s: set<nat>, n: nat) requires s != {} { var z := [|s|]; z := [-1]; }",
        &[],
    ),
    (
        "method M(s: set<nat>, n: nat) requires s != {} { var z := (|s|, 1); z := (-1, 1); }",
        &[],
    ),
    (
        "method M(s: set<nat>, n: nat) requires s != {} { var z := [n]; var i := -1; z := [i]; }",
        &[(1, 72)],
    ),
    (
        "method M(s: set<nat>, n: nat) requires s != {} { var z := set y | y in s :: y; z := {-1}; }",
        &[],
    ),
    (
        "method M(s: set<nat>, n: nat) requires s != {} { var z := set y | y in s :: (y, n); z := {(-1, 1)}; }",
        &[],
    ),
    (
        "method M(s: set<nat>, n: nat) requires s != {} { var y :| y in s; var z := {y}; z := {-1}; var m := map[y := n]; m := map[-1 := 1]; }",
        &[],
    ),
    (
        "method M(s: set<nat>, n: nat) requires s != {} { var z := map y | y in s :: y; z := map[-1 := -1]; }",
        &[],
    ),
    (
        "method M(s: set<nat>, n: nat) requires s != {} { var z := var k := n; k; z := -1; }",
        &[(1, 78)],
    ),
    (
        "method M(s: set<nat>, n: nat) requires s != {} { var z := var k := |s|; k; z := -1; }",
        &[],
    ),
    (
        "method M(s: set<nat>, n: nat) requires s != {} { var z := seq(3, i => i); z := [-1]; }",
        &[],
    ),
    (
        "function U(n: nat): nat { n } type E = x: int | x % 2 == 0
function V(n: E): int { n }
method M() { var y :| y == 4; var u := U(y); var v := V(y); y := *; assert y >= 0; }",
        &[(3, 68)],
    ),
    (
        "function U(n: nat): nat { n }
method M() { var y :| y == 4; var u := U(y); y := *; assert y >= 0; }",
        &[],
    ),
    (
        "method M(s: set<nat>, n: nat) requires s != {} { var y :| y in s; y := *; assert y >= 0; }",
        &[(1, 74)],
    ),
];

/// The verifier compares the constraints in the type arguments of a datatype. The arguments of a
/// class or an array must be equal.
const INVARIANT_ARGUMENTS: &[Case] = &[
    (
        "datatype O<T> = N | S(v: T)
class K { var f: O<nat> constructor() { f := N; } }
method M(k: K, i: O<int>) requires i.N? { var c := k.f; c := i; var a := [k.f]; a := [i]; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
method M(o: O<nat>, i: O<int>) requires i.N? || i.v >= 0 { var c := o; c := i; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
method M(o: O<nat>, i: O<int>) requires i.N? || i.v >= 0 { var c := i; c := o; var d: O<nat> := i; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
method M(o: O<nat>, i: O<int>) requires i.N? || i.v >= 0 { var c := [o]; c := [i]; var d := (o, 1); d := (i, 1); }",
        &[],
    ),
    (
        "class C {} datatype O<T> = N | S(v: T)
method M(o: O<C>, q: O<C?>) requires q.S? && q.v != null { var c := o; c := q; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
datatype V<+T> = VN | VS(v: T)
trait T {} class C extends T {}
method M(o: O<nat>, i: O<int>) requires i.N? { var c := i; c := o; c := S(-1); }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
datatype V<+T> = VN | VS(v: T)
trait T {} class C extends T {}
method M(o: O<nat>, i: O<int>) requires i.N? { var c := o; c := i; c := S(-1); }",
        &[(4, 74)],
    ),
    (
        "datatype O<T> = N | S(v: T)
datatype V<+T> = VN | VS(v: T)
trait T {} class C extends T {}
method M(o: O<nat>, i: O<bool>) { var c := o; c := i; }",
        &[(4, 48)],
    ),
    (
        "datatype O<T> = N | S(v: T)
datatype V<+T> = VN | VS(v: T)
trait T {} class C extends T {}
method M(o: O<T>, i: O<C>) { var c := o; c := i; }",
        &[(4, 43)],
    ),
    (
        "datatype O<T> = N | S(v: T)
datatype V<+T> = VN | VS(v: T)
trait T {} class C extends T {}
method M(o: O<C>, i: O<T>) { var c := o; c := i; }",
        &[(4, 43)],
    ),
    (
        "datatype O<T> = N | S(v: T)
datatype V<+T> = VN | VS(v: T)
trait T {} class C extends T {}
method M(o: O<O<nat>>, i: O<O<int>>) requires i.N? { var c := o; c := i; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
datatype V<+T> = VN | VS(v: T)
trait T {} class C extends T {}
method M(o: V<O<nat>>, i: V<O<int>>) requires i.VN? { var c := o; c := i; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
datatype V<+T> = VN | VS(v: T)
trait T {} class C extends T {}
method M(o: O<nat>, i: O<int>) { var c := o; c := i; }",
        &[(4, 50)],
    ),
    (
        "datatype O<T> = N | S(v: T)
datatype V<+T> = VN | VS(v: T)
trait T {} class C extends T {}
method M(o: O<nat>, i: O<int>, b: bool) requires i.N? { var c := if b then o else i; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
class K<T> {} class C {}
method M(o: array<nat>, i: array<int>) { var c := o; c := i; }",
        &[(3, 55)],
    ),
    (
        "datatype O<T> = N | S(v: T)
class K<T> {} class C {}
method M(o: K<nat>, i: K<int>) { var c := o; c := i; }",
        &[(3, 47)],
    ),
    (
        "datatype O<T> = N | S(v: T)
class K<T> {} class C {}
method M(o: K<C>, i: K<C?>) { var c := o; c := i; }",
        &[(3, 44)],
    ),
    (
        "datatype O<T> = N | S(v: T)
class K<T> {} class C {}
method M(o: array<C>, i: array<C?>) { var c := o; c := i; }",
        &[(3, 52)],
    ),
    (
        "datatype O<T> = N | S(v: T)
class K<T> {} class C {}
method M(o: O<seq<nat>>, i: O<seq<int>>) requires i.N? { var c := o; c := i; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
class K<T> {} class C {}
method M(o: O<int -> nat>, i: O<int -> int>) requires i.N? { var c := o; c := i; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
class K<T> {} class C {}
method M(o: O<int -> int>, i: O<int --> int>) requires i.N? { var c := o; c := i; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
class K<T> {} class C {}
method M(o: O<array<nat>>, i: O<array<int>>) requires i.N? { var c := o; c := i; }",
        &[],
    ),
    (
        "datatype O<T> = N | S(v: T)
class K<T> {} class C {}
method M(o: O<C>, i: O<C?>) requires i.N? { var c := i; c := o; }",
        &[],
    ),
];

/// A function that accepts fewer arguments than its new arrow type has a proof obligation.
const ARROW_PARAMETERS: &[Case] = &[
    (
        "function Ap<A, B>(f: A -> B, s: A): B { f(s) }
function N(x: nat): nat { x }
method Main() { var y := Ap(N, -1); assert y == N(-1); }",
        &[(3, 31)],
    ),
    (
        "function N(x: nat): nat { x }
function Map<A, B>(f: A -> B, s: seq<A>): seq<B>
method M(s: seq<nat>, i: seq<int>) { var x := Map(N, s); x := *; assert forall j :: 0 <= j < |x| ==> x[j] >= 0; var y := Map(N, i); }",
        &[(3, 125)],
    ),
    (
        "function Map<A, B>(f: A -> B, s: seq<A>): seq<B>
function N(x: nat): nat { x } method M(i: seq<int>) { var y := Map(N, i); }",
        &[(2, 67)],
    ),
    (
        "function Ap<A, B>(f: A -> B, s: A): B { f(s) }
function N(x: nat): nat { x } method M(i: int) { var y := Ap(N, i); }",
        &[(2, 61)],
    ),
    (
        "function Ap<A, B>(f: A -> B, s: seq<A>): bool { true }
function N(x: nat): nat { x } method M(i: seq<int>, j: seq<nat>) { var y := Ap(N, i); var z := Ap(N, j); }",
        &[(2, 79)],
    ),
    (
        "function Map<A, B>(s: seq<A>, f: A -> B): seq<B>
function N(x: nat): nat { x }
method Main(i: seq<int>) { var y := Map(i, N); }",
        &[(3, 43)],
    ),
    (
        "function Fold<A, B>(f: (B, A) -> B, b: B, s: seq<A>): B
function N(x: nat, y: nat): nat { x + y }
method Main(i: seq<int>) { var y := Fold(N, 0, i); var z := Fold(N, -1, [1]); }",
        &[(3, 41), (3, 68)],
    ),
    (
        "function N(x: nat): nat { x }
method M() { var f: int -> nat := N; }",
        &[(2, 34)],
    ),
    (
        "function N(x: nat): nat { x }
method M() { var f: int --> nat := N; }",
        &[(2, 35)],
    ),
    (
        "function N(x: nat): nat { x }
method M() { var f: int ~> nat := N; }",
        &[(2, 34)],
    ),
    (
        "function N(x: nat): nat { x }
method M(g: nat --> nat) { var f: int --> nat := g; }",
        &[(2, 49)],
    ),
    (
        "function N(x: nat): nat { x }
method M(g: nat -> nat) { var f: int -> nat := g; }",
        &[(2, 47)],
    ),
    (
        "function N(x: nat): nat { x }
method M() { var f: int -> nat := (x: nat) => x; }",
        &[(2, 34)],
    ),
    (
        "function N(x: nat): nat { x }
method M() { var f: int -> int := (x: nat) => x; }",
        &[(2, 34)],
    ),
    (
        "function N(x: nat): nat { x }
method M(g: int -> nat) { var f: nat -> int := g; }",
        &[],
    ),
    (
        "function N(x: nat): nat { x }
function P(x: int): int requires x > 0 { x } method M() { var f: nat -> int := P; }",
        &[(2, 79)],
    ),
    (
        "function N(x: nat): nat { x }
method M() { var f: seq<int -> int> := [N]; }",
        &[(2, 39)],
    ),
    (
        "trait T0 extends object {} class C0 extends T0 { constructor() {} }
datatype O<T> = N0 | S0(v: T)
function Cn(o: C0): int { 0 } function Ap<A, B>(f: A -> B, s: A): B { f(s) } function Tn(a: T0): int { 1 }
method M(f: int --> int, g: int -> int, n: nat -> int, p: nat --> int, c: C0, cq: C0?, t: T0, b: bool) { var r := [n, f]; }",
        &[],
    ),
    (
        "trait T0 extends object {} class C0 extends T0 { constructor() {} }
datatype O<T> = N0 | S0(v: T)
function Cn(o: C0): int { 0 } function Ap<A, B>(f: A -> B, s: A): B { f(s) } function Tn(a: T0): int { 1 }
method M(f: int --> int, g: int -> int, n: nat -> int, p: nat --> int, c: C0, cq: C0?, t: T0, b: bool) { var r := [n, g]; }",
        &[],
    ),
    (
        "trait T0 extends object {} class C0 extends T0 { constructor() {} }
datatype O<T> = N0 | S0(v: T)
function Cn(o: C0): int { 0 } function Ap<A, B>(f: A -> B, s: A): B { f(s) } function Tn(a: T0): int { 1 }
method M(f: int --> int, g: int -> int, n: nat -> int, p: nat --> int, c: C0, cq: C0?, t: T0, b: bool) { var r := [p, g]; }",
        &[],
    ),
    (
        "trait T0 extends object {} class C0 extends T0 { constructor() {} }
datatype O<T> = N0 | S0(v: T)
function Cn(o: C0): int { 0 } function Ap<A, B>(f: A -> B, s: A): B { f(s) } function Tn(a: T0): int { 1 }
method M(f: int --> int, g: int -> int, n: nat -> int, p: nat --> int, c: C0, cq: C0?, t: T0, b: bool) { var r := [n, f]; r := [p]; }",
        &[],
    ),
    (
        "trait T0 extends object {} class C0 extends T0 { constructor() {} }
datatype O<T> = N0 | S0(v: T)
function Cn(o: C0): int { 0 } function Ap<A, B>(f: A -> B, s: A): B { f(s) } function Tn(a: T0): int { 1 }
method M(f: int --> int, g: int -> int, n: nat -> int, p: nat --> int, c: C0, cq: C0?, t: T0, b: bool) { var r := [n, g]; r := [n]; }",
        &[],
    ),
    (
        "trait T0 extends object {} class C0 extends T0 { constructor() {} }
datatype O<T> = N0 | S0(v: T)
function Cn(o: C0): int { 0 } function Ap<A, B>(f: A -> B, s: A): B { f(s) } function Tn(a: T0): int { 1 }
method M(f: int --> int, g: int -> int, n: nat -> int, p: nat --> int, c: C0, cq: C0?, t: T0, b: bool) { var r := Ap(Cn, null); }",
        &[],
    ),
    (
        "trait T0 extends object {} class C0 extends T0 { constructor() {} }
datatype O<T> = N0 | S0(v: T)
function Cn(o: C0): int { 0 } function Ap<A, B>(f: A -> B, s: A): B { f(s) } function Tn(a: T0): int { 1 }
method M(f: int --> int, g: int -> int, n: nat -> int, p: nat --> int, c: C0, cq: C0?, t: T0, b: bool) { var r := Ap(Cn, cq); }",
        &[(4, 117)],
    ),
    (
        "trait T0 extends object {} class C0 extends T0 { constructor() {} }
datatype O<T> = N0 | S0(v: T)
function Cn(o: C0): int { 0 } function Ap<A, B>(f: A -> B, s: A): B { f(s) } function Tn(a: T0): int { 1 }
method M(f: int --> int, g: int -> int, n: nat -> int, p: nat --> int, c: C0, cq: C0?, t: T0, b: bool) { var r := Ap(Cn, c); }",
        &[],
    ),
    (
        "trait T0 extends object {} class C0 extends T0 { constructor() {} }
datatype O<T> = N0 | S0(v: T)
function Cn(o: C0): int { 0 } function Ap<A, B>(f: A -> B, s: A): B { f(s) } function Tn(a: T0): int { 1 }
method M(f: int --> int, g: int -> int, n: nat -> int, p: nat --> int, c: C0, cq: C0?, t: T0, b: bool) { var r := Ap(Tn, null); }",
        &[],
    ),
    (
        "trait T0 extends object {} class C0 extends T0 { constructor() {} }
datatype O<T> = N0 | S0(v: T)
function Cn(o: C0): int { 0 } function Ap<A, B>(f: A -> B, s: A): B { f(s) } function Tn(a: T0): int { 1 }
method M(f: int --> int, g: int -> int, n: nat -> int, p: nat --> int, c: C0, cq: C0?, t: T0, b: bool) { var k: C0? -> int := Cn; }",
        &[(4, 126)],
    ),
    (
        "trait T0 extends object {} class C0 extends T0 { constructor() {} }
datatype O<T> = N0 | S0(v: T)
function Cn(o: C0): int { 0 } function Ap<A, B>(f: A -> B, s: A): B { f(s) } function Tn(a: T0): int { 1 }
method M(f: int --> int, g: int -> int, n: nat -> int, p: nat --> int, c: C0, cq: C0?, t: T0, b: bool) { var k: C0 -> int := Tn; }",
        &[],
    ),
    (
        "trait T0 extends object {} class C0 extends T0 { constructor() {} }
datatype O<T> = N0 | S0(v: T)
function Cn(o: C0): int { 0 } function Ap<A, B>(f: A -> B, s: A): B { f(s) } function Tn(a: T0): int { 1 }
method M(f: int --> int, g: int -> int, n: nat -> int, p: nat --> int, c: C0, cq: C0?, t: T0, b: bool) { var k: C0 --> int := Cn; assert k.requires(c); }",
        &[],
    ),
    (
        "trait T0 extends object {} class C0 extends T0 { constructor() {} }
datatype O<T> = N0 | S0(v: T)
function Cn(o: C0): int { 0 } function Ap<A, B>(f: A -> B, s: A): B { f(s) } function Tn(a: T0): int { 1 }
method M(f: int --> int, g: int -> int, n: nat -> int, p: nat --> int, c: C0, cq: C0?, t: T0, b: bool) { var k: O<int> --> int := (o: O<int>) => 1; assert k.requires(N0); }",
        &[],
    ),
];

/// A number as an argument takes the type of the other arguments.
const NUMBER_ARGUMENTS: &[Case] = &[
    (
        "function N(x: nat): nat { x }
function P<A>(a: A, b: A): bool { true } function Q<A>(a: A, s: seq<A>): bool { true } function Ap<A, B>(f: A -> B, s: A): B { f(s) }  function Ms<A, B>(f: A -> B, s: seq<A>): seq<B>
function Fold<A, B>(f: (B, A) -> B, b: B, s: seq<A>): B function N2(x: nat, y: nat): nat { x + y } function E<A>(s: set<A>, a: A): bool { true }
method M(n: nat, i: int, s: seq<nat>, z: set<nat>) {  var y := P(n, -1); }",
        &[(4, 68)],
    ),
    (
        "function N(x: nat): nat { x }
function P<A>(a: A, b: A): bool { true } function Q<A>(a: A, s: seq<A>): bool { true } function Ap<A, B>(f: A -> B, s: A): B { f(s) }  function Ms<A, B>(f: A -> B, s: seq<A>): seq<B>
function Fold<A, B>(f: (B, A) -> B, b: B, s: seq<A>): B function N2(x: nat, y: nat): nat { x + y } function E<A>(s: set<A>, a: A): bool { true }
method M(n: nat, i: int, s: seq<nat>, z: set<nat>) {  var y := P(-1, n); }",
        &[(4, 65)],
    ),
    (
        "function N(x: nat): nat { x }
function P<A>(a: A, b: A): bool { true } function Q<A>(a: A, s: seq<A>): bool { true } function Ap<A, B>(f: A -> B, s: A): B { f(s) }  function Ms<A, B>(f: A -> B, s: seq<A>): seq<B>
function Fold<A, B>(f: (B, A) -> B, b: B, s: seq<A>): B function N2(x: nat, y: nat): nat { x + y } function E<A>(s: set<A>, a: A): bool { true }
method M(n: nat, i: int, s: seq<nat>, z: set<nat>) {  var y := Q(-1, s); }",
        &[(4, 65)],
    ),
    (
        "function N(x: nat): nat { x }
function P<A>(a: A, b: A): bool { true } function Q<A>(a: A, s: seq<A>): bool { true } function Ap<A, B>(f: A -> B, s: A): B { f(s) }  function Ms<A, B>(f: A -> B, s: seq<A>): seq<B>
function Fold<A, B>(f: (B, A) -> B, b: B, s: seq<A>): B function N2(x: nat, y: nat): nat { x + y } function E<A>(s: set<A>, a: A): bool { true }
method M(n: nat, i: int, s: seq<nat>, z: set<nat>) {  var y := E(z, -1); }",
        &[(4, 68)],
    ),
    (
        "function N(x: nat): nat { x }
function P<A>(a: A, b: A): bool { true } function Q<A>(a: A, s: seq<A>): bool { true } function Ap<A, B>(f: A -> B, s: A): B { f(s) }  function Ms<A, B>(f: A -> B, s: seq<A>): seq<B>
function Fold<A, B>(f: (B, A) -> B, b: B, s: seq<A>): B function N2(x: nat, y: nat): nat { x + y } function E<A>(s: set<A>, a: A): bool { true }
method M(n: nat, i: int, s: seq<nat>, z: set<nat>) {  var y := Ap(N, i - 1); }",
        &[(4, 66)],
    ),
    (
        "function N(x: nat): nat { x }
function P<A>(a: A, b: A): bool { true } function Q<A>(a: A, s: seq<A>): bool { true } function Ap<A, B>(f: A -> B, s: A): B { f(s) }  function Ms<A, B>(f: A -> B, s: seq<A>): seq<B>
function Fold<A, B>(f: (B, A) -> B, b: B, s: seq<A>): B function N2(x: nat, y: nat): nat { x + y } function E<A>(s: set<A>, a: A): bool { true }
method M(n: nat, i: int, s: seq<nat>, z: set<nat>) {  var y := Ap(N, |s| - 1); }",
        &[(4, 66)],
    ),
    (
        "function N(x: nat): nat { x }
function P<A>(a: A, b: A): bool { true } function Q<A>(a: A, s: seq<A>): bool { true } function Ap<A, B>(f: A -> B, s: A): B { f(s) }  function Ms<A, B>(f: A -> B, s: seq<A>): seq<B>
function Fold<A, B>(f: (B, A) -> B, b: B, s: seq<A>): B function N2(x: nat, y: nat): nat { x + y } function E<A>(s: set<A>, a: A): bool { true }
method M(n: nat, i: int, s: seq<nat>, z: set<nat>) {  var y := Ms(N, [-1]); }",
        &[(4, 69)],
    ),
    (
        "function N(x: nat): nat { x }
function P<A>(a: A, b: A): bool { true } function Q<A>(a: A, s: seq<A>): bool { true } function Ap<A, B>(f: A -> B, s: A): B { f(s) }  function Ms<A, B>(f: A -> B, s: seq<A>): seq<B>
function Fold<A, B>(f: (B, A) -> B, b: B, s: seq<A>): B function N2(x: nat, y: nat): nat { x + y } function E<A>(s: set<A>, a: A): bool { true }
method M(n: nat, i: int, s: seq<nat>, z: set<nat>) {  var y := Fold(N2, 0, [-1]); }",
        &[(4, 75)],
    ),
    (
        "function N(x: nat): nat { x }
function P<A>(a: A, b: A): bool { true } function Q<A>(a: A, s: seq<A>): bool { true } function Ap<A, B>(f: A -> B, s: A): B { f(s) }  function Ms<A, B>(f: A -> B, s: seq<A>): seq<B>
function Fold<A, B>(f: (B, A) -> B, b: B, s: seq<A>): B function N2(x: nat, y: nat): nat { x + y } function E<A>(s: set<A>, a: A): bool { true }
method M(n: nat, i: int, s: seq<nat>, z: set<nat>) {  var y := Fold(N2, -1, s); }",
        &[(4, 72)],
    ),
    (
        "function N(x: nat): nat { x }
function P<A>(a: A, b: A): bool { true } function Q<A>(a: A, s: seq<A>): bool { true } function Ap<A, B>(f: A -> B, s: A): B { f(s) }  function Ms<A, B>(f: A -> B, s: seq<A>): seq<B>
function Fold<A, B>(f: (B, A) -> B, b: B, s: seq<A>): B function N2(x: nat, y: nat): nat { x + y } function E<A>(s: set<A>, a: A): bool { true }
method M(n: nat, i: int, s: seq<nat>, z: set<nat>) {  var y := Fold(N2, i, s); }",
        &[(4, 68)],
    ),
    (
        "function N(x: nat): nat { x }
function P<A>(a: A, b: A): bool { true } function Q<A>(a: A, s: seq<A>): bool { true } function Ap<A, B>(f: A -> B, s: A): B { f(s) }  function Ms<A, B>(f: A -> B, s: seq<A>): seq<B>
function Fold<A, B>(f: (B, A) -> B, b: B, s: seq<A>): B function N2(x: nat, y: nat): nat { x + y } function E<A>(s: set<A>, a: A): bool { true }
method M(n: nat, i: int, s: seq<nat>, z: set<nat>) {  var y := Q(i, s); }",
        &[],
    ),
    (
        "function N(x: nat): nat { x }
function P<A>(a: A, b: A): bool { true } function Q<A>(a: A, s: seq<A>): bool { true } function Ap<A, B>(f: A -> B, s: A): B { f(s) }  function Ms<A, B>(f: A -> B, s: seq<A>): seq<B>
function Fold<A, B>(f: (B, A) -> B, b: B, s: seq<A>): B function N2(x: nat, y: nat): nat { x + y } function E<A>(s: set<A>, a: A): bool { true }
method M(n: nat, i: int, s: seq<nat>, z: set<nat>) {  var y := Ap(N, (-1)); }",
        &[(4, 70)],
    ),
];

/// The declarations for [`NATURAL_VALUES`] and [`INTEGER_VALUES`].
const VALUE_DECLARATIONS: &str = "datatype O<T> = N0 | S0(v: T)
function Id<T>(x: T): T { x } function P2<T>(a: T, b: T): T { a } function Sq<T>(x: T): seq<T> { [x] } function Hd<T>(s: seq<T>): T requires |s| > 0 { s[0] }
method Put<T>(x: T) returns (r: T) ensures r == x { r := x; }
method M(x: int, n: nat, b: bool, q: seq<nat>, w: set<nat>, m: map<int, nat>) requires w != {} && |q| > 0 && 1 in m { ";

/// Values that give a variable a type with `nat`, and what this type says about each such value.
const NATURAL_VALUES: &[(&str, &str)] = &[
    ("seq(3, i => q[0])[0]", "r >= 0"),
    ("map[1 := q[0]][1]", "r >= 0"),
    ("map[1 := q[0] + 0][1]", "r >= 0"),
    ("map[1 := Id(n)][1]", "r >= 0"),
    ("map[1 := 2][2 := q[0]][1]", "r >= 0"),
    ("map[1 := (q[0], 1).0][1]", "r >= 0"),
    ("if b then q[0] else 0", "r >= 0"),
    ("q[0] + 0", "r >= 0"),
    ("Id([n][0])", "r >= 0"),
    ("Id([n, 1][0])", "r >= 0"),
    ("m[1]", "r >= 0"),
    ("[n][0]", "r >= 0"),
    ("P2(n, 1)", "r >= 0"),
    ("P2(1, n)", "r >= 0"),
    ("Id(Id(n))", "r >= 0"),
    ("var k := Id(n); k", "r >= 0"),
    ("Id(var k := n; k)", "r >= 0"),
    ("Id(m[1])", "r >= 0"),
    ("Id(q[0])", "r >= 0"),
    ("Hd([n])", "r >= 0"),
    ("Hd(q)", "r >= 0"),
    ("Hd([n, 1])", "r >= 0"),
    ("m[1 := n][1]", "r >= 0"),
    ("q[0 := 3][0]", "r >= 0"),
    ("([n] + [1])[0]", "r >= 0"),
    ("[Id(n)][0]", "r >= 0"),
    ("[n, 1]", "|r| > 0 ==> r[0] >= 0"),
    ("[1, n]", "|r| > 0 ==> r[0] >= 0"),
    ("Sq(n)", "|r| > 0 ==> r[0] >= 0"),
    ("if b then [n] else [n]", "|r| > 0 ==> r[0] >= 0"),
    ("if b then [n] else []", "|r| > 0 ==> r[0] >= 0"),
    ("if b then q else [1]", "|r| > 0 ==> r[0] >= 0"),
    ("if b then q else q", "|r| > 0 ==> r[0] >= 0"),
    ("Id([n])", "|r| > 0 ==> r[0] >= 0"),
    ("[n] + [1]", "|r| > 0 ==> r[0] >= 0"),
    ("q + [1]", "|r| > 0 ==> r[0] >= 0"),
    ("q[0 := 1]", "|r| > 0 ==> r[0] >= 0"),
    ("Id(q)", "|r| > 0 ==> r[0] >= 0"),
    (
        "match b case true => q case false => q",
        "|r| > 0 ==> r[0] >= 0",
    ),
    ("[Id(n)]", "|r| > 0 ==> r[0] >= 0"),
    ("[P2(n, 1)]", "|r| > 0 ==> r[0] >= 0"),
    ("[m[1]]", "|r| > 0 ==> r[0] >= 0"),
    ("[S0(n).v]", "|r| > 0 ==> r[0] >= 0"),
    ("if b then m else m", "1 in r ==> r[1] >= 0"),
    ("m[2 := 1]", "1 in r ==> r[1] >= 0"),
    ("{n}", "forall e :: e in r ==> e >= 0"),
    ("{n, 1}", "forall e :: e in r ==> e >= 0"),
    ("multiset{n}", "forall e :: e in r ==> e >= 0"),
    ("(n, 1)", "r.0 >= 0"),
    ("(Id(n), 1)", "r.0 >= 0"),
    ("([n][0], 1)", "r.0 >= 0"),
    ("(m[1], 1)", "r.0 >= 0"),
    ("S0(n)", "r.S0? ==> r.v >= 0"),
    ("S0(Id(n))", "r.S0? ==> r.v >= 0"),
    ("Put(n)", "r >= 0"),
    ("Put([n][0])", "r >= 0"),
    ("Put(Id(n))", "r >= 0"),
];

/// Values that give a variable a type with `int`, so that the claim does not hold.
const INTEGER_VALUES: &[(&str, &str)] = &[
    ("seq(3, i => n)[0]", "r >= 0"),
    ("(seq(3, i => n) + [1])[0]", "r >= 0"),
    ("map[1 := q[0] + n][1]", "r >= 0"),
    ("map[1 := n, 2 := q[0]][1]", "r >= 0"),
    ("if b then q[0] else n", "r >= 0"),
    ("map[1 := 2][2 := n][1]", "r >= 0"),
    ("[n + 1, n][0]", "r >= 0"),
    ("[if b then n else n, n][0]", "r >= 0"),
    ("[|q|, n][0]", "r >= 0"),
    ("if b then n else n", "r >= 0"),
    ("if b then n else 1", "r >= 0"),
    ("match b case true => n case false => n", "r >= 0"),
    ("P2(n, x)", "r >= 0"),
    ("P2(x, n)", "r >= 0"),
    ("P2(n + 1, n)", "r >= 0"),
    ("P2(n, n + 1)", "r >= 0"),
    ("P2(n, |q|)", "r >= 0"),
    ("P2(1, 1)", "r >= 0"),
    ("P2(n, if b then n else n)", "r >= 0"),
    ("P2(if b then n else n, n)", "r >= 0"),
    ("Id(Id(n + 1))", "r >= 0"),
    ("S0(n + 1).v", "r >= 0"),
    ("S0(if b then n else n).v", "r >= 0"),
    ("S0(1).v", "r >= 0"),
    ("Id(-n)", "r >= 0"),
    ("(n + 1, n).0", "r >= 0"),
    ("var k := n + 1; k", "r >= 0"),
    ("var k := if b then n else n; k", "r >= 0"),
    ("Id(|q|)", "r >= 0"),
    ("Hd([n + 1])", "r >= 0"),
    ("Hd([n, x])", "r >= 0"),
    ("Hd([if b then n else n])", "r >= 0"),
    ("map[1 := n, 2 := n][2]", "r >= 0"),
    ("Id(map[1 := n][1])", "r >= 0"),
    ("map[1 := n + 1][1]", "r >= 0"),
    ("([n] + [x])[0]", "r >= 0"),
    ("[if b then n else 1][0]", "r >= 0"),
    ("[map[1 := n][1]][0]", "r >= 0"),
    ("Id(if b then q[0] else n)", "r >= 0"),
    ("[n + 1, n]", "|r| > 0 ==> r[0] >= 0"),
    ("[n, n + 1]", "|r| > 0 ==> r[0] >= 0"),
    ("[if b then n else n, n]", "|r| > 0 ==> r[0] >= 0"),
    ("[|q|, n]", "|r| > 0 ==> r[0] >= 0"),
    ("[n, x]", "|r| > 0 ==> r[0] >= 0"),
    ("[x, n]", "|r| > 0 ==> r[0] >= 0"),
    ("[1]", "|r| > 0 ==> r[0] >= 0"),
    ("[n + 1]", "|r| > 0 ==> r[0] >= 0"),
    ("[if b then n else n]", "|r| > 0 ==> r[0] >= 0"),
    ("Sq(n + 1)", "|r| > 0 ==> r[0] >= 0"),
    ("Sq(1)", "|r| > 0 ==> r[0] >= 0"),
    ("Sq(if b then n else n)", "|r| > 0 ==> r[0] >= 0"),
    ("if b then q else [x]", "|r| > 0 ==> r[0] >= 0"),
    ("Id([n, x])", "|r| > 0 ==> r[0] >= 0"),
    ("Id([n + 1])", "|r| > 0 ==> r[0] >= 0"),
    ("[n] + [x]", "|r| > 0 ==> r[0] >= 0"),
    ("[n] + [n + 1]", "|r| > 0 ==> r[0] >= 0"),
    ("q + [x]", "|r| > 0 ==> r[0] >= 0"),
    ("q[0 := x]", "|r| > 0 ==> r[0] >= 0"),
    ("[Id(n + 1)]", "|r| > 0 ==> r[0] >= 0"),
    ("[map[1 := n][1]]", "|r| > 0 ==> r[0] >= 0"),
    ("map[1 := n]", "1 in r ==> r[1] >= 0"),
    ("map[1 := n, 2 := 1]", "1 in r ==> r[1] >= 0"),
    ("map[1 := 1, 2 := n]", "1 in r ==> r[1] >= 0"),
    ("map[1 := n, 2 := x]", "1 in r ==> r[1] >= 0"),
    ("map[1 := n + 1]", "1 in r ==> r[1] >= 0"),
    ("map[1 := if b then n else n]", "1 in r ==> r[1] >= 0"),
    ("map[1 := n + 1, 2 := n]", "1 in r ==> r[1] >= 0"),
    ("Id(map[1 := n])", "1 in r ==> r[1] >= 0"),
    ("m[2 := x]", "1 in r ==> r[1] >= 0"),
    ("map[n := 1]", "forall e :: e in r.Keys ==> e >= 0"),
    ("map[n := 1, 1 := 1]", "forall e :: e in r.Keys ==> e >= 0"),
    ("map[n := 1, x := 1]", "forall e :: e in r.Keys ==> e >= 0"),
    ("map[n + 1 := 1]", "forall e :: e in r.Keys ==> e >= 0"),
    ("{n, x}", "forall e :: e in r ==> e >= 0"),
    ("{n + 1}", "forall e :: e in r ==> e >= 0"),
    ("{if b then n else n}", "forall e :: e in r ==> e >= 0"),
    ("multiset{n, x}", "forall e :: e in r ==> e >= 0"),
    ("multiset{n + 1}", "forall e :: e in r ==> e >= 0"),
    ("(n + 1, 1)", "r.0 >= 0"),
    ("(if b then n else n, 1)", "r.0 >= 0"),
    ("(Id(n + 1), 1)", "r.0 >= 0"),
    ("S0(1)", "r.S0? ==> r.v >= 0"),
    ("S0(n + 1)", "r.S0? ==> r.v >= 0"),
    ("S0(if b then n else n)", "r.S0? ==> r.v >= 0"),
    ("S0([n, x][0])", "r.S0? ==> r.v >= 0"),
    ("Put(1)", "r >= 0"),
];

/// `h` accepts a function that `g` does not accept, so `g` has no precondition only for a part of
/// the arguments of `h`. Dafny also reports the value of `h`.
const PARTIAL_ARGUMENTS: &[&str] = &[
    "method M(g: (int -> int) -> int, x: int --> int) { var h: (int --> int) --> int := g; assert h.requires(x); }",
    "method M(g: O<int -> int> -> int, x: O<int --> int>) { var h: O<int --> int> --> int := g; assert h.requires(x); }",
    "method M(g: seq<int -> int> -> int, x: seq<int --> int>) { var h: seq<int --> int> --> int := g; assert h.requires(x); }",
    "method M(g: (int --> int) -> int, x: int ~> int) { var h: (int ~> int) --> int := g; assert h.requires(x); }",
    "method M(g: (nat -> int) -> int, x: int --> int) { var h: (int --> int) --> int := g; assert h.requires(x); }",
    "datatype Ph<T> = Ph(i: int) method M(g: Ph<nat> -> int, x: Ph<int>) { var h: Ph<int> --> int := g; assert h.requires(x); }",
    "type SP<T> = s: seq<int> | |s| < 9 method M(g: SP<nat> -> int, x: SP<int>) { var h: SP<int> --> int := g; assert h.requires(x); }",
];

/// A type variable keeps the subset type of an element of a collection, but it gets only the base
/// type from a declaration.
const ELEMENTS: &[Case] = &[
    (
        "type Even = x: int | x % 2 == 0\nmethod M(n: nat) { var a := new [1](_ => n); var r := a[0]; r := *; assert r >= 0; }",
        &[(2, 68)],
    ),
    (
        "type Even = x: int | x % 2 == 0\nmethod M(n: nat) { var a := new nat[1](_ => n); var r := a[0]; r := *; assert r >= 0; }",
        &[],
    ),
    (
        "type Even = x: int | x % 2 == 0\nmethod M(n: nat) { var a := new [2, 2]((_, _) => n); var r := a[0, 0]; r := *; assert r >= 0; }",
        &[(2, 79)],
    ),
    (
        "type Even = x: int | x % 2 == 0\nmethod M(q: seq<Even>) requires |q| > 0 { var a := new [1](_ => 2); a := new [1](i requires i == 0 => q[0]); var r := a[0]; r := *; assert r % 2 == 0; }",
        &[],
    ),
    (
        "type Even = x: int | x % 2 == 0\nmethod M(q: seq<Even>) requires |q| > 0 { var a := new [1](i requires i == 0 => q[0]); var r := a[0]; r := *; assert r % 2 == 0; }",
        &[],
    ),
    (
        "type Even = x: int | x % 2 == 0\nmethod M(q: seq<Even>) requires |q| > 0 { var r := map[1 := q[0]][1]; r := *; assert r % 2 == 0; }",
        &[],
    ),
    (
        "type Even = x: int | x % 2 == 0\nmethod M(q: seq<Even>, e: Even) requires |q| > 0 { var r := map[1 := q[0], 2 := e][1]; r := *; assert r % 2 == 0; }",
        &[(2, 95)],
    ),
    (
        "type Even = x: int | x % 2 == 0\nmethod M(e: Even) { var z := e; var r := map[1 := z][1]; r := *; assert r % 2 == 0; }",
        &[],
    ),
    (
        "type Even = x: int | x % 2 == 0\nmethod M(e: Even) { var z: Even := e; var r := map[1 := z][1]; r := *; assert r % 2 == 0; }",
        &[(2, 71)],
    ),
    (
        "type Even = x: int | x % 2 == 0\nmethod M(t: (Even, int)) { var r := map[1 := t.0][1]; r := *; assert r % 2 == 0; }",
        &[(2, 62)],
    ),
    (
        "type Even = x: int | x % 2 == 0\nmethod M(e: Even) { var r := map[1 := (e, 1).0][1]; r := *; assert r % 2 == 0; }",
        &[],
    ),
    (
        "type Even = x: int | x % 2 == 0\nmethod M(e: Even, a: array<Even>) { var b := new [1] [e]; var r := b[0]; r := *; assert r % 2 == 0; }",
        &[],
    ),
];

fn error_positions(src: &str) -> Vec<(usize, usize)> {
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
    run_with_options(&opts, Some(src.to_owned()), &mut out);
    let out = String::from_utf8_lossy(&out);
    let mut positions: Vec<(usize, usize)> = (out.lines())
        .filter_map(|line| {
            let (place, _) = line.split_once("): Error")?;
            let (line, column) = place.rsplit_once('(')?.1.split_once(',')?;
            Some((line.parse().ok()?, column.parse().ok()?))
        })
        .collect();
    positions.sort_unstable();
    positions
}

fn check(cases: &[Case]) {
    for (src, expected) in cases {
        assert_eq!(error_positions(src), *expected, "{src}");
    }
}

#[test]
fn an_element_of_a_collection_keeps_its_subset_type() {
    check(ELEMENTS);
}

#[test]
fn a_bound_variable_gives_its_base_type() {
    check(BOUND_VARIABLES);
}

#[test]
fn constraints_in_invariant_arguments_are_proof_obligations() {
    check(INVARIANT_ARGUMENTS);
}

#[test]
fn an_arrow_type_with_more_arguments_is_a_proof_obligation() {
    check(ARROW_PARAMETERS);
}

#[test]
fn a_number_does_not_decide_a_type_argument() {
    check(NUMBER_ARGUMENTS);
}

#[test]
fn a_value_gives_a_variable_its_type() {
    for (values, is_natural) in [(NATURAL_VALUES, true), (INTEGER_VALUES, false)] {
        for (value, claim) in values {
            let src = format!("{VALUE_DECLARATIONS}var r := {value}; r := *; assert {claim}; }}");
            assert_eq!(error_positions(&src).is_empty(), is_natural, "{value}");
        }
    }
}

#[test]
fn a_total_function_accepts_only_its_own_arguments() {
    for method in PARTIAL_ARGUMENTS {
        let column = method.find("assert").expect("an assertion");
        let src = format!("datatype O<T> = N0 | S0(v: T)\n{method}");
        let errors = error_positions(&src);
        let is_in_assert = |(line, at): &(usize, usize)| *line == 2 && *at >= column;
        assert!(errors.iter().any(is_in_assert), "{method}: {errors:?}");
    }
}
