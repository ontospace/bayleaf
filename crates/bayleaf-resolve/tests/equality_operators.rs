//! Operators that need equality. All texts and positions are the output of Dafny 4.11.0.

mod support;

use support::check;

#[test]
#[allow(clippy::too_many_lines)]
fn the_operands_support_equality_w24() {
    check(
        false,
        &[
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Has<T>(a: seq<T>, x: T) { x in a }",
            &["9,41: in can only be applied to expressions of sequence types that support equality (got seq<T>) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Has<T>(a: seq<T>, x: T) { x !in a }",
            &["9,42: !in can only be applied to expressions of sequence types that support equality (got seq<T>) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Has<T>(a: array<T>, x: T) reads a { x in a[..] }",
            &["9,52: in can only be applied to expressions of sequence types that support equality (got seq<T>) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Has<T(==)>(a: seq<T>, x: T) { x in a }",
            &[],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
ghost predicate Has<T>(a: seq<T>, x: T) { x in a && a == a && a <= a }",
            &[],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Eq<T>(a: T, x: T) { a == x }",
            &["9,30: == can only be applied to expressions of types that support equality (got T) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Eq<T>(a: T, x: T) { a != x }",
            &["9,30: != can only be applied to expressions of types that support equality (got T) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Eq<T>(a: seq<T>, x: seq<T>) { a <= x }",
            &["9,45: <= can only be applied to expressions of sequence types that support equality (got seq<T>) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Eq<T>(a: seq<T>, x: seq<T>) { a < x }",
            &["9,44: < can only be applied to expressions of sequence types that support equality (got seq<T>) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Eq<T>(a: seq<T>, x: seq<T>) { a == x }",
            &["9,40: == can only be applied to expressions of types that support equality (got seq<T>) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Eq<T>(a: O<T>, x: O<T>) { a == x }",
            &["9,36: == can only be applied to expressions of types that support equality (got O<T>) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Eq<T>(a: O<T>, x: O<T>, z: O<T>) { a == N0 || N0 == a || a == S0(a.v) }",
            &["9,67: == can only be applied to expressions of types that support equality (got O<T>) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Eq<T>(a: seq<T>, x: seq<T>) { a == [] || [] != a || [] <= a }",
            &["9,68: <= can only be applied to expressions of sequence types that support equality (got seq<T>) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Eq(a: Fn, x: Fn, f: int -> int) { a == x }",
            &["9,44: == can only be applied to expressions of types that support equality (got Fn)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Eq(a: Fn, x: Fn, f: int -> int) { f == f }",
            &["9,44: == can only be applied to expressions of types that support equality (got int ~> int)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Eq(a: Gh, x: Gh) { a == x }",
            &["9,29: == can only be applied to expressions of types that support equality (got Gh)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Eq(a: Gc, x: Gc) requires a.A? && x.A? { a == x }",
            &[],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Eq(a: Str, x: Str) { a == x }",
            &["9,31: == can only be applied to expressions of types that support equality (got Str)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Eq(a: Q, x: Q) { a == x }",
            &["9,27: == can only be applied to expressions of types that support equality (got Q) (perhaps try declaring abstract type 'Q' on line 7 as 'Q(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Eq(a: W, x: W) { a == x }",
            &[],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Eq<T>(a: C<T>, x: C<T>) { a == x }",
            &[],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Eq<K(==), T>(a: map<K, T>, x: map<K, T>, k: K) { k in a && a == x }",
            &["9,69: == can only be applied to expressions of types that support equality (got map<K, T>) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Eq<T>(a: (T, int), x: (T, int)) { a == x }",
            &["9,44: == can only be applied to expressions of types that support equality (got (T, int)) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
predicate Eq<T>(a: T, b: T, c: T) { a == b == c }",
            &["9,36: == can only be applied to expressions of types that support equality (got T) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)", "9,41: == can only be applied to expressions of types that support equality (got T) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
method M<T>(a: seq<T>, x: T) { if x in a { } var b := x in a; while x in a { } }",
            &["9,59: in can only be applied to expressions of sequence types that support equality (got seq<T>) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
method M<T>(a: seq<T>, x: T) { ghost var b := x in a; assert x in a; if * { assume {:axiom} x == x; } }",
            &[],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
method M<T>(a: seq<T>, x: T) { var b := forall y :: y in a ==> y == x; }",
            &["9,57: in can only be applied to expressions of sequence types that support equality (got seq<T>) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)", "9,63: == can only be applied to expressions of types that support equality (got T) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
method M<T>(a: seq<T>, x: T) requires |a| > 0 { var y :| y in a; var z :| z == x; }",
            &["9,62: in can only be applied to expressions of sequence types that support equality (got seq<T>) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)", "9,74: == can only be applied to expressions of types that support equality (got T) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
class D<T> { method M(a: seq<T>, x: T) { var b := x in a; } }",
            &["9,55: in can only be applied to expressions of sequence types that support equality (got seq<T>) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
datatype D<T> = D(x: T) { predicate P(y: T) { x == y } }",
            &["9,46: == can only be applied to expressions of types that support equality (got T) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
method M(s: seq<int -> int>, f: int -> int) { var b := f in s; }",
            &["9,60: in can only be applied to expressions of sequence types that support equality (got seq<int -> int>)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
method M<T>(x: T, s: seq<seq<T>>) { var b := [x] in s; }",
            &["9,52: in can only be applied to expressions of sequence types that support equality (got seq<seq<T>>) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
method M<T>(x: T) { match x case y => if y == x { } }",
            &[],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
method M<T>(a: multiset<int>, b: set<int>, x: T) { print a !! a, b !! b, a <= a, x == x, \"\\n\"; }",
            &["9,81: == can only be applied to expressions of types that support equality (got T) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype Fn = Fn(f: int -> int)
datatype O<T> = N0 | S0(v: T)
datatype Gh = Gh(ghost n: int, m: int)
datatype Gc = A(x: int) | ghost B(y: int)
class C<T> { var t: T constructor(t: T) { this.t := t; } }
codatatype Str = Cons(int, Str)
type Q  type W(==)
trait Tr { }
method M<T>(a: seq<T>, x: T) { calc { x in a; x in a; } var f := (y: T) => y == x; }",
            &["9,75: == can only be applied to expressions of types that support equality (got T) (perhaps try declaring type parameter 'T' on line 9 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        ],
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn the_operands_support_equality_w25() {
    check(
        false,
        &[
        (
            "datatype O<T> = N0 | S0(v: T)
class C<T> { var t: T var s: seq<T> constructor(t: T) { this.t := t; s := []; } function G(): T reads this { t } }
function Id<T>(x: T): T { x }
const fs: seq<int -> int>
predicate Has<T>(a: seq<T>, x: T) { x in a[1..] }",
            &["5,42: in can only be applied to expressions of sequence types that support equality (got seq<T>) (perhaps try declaring type parameter 'T' on line 5 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype O<T> = N0 | S0(v: T)
class C<T> { var t: T var s: seq<T> constructor(t: T) { this.t := t; s := []; } function G(): T reads this { t } }
function Id<T>(x: T): T { x }
const fs: seq<int -> int>
predicate Has<T>(a: seq<seq<T>>, x: T) requires |a| > 1 { x in a[0] }",
            &["5,64: in can only be applied to expressions of sequence types that support equality (got seq<T>) (perhaps try declaring type parameter 'T' on line 5 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype O<T> = N0 | S0(v: T)
class C<T> { var t: T var s: seq<T> constructor(t: T) { this.t := t; s := []; } function G(): T reads this { t } }
function Id<T>(x: T): T { x }
const fs: seq<int -> int>
predicate Has<T>(a: seq<seq<T>>, x: T) requires |a| > 1 { x in a[0] + a[1] }",
            &["5,68: in can only be applied to expressions of sequence types that support equality (got seq<T>) (perhaps try declaring type parameter 'T' on line 5 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype O<T> = N0 | S0(v: T)
class C<T> { var t: T var s: seq<T> constructor(t: T) { this.t := t; s := []; } function G(): T reads this { t } }
function Id<T>(x: T): T { x }
const fs: seq<int -> int>
predicate Has<T>(a: O<T>, x: T) requires a.S0? { a.v == x }",
            &["5,51: == can only be applied to expressions of types that support equality (got T) (perhaps try declaring type parameter 'T' on line 5 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype O<T> = N0 | S0(v: T)
class C<T> { var t: T var s: seq<T> constructor(t: T) { this.t := t; s := []; } function G(): T reads this { t } }
function Id<T>(x: T): T { x }
const fs: seq<int -> int>
predicate Has<T>(a: O<T>, x: T) requires a.S0? { x == a.v }",
            &["5,49: == can only be applied to expressions of types that support equality (got T) (perhaps try declaring type parameter 'T' on line 5 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype O<T> = N0 | S0(v: T)
class C<T> { var t: T var s: seq<T> constructor(t: T) { this.t := t; s := []; } function G(): T reads this { t } }
function Id<T>(x: T): T { x }
const fs: seq<int -> int>
predicate Has<T>(a: C<T>, x: T) reads a { a.t == x || x in a.s || x == a.G() || a.G() == x }",
            &["5,44: == can only be applied to expressions of types that support equality (got T) (perhaps try declaring type parameter 'T' on line 5 as 'T(==)', which says it can only be instantiated with a type that supports equality)", "5,61: in can only be applied to expressions of sequence types that support equality (got seq<T>) (perhaps try declaring type parameter 'T' on line 5 as 'T(==)', which says it can only be instantiated with a type that supports equality)", "5,66: == can only be applied to expressions of types that support equality (got T) (perhaps try declaring type parameter 'T' on line 5 as 'T(==)', which says it can only be instantiated with a type that supports equality)", "5,83: == can only be applied to expressions of types that support equality (got T) (perhaps try declaring type parameter 'T' on line 5 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype O<T> = N0 | S0(v: T)
class C<T> { var t: T var s: seq<T> constructor(t: T) { this.t := t; s := []; } function G(): T reads this { t } }
function Id<T>(x: T): T { x }
const fs: seq<int -> int>
predicate Has<T>(a: seq<T>, x: T) { Id(x) == x || Id<T>(x) == x }",
            &["5,38: == can only be applied to expressions of types that support equality (got T) (perhaps try declaring type parameter 'T' on line 5 as 'T(==)', which says it can only be instantiated with a type that supports equality)", "5,55: == can only be applied to expressions of types that support equality (got T) (perhaps try declaring type parameter 'T' on line 5 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype O<T> = N0 | S0(v: T)
class C<T> { var t: T var s: seq<T> constructor(t: T) { this.t := t; s := []; } function G(): T reads this { t } }
function Id<T>(x: T): T { x }
const fs: seq<int -> int>
predicate Has<T>(a: seq<T>, x: T, b: bool) { (x, 1) == (x, 2) || S0(x) == S0(x) || x in [x] }",
            &["5,45: == can only be applied to expressions of types that support equality (got (T, int)) (perhaps try declaring type parameter 'T' on line 5 as 'T(==)', which says it can only be instantiated with a type that supports equality)", "5,67: == can only be applied to expressions of types that support equality (got O<T>) (perhaps try declaring type parameter 'T' on line 5 as 'T(==)', which says it can only be instantiated with a type that supports equality)", "5,88: in can only be applied to expressions of sequence types that support equality (got seq<T>) (perhaps try declaring type parameter 'T' on line 5 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype O<T> = N0 | S0(v: T)
class C<T> { var t: T var s: seq<T> constructor(t: T) { this.t := t; s := []; } function G(): T reads this { t } }
function Id<T>(x: T): T { x }
const fs: seq<int -> int>
predicate Has<T>(m: map<int, T>, x: T, b: bool) requires 1 in m { m[1] == x || m[1 := x] == m || x in m.Values }",
            &["5,67: == can only be applied to expressions of types that support equality (got T) (perhaps try declaring type parameter 'T' on line 5 as 'T(==)', which says it can only be instantiated with a type that supports equality)", "5,80: == can only be applied to expressions of types that support equality (got map<int, T>) (perhaps try declaring type parameter 'T' on line 5 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype O<T> = N0 | S0(v: T)
class C<T> { var t: T var s: seq<T> constructor(t: T) { this.t := t; s := []; } function G(): T reads this { t } }
function Id<T>(x: T): T { x }
const fs: seq<int -> int>
predicate Has(i: int) requires 0 <= i < |fs| { fs[i] == fs[i] || fs[i] in fs || fs == fs }",
            &["5,49: == can only be applied to expressions of types that support equality (got int ~> int)", "5,74: in can only be applied to expressions of sequence types that support equality (got seq<int -> int>)", "5,80: == can only be applied to expressions of types that support equality (got seq<int -> int>)"],
        ),
        (
            "datatype O<T> = N0 | S0(v: T)
class C<T> { var t: T var s: seq<T> constructor(t: T) { this.t := t; s := []; } function G(): T reads this { t } }
function Id<T>(x: T): T { x }
const fs: seq<int -> int>
method M<T>(a: seq<T>, x: T) requires |a| > 0 { ghost var z :| z == x; var w := var y :| y == x; y; }",
            &["5,89: == can only be applied to expressions of types that support equality (got T) (perhaps try declaring type parameter 'T' on line 5 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype O<T> = N0 | S0(v: T)
class C<T> { var t: T var s: seq<T> constructor(t: T) { this.t := t; s := []; } function G(): T reads this { t } }
function Id<T>(x: T): T { x }
const fs: seq<int -> int>
method M<T>(a: seq<T>, x: T) requires |a| > 0 { var z :| z == x && z in a; }",
            &["5,57: == can only be applied to expressions of types that support equality (got T) (perhaps try declaring type parameter 'T' on line 5 as 'T(==)', which says it can only be instantiated with a type that supports equality)", "5,72: in can only be applied to expressions of sequence types that support equality (got seq<T>) (perhaps try declaring type parameter 'T' on line 5 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype O<T> = N0 | S0(v: T)
class C<T> { var t: T var s: seq<T> constructor(t: T) { this.t := t; s := []; } function G(): T reads this { t } }
function Id<T>(x: T): T { x }
const fs: seq<int -> int>
method M<T>(a: seq<T>, x: T) requires |a| > 0 { if z :| z == x { } var s := set t: int | t in [1] && x == x; }",
            &["5,101: == can only be applied to expressions of types that support equality (got T) (perhaps try declaring type parameter 'T' on line 5 as 'T(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "datatype O<T> = N0 | S0(v: T)
class C<T> { var t: T var s: seq<T> constructor(t: T) { this.t := t; s := []; } function G(): T reads this { t } }
function Id<T>(x: T): T { x }
const fs: seq<int -> int>
lemma M<T>(a: seq<T>, x: T) requires |a| > 0 { if x in a { } var z :| z == x; }",
            &[],
        ),
        (
            "datatype O<T> = N0 | S0(v: T)
class C<T> { var t: T var s: seq<T> constructor(t: T) { this.t := t; s := []; } function G(): T reads this { t } }
function Id<T>(x: T): T { x }
const fs: seq<int -> int>
method M<T>(a: seq<T>, x: T) requires x in a ensures x in a { while true invariant x in a decreases x in a { } }",
            &[],
        ),
        ],
    );
}

#[test]
fn the_operands_support_equality_w26() {
    check(
        false,
        &[
        (
            "module W { type ZT datatype D<T> = D(x: T) type S = seq<ZT> }
module V { import W predicate P(x: W.ZT) { x == x } }",
            &["2,43: == can only be applied to expressions of types that support equality (got W.ZT) (perhaps try declaring abstract type 'ZT' on line 1 as 'ZT(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "module W { type ZT datatype D<T> = D(x: T) type S = seq<ZT> }
module V { import opened W predicate P(x: ZT) { x == x } }",
            &["2,48: == can only be applied to expressions of types that support equality (got ZT) (perhaps try declaring abstract type 'ZT' on line 1 as 'ZT(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "module W { type ZT datatype D<T> = D(x: T) type S = seq<ZT> }
module V { import W predicate P(x: W.D<W.ZT>) { x == x } }",
            &["2,48: == can only be applied to expressions of types that support equality (got W.D<W.ZT>) (perhaps try declaring abstract type 'ZT' on line 1 as 'ZT(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "module W { type ZT datatype D<T> = D(x: T) type S = seq<ZT> }
module V { import W predicate P(x: W.S) { x == x } predicate Q(x: seq<W.ZT>) { x[0..] == x } }",
            &["2,42: == can only be applied to expressions of types that support equality (got seq<ZT>) (perhaps try declaring abstract type 'ZT' on line 1 as 'ZT(==)', which says it can only be instantiated with a type that supports equality)", "2,80: == can only be applied to expressions of types that support equality (got seq<W.ZT>) (perhaps try declaring abstract type 'ZT' on line 1 as 'ZT(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "module W { export provides ZT, S, D type ZT datatype D<T> = D(x: T) type S = seq<int> }
module V { import W predicate P(x: W.ZT, y: W.S) { x == x || y == y } }",
            &["2,51: == can only be applied to expressions of types that support equality (got W.ZT)", "2,61: == can only be applied to expressions of types that support equality (got W.S)"],
        ),
        (
            "module W { export reveals ZT, S, D, N type ZT datatype D<T> = D(x: T) type S = seq<ZT> type N = x: int | x > 0 witness 1 }
module V { import W predicate P(x: W.ZT, y: W.S, z: W.N) { x == x || y == y || z == z } }",
            &["2,59: == can only be applied to expressions of types that support equality (got W.ZT) (perhaps try declaring abstract type 'ZT' on line 1 as 'ZT(==)', which says it can only be instantiated with a type that supports equality)", "2,69: == can only be applied to expressions of types that support equality (got seq<ZT>) (perhaps try declaring abstract type 'ZT' on line 1 as 'ZT(==)', which says it can only be instantiated with a type that supports equality)"],
        ),
        (
            "method M<A>(q: seq<A>, a: A) { if a: A :| a in q { } if { case a: A :| a in q => } }",
            &[],
        ),
        ],
    );
}
