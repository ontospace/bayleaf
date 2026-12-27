//! The number of type arguments. All texts and positions are the output of Dafny 4.11.0.

mod support;

use support::check;

#[test]
#[allow(clippy::too_many_lines)]
fn the_number_of_type_arguments_is_checked_w2_legacy() {
    check(
        false,
        &[
        (
            "datatype D<T> = D(T)
method M(d: D<int, int>) { }",
            &["2,12: Wrong number of type arguments (2 instead of 1) passed to datatype: D"],
        ),
        (
            "datatype D<T> = D(T)
method M(d: D) { }",
            &[],
        ),
        (
            "datatype D = D
method M(d: D<int>) { }",
            &["2,12: Wrong number of type arguments (1 instead of 0) passed to datatype: D"],
        ),
        (
            "class C<T> { }
method M(d: C, e: C<int, int>) { var f: C := d; var g: C<bool, int>; }",
            &["2,18: Wrong number of type arguments (2 instead of 1) passed to non-null type: C"],
        ),
        (
            "type T1<A> = seq<A>
type T2<A(0)>
type S<A> = x: seq<A> | true
method M(a: T1, b: T2, c: S) { }",
            &["4,19: type parameter (A) passed to type T2 must support auto-initialization (got _T0) (perhaps try declaring type parameter '_T0' on line 4 as '_T0(0)', which says it can only be instantiated with a type that supports auto-initialization)"],
        ),
        (
            "type T1<A> = seq<A>
type T2 = T1
type T3 = T1<int, int>
type T4 = x: T1 | true",
            &["2,10: Wrong number of type arguments (0 instead of 1) passed to type synonym: T1", "3,10: Wrong number of type arguments (2 instead of 1) passed to type synonym: T1", "4,13: Wrong number of type arguments (0 instead of 1) passed to type synonym: T1"],
        ),
        (
            "newtype N<T> = x: int | true
newtype M<+T> = N",
            &["2,16: Wrong number of type arguments (0 instead of 1) passed to newtype: N"],
        ),
        (
            "newtype N<T> = int
newtype M = N<int, int>
function F(m: N): N { m }",
            &["2,12: Wrong number of type arguments (2 instead of 1) passed to newtype: N"],
        ),
        (
            "trait Q<T> { }
class C extends Q { }
class D extends Q<int, int> { }
trait R extends Q { }",
            &["2,16: Wrong number of type arguments (0 instead of 1) passed to non-null type: Q", "3,16: Wrong number of type arguments (2 instead of 1) passed to non-null type: Q", "4,16: Wrong number of type arguments (0 instead of 1) passed to non-null type: Q"],
        ),
        (
            "datatype D<T> = N | D(d: D)",
            &[],
        ),
        (
            "datatype D<T> = N | D(d: D)
function F<T>(x: D): D { x }
method M() returns (r: D) { r := N; }",
            &[],
        ),
        (
            "class C<T> { constructor () {} }
method M() { var c := new C(); }",
            &["2,17: the type of this variable is underspecified", "2,26: type parameter 'T' (inferred to be '?') to the constructor '_ctor' could not be determined"],
        ),
        (
            "class C<T> { constructor () {} }
method M() { var c: C := new C(); var d: C<int> := new C<int, int>(); }",
            &["2,51: new can be applied only to class types (got C<int, int>)", "2,55: Wrong number of type arguments (2 instead of 1) passed to non-null type: C"],
        ),
        (
            "method M(s: seq, t: set, m: map<int>, u: multiset, w: map, i: imap, j: iset) { }",
            &["1,31: map type expects two type arguments"],
        ),
        (
            "method M(s: seq<int, int>, a: array<int, int>, b: array, n: array2) { }",
            &["1,15: seq type expects only one type argument"],
        ),
        (
            "method M() { var s: seq := [1]; var m: map := map[1 := 2]; var a: array := new int[2]; }",
            &[],
        ),
        (
            "module A { datatype D<T> = D(T) }
module B { import A  method M(d: A.D, e: A.D<int, int>) { } }",
            &["2,43: Wrong number of type arguments (2 instead of 1) passed to datatype: D"],
        ),
        (
            "function F<T>(x: T): T { x }
method M() { var x := F<int, int>(3); assert x == x; }",
            &["2,22: function 'F' expects 1 type argument (got 2)"],
        ),
        (
            "type T<A>
method M<T>(x: T<int>) { }",
            &["2,15: Type parameter expects no type arguments: T"],
        ),
        (
            "const c: seq := [1]
const m: map := map[1 := 2]
class K { var s: set  const a: array }",
            &["1,6: Wrong number of type arguments (0 instead of 1) passed to type: seq", "2,6: Wrong number of type arguments (0 instead of 2) passed to type: map", "3,14: Wrong number of type arguments (0 instead of 1) passed to type: set", "3,31: Wrong number of type arguments (0 instead of 1) passed to non-null type: array"],
        ),
        (
            "type T = seq
newtype N = s: seq | true
type U = s: map | true witness *",
            &["1,5: Wrong number of type arguments (0 instead of 1) passed to type: seq", "2,8: Wrong number of type arguments (0 instead of 1) passed to type: seq", "3,5: Wrong number of type arguments (0 instead of 2) passed to type: map"],
        ),
        (
            "datatype E<A, B> = E(a: A, b: B)
datatype D<T> = D(e: E)
function F<T>(e: E): int { 1 }
method M<T, U>(e: E, m: map) { }",
            &["2,21: Wrong number of type arguments (0 instead of 2) passed to datatype: E", "3,17: Wrong number of type arguments (0 instead of 2) passed to datatype: E"],
        ),
        (
            "datatype D<T> = D(m: map)
function F<T>(e: map): int { 1 }",
            &["1,18: Wrong number of type arguments (0 instead of 2) passed to type: map", "2,14: Wrong number of type arguments (0 instead of 2) passed to type: map"],
        ),
        (
            "type O<A>
codatatype Co<A> = Co
class K<A> { }
trait R<A> { }
trait R1<A> extends object { }
type Sub<A> = x: int | true
method M(a: O<int, int>, b: Co<int, int>, c: K?<int, int>, d: R<int, int>, e: R1?<int, int>, f: Sub<int, int>, g: R1<int, int>) { }",
            &["7,12: Wrong number of type arguments (2 instead of 1) passed to abstract type: O", "7,28: Wrong number of type arguments (2 instead of 1) passed to codatatype: Co", "7,45: Wrong number of type arguments (2 instead of 1) passed to class: K?", "7,62: Wrong number of type arguments (2 instead of 1) passed to non-null type: R", "7,78: Wrong number of type arguments (2 instead of 1) passed to trait: R1?", "7,96: Wrong number of type arguments (2 instead of 1) passed to subset type: Sub", "7,114: Wrong number of type arguments (2 instead of 1) passed to non-null type: R1"],
        ),
        (
            "function F<T>(x: T): T { x }
function G(x: int): int { x }
method M<T, U>(x: T, y: U) { }
lemma L(x: int) { }
class K { var f: int  constructor <T>(t: T) { }  constructor N(t: int) { } }
method Q(k: K) { M<int>(1, 2); L<int>(3); var a := G<int>(3); var b := k.f<int>; var c := new K<int>(3); var d := new K.N<int>(3); var e := F<int, int>; }",
            &["6,17: method 'M' expects 2 type arguments (got 1)", "6,31: method 'L' expects 0 type arguments (got 1)", "6,51: function 'G' expects 0 type arguments (got 1)", "6,73: a field (f) does not take any type arguments (got 1)", "6,90: new can be applied only to class types (got K<int>)", "6,94: Wrong number of type arguments (1 instead of 0) passed to non-null type: K", "6,118: method 'N' expects 0 type arguments (got 1)", "6,140: function 'F' expects 1 type argument (got 2)"],
        ),
        (
            "datatype D<T> = N | S(x: T) { function F(): int { 1 } static function G<U>(u: U): int { 2 } }
method M(d: D<int>) { var a := D.N; var b := D<int, int>.N; var c := D<int>.S<int>(3); var e := D<int>.G<int, bool>(3); var f := d.F<int>(); var g := D.S<int>(3); }",
            &["2,45: Wrong number of type arguments (2 instead of 1) passed to datatype: D", "2,76: datatype constructor does not take any type parameters ('S')", "2,103: function 'G' expects 1 type argument (got 2)", "2,131: function 'F' expects 0 type arguments (got 1)", "2,152: datatype constructor does not take any type parameters ('S')"],
        ),
        (
            "datatype D<T> = N
method M(x: int) { var q := forall d: D<int, int> :: d == d; var r := (d: D<int, int>) => 1; var s := set d: D<int,int> | d in {}; assert x is D<int,int>; var a := new D<int, int>[3]; }",
            &["2,38: Wrong number of type arguments (2 instead of 1) passed to datatype: D", "2,74: Wrong number of type arguments (2 instead of 1) passed to datatype: D", "2,109: Wrong number of type arguments (2 instead of 1) passed to datatype: D", "2,140: type test for type 'D<int, int>' must be from an expression assignable to it (got 'int')", "2,143: Wrong number of type arguments (2 instead of 1) passed to datatype: D", "2,168: Wrong number of type arguments (2 instead of 1) passed to datatype: D"],
        ),
        (
            "datatype D<T> = N
method M(x: int) returns (d: D<D<int, int>>) decreases (var z: D<int, int> := N; 1) { }
iterator I(d: D<int, int>) yields (e: D<int, int>) { }
const c: D<int, int> := N
const c2: D := N
class A { var d: D<int, int> var e: D }",
            &["2,31: Wrong number of type arguments (2 instead of 1) passed to datatype: D", "3,14: Wrong number of type arguments (2 instead of 1) passed to datatype: D", "3,38: Wrong number of type arguments (2 instead of 1) passed to datatype: D", "4,9: Wrong number of type arguments (2 instead of 1) passed to datatype: D", "5,10: Wrong number of type arguments (0 instead of 1) passed to datatype: D", "6,17: Wrong number of type arguments (2 instead of 1) passed to datatype: D", "6,36: Wrong number of type arguments (0 instead of 1) passed to datatype: D"],
        ),
        (
            "module A { trait T<X> { function F(x: seq<X>): int { 1 } method M(d: D<int, int>) { } } datatype D<T> = N }
module B refines A { method N(d: D<int, int>) { } }
module C { import opened A  class K extends T<int> { } }",
            &["1,69: Wrong number of type arguments (2 instead of 1) passed to datatype: D", "1,69: Wrong number of type arguments (2 instead of 1) passed to datatype: D", "2,33: Wrong number of type arguments (2 instead of 1) passed to datatype: D"],
        ),
        (
            "class C<T> { static function F(): int { 1 } static method M<U>() { } static const c: int := 1 }
trait R<T> { static function F(): int { 1 } }
type O<A> { static function F(): int { 1 } }
newtype N<A> = int { static function F(): int { 1 } }
type S<A> = seq<A>
method Q() { var a := C<int, int>.F(); C<int, int>.M(); C<int>.M<int, int>(); var b := C<int,int>.c; var d := R<int,int>.F(); var e := O<int,int>.F(); var f := N<int,int>.F(); }",
            &["6,22: Wrong number of type arguments (2 instead of 1) passed to non-null type: C", "6,39: Wrong number of type arguments (2 instead of 1) passed to non-null type: C", "6,63: method 'M' expects 1 type argument (got 2)", "6,87: Wrong number of type arguments (2 instead of 1) passed to non-null type: C", "6,110: Wrong number of type arguments (2 instead of 1) passed to non-null type: R", "6,135: Wrong number of type arguments (2 instead of 1) passed to abstract type: O", "6,160: Wrong number of type arguments (2 instead of 1) passed to newtype: N"],
        ),
        (
            "method M(a: array<int, int>) { }",
            &["1,12: Wrong number of type arguments (2 instead of 1) passed to non-null type: array"],
        ),
        (
            "method M(a: array?<int, int>, b: array2<int, int>) { }
class K { var a: array?  var b: array2 }",
            &["1,12: Wrong number of type arguments (2 instead of 1) passed to array type: array?", "1,33: Wrong number of type arguments (2 instead of 1) passed to non-null type: array2", "2,17: Wrong number of type arguments (0 instead of 1) passed to array type: array?", "2,32: Wrong number of type arguments (0 instead of 1) passed to non-null type: array2"],
        ),
        (
            "module A { class C<T> { static function F(): int { 1 } } function G<T>(): int { 1 } datatype D<T> = N method M<T>() { } }
module B { import A  method Q() { var a := A.C<int, int>.F(); var b := A.G<int, int>(); var c := A.D<int, int>.N; A.M<int, int>(); var d := A.N<int>; } }",
            &["2,45: Wrong number of type arguments (2 instead of 1) passed to non-null type: C", "2,73: function 'G' expects 1 type argument (got 2)", "2,99: Wrong number of type arguments (2 instead of 1) passed to datatype: D", "2,116: method 'M' expects 1 type argument (got 2)", "2,142: datatype constructor does not take any type parameters ('N')"],
        ),
        (
            "class C<T> { var x: T constructor () }
method M() { var c := new C<int, int>(); var d := new C<int, int>; var e := new int<int>[2]; }",
            &["2,83: this symbol not expected in VarDeclStatement"],
        ),
        (
            "datatype D = D(x: int)
method M(d: D) { var a := D<int>(3); var b := D<int>.D(3); var c := D.D<int>(3); match d case D(x) => var z := d.x<int>; }",
            &["2,26: datatype constructor does not take any type parameters ('D')", "2,46: Wrong number of type arguments (1 instead of 0) passed to datatype: D", "2,70: datatype constructor does not take any type parameters ('D')", "2,113: a field (x) does not take any type arguments (got 1)"],
        ),
        (
            "codatatype S<A> = S(a: A, s: S)
greatest predicate P<A>(s: S<A>) { P<A, A>(s.s) }
greatest lemma L<A>(s: S<A>) ensures P<int, int>(s) { L<A, A>(s.s); L#<A, A>[_k - 1](s.s); }",
            &["2,35: function 'P' expects 1 type argument (got 2)", "3,37: function 'P' expects 1 type argument (got 2)", "3,49: incorrect argument type for greatest predicate parameter 's' (expected S<int>, found S<A>) (non-variant type parameter would require int = A)", "3,54: method 'L' expects 1 type argument (got 2)", "3,68: method 'L#' expects 1 type argument (got 2)"],
        ),
        ],
    );
}

#[test]
fn the_number_of_type_arguments_is_checked_w2_refresh() {
    check(
        true,
        &[
        (
            "datatype D<T> = N | S(x: T) { function F(): int { 1 } static function G<U>(u: U): int { 2 } }
method M(d: D<int>) { var a: D := D<int>.N; var b := D<int, int>.N; var c := D<int>.S<int>(3); var e := D<int>.G<int, bool>(3); var f := d.F<int>(); var g := D.S<int>(3); }",
            &["2,53: Wrong number of type arguments (2 instead of 1) passed to datatype: D", "2,84: datatype constructor does not take any type parameters ('S')", "2,111: function 'G' expects 1 type argument (got 2)", "2,139: function 'F' expects 0 type arguments (got 1)", "2,160: datatype constructor does not take any type parameters ('S')"],
        ),
        ],
    );
}

#[test]
fn the_number_of_type_arguments_is_checked_w3_legacy() {
    check(
        false,
        &[
            (
                "method M(d: Zz) { var x: int := true; }",
                &[
                    "1,12: Type or type parameter is not declared in this scope: Zz (did you forget to qualify a name or declare a module import 'opened'?) (note that names in outer modules are not visible in contained modules)",
                ],
            ),
            (
                "method M(d: int) { var x: int := true; }
module A { method M(d: Zz) { var x: int := true; } }",
                &[
                    "2,7: not resolving module '_module' because there were errors in resolving its nested module 'A'",
                    "2,23: Type or type parameter is not declared in this scope: Zz (did you forget to qualify a name or declare a module import 'opened'?) (note that names in outer modules are not visible in contained modules)",
                ],
            ),
            (
                "method M(d: Zz) { var x: int := true; }
module A { method M() { var x: int := true; } }",
                &[
                    "2,7: not resolving module '_module' because there were errors in resolving its nested module 'A'",
                    "2,35: RHS (of type bool) not assignable to LHS (of type int)",
                ],
            ),
            (
                "datatype D<T> = N
method M(d: D<int, int>) { var x: int := true; }
module A { method M() { var x: int := true; } }",
                &[
                    "3,7: not resolving module '_module' because there were errors in resolving its nested module 'A'",
                    "3,35: RHS (of type bool) not assignable to LHS (of type int)",
                ],
            ),
            (
                "datatype D<T> = N(x: D<T, T>)
method M() { var x: int := true; }
module A { method M() { var x: int := true; } }",
                &[
                    "3,7: not resolving module '_module' because there were errors in resolving its nested module 'A'",
                    "3,35: RHS (of type bool) not assignable to LHS (of type int)",
                ],
            ),
        ],
    );
}

#[test]
fn the_number_of_type_arguments_is_checked_w4_legacy() {
    check(
        false,
        &[
        (
            "type B<A> = f: A -> int | true witness *
method M() { print W(1); }
ghost function W(x: int): int { x }",
            &["2,20: a call to a ghost function is allowed only in specification contexts (consider declaring the function without the 'ghost' keyword)"],
        ),
        (
            "type B<A> = f: A -> int | true witness *
class C { var x: B<int> }
type N = C",
            &["1,15: formal type parameter 'A' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'A' as '-A' or '!A')"],
        ),
        (
            "trait YT<W> extends object { }
class Y extends YT<Y? -> nat> { }
class Z extends YT<Z -> nat> { }
class X extends YT<int -> X?> { }
class V<T> extends YT<V?<int -> T>> { }
class U<T> extends YT<U?<T -> int>> { }",
            &["6,25: formal type parameter 'T' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'T' as '-T' or '!T')"],
        ),
        (
            "trait YT<W> { }
trait Y extends YT<Y -> nat> { }",
            &[],
        ),
        (
            "datatype Color = White | Gray(int)
datatype PC<X, Y> = Blue | Red(X) | Green(Y)
method M() { var w := White<int>; var b := Blue<int>; var g := Gray<int>(2); var r := Red<int>(3); var s := PC.Red<int>(3); }",
            &["3,22: datatype constructor does not take any type parameters ('White')", "3,43: datatype constructor does not take any type parameters ('Blue')", "3,63: datatype constructor does not take any type parameters ('Gray')", "3,86: datatype constructor does not take any type parameters ('Red')", "3,111: datatype constructor does not take any type parameters ('Red')"],
        ),
        (
            "module A { export provides T, S, O, D, F  type T<A> = seq<A>  type S<A(!new)> = x: A | true witness *  type O<A>  datatype D<A> = D  function F(): T { [] } }
module B { import A
  method M(a: A.T<int>, b: A.S<int>, c: A.O<int>, d: A.D<int>) { } }
module C { import A
  method M(a: A.T<int, int>, b: A.S<int, int>, c: A.O<int, int>, d: A.D<int, int>) { } }
module D { import A
  method M(a: A.T, b: A.S, c: A.O, d: A.D) { } }",
            &["5,16: Wrong number of type arguments (2 instead of 1) passed to type synonym: T", "5,34: Wrong number of type arguments (2 instead of 1) passed to subset type: S", "5,52: Wrong number of type arguments (2 instead of 1) passed to abstract type: O", "5,70: Wrong number of type arguments (2 instead of 1) passed to datatype: D", "7,24: type parameter (A) passed to type S must contain no references (got _T0) (perhaps try declaring type parameter '_T0' on line 7 as '_T0(!new)', which says it can only be instantiated with a type that contains no references)"],
        ),
        (
            "class K { constructor Init<A(==), B(0)>() { }  constructor P<A(0)>(a: A) { } }
codatatype S = M(S)
class C { constructor () { } }
method M(c: C) { var a := new K.Init<S, int>(); var b := new K.Init<int, C>(); var d := new K.P<C>(c); var e := new K.P(c); var f := new K.P<int>(true); var g := new K.Init(); }",
            &["4,146: incorrect argument type for constructor parameter 'a' (expected int, found bool)"],
        ),
        (
            "class A { var f: int -> int  var c: C }
class C { constructor () { } }
type S<T> = f: T -> int | true witness *",
            &["3,15: formal type parameter 'T' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'T' as '-T' or '!T')"],
        ),
        ],
    );
}

#[test]
fn the_number_of_type_arguments_is_checked_w4_refresh() {
    check(
        true,
        &[
        (
            "trait YT<W> { }
trait Y extends YT<Y -> nat> { }
datatype D extends YT<D -> nat> = D
newtype N extends YT<N -> nat> = int
type O extends YT<O -> nat>",
            &["4,10: newtype extending traits is not fully supported (specifically, compilation of such types is not supported); to use them for verification only, use --general-traits=full"],
        ),
        (
            "datatype Color = White | Gray(int)
datatype PC<X, Y> = Blue | Red(X) | Green(Y)
method M() { var w := White<int>; var b := Blue<int>; var g := Gray<int>(2); var r := Red<int>(3); var s := PC.Red<int>(3); }",
            &["3,22: datatype constructor does not take any type parameters ('White')", "3,43: datatype constructor does not take any type parameters ('Blue'); did you perhaps mean to write 'PC<int>.Blue'?", "3,63: datatype constructor does not take any type parameters ('Gray')", "3,86: datatype constructor does not take any type parameters ('Red'); did you perhaps mean to write 'PC<int>.Red'?", "3,111: datatype constructor does not take any type parameters ('Red')"],
        ),
        ],
    );
}
