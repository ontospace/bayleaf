//! The checks of type arguments. All texts and positions are the output of Dafny 4.11.0.

use bayleaf_core::{DafnyOptions, GeneralTraits, SourceMap};
use bayleaf_resolve::resolve_units;
use bayleaf_syntax::load_program_with_includes;

/// Compares the errors of each program, as `line,column: text` in the order of the positions.
fn check(type_system_refresh: bool, cases: &[(&str, &[&str])]) {
    let opts = DafnyOptions {
        type_system_refresh,
        general_newtypes: false,
        general_traits: if type_system_refresh {
            GeneralTraits::Datatype
        } else {
            GeneralTraits::Legacy
        },
        ..DafnyOptions::default()
    };
    for (program, expected) in cases {
        let mut sources = SourceMap::new();
        let source = Some((*program).to_owned());
        let loaded = load_program_with_includes(&mut sources, &[], source, &opts);
        assert_eq!(loaded.diagnostics, Vec::new(), "{program}");
        let diagnostics = resolve_units(&loaded.units, &opts)
            .err()
            .unwrap_or_default();
        let mut errors: Vec<(u32, u32, String)> = (diagnostics.into_iter())
            .map(|d| {
                let file = sources.get(d.span.file).expect("the file of an error");
                let at = file.line_col(d.span.start);
                (at.line, at.col_zero_based, d.message)
            })
            .collect();
        errors.sort();
        let errors: Vec<String> = errors
            .into_iter()
            .map(|(line, column, message)| format!("{line},{column}: {message}"))
            .collect();
        assert_eq!(errors, *expected, "{program}");
    }
}

#[test]
fn arguments_of_a_synonym_are_checked() {
    check(
        false,
        &[
            (
                "type W<T(==)> = seq<T>
method M(w: W<int -> int>) { }",
                &[
                    "2,12: type parameter (T) passed to type W must support equality (got int -> int)",
                ],
            ),
            (
                "type W<T(==)> = seq<T>
datatype E = E(w: seq<W<int -> int>>)",
                &[
                    "2,22: type parameter (T) passed to type W must support equality (got int -> int)",
                ],
            ),
            (
                "type W<T(0)> = seq<T>
class K { }
method M() { var w: W<K>; }",
                &[
                    "3,20: type parameter (T) passed to type W must support auto-initialization (got K)",
                ],
            ),
            (
                "type W<T(==)> = seq<T>
type V = W<int -> int>",
                &[
                    "2,9: type parameter (T) passed to type W must support equality (got int -> int)",
                ],
            ),
        ],
    );
}

#[test]
fn the_text_names_the_parameter_and_its_declaration() {
    check(
        false,
        &[
            (
                "datatype D<T(==)> = D(T)
class K { }
method M(d: D<int -> int>) { }",
                &[
                    "3,12: type parameter (T) passed to type D must support equality (got int -> int)",
                ],
            ),
            (
                "class K { }
method P<A, B(0)>(a: A) { }
method M() { P<int, K>(3); }",
                &[
                    "3,22: type parameter 1 (B) passed to method P must support auto-initialization (got K)",
                ],
            ),
            (
                "class K { }
lemma L<T(!new)>(t: T) { }
method M(k: K) { L(k); }",
                &["3,18: type parameter (T) passed to lemma L must contain no references (got K)"],
            ),
            (
                "class K { }
function F<T(00)>(): int { 0 }
method M() { var x := F<K>(); }",
                &["3,26: type parameter (T) passed to function F must be nonempty (got K)"],
            ),
            (
                "method P<T(==)>(t: T) { }
method M<U>(u: U) { P(u); }",
                &[
                    "2,21: type parameter (T) passed to method P must support equality (got U) (perhaps try declaring type parameter 'U' on line 2 as 'U(==)', which says it can only be instantiated with a type that supports equality)",
                ],
            ),
            (
                "method P<T(0)>(t: T) { }
type A
method M(a: A) { P(a); }",
                &[
                    "3,18: type parameter (T) passed to method P must support auto-initialization (got A) (perhaps try declaring abstract type 'A' on line 2 as 'A(0)', which says it can only be instantiated with a type that supports auto-initialization)",
                ],
            ),
            (
                "method P<T(==)>(t: T) { }
datatype D<X> = D(X)
method M<Y>(d: D<Y>, t: (int, Y)) { P(d); P(t); }",
                &[
                    "3,37: type parameter (T) passed to method P must support equality (got D<Y>) (perhaps try declaring type parameter 'Y' on line 3 as 'Y(==)', which says it can only be instantiated with a type that supports equality)",
                    "3,43: type parameter (T) passed to method P must support equality (got (int, Y)) (perhaps try declaring type parameter 'Y' on line 3 as 'Y(==)', which says it can only be instantiated with a type that supports equality)",
                ],
            ),
            (
                "method M<U>() { var s: set<U>; var m: map<U, int>; }",
                &[
                    "1,20: set argument type must support equality (got U) (perhaps try declaring type parameter 'U' on line 1 as 'U(==)', which says it can only be instantiated with a type that supports equality)",
                    "1,35: map domain type must support equality (got U) (perhaps try declaring type parameter 'U' on line 1 as 'U(==)', which says it can only be instantiated with a type that supports equality)",
                ],
            ),
        ],
    );
}

#[test]
fn the_position_is_the_name_or_the_parenthesis() {
    check(
        false,
        &[
            (
                "datatype D<T(==)> = D(T)
method M(s: seq<D<int -> int>>) returns (r: (int, D<int -> int>)) { }",
                &[
                    "2,16: type parameter (T) passed to type D must support equality (got int -> int)",
                    "2,50: type parameter (T) passed to type D must support equality (got int -> int)",
                ],
            ),
            (
                "class C<T(==)> { constructor () { } }
method M() { var c := new C<int -> int>(); }",
                &[
                    "2,26: type parameter (T) passed to type C must support equality (got int -> int)",
                    "2,26: type parameter (T) passed to type C must support equality (got int -> int)",
                ],
            ),
            (
                "function F<T(==)>(t: T): int { 0 }
method M(f: int -> int) { var x := 1 + F(f); var g := F<int -> int>; }",
                &[
                    "2,40: type parameter (T) passed to function F must support equality (got int -> int)",
                    "2,54: type parameter (T) passed to function F must support equality (got int -> int)",
                ],
            ),
            (
                "class C<T(==)> { static function F(): int { 0 } static const k: int := 0 }
method M() { var x := C<int -> int>.F(); }",
                &[
                    "2,22: type parameter (T) passed to type C must support equality (got int -> int)",
                ],
            ),
            (
                "class C<T> { static function F<U(==)>(): int { 0 } constructor Init<A(==)>() }
method M(c: C<int>) { var x := c.F<int -> int>(); }",
                &[
                    "2,46: type parameter (U) passed to function F must support equality (got int -> int)",
                ],
            ),
            (
                "class C { constructor Init<A(==)>() { } }
method M() { var c := new C.Init<int -> int>(); }",
                &[
                    "2,28: type parameter (A) passed to constructor Init must support equality (got int -> int)",
                ],
            ),
            (
                "trait T<X(==)> extends object { }
class C extends T<int -> int> { }",
                &[
                    "2,16: type parameter (X) passed to type T must support equality (got int -> int)",
                ],
            ),
            (
                "trait T<X(==)> extends object { }
method M(o: object) { var t := o as T<int -> int>; }",
                &[
                    "2,36: type parameter (X) passed to type T must support equality (got int -> int)",
                ],
            ),
        ],
    );
}

#[test]
fn ghost_code_needs_no_equality() {
    check(
        false,
        &[
            (
                "datatype D<T(==)> = D(T)
ghost method M(d: D<int -> int>) { var e := d; }",
                &[],
            ),
            (
                "datatype D<T(==)> = D(T)
method M(ghost d: D<int -> int>) requires d == d { ghost var e := d; assert e == d; }",
                &[],
            ),
            (
                "function F<T(==)>(): int { 0 }
method M() ensures F<int -> int>() == 0 { var x := F<int>(); }",
                &[],
            ),
            (
                "datatype D<T(==)> = D(T)
method M() { if m: D<int -> int> :| true { var x: D<int -> int>; } }",
                &[],
            ),
            (
                "function F<T(!new)>(): int
class K { }
iterator I() requires F<K>() == 0 { }",
                &[
                    "3,26: type parameter (T) passed to function F must contain no references (got K)",
                    "3,26: type parameter (T) passed to function F must contain no references (got K)",
                ],
            ),
        ],
    );
}

#[test]
fn the_need_for_equality_is_inferred() {
    check(
        false,
        &[
            (
                "method P<T>(s: set<T>) { }
method M() { P<int -> int>({}); }",
                &[
                    "2,26: type parameter (T) passed to method P must support equality (got int -> int)",
                    "2,27: set argument type must support equality (got int -> int)",
                ],
            ),
            (
                "datatype D<T> = D(s: set<T>)
method M(d: D<int -> int>) { }",
                &[
                    "2,12: type parameter (T) passed to type D must support equality (got int -> int)",
                ],
            ),
            (
                "type W<X(==)> = seq<X>
function F<T>(w: W<T>): int { 0 }
method M() { var x := F<int -> int>([]); }",
                &[
                    "3,35: type parameter (T) passed to function F must support equality (got int -> int)",
                ],
            ),
            (
                "datatype A<X> = A(b: B)
datatype B<Y> = B(a: A, s: set) | N
method M<Z>(a: A<Z>) { }",
                &[],
            ),
            (
                "datatype D<T(==)> = D(T)
method P(d: D) { }
method M(d: D<int>) { P(d); }",
                &[],
            ),
            (
                "module A { export provides D datatype D<T> = D(s: set<T>) }",
                &[
                    "1,47: set argument type must support equality (got T) (perhaps try declaring type parameter 'T' on line 1 as 'T(==)', which says it can only be instantiated with a type that supports equality)",
                ],
            ),
        ],
    );
}

#[test]
fn an_export_set_hides_the_characteristics() {
    check(
        false,
        &[
            (
                "module S { export provides D, N datatype D = X | Y newtype N = int }
module U { import S method P<T(==)>(t: T) { } method Q<T(0)>(t: T) { } method R<T(!new)>(t: T) { }
 method M(d: S.D) { P(d); Q(d); R(d); }
 method L(n: S.N) { P(n); Q(n); R(n); } }",
                &[
                    "3,21: type parameter (T) passed to method P must support equality (got S.D)",
                    "3,27: type parameter (T) passed to method Q must support auto-initialization (got S.D)",
                    "3,33: type parameter (T) passed to method R must contain no references (got S.D)",
                    "4,21: type parameter (T) passed to method P must support equality (got S.N)",
                    "4,27: type parameter (T) passed to method Q must support auto-initialization (got S.N)",
                    "4,33: type parameter (T) passed to method R must contain no references (got S.N)",
                ],
            ),
            (
                "module S { export reveals D, N datatype D = X | Y newtype N = int }
module U { import S method P<T(==)>(t: T) { } method Q<T(0)>(t: T) { }
 method M(d: S.D, n: S.N) { P(d); Q(d); P(n); Q(n); } }",
                &[],
            ),
            (
                "module S { method P<T(==)>(t: T) { } method M(f: int -> int) { P(f); } }
module U { import S method M(f: int -> int) { S.P(f); } }",
                &[
                    "1,64: type parameter (T) passed to method P must support equality (got int -> int)",
                ],
            ),
        ],
    );
}

#[test]
fn omitted_arguments_are_the_parameters_of_the_declaration() {
    check(
        false,
        &[
            (
                "datatype A<X> = A(b: B) | N
datatype B<Y> = B(a: A, s: set)
method M<Z>() { var a: A<Z>; var b: B<Z>; }",
                &[
                    "3,23: type parameter (X) passed to type A must support equality (got Z) (perhaps try declaring type parameter 'Z' on line 3 as 'Z(==)', which says it can only be instantiated with a type that supports equality)",
                    "3,36: type parameter (Y) passed to type B must support equality (got Z) (perhaps try declaring type parameter 'Z' on line 3 as 'Z(==)', which says it can only be instantiated with a type that supports equality)",
                ],
            ),
            (
                "datatype D<T(0)> = D(T)
class C<T(0)> { method P(d: D) { } }",
                &[
                    "2,28: type parameter (T) passed to type D must support auto-initialization (got _T0) (perhaps try declaring type parameter '_T0' on line 2 as '_T0(0)', which says it can only be instantiated with a type that supports auto-initialization)",
                ],
            ),
            (
                "datatype L<A> = N | C(A, L)
method M(x: L<bool>) returns (y: L<bool>) { y := C(true, x); }",
                &[],
            ),
            (
                "datatype L<A> = N | C(A, L)
type S<B> = L
method M(l: L, s: S) returns (r: S) { r := l; r := s; }",
                &[],
            ),
            (
                "method M(a: array, s: seq) returns (r: seq) { r := a[..]; r := s; }",
                &[],
            ),
        ],
    );
}

#[test]
fn arguments_must_meet_the_bounds() {
    check(
        false,
        &[
            (
                "trait T extends object { }
class C extends T { }
class K { }
method P<X extends T>(x: X) { }
method M(c: C, k: K) { P(c); P(k); }",
                &[
                    "5,30: type parameter ('X') passed to method 'P' must meet type bound 'T' (got 'K')",
                ],
            ),
            (
                "trait T<A> extends object { }
class C<B> extends T<B> { constructor () { } }
method P<X extends T<int>>(x: X) { }
method M(a: C<int>, b: C<bool>) { P(a); P(b); }",
                &[
                    "4,41: type parameter ('X') passed to method 'P' must meet type bound 'T<int>' (got 'C<bool>')",
                ],
            ),
            (
                "trait T extends object { }
type W<X extends T> = seq<X>
method M(w: W<int>) { }",
                &[
                    "3,12: type parameter ('X') passed to type 'W' must meet type bound 'T' (got 'int')",
                ],
            ),
        ],
    );
}

#[test]
fn inference_checks_the_bounds_of_a_call() {
    check(
        true,
        &[
            (
                "trait T extends object { }
class K { }
method P<X extends T>(x: X) { }
method M(k: K) { P(k); }
method L(k: K) { P<K>(k); }",
                &[
                    "4,17: actual type argument 'K?' for formal type parameter 'X' must satisfy the type bound 'T'",
                    "4,18: actual type argument 'K?' for formal type parameter 'X' must satisfy the type bound 'T'",
                    "5,17: actual type argument 'K' for formal type parameter 'X' must satisfy the type bound 'T'",
                ],
            ),
            (
                "trait T { }
class K { }
function F<X extends T>(x: X): int { 0 }
method M(n: nat) { var x := F(n); }
method L(k: K) { var x := F<K>; }",
                &[
                    "4,28: actual type argument 'int' for formal type parameter 'X' must satisfy the type bound 'T'",
                    "5,26: actual type argument 'K' for formal type parameter 'X' must satisfy the type bound 'T'",
                ],
            ),
            (
                "trait T { }
method P<X extends T>(x: X) { }
datatype D<X(==)> = D(X)
method M(r: real, d: D<int -> int>) { P(r); }",
                &[
                    "4,38: actual type argument 'real' for formal type parameter 'X' must satisfy the type bound 'T'",
                    "4,39: actual type argument 'real' for formal type parameter 'X' must satisfy the type bound 'T'",
                ],
            ),
        ],
    );
}

#[test]
fn a_bound_determines_a_type_argument() {
    check(
        true,
        &[
            (
                "trait T<A> extends object { }
class K { }
class C<R> extends T<R> { constructor (r: R) { } }
method P<Y extends T<K?>>(y: Y) { }
lemma L<X(!new)>(x: X) { }
method M() { var v := *; var i := new C(v); P(i); L(v); }",
                &["6,51: type parameter (X) passed to lemma L must contain no references (got K?)"],
            ),
            (
                "trait T<A> { function V(): A }
class C<R> extends T<R> { const r: R constructor (r: R) { this.r := r; } function V(): R { r } }
method P<Y extends T<string>>(y: Y) { }
method M() { var v := *; var i := new C(v); P(i); }",
                &[],
            ),
        ],
    );
}

#[test]
fn a_type_in_its_own_right_side_has_one_error() {
    let cases: &[(&str, &[&str])] = &[
        (
            "type S<T> = x: S<(T, T)> | true
method M<T(==)>(a: S<T>) { }",
            &["1,5: recursive constraint dependency involving a subset type: S -> S"],
        ),
        (
            "type S<T(==)> = x: seq<S<T>> | true
datatype D<T> = D(s: S<T>, t: set<T>)
method M<T>(a: S<T>, d: D<T>) { var s: set<S<int>> := {}; }",
            &["1,5: recursive constraint dependency involving a subset type: S -> S"],
        ),
    ];
    check(false, cases);
}
