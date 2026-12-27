//! The use of type parameters with a variance. All texts and positions are the output of Dafny 4.11.0.

mod support;

use support::check;

#[test]
#[allow(clippy::too_many_lines)]
fn type_parameters_follow_their_variance() {
    check(
        false,
        &[
        (
            "datatype Lz<T> = Lz(f: T -> int)",
            &["1,23: formal type parameter 'T' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'T' as '-T' or '!T')"],
        ),
        (
            "datatype Lz<-T> = Lz(f: int -> T)",
            &["1,31: formal type parameter 'T' is not used according to its variance specification"],
        ),
        (
            "datatype Lz<+T> = Lz(f: T -> int)",
            &["1,24: formal type parameter 'T' is not used according to its variance specification"],
        ),
        (
            "datatype Lz<*T> = Lz(f: int -> T)",
            &[],
        ),
        (
            "datatype Lz<*T> = Lz(f: T -> int)",
            &["1,24: formal type parameter 'T' is not used according to its variance specification"],
        ),
        (
            "datatype Lz<+T> = Lz(f: (T -> int) -> int)",
            &["1,25: formal type parameter 'T' is not used according to its variance specification (it is used left of an arrow) (perhaps try changing the declaration from '+T' to '*T')"],
        ),
        (
            "datatype Lz<T> = Lz(f: (T -> int) -> int, g: T --> int, h: int ~> T)",
            &["1,24: formal type parameter 'T' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'T' as '-T' or '!T')", "1,45: formal type parameter 'T' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'T' as '-T' or '!T')"],
        ),
        (
            "type S<T> = s: T -> int | true witness *",
            &["1,15: formal type parameter 'T' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'T' as '-T' or '!T')"],
        ),
        (
            "type S<+T> = T -> int",
            &["1,13: formal type parameter 'T' is not used according to its variance specification"],
        ),
        (
            "type S<T> = iset<T>",
            &["1,17: formal type parameter 'T' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'T' as '-T' or '!T')"],
        ),
        (
            "type S<T> = imap<T, int>",
            &["1,17: formal type parameter 'T' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'T' as '-T' or '!T')"],
        ),
        (
            "type S<T> = imap<int, T>",
            &[],
        ),
        (
            "datatype A<!T> = A(x: T)
datatype B<T> = B(a: A<T>)",
            &["2,23: formal type parameter 'T' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'T' as '-T' or '!T')"],
        ),
        (
            "datatype A<+T> = A(x: T)
datatype B<T> = B(a: A<T>)",
            &[],
        ),
        (
            "datatype A<!T> = A(x: T)
datatype B<+T> = B(a: A<T>)",
            &["2,24: formal type parameter 'T' is not used according to its variance specification"],
        ),
        (
            "type A<!T> = seq<T>
datatype B<T> = B(a: A<T>)",
            &["2,23: formal type parameter 'T' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'T' as '-T' or '!T')"],
        ),
        (
            "type A<-T>
datatype B<T> = B(a: A<T>)
datatype C<+T> = C(a: A<T>)
datatype D<-T> = D(a: A<T>)",
            &["2,23: formal type parameter 'T' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'T' as '-T' or '!T')", "3,24: formal type parameter 'T' is not used according to its variance specification"],
        ),
        (
            "type A<T>
datatype C<+T> = C(a: A<T>)
datatype E<!T> = E(a: A<T>)",
            &["2,24: formal type parameter 'T' is not used according to its variance specification"],
        ),
        (
            "class C<+T> { }
trait Q<-T> { }
class E<!T, *U> {}",
            &["1,9: class declarations only support non-variant type parameters", "2,9: trait declarations only support non-variant type parameters", "3,13: class declarations only support non-variant type parameters"],
        ),
        (
            "trait Q<!T> extends object { }
class E<T> extends Q<T> { }",
            &["2,21: formal type parameter 'T' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'T' as '-T' or '!T')"],
        ),
        (
            "trait Q<T> { }
datatype E<+T> extends Q<T> = E(t: T)",
            &["2,15: datatype extending traits is not yet enabled by default; use --general-traits=datatype to enable it"],
        ),
        (
            "datatype D = D(f: D -> int)",
            &["1,18: using the type being defined ('D') here would cause a logical inconsistency by defining a type whose cardinality exceeds itself (like the Continuum Transfunctioner, you might say its power would then be exceeded only by its mystery)"],
        ),
        (
            "datatype D = N | D(f: int -> D)",
            &[],
        ),
        (
            "datatype D = N | D(f: iset<D>)",
            &["1,27: using the type being defined ('D') here would cause a logical inconsistency by defining a type whose cardinality exceeds itself (like the Continuum Transfunctioner, you might say its power would then be exceeded only by its mystery)"],
        ),
        (
            "datatype D = N | D(f: E)
datatype E = E(d: D -> int)",
            &["2,18: using the type being defined ('D') here would cause a logical inconsistency by defining a type whose cardinality exceeds itself (like the Continuum Transfunctioner, you might say its power would then be exceeded only by its mystery)"],
        ),
        (
            "type S = D -> bool
datatype D = N | D(s: S)",
            &["1,9: using the type being defined ('D') here would cause a logical inconsistency by defining a type whose cardinality exceeds itself (like the Continuum Transfunctioner, you might say its power would then be exceeded only by its mystery)"],
        ),
        (
            "datatype D<T> = N | D(s: D<T -> bool>)",
            &["1,27: formal type parameter 'T' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'T' as '-T' or '!T')"],
        ),
        (
            "datatype D<!T> = N | D(s: T -> bool)
datatype E = E(d: D<E>)",
            &["2,20: using the type being defined ('E') here would cause a logical inconsistency by defining a type whose cardinality exceeds itself (like the Continuum Transfunctioner, you might say its power would then be exceeded only by its mystery)"],
        ),
        (
            "codatatype D<T> = N | D(s: T -> bool, t: D<T>)",
            &["1,27: formal type parameter 'T' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'T' as '-T' or '!T')"],
        ),
        (
            "newtype N<T> = x: int | true
newtype M<+T> = N",
            &["2,16: Wrong number of type arguments (0 instead of 1) passed to newtype: N"],
        ),
        (
            "datatype Lz<T> = Lz(f: (T, int) -> int, a: T -> T)
method M() { var x: int := true; }",
            &["2,24: RHS (of type bool) not assignable to LHS (of type int)"],
        ),
        (
            "datatype Lz<T> = Lz(f: array<T>, a: seq<T -> T>, ghost m: map<T, iset<T>>)",
            &["1,40: formal type parameter 'T' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'T' as '-T' or '!T')", "1,70: formal type parameter 'T' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'T' as '-T' or '!T')"],
        ),
        (
            "module A { datatype Lz<T> = Lz(f: T -> int) }
module B { import A method M(a: A.Lz<int>) { var x: bool := 3; } }",
            &["1,34: formal type parameter 'T' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'T' as '-T' or '!T')"],
        ),
        (
            "datatype Lz<T> = Lz(f: T -> int)
function F(x: int): nat { true }",
            &["2,9: Function body type mismatch (expected nat, got bool)"],
        ),
        (
            "datatype Lz<T> = Lz(f: T -> int)
method M(b: bool) { ghost var g := 3; if g > 1 { print 3; } }",
            &["2,49: print statement is not allowed in this context (because this is a ghost method or because the statement is guarded by a specification-only expression)"],
        ),
        (
            "datatype Lz<T> = Lz(f: T -> int)
method M<T(==)>() { M<int -> int>(); }",
            &["2,33: type parameter (T) passed to method M must support equality (got int -> int)"],
        ),
        (
            "datatype Lz<T(==)> = Lz(f: T -> int) { const c: iset<T> function F(g: T -> T): int { 0 } }
class K<T> { var f: T -> int }",
            &["1,27: formal type parameter 'T' is not used according to its variance specification (it is used left of an arrow) (perhaps try declaring 'T' as '-T' or '!T')"],
        ),
        ],
    );
}

#[test]
fn an_earlier_error_hides_the_variance_errors() {
    check(
        false,
        &[
            (
                "method R(ghost g: int) { print g; } datatype V<+X> = V(f: X -> int)",
                &[
                    "1,31: ghost variables such as g are allowed only in specification contexts. g was inferred to be ghost based on its declaration or initialization.",
                ],
            ),
            (
                "method R(ghost g: int) { var x: nat := *; print g; } type V<X> = X -> int",
                &[
                    "1,48: ghost variables such as g are allowed only in specification contexts. g was inferred to be ghost based on its declaration or initialization.",
                ],
            ),
        ],
    );
}
