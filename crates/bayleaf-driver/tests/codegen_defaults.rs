//! Default values of datatypes, compared with Dafny 4.11.0.

mod audit_support;

use audit_support::check;

const TARGETS: [&str; 5] = ["js", "py", "go", "java", "cs"];

/// The constructor that Dafny finds first, or the one that needs the fewest type parameters.
#[test]
fn grounding_constructor() {
    check(
        &TARGETS,
        r#"datatype L<T> = Cons(h: T, t: L<T>) | Nil
datatype Two<A, B> = X(a: A, b: B) | Y(a: A) | Z(b: B, n: int)
datatype Mu1 = M1(m: Mu2) | E1  datatype Mu2 = M2(m: Mu1, k: int)
type Pos = x: int | x > 3 witness 7
datatype W = W1(p: Pos, l: L<int>) | W2
codatatype S = SC(h: int, t: S)
datatype F = F1(f: int -> Pos) | F2(s: seq<F>)
datatype N<T> = N1(o: L<N<T>>, t: T) | N2(o: L<N<T>>)
method Main() { var a: L<int> := *; var b: Two<int, bool> := *; var c: Mu1 := *; var d: Mu2 := *; var e: W := *; var g: N<int> := *; var h: Two<Pos, Pos> := *; print a, b, c, d, e, g, h, "\n"; }
"#,
        "L.NilTwo.Y(0)Mu1.E1Mu2.M2(Mu1.E1, 0)W.W1(7, L.Nil)N.N2(L.Nil)Two.Y(7)\n",
    );
}

/// Compiled code uses the type that refines an abstract type.
#[test]
fn grounding_constructor_after_refinement() {
    check(
        &["js", "py"],
        r#"abstract module A {
  type T<X(0)>
  datatype D<Z(0)> = P(t: T<Z>) | Q(q: int)
  datatype E = R(t: T<int>) | S
  method Show() { var d: D<int> := *; var e: E := *; print d.P?, " ", e.R?, "\n"; }
}
module B refines A { type T<X(0)> = X }
method Main() { B.Show(); }
"#,
        "false true\n",
    );
    check(
        &["js", "py"],
        r#"abstract module A {
  type T<X(0)>
  datatype D<Z(0)> = P(t: T<Z>) | Q(q: int)
  datatype E = R(t: T<int>) | S
  method Show() { var d: D<int> := *; var e: E := *; print d.P?, " ", e.R?, "\n"; }
}
module B refines A { datatype T<X(0)> = K(x: X) | L }
method Main() { B.Show(); }
"#,
        "true true\n",
    );
}
