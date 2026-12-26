ghost method P<X(==)>(x: X) {}
lemma L<X(==), Y>(x: X, y: Y) {}
ghost function F<X(==)>(x: X): int { 1 }
ghost predicate Q<X(==), Z(==)>(x: X, z: Z) { x == x }
function G<X(==)>(x: X): int { 1 }
twostate lemma T<X(==)>(x: X) {}
least predicate LP<X(==)>(x: X) { true }
greatest lemma GL<X(==)>(x: X) {}
class C<A(==)> { ghost method P<X(==)>(x: X) {} ghost function FF<X(==)>(x: X): X { x } }
function BM<X(==)>(x: X): int { 1 } by method { return 1; }
twostate function TF<X(==)>(x: X): int { 1 }
ghost method NoBody<X(==)>(x: X)
abstract module A { ghost method P<X(==)>(x: X)  lemma AL<X(==)>() }
module B refines A { ghost method P<X(==)>(x: X) {} }
