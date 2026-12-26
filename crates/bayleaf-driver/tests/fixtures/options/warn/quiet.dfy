// Dafny accepts this file without a warning.
lemma {:axiom} A(x: int) ensures x == x
lemma B(x: int) ensures {:axiom} x == x
method {:extern} {:axiom} C() returns (n: nat) ensures n == n
method {:extern} D(x: int) returns (y: int)
trait T { method Q(x: int) ensures x == x }
abstract module Ab { lemma L(x: int) ensures x == x }
class K { var f: int
  method M(a: array<int>, k: K?) modifies this ensures old(f) == old(f) ensures old(a[..]) == old(a[..]) {
    while f > 0 { f := f - 1; }
    if k == null { }
    assert !(f > 100000) || true;
    forall i | 0 <= i < a.Length ensures a[i] == a[i] { }
  }
}
datatype List = Nil | Cons(int, List)
datatype Fn = Fn(int -> Fn) | End
module E { export provides F function F(): int { 1 } }
