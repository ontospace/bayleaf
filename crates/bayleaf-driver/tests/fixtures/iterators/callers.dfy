iterator S(n: nat) yields (y: nat) ensures |ys| > 0 { yield 1; }
method Bad(k: nat) { var it := new S(k); var more := it.MoveNext(); more := it.MoveNext(); more := it.MoveNext(); }
iterator G<T(0)>(q: seq<T>) yields (t: T, i: nat) yield ensures i < |q| && q[i] == t ensures ts == q
{ var j := 0; while j < |q| invariant j <= |q| && |ts| == j && ts == q[..j] { yield q[j], j; j := j + 1; } }
iterator B(n: nat)
iterator D(n: nat, d: int) yields (y: int) decreases n + 1, d { if n > 0 { var r := new D(n - 1, d + 100); var m := r.MoveNext(); } }
class A { var a: int }
iterator F(a: A) yields (y: int) requires a.a > 3 modifies a reads a yield requires a.a > 3
{ a.a := a.a + 1; assert old(a.a) > 3; yield a.a; assert a.a > 3; var b := new A; b.a := 7; yield 2; assert b.a == 7; helper(b); assert _new == {b}; }
method helper(x: A) modifies x { x.a := 9; }
method alloc() returns (x: A) ensures fresh(x) { x := new A; }
iterator H() yields (y: int) { var x := alloc(); yield 1; assert x in _new; x.a := 5; while y < 3 { x := alloc(); yield 1; } x.a := 6; }
