trait T {
  method M(x: int) returns (r: int) ensures r > x
  function F(x: int): int requires x > 0
}
class C extends T {
  method M(x: int) returns (r: int) ensures r >= x { r := x; }
  function F(x: int): int requires x > 1 { x }
}
class D {
  var f: int
  const c: nat := 0 - 1
  constructor (x: int) requires 3 <= x { f := x; }
  static method New(y: int) { var d := new D(y); }
}
function {:fuel 2} Fuel(x: nat): nat { if x == 0 then 0 else 1 + Fuel(x - 1) }
method Fueled(z: nat) { assert Fuel(z) == 7; }
iterator It(n: int) yields (y: int) yield ensures y > n && y > 0 { yield; }
method Uninit() returns (z: int) ensures z == z { if * { return; } }
predicate P(x: int) { x > 3 }
function Body(x: int): (r: int) ensures P(r) { var y := x; if y > 0 then y else 7 }
function Nat(x: int): nat { if x > 0 then x else x - 1 }
method Order(x: int, a: array<int>) {
  assert 1 / x == 0; assert forall i | i > x :: i > 3 && P(i); assert !(x == 1 || x == 2);
}
method Calc(x: int) { calc ==> { x > 1; x > 2; { assert x == 9; } x > 3; } }
datatype List = Nil | Cons(head: nat, tail: List)
type Full = xs: List | xs != Nil witness Nil
method Constructors(x: int) { var a: Full := Cons(x, Nil); var b: Full := List.Nil; var c := a.head / x; }
class Node { var val: int --> int  var next: Node?
  function Read(): bool reads {} { (var th := this; th).next == null }
  method Two(o: Node) modifies this, o { next, o.next := this, o; assert val(0) == 3; }
}
