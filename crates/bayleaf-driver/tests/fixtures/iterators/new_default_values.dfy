class C { var x: int constructor (n: int, k: int := n) ensures x == k { x := k; } }
method A() { var d := new C(3); assert d.x == 3; }
class C2 { var x: int constructor (n: int, k: nat := 4) ensures x == k { x := k; } }
method B() { var d := new C2(3); assert d.x == 4; }
method P(n: int, k: int := n) returns (r: int) ensures r == k { r := k; }
method D() { var d := P(3); assert d == 3; }
method P2(a: array<int>, k: int := a.Length) returns (r: int) ensures r == k { r := k; }
method E(a: array<int>) { var d := P2(a); assert d == a.Length; }
class C3 { var x: int constructor (n: int, k: nat := 4) ensures x == n { x := n; } }
method F() { var d := new C3(3); assert d.x == 3; }
