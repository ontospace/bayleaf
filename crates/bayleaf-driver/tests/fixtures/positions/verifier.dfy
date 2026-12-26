method A(x: int) { var y := 1 / x; }
method B(x: int) { assert x == 1; }
method C(s: seq<int>, i: nat) { var y := s[i]; var z := s[i..]; var w := s[..i]; }
method D(x: int, z: int) returns (r: int) { r := z + 1 / x; }
function F(x: int): int { 1 / x }
method E(a: array<int>, m: array2<int>, i: int)
  requires m.Length0 == 3
{ var y := a[i]; var z := m[i, 1]; }
class K { var f: int
  function G(): int reads this { f }
  method H(k: K?) { var y := k.f; }
  method H2(k: K?) { var y := k.G(); }
  method H3(k: K?) { k.f := 3; }
  method H4(k: K) { k.f := 3; }
  method H5(a: array<int>) requires a.Length == 9 { a[3] := 3; }
  method H6(k: K?) { k.H4(this); }
  method H7(k: K) { H4(k); }
}
function P(x: int): int requires x > 0 { x }
function P2(x: int): int requires x > 0 && x < 9 { x }
predicate Q(x: int) { x > 0 && x < 9 }
function P3(x: int): int requires Q(x) { x }
method I(x: int) { var a := P(x); }
method I2(x: int) { var a := P2(x); }
method I3(x: int) { var a := P3(x + 1); }
method J(x: int) requires x > 0 && x < 7 { }
method J2(x: int) { J(x); }
method J3(x: int) requires x > 0 { J(x); }
method L(x: int) returns (r: int) ensures r == x && r > 0 { r := x; }
method L2(x: int) returns (r: int) ensures r > 0 { if x > 3 { return 0; } r := 1; }
function M(x: int): (r: int) ensures r > 0 { if x > 3 then x else x - 9 }
method N(n: int) { var i := 0; while i < n invariant i <= n && i < 9 { i := i + 1; } }
method T(x: int) { assert Q(x); assert !Q(x) || x == 0; assert x == 1 && x == 2; }
method U(x: int) { var a: nat := x; var b := x as nat; }
method V(x: int) returns (g: K) { }
method W(x: int) { var z :| z > 3 && z < 2; }
method X(x: int) { calc { x; == 1; } }
datatype DT = A1(q: int) | B1
method Y(d: DT) { var a := d.q; var b := match d case A1(q) => q; }
method Z(m: map<int, int>, r: real) { var a := m[3]; var b := r as int; var c := 1 % a; }
