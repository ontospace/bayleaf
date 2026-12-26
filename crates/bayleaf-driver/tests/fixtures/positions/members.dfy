abstract module A {
  method M(x: int) returns (r: int) ensures r > x + 1 && r > 4 { r := x; }
  method N(x: int) { var y := 1 / x; }
  predicate P(x: int) { x > 0 && x < 5 }
  method O(x: int) ensures P(x)
  function F(x: int): int requires P(x) { 10 / (x - 7) }
}
module B refines A {
  method M2(x: int) { var q := 7 / x; }
  method O(x: int) ensures x != 3 { }
  method Q(x: int) { var y := F(x); O(x); assert P(x); }
}
module C {
  import B
  module D {
    method M(x: int) { assert (x as nat) > 0; }
  }
  method N(x: int) { var a := B.F(x); var (b, c) := (1 / x, 2); var d := ((a) / (x)); }
  datatype DT = Mk(a: int, b: int)
  method R(d: DT, s: seq<int>, m: map<int, int>) {
    var e := d.(a := 1 / d.b);
    var f := s[1 := 2];
    var g := m[1 := 2][3];
    var h := seq(-5, i => i);
    var t := (1, d.a / d.b).1;
    var u := new int[d.a];
    var v := new int[3](i requires i > 0 => i);
    print 1 / d.a, "\n";
    if d.a / d.b > 3 { } else if 3 / d.a == 1 { }
    match d.a % d.b case 0 => case _ => assert d.b == 0;
    assert forall i :: s[i] > 0;
    assume {:axiom} s[2] == 3;
    expect s[7] == 3;
    var z: nat := d.a;
    z := d.b;
  }
  function G(d: DT): (r: nat) requires d.a >= 0 && d.b >= 0 ensures r > 2 {
    match d case Mk(a, b) => var c := a; if b > c then a else b
  }
  lemma L(d: DT) ensures G(d) > 3 || d.a == 1 {
    assert d.b == 4 by { assert d.a == 9; }
  }
  method Lp(a: array<int>, n: int) modifies a decreases n, a.Length {
    for i := 0 to a.Length invariant i / n == 1 invariant forall j | 0 <= j < i :: a[j] == 0 { a[i] := 1; }
    var k := 0;
    while k < n decreases n - k invariant k != 3 modifies {} { a[0] := k; k := k + 2; }
    Lp(a, n + 1);
  }
  twostate lemma TL(a: array<int>) requires old(a[0]) == a[0] { }
  method AA(a: array<int>, b: array<int>) modifies a { a[1], a[2] := b[3], 4; }
  newtype byte = x | 0 <= x < 256
  method NT(x: byte) { var y: byte := x + 1; var z := (x as int + 300) as byte; var w := x - 3 * x; }
  method Lm(x: int) { var f := (y: int) requires y > 0 => y; var g := f(x); var c: char := x as char; }
}
