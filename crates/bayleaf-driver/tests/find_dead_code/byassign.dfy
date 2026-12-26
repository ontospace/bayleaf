module M {
  class C { var f: int constructor (x: int) requires x > 0 { f := x; } }
  method P(x: int) returns (r: int) requires x > 5 ensures r > x { r := x + 1; }
  method {:testEntry} Main(x: int) returns (r: int)
    requires x == 7
  {
    var y := 10 / x by { assert x > 3; }
    y := P(x) by { assert x > 5; }
    var z := P(y) by { assert y > 7; }
    if z < 3 {
      r := 3 / y by { assert y > 3; }
    } else {
      var p, q := x / y, y / x by { assert y > 0; if x > 9 { assert x > 8; } }
      r := p + q;
    }
    var c := new C(x) by { assert x > 1; }
    var a := new int[x];
    a[0] := 3 by { assert a.Length > 1; }
  }
}
