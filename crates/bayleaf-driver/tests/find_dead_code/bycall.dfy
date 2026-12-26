module M {
  lemma L(x: int) requires x > 0 { }
  method {:testEntry} C(a: int) returns (r: int)
    requires a > 3
  {
    r := 0;
    L(a) by { assert a > 1; }
    r := 1;
    var b := a > 5 by { assert a > 2; }
    print r;
  }
}
