module M {
  method {:testEntry} A(x: int) returns (r: int)
  {
    r := 1;
    if x > 5 {
      r := 2;
      assert x > 6 ==> x > 5;
      assume {:axiom} false;
      r := 3;
    }
    print r;
    expect x > 0;
    if x < 0 { print x; }
    print r;
  }
}
