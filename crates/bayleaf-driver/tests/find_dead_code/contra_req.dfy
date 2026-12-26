module M {
  method {:testEntry} K(x: int) returns (r: int)
    requires x > 0 && x < 0
  {
    r := 2;
    if x == 5 {
      r := 3;
    }
    print r;
  }
}
