module M {
  method {:testEntry} D(x: int) returns (r: int)
    requires x > 0
  {
    if x < 0 {
      r := 1;
      print r;
    } else {
      r := 2;
    }
  }
}
