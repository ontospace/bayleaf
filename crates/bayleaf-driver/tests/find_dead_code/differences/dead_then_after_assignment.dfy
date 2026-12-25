module M {
  method {:testEntry} D(x: int) returns (r: int)
    requires x > 0
  {
    r := 0;
    if x < 0 {
      r := 1;
    } else {
      r := 2;
    }
  }
}
