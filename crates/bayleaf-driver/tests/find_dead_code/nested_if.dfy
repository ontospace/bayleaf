module M {
  method {:testEntry} N(x: int, y: int) returns (r: int)
    requires 0 < x < 10
  {
    r := 0;
    if x < 5 {
      if y > x {
        if y < 0 {
          r := 1;
        }
        r := 2;
      } else {
        if y == 100 {
          r := 3;
        }
      }
    }
    print r;
  }
}
