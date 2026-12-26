module M {
  method {:testEntry} A(x: int, y: int, b: bool) returns (r: bool)
    requires x > 0
  {
    r := x > 0 || y > 0;
    r := x < 0 && y > 0;
    r := x < 0 ==> y > 0;
    r := (x > 5 && b) || (y > 3 && !b);
    print r;
  }
}
