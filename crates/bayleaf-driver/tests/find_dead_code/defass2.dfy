module M {
  method {:testEntry} D(s: int) returns (r: int)
  {
    r := 1;
    var z: int;
    if s > 0 { z := 1; }
    print z;
    if s <= 0 { print 3; }
  }
}
