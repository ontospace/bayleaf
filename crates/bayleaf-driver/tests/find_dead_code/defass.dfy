module M {
  method {:testEntry} D(s: int) returns (r: int)
  {
    var z: int;
    if s > 0 { z := 1; }
    if s <= 0 { print s; }
    print z;
    if s <= 0 { r := 3; } else { r := 4; }
    print r;
  }
}
