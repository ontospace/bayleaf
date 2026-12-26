module M {
  method {:testEntry} P1(x: int) returns (r: int)
    requires x > 0
  {
    if x < 0 { r := 1; }
    r := 2;
    print r;
  }
  function {:testEntry} P2(x: int): int { if x > 0 then 1 else 2 }
  method Other(x: int) { if x < x { print 1; } }
  method {:testEntry} P3(x: int) returns (r: int)
  {
    if x < x { r := 1; print r; }
    r := 2;
    print r;
  }
}
