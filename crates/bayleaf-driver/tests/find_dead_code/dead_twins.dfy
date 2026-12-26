module M {
  method {:testInline} F(x: int) returns (r: int) { r := x; if x > 3 { r := 1; } print r; }
  method {:testEntry} H(x: int) returns (r: int) {
    r := 0;
    if x > 0 { r := F(x); r := 5; } else { r := F(x); r := 6; }
    if x > x { r := F(1); print 7; r := F(2); print 8; }
    print r;
  }
}
