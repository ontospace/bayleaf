module M {
  method {:testEntry} E(a: int, b: int) returns (r: int)
    requires a > 0 && b == a
    ensures r > 0
  {
    if a > b { return 0; }
    if a > 5 { r := 1; } else { r := 2; }
    r := r + b;
  }
  method {:testEntry} F(a: int) returns (r: int)
    requires a > 0
    requires a < 0
  { r := a; if r > 0 { print 1; } print 2; }
}
