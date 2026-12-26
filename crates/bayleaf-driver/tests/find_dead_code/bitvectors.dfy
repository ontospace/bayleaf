module M {
  method {:testEntry} E(x: bv8, c: char, d: real) returns (r: bool)
  {
    r := x & 1 == 1;
    if x & 1 == 2 { r := false; print r; }
    if c == 'a' { r := true; } else if c == 'a' { r := false; print c; }
    if d > 1.0 && d < 0.5 { print d; }
    print r;
  }
}
