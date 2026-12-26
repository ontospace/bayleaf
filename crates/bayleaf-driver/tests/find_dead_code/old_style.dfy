module M {
  method {:testEntry} D(s: int) returns (r: int)
  {
    if
    case s > 0 => r := 1; print r;
    case s < 0 => r := 2; print r;
    case s == 0 => r := 3; print r;
    label L: { r := 4; if s == 9 { break L; } r := 5; }
    print r;
  }
}
