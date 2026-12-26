module M {
  const C := 10
  const D: int := C + 1
  predicate P(x: int) { x > C }
  opaque function Q(x: int): int { x }
  method {:testEntry} E(x: int) returns (r: int)
    requires P(x)
  {
    if x < D { print x; }
    r := Q(x);
    if r != x { print r; }
    if P(x) { r := 1; } else { r := 2; print r; }
    print C;
  }
}
