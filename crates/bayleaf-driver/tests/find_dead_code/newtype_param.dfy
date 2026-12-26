module M {
  newtype Small = x: int | 0 <= x < 100
  type Pos = x: int | x > 0 witness 1
  codatatype S = Cons(h: int, t: S)
  datatype Q = Q(p: Pos, n: nat)
  method {:testEntry} Main2(c: Small, p: Pos, q: Q, s: S, z: seq<nat>) returns (r: int)
  {
    if c < 50 { r := 1; } else { r := 2; }
    if p < 0 { r := 3; }
    print r;
  }
}
