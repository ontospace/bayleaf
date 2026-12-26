module M {
  ghost function {:testEntry} GF(x: int): int { if x > 0 then 1 else 2 }
  method {:testEntry} U(x: int) { print x; }
}
