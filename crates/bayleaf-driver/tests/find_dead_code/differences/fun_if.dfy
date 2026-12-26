module M {
  function {:testEntry} G(x: int, y: int): int
    requires x > y
  {
    var z := x + 1;
    if z > 0 && y < 5 then (if y > x then 7 else z) else if x == y then 3 else 4
  }
}
