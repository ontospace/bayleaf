module M {
  function {:testEntry} F(x: int, y: int): (int, int)
  {
    var (a, b) := (x + 1, y);
    if a == x then (0, 0) else (a, b)
  }
  function {:testEntry} H(x: int): int
    ensures H(x) >= 0
  {
    assert x == x;
    var q := if x > 0 then x else 0;
    q
  }
}
