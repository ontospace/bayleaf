module M {
  function {:testEntry} F(x: int): int
    requires x > 0
  {
    if x < 0 then 1 else 2
  }
}
