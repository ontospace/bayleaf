module M {
  function {:testInline} Sq(x: int): int
  {
    if x < 0 then 0 else x * x
  }
  method {:testEntry} Main2(y: int) returns (r: int)
    requires y > 3
  {
    r := Sq(y);
    if Sq(y) < 0 {
      r := 0;
    }
    print r;
  }
}
