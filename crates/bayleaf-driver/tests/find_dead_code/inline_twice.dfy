module M {
  function {:testInline} F(x: int): int requires x > 0 { if x > 5 then 1 else 2 }
  function {:testEntry} G(x: int): int requires x > 0 { var y := F(x); if y == 3 then 0 else y + F(x + 1) }
  method {:testEntry} H(x: int, f: int) returns (r: int) requires x > 6 { r := F(x) + 1; if x > 7 { r := G(x); } print r; }
}
