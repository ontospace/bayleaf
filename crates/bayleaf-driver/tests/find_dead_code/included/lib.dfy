module Lib {
  function {:testEntry} {:testInline} F(x: int): int { if x > 0 then 1 else 2 }

  method {:testEntry} G(x: int) returns (r: int)
  {
    r := F(x);
    if x == 2 {

      print 2;
    }
  }
}
