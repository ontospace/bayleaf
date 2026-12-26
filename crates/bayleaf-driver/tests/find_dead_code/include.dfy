include "included/lib.dfy"
module Main {
  import Lib
  module Inner {
    method {:testEntry} I(x: int) returns (r: int) {
      r := 1;
    }
  }

  method {:testEntry} P(x: int) returns (r: int)
    requires x > 0
  {
    r := Lib.F(if x > 3 then 1 else 2);
    if x < 0 { r := 1; }
    if x < 0 { print 3; print 4; } print r;
  }
}
