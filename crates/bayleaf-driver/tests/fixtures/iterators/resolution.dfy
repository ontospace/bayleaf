iterator {:verify false} V(x: int) yields (y: int) { assert x > 5; }
iterator Lbl(x: int) yields (y: int) requires A: x > 2 { assert x > 2; reveal A; assert x > 2; }
iterator Old(c: Cell) yields (y: int) modifies c yield ensures c.v >= old(c.v) { c.v := c.v + 1; yield; c.v := c.v - 1; yield; }
class Cell { var v: int }
iterator Two() yields (q: int, ghost b: int) yield ensures b == q + 1 ensures |qs| == |bs| && |qs| == 2 { q, b := 1, 2; yield; yield 4, 5; }
iterator Short() yields (q: int) ensures |qs| == 2 { yield 1; if * { return; } yield 2; }
iterator Neg() yields (n: nat) { yield 3; yield -1; }
iterator Brk() yields (q: int) { while true decreases * { yield 3; } }
iterator BrkS() yields (q: int)
{ while true
    decreases *
  { yield 3; }
  assert false; }
