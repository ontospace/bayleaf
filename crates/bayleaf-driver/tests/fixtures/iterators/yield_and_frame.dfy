class C { var v: int }
iterator R(c: C) yields (y: int) reads c { yield 1; assert c.v == old(c.v); }
iterator N(c: C) yields (y: int) { yield 1; assert c.v == old(c.v); }
iterator W(c: C) yields (y: int) { c.v := 3; }
iterator M(c: C) yields (y: int) modifies c { c.v := 3; yield 1; assert c.v == 3; }
iterator MR(c: C) yields (y: int) modifies c reads c { c.v := 3; yield 1; assert c.v == 3; }
iterator New() yields (y: int) { var c := new C; c.v := 3; yield 1; assert c.v == 3; assert fresh(c); assert c in _new; }
