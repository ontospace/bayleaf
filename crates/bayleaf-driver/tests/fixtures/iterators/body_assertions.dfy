iterator I(x: int) yields (y: int) { assert x > 5; }
iterator J(x: int) yields (y: int) { assert x > 5; yield 1; assert false; }
iterator K() yields (y: int) { var a := 1; yield a; assert y == 1; assert ys == [1]; }
iterator Ok(x: int) yields (y: int) requires x > 5 { assert x > 5; yield x; assert ys == [x]; }
