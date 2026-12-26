iterator YR(c: array<int>) yields (y: int) yield requires c.Length > 3 && c[0] == 1 reads c { assert c[0] == 1; yield 2; assert c[0] == 1; assert c[1] == 1; }
iterator YE(n: int) yields (y: int) yield ensures y > n ensures |ys| == 2 { yield n + 1; yield n; }
iterator E1(n: int) yields (y: int) ensures |ys| == 2 { yield n + 1; }
iterator E2(n: int) yields (y: int) ensures |ys| == 1 { yield n + 1; }
iterator WF(n: int) yields (y: int) requires 10 / n > 1 { }
iterator WY(n: int) yields (y: int) yield ensures 10 / y > 1 { }
