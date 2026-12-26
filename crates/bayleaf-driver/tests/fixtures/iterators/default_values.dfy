iterator I1(k: nat := -1) yields (y: int) ensures k >= 0 { }
method T1() { var i := new I1(); assert i.k >= 0; }
iterator I2(k: int := 10 / 0) yields (y: int) { }
method T2() { var i := new I2(); }
iterator I3(n: int, k: int := 10 / n) yields (y: int) requires n != 0 { assert n * k <= 10 || true; }
method T3() { var i := new I3(0); }
method T4() { var i := new I3(2, 1); }
iterator I5(s: seq<int>, k: int := s[0]) yields (y: int) { }
method T5() { var i := new I5([]); }
