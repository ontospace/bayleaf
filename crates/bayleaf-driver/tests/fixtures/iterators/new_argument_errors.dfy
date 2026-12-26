class C { constructor (n: int, k: int := n + 1) { } }
method A() { var d := new C(); d := new C(1, 2, 3); d := new C(q := 3); d := new C(k := 3); d := new C(1, n := 2); }
