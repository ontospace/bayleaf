class C { var x: int var z: int constructor (n: int, k: int := n + 1) ensures x == k && z == n { x := k; z := n; } }
method A() { var d := new C(k := 5, n := 2); assert d.x == 5 && d.z == 2; d := new C(n := 2); assert d.x == 3; d := new C(2, k := 9); assert d.x == 9; }
iterator I(n: int, k: int := n + 1) yields (y: int) { }
method B() { var i := new I(3); assert i.k == 4; i := new I(n := 1, k := 2); assert i.k == 2; }
method Main() { var d := new C(3); print d.x, "\n"; d := new C(k := 8, n := 1); print d.x, d.z, "\n"; }
