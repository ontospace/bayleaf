class C { constructor (n: int, k: int := n + 1) { } constructor D(a: int) { } constructor E() { } }
class B { method Init(x: int) { } }
iterator I(x: int) yields (y: int)
method A() { var d := new C.D(); d := new C.D(1, 2); d := new C.E(1); d := new C(1, k := 2, k := 3); d := new C(k := 3, 1); d := new C(1, 2, k := 3); }
method F() { var b := new B.Init(); b := new B.Init(1, 2); b := new B.Init(q := 1); b := new B.Init(x := 1); var i := new I(); i := new I(1, 2); }
