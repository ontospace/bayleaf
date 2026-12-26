iterator A() yields (x: int, y: bool) { yield 1; }
iterator B() yields (x: int, y: bool) { yield 1, 2; }
iterator C() yields (x: int, y: bool) { yield; }
iterator D() yields () { yield; }
iterator E() { yield 1; }
iterator F() yields (x: nat) { yield 2; yield true; }
class K { constructor () {} }
iterator G() yields (x: K?) { yield new K(); }
iterator H() yields (x: int) { yield *; }
iterator I<T(0)>(t: T) yields (x: T, z: K?) { yield t, null; }
iterator J() yields (x: K?) { yield new int[3]; }
iterator P() yields (x: int) { if true { yield 1, 2; } x := true; }
