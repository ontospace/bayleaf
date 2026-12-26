class D { var f: int }
iterator R0(d: D) yields (y: int) requires d.f > 0 { }
iterator R1(d: D) yields (y: int) reads d requires d.f > 0 yield requires d.f > 1 yield ensures d.f > y { yield d.f - 1; }
iterator R2(d: D?) yields (y: int) reads d requires d.f > 0 { }
iterator R3(a: array<int>) yields (y: int) modifies a decreases a[0] { }
iterator R4(a: array<int>) yields (y: int) yield ensures a[0] == y { }
iterator R5(n: int) yields (y: int) decreases 10 / n { }
iterator R6<T(0)>(s: seq<T>) yields (t: T) ensures ts == s { var i := 0; while i < |s| invariant 0 <= i <= |s| invariant ts == s[..i] { yield s[i]; i := i + 1; } }
iterator R7<T(0)>(n: nat) yields (t: T) { assert |ts| == 0; assert t in ts; }
iterator R8(n: nat) yields (t: int) { t := 4; assert ts == []; yield; assert ts == [4]; t := 5; assert ts == [4]; }
