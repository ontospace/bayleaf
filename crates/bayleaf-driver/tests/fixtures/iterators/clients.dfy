iterator Gen(n: nat) yields (y: nat) yield ensures y < n ensures |ys| == n {
  var i := 0; while i < n invariant i <= n && |ys| == i { yield i; i := i + 1; } }
method Use() { var g := new Gen(4); assert g.ys == [];
  var m := g.MoveNext(); if m { assert g.y < 4; assert |g.ys| == 1; assert g.ys[0] == g.y; assert false; }
  else { assert |g.ys| == 4; assert false; } }
method Bad() { var g := new Gen(4); var m := g.MoveNext(); m := g.MoveNext(); }
method Loop() decreases * { var g := new Gen(4); while true invariant g.Valid() && fresh(g._new) decreases * { var m := g.MoveNext(); if !m { break; } } }
method Loop2() { var g := new Gen(4); while true invariant g.Valid() && fresh(g._new) decreases g._decreases0 { var m := g.MoveNext(); if !m { break; } } }
class D { var f: int }
iterator Mod(d: D) yields (y: int) modifies d reads d yield requires d.f == 3 { d.f := 3; yield; assert d.f == 3; var e := new D; e.f := 7; yield; assert e.f == 7; assert d.f == 2; }
method UseMod(d: D) modifies d { var g := new Mod(d); d.f := 2; var m := g.MoveNext(); }
method UseMod2(d: D) modifies d { var g := new Mod(d); d.f := 3; var m := g.MoveNext(); if m { d.f := 4; m := g.MoveNext(); } }
method UseMod3(d: D) { var g := new Mod(d); }
