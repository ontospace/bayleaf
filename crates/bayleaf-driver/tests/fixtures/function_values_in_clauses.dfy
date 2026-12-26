datatype D = D(f: int -> int, p: int --> int)
datatype O<+T> = O(v: T)
function Ap(f: int ~> int, x: int): int reads f.reads(x) requires f.requires(x) { f(x) }
method Q(f: int ~> int) requires f.requires(2) && f.reads(2) == {} {}
class C { var x: int var g: int ~> int constructor () { g := i => i; } }
method f1(g: int ~> int) { var h: int -> int := g; }
method f2(m: map<int, int ~> int>) requires 1 in m { var n: map<int, int -> int> := m; Q(n[1]); }
method f4(s: seq<int ~> int>) requires |s| > 0 { var n: seq<int -> int> := s; Q(n[0]); }
method f5(c: C) { Q(c.g); }
method f6(d: D) { Q(d.p); }
method f7(d: D) ensures false { Q(d.f); }
function f8(d: D): int { Ap(d.p, 2) }
function f9(d: D): int ensures false { Ap(d.f, 2) }
method f10(d: D) ensures false { var h: int ~> int := d.f; var k: int ~> int; k := h; }
method f11(d: D, b: bool) { var h: int ~> int := if b then d.f else d.p; assert h.requires(2); }
method f12(d: D, b: bool) { var h: int ~> int := if b then d.f else d.p; assert h.reads(2) == {}; }
function f13(d: D): (r: int --> int) ensures r.requires(7) { d.f }
function f14(x: int): int requires (exists f: int ~> int :: f.requires(x) && f.reads(x) == {}) && x / 0 == 1 { 1 }
function f15(x: int): int requires exists f: int ~> int :: f.requires(x) && f.reads(x) == {} ensures false { 1 }
method f16() { var k := (g: int ~> int, x: int) requires g.requires(x) && g.reads(x) == {} => g(x); }
method f17() { var k := (x: int) requires exists g: int ~> int :: g.requires(x) && g.reads(x) == {} => x; }
method f18() { var k := (g: int ~> int, x: int) requires g.reads(x) == {} || g.requires(x) => 1; }
ghost predicate f19(x: int) requires exists c: int :: c == 3 { true }
lemma f20(x: int) requires exists c: C | false :: c.x == 3 { }
function f21(c: C): int requires c.x == 3 ==> x() == 3 { 1 }
function x(): int { 3 }
function f22(c: C): int requires if c.x == 3 then false else true { 1 }
function f23(c: C): int requires if c.x == 3 then true else false { 1 }
function f24(c: C): int requires c.x == 3 && false { 1 }
function f25(c: C): int requires c.x == 3 || false { 1 }
function f26(c: C): int requires false || c.x == 3 { 1 }
function f27(c: C): int requires (c.x == 3 && false) || true { 1 }
function f28(c: C): int requires false ==> c.x == 3 { 1 }
function f29(c: C): int requires true <== (c.x == 3 && false) { 1 }
