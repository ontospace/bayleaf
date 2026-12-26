datatype D = D(f: int -> int, p: int --> int)
class C { const f: int -> int var v: int -> int constructor () { f := i => i; v := i => i; } }
function Ap(f: int ~> int, x: int): int reads f.reads(x) requires f.requires(x) { f(x) }
function Pa(f: int --> int, x: int): int requires f.requires(x) { f(x) }
method N(f: int ~> int) requires f.requires(2) {}
method Q(f: int ~> int) requires f.requires(2) && f.reads(2) == {} {}
function Id(f: int -> int): int -> int { f }
datatype E = E(f: int ~> int)
function a1(d: D): int { var f: int ~> int := d.f; Ap(f, 2) }
function a2(d: D): int { var f := d.f; Ap(f, 2) }
function a3(d: D): int { Pa(d.f, 2) }
function a4(d: D): int requires d.p.requires(2) { Ap(d.p, 2) }
function a5(c: C): int { Ap(c.f, 2) }
function a6(c: C): int reads c { Ap(c.v, 2) }
function a7(s: seq<int -> int>): int requires |s| > 0 { Ap(s[0], 2) }
function a8(g: int -> int): int { Ap(Id(g), 2) }
function a9(d: D): int { var e := E(d.f); 3 }
function a10(d: D): int { var e := E(d.f); Ap(e.f, 2) }
method b1(d: D) { N(d.f); }
method b2(d: D) { Q(d.f); }
method b3(d: D) { var f: int ~> int := d.f; assert f.requires(2); assert f.reads(2) == {}; }
method b4(d: D) { var f: int ~> int; f := d.f; N(f); }
method b5(c: C) { var f: int ~> int := c.v; N(f); }
method b6(d: D) { var f: int ~> int, y := d.f, 1; Q(f); }
method b7(d: D) returns (f: int ~> int) ensures f.requires(2) { return d.f; }
method b8(d: D) returns (f: int ~> int) ensures f.requires(2) { f := d.f; }
method b9(d: D) { assert d.f.requires(2); }
method b10(d: D) { var h := d.f; Q(h); }
method b11(d: D) { var h := d.f; var k := (x: int) => Ap(h, x); }
method b12(d: D) { var h: int ~> int := d.f; var k := (x: int) requires h.requires(x) => Ap(h, x); }
method b13(m: map<int, int -> int>) requires 1 in m { Q(m[1]); }
method b14(g: int -> int) { Q(Id(g)); }
method b15(d: D) requires d.p.requires(2) { Q(d.p); }
function c1(d: D): (r: int ~> int) ensures r.requires(2) { d.f }
function c3(): int requires exists f: int ~> int :: f.reads(1) == {} && f.requires(1) { 1 }
function c4(): int requires exists f: int ~> int :: f.requires(1) { 1 }
function c5(x: int): int requires x > 0 ==> exists f: int ~> int :: f.requires(x) && f.reads(x) == {} && f(x) == 3 { 1 }
function c6(x: int): int requires !(exists f: int ~> int :: f.requires(x) && f.reads(x) == {}) { 1 }
function c7(x: int): int requires forall f: int ~> int :: f.requires(x) ==> f.reads(x) == {} { 1 }
function c8(x: int): int requires forall f: int ~> int :: f.reads(x) == {} && f.requires(x) { 1 }
function c9(f: int ~> int): int requires (f.requires(1) && f.reads(1) == {}) || (f.reads(2) == {} && f.requires(2)) { 1 }
function c10(f: int ~> int): int requires f.requires(1) || f.reads(1) == {} { 1 }
function c11(f: int ~> int): int requires f.reads(1) == {} || f.requires(1) { 1 }
function c12(x: int): int requires exists f: int ~> int | f.requires(x) :: f.reads(x) == {} { 1 }
function c13(x: int): int requires if x > 0 then exists f: int ~> int :: f.requires(x) && f.reads(x) == {} else true { 1 }
function c14(f: int ~> int): int requires f.reads(1) == {} <== f.requires(1) { 1 }
function c15(f: int ~> int): int requires (f.requires(1) && f.reads(1) == {}) == true { 1 }
method c16() requires exists f: int ~> int :: f.requires(1) && f.reads(1) == {} { }
