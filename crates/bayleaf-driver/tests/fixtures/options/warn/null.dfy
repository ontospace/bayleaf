class C { constructor (a0: C, b0: array<int>) { n := a0; a := b0; k := a0; } var n: C var m: C? var a: array<int> const k: C
  method M(c: C, d: C?, s: set<C>, q: seq<C>, u: multiset<C>, m1: map<C, int>, s2: set<C?>, a2: array?<int>) requires c != null
    ensures null == c
  { var x := c;
    if x == null { } if d == null { } if null in s { } if null !in s { } if null in q { } if null !in u { }
    if null in m1 { } if null !in m1 { } if null in s2 { } if this.n == null { } if n == null { } if a == null { } if a2 == null { }
    if (null) == c { } if c == (null) { } if (c) == null { } if k == null { } if F(c) == null { } if q[0] == null { }
    if this == null { } if c == d == null { } if null != null { }
    while true
    assert exists z: int {:nowarn} :: z == 1 ==> true;
    assert exists z: int {:nowarn} | z == 2 :: z == 1 ==> true;
    assert exists z: int {:nowarn} :: z == 1 <== true;
    assert exists z: int {:nowarn} :: (z == 1 ==> true);
    assert old(1) == 1;
  }
  function F(c: C): C { c }
  lemma Pr() ensures true
  lemma {:verify false} Pq(x: int)
  method N(s: set<int>, a: array<int>) modifies a {
    forall i | i in s { Pr(); }
    forall i | i in s { }
    forall i | i in s { assert i == i; }
    forall i | i in s { calc { 1; 1; } }
    forall i | 0 <= i < a.Length { a[i] := 1; }
    forall i | i in s { Pr(); Pr(); }
    forall i | i in s { { Pr(); } }
    forall i | i in s { { assert true; } }
    forall i | i in s { { } }
    forall i | i in s { var z := 1; }
    forall i | i in s { if * { } }
    forall i | i in s ensures true { assert true; }
    forall i | i in s { label L: Pr(); }
    forall i | i in s { assume {:axiom} true; }
    forall i | i in s { forall i | i in s { assert true; } }
    forall i | i in s { Pr(); assert true; }
    forall i | i in s { Pr(); assert true; }
    forall i | i in s { reveal F(); }
  }
}
method {:timeLimitMultiplier 2} {:timeLimit 3} TL() { }
method {:timeLimitMultiplier 2} {:rlimit 3} TL2() { }
const c0: C?
const c1 := c0 == null
function Fz(c: C): bool { c == null }
type S = x: int | (exists z: int {:nowarn} :: z == 1 ==> true) && x == 0
module MM { class P<T> { } trait Tr { }
 newtype nt = x: int | (exists z: int {:nowarn} :: z == 1 ==> true) && x == 0 witness (var t: Tr? := null; if t == null then 0 else 0)
 class U { method M(p: P<int>, o: object, t: Tr, a: array2<bool>, w: (P<int>, int)) ensures null in {p}
   { while true
     assert o != null && null != t && a != null && w.0 != null; var l: P<int> := p; var l2 := l; ghost var i: iset<Tr> := iset{}; assert null in i || l2 == null || null in map[p := 1]; }
   ghost const e: bool := exists z: int {:nowarn} :: z == 1 ==> true }
 datatype DD = DD(P<int>) | DF(x: P<int>, b: bool := x == null) { ghost function Q(): bool { exists z: int {:nowarn} :: z == 1 ==> true } } }
module MN refines MM { method Z(p: P<int>) { if p == null { } } }
