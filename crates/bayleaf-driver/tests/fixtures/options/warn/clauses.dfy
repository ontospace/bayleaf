datatype D = D1(x: int) | D2
class K { var g: K? var h: int function F(): bool }
lemma A1(x: int, s: seq<int>, d: D, b: bool, a: array<int>, k: K)
  ensures (x == 1)
  ensures 0 <= x < 5
  ensures d.D1?
  ensures b
  ensures k.F()
  ensures [b][0]
  ensures x in s
  ensures x !in s
  ensures b ==> b
  ensures b <== b
  ensures !b
  ensures b && b && b
  ensures (b || b) && (b || b)
  ensures if b then b else b
  ensures match d { case D1(_) => b case D2 => b }
  ensures var z := b; z
  ensures G(b)
  ensures d is D
  ensures old(k.h) == 1
  ensures k.h > 1 <==> b
  ensures fresh(k)
  ensures forall z {:nowarn} :: z == z + x
  ensures && b && b
  ensures ((b))
  ensures true
  ensures unchanged(k)
  ensures D1(1) == d
  ensures G2(b)(b)
function G(b: bool): bool
function G2(b: bool): bool -> bool
abstract module R0 { lemma {:verify false} Va() lemma {:verify false} Vb() method Mo() { while true } method {:verify false} Vd() { assert old(1) == 1; } }
module R1 refines R0 { lemma {:verify false} Vc() method Mp() { assert old(1) == 1; while true } method Mq() { while false } }
function I<T>(b: T): T
lemma A2(x: int, s: seq<bool>, d: D, b: bool, a: array<bool>, k: K?, m: map<int, bool>)
  ensures I<bool>(b)
  ensures k is K
  ensures (k as K?) == k
  ensures b == b == b
  ensures b == b <==> b
  ensures s[0..1][0]
  ensures s[0 := true] == s
  ensures d.(x := 2) == d
  ensures (b, b).0
  ensures a[0]
  ensures m[1]
  ensures assert b; b
  ensures forall x: int {:nowarn} | x == 1 :: x == 1
  ensures |s| == 0
  ensures (x => x)(b)
