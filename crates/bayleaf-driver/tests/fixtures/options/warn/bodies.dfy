method A(s: set<int>) {
  forall i | i in s ensures i == i
  while true
  forall j | j in s { while false }
  forall k | k in s ensures k == k { forall m | m in s ensures m == m }
  if * { forall z | z in s ensures z == z }
  assert forall q :: q in s ==> q == q by { forall z | z in s ensures z == z while true decreases 1 }
}
lemma {:only} Le() ensures 1 == 1
lemma {:only} {:verify false} Lf() ensures 1 == 1
class C { const {:only} k: int method {:only} {:verify false} Q() method {:extern} {:only} N() returns (n: nat) const {:only 1} z: int := 3 }
iterator {:only} I(c: C) { while true  forall z: int | z == 1 ensures z == z }
function F(): int { calc { 1; == { while true } 1; } 1 } by method { while false return 1; }
