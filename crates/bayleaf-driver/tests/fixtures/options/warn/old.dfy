datatype DT<X> = Green | Blue(value: X) { const kk := 3 }
newtype NT = x | 0 <= x < 86 { const value := 18 }
type OT<X> { const value := 18 }
method FA(d0: DT<int>, nt: NT, ot: OT<int>, r: int) requires d0.Blue? {
  label Label:
  if * { var x := 1; } else if * {
      ghost var f0 := old(d0.value); ghost var f1 := old(nt.value); ghost var f2 := old(ot.value); ghost var f3 := old(d0.kk);
  }
  ghost var g0 := old@Label(d0.value);
  ghost var f1 := old(nt.value);
  assert forall s: int {:trigger old(P(s))} :: P(s) == old(P(s));
  assert!(old(1) == 1);
}
predicate P(s: int)
lemma {:induction 3} I1(x: int) ensures old(1) == 1 { }
