type W = x: int | (x > 5) witness 3
method P(x: int)
  requires (x > 1)
{ }
method Q(x: int) returns (r: int)
  ensures (r > 1)
{ r := x; P(x); }
method R(x: int) {
  assert (x > 1);
  assert (x > 2 && (x > 3));
}
method S(x: int) {
  calc { true; ==> (x > 1); ==> ((x > 2) && x > 3); }
}
method T(x: int) {
  forall i: int {:nowarn} | i > 0 ensures (i > x) { }
}
method U(x: int) {
  for i := 0 to 3
    invariant ((x > 3))
    invariant (x > 4 && (x > 5))
    invariant (x + 1) > 9
  { }
}
method V(x: int) {
  while (x > 1)
    invariant (forall i: int | i == x :: (i > 7))
  { }
}
