class C { var x: int }
ghost predicate P(y: int)
method M7(c: C, n: nat) modifies c {
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant unchanged(c)
}
method M8(f: int ~> int, n: nat) {
  var i := 0;
  while i < n
    invariant f.requires(i)
}
method F2() {
  forall y: int
    ensures P(y)

  forall x: int | P(x)
}
