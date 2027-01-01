type Seats = nat
method Q(c: int, a: seq<int>, s: Seats)
  requires c in a
  requires forall x :: x in a && s - |a| != 0 ==> x >= 0
  requires s - |a| != 0
{}
