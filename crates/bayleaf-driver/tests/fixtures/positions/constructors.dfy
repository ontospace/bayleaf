datatype D = A(p: int) | B(q: D) | N
type Good = d: D | d.N? witness N

function F(g: Good): int { 0 }

method Calls(g: Good) {
  var a := F(A(1));
}

method Arguments(g: Good) {
  Calls(A(2));
}

function Result(b: bool): Good {
  if b then N else A(5)
}

function Ensured(b: bool): D
  ensures Ensured(b).N?
{
  if b then N else A(6)
}

const c: Good := A(3)

predicate Both(x: int) { x > 0 && x < 5 }

method Parts(x: int, y: int)
  requires x > 0
{
  assert x > 0 && y > 0 && x > 3;
  assert Both(x) && y > 7;
}
