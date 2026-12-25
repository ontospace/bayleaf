datatype Color = Red | Green | Lit(n: int, b: bool, s: string, r: real, c: char)
function G(c: Color): int
  requires match c { case Red => true case _ => true }
  ensures match c { case Green => true case _ => true }
{ match c case Red => 1 case _ => 2 }
by method { match c { case Red => return 1; case _ => return 2; } }
const k := match Red case Red => 1 case _ => 2
type S = x: Color | (match x case Red => true case _ => false) witness Red
iterator It(c: Color) requires match c case Red => true case _ => true { match c { case Red => case _ => } }
least predicate L(c: Color) { match c case Red => true case _ => false }
twostate function Tw(c: Color): int { match c case Red => 1 case _ => 2 }
lemma Le(c: Color) ensures match c case Red => true case _ => true { calc { 1; { match c { case Green => case _ => } } 1; } }
method M(p: (Color, (int, bool), string), q: (real, char, int), t: (int, Color))
  modifies {} decreases match t case (_, Red) => 1 case _ => 2
{
  match p { case (Red, (3, true), "ab\n") => case (x, y, _) => }
  match q { case (1.50, 'c', -3) => case (_, '\n', 0x1F) => case _ => }
  match t { case (n: int, Red()) => case (_, Lit(1, false, "", 2.0, 'x')) => case _ => }
  var f := (c: Color) => match c case Red => 1 case _ => 2;
  if match t.1 case Red => true case _ => false { match t.1 { case Red => case _ => } }
  while match t.1 case Red => false case _ => false invariant match t.1 case Red => true case _ => true { match t.1 { case Red => case _ => } }
}
