module N refines Q {
  method X() { var z := match 1 case 1 => 1 case 1 => 3 case _ => 4; }
  method Z() { var z := match 1 case 1 => 1 case 1 => 3 case _ => 4; }
  class C ... {
    method Own() { var z := match 1 case 1 => 1 case 1 => 3 case _ => 4; }
    method X() { var z := match 1 case 1 => 1 case 1 => 3 case _ => 4; }
  }
  const own := match 1 case 1 => 1 case 1 => 3 case _ => 4
}
module Q {
  method X()
  method Y(o: int) { var z := match o case 1 => 1 case 1 => 3 case _ => 4; }
  class C {
    method X()
    method Y(o: int) { var z := match o case 1 => 1 case 1 => 3 case _ => 4; }
  }
  type S = x: int | x < match x case 1 => 1 case 1 => 3 case _ => 4 witness -10
  function W(o: int): int { match o case 1 => 1 case 1 => 3 case _ => 4 }
  const c := match 1 case 1 => 1 case 1 => 3 case _ => 4
  datatype DD = AA(x: int := match 1 case 1 => 1 case 1 => 3 case _ => 4) { function dd(): int { match 1 case 1 => 1 case 1 => 3 case _ => 4 } }
}
type S = x: int | x < match x case 1 => 1 case 1 => 3 case _ => 4 witness match 2 case 1 => 1 case 1 => 3 case _ => 4
method Attr(x: int := match 1 case 1 => 1 case 1 => 3 case _ => 4) { assert true; }
iterator It() yields (x: int) requires 1 < match 1 case 1 => 1 case 1 => 3 case _ => 4 { yield match 1 case 1 => 1 case 1 => 3 case _ => 4; }
