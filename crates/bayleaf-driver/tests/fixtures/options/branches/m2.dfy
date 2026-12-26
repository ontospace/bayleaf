include "m1.dfy"
module N refines Q { method X() { var z := match 1 case 1 => 2 case 1 => 3 case _ => 5; } }
module Q { method X() method Y(o: int) { match o case 1 => { match o case _ => case 3 => } case 1 => case _ => } }
datatype E = A | B(x: int) { function G(): int { match this case A => 1 case B(_) => 2 case A => 3 } }
const k := 3
method P(x: int) requires match x case k => true case 3 => true case _ => true { var f := (y: int) => match y case -1 => 1 case -1 => 3 case _ => 5; assert f(1) == 5;
  match (x, f) case (1, g) => case (2, h) => case (1, h) => case _ => }
lemma {:induction false} L(e: E) ensures match e case A => true case A => false case _ => true {}
function H(e: E, f: E): int { match e case B(1) => 1 case A => (match f case A => 1 case A => 4 case _ => 3) case A => 1 case _ => 2 } by method { match e case A => return 1; case A => return 1; case _ => return 2; } 
