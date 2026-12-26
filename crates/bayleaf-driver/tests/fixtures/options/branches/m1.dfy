datatype D = A | B(x: int) | C(d: D, b: bool)
function F1(d: D): int { match d case A => 1 case B(_) => 2 case C(_, _) => 3 case _ => 4 }
function F2(d: D): int { match d case A | A => 1 case B(x) => 2 case C(_, true) => 3 case C(_, _) => 4 }
function F3(b: bool): int { match b case true => 1 case false => 2 case _ => 3 }
function F4(b: int): int { match b case 1 => 1 case 1 => 2 case _ => 3 case 5 => 4 }
method M1(d: D) { match d { case A => return; case A => print 1; case x => case B(3) | C(A, _) => } }
function F5(d: D, e: D): int { match (d, e) case (A, A) => 1 case (_, _) => 2 case (B(1), C(_, _)) => 3 }
function F6(d: D): int { match d case C(A, true) => 1 case C(A, false) => 3 case C(A, _) => 4 case C(_, _) => 7 case A => 5 case B(0) => 6 case B(n) => 8  case B(1) => 9 }
ghost function F7(s: string): int { match s case "a" => 1 case "b" => 2 case "a" => 3 case _ => 4 }
const c: int := match D.A case A => 1 case A => 2 case _ => 3
type T = x: int | match x case 1 => true case 1 => false case _ => false witness 1
function F8(d: D): int { match d { case A => 1 case B(x) => 5 case C(C(C(A, _), _), _) => 6 case C(_, _) => 3 case C(A, _) => 2 } }
function F9(r: real, ch: char): int { match (r, ch) case (1.0, 'a') => 1 case (1.0, _) => 3 case (1.0, 'b') => 1 case _ => 2 case (_, _) => 3}
