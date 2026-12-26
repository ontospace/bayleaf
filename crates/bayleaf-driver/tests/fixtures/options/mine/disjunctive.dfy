datatype T = A(int) | B(nat) | C(bool) | D(int, int)
method V1(t: T) { match t case D(n, n) => case _ => }
method V2(t: T) { match t case A(n) | B(n) => case _ => }
method V3(t: T) { match t case A(_) | B(n) => case _ => }
method V4(t: T) { match t case D(n, _) | D(_, n) => case _ => }
function V5(t: T): int { match t case D(n, n) => 1 case A(k) | B(k) => 2 case _ => 3 }
method V6(t: T, u: (T, T)) { match u case (A(n) | B(n), _) => case _ => }
method V8(t: T) { var D(b, b) := t; }
