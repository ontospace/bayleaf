datatype T = A(int) | B(nat) | C(bool) | D(int, int)
function V5(t: T): int { match t case D(n, n) => 1 case A(k) | B(k) => 2 case _ => 3 }
function V7(t: T): int { match t case D(1 | 2 | 3, _) => 1 case _ => 3 }
function V9(t: T): int { match t case A(j) | B(k) | C(m) => 1 case _ => 3 }
