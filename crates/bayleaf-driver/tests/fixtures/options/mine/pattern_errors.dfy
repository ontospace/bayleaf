datatype T = A(int) | B(nat) | C(bool) | D(int, int)
method W1(t: T) { match t case D(n, n) => var q: bool := 3; case A(k) => zz := 1; case _ => }
method W2(t: T) { match t case A(k) | B(k) => var q: bool := unknown; case _ => }
method W3(t: T) { match t case D(n, m) => { match t case D(n, n) => case _ => var x := yy; } case _ => var z := ww; }
