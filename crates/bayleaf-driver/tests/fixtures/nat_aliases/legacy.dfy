type seats = nat
type Chairs = seats
type Group = seq<int>
method A(s: nat, a: seq<int>) requires s - |a| != 0 {}
method B(s: seats, a: seq<int>) requires s - |a| != 0 {}
method C(s: nat, a: Group) requires s - |a| != 0 {}
method D(s: seats, a: Group) requires s - |a| != 0 {}
method E(s: Chairs, a: Group) requires s - |a| != 0 {}
method F(s: seats) requires s - 5 != 0 {}
method G(s: nat) requires s - 5 != 0 {}
method H(s: nat, n: int) requires s - n != 0 {}
method I(s: nat, n: nat) requires s - n != 0 {}
method J(s: seats, n: seats) requires s - n != 0 {}
method K(a: seq<int>,s:nat) requires |a| - s != 0 {}
method L(s: nat, a: seq<int>) requires s - |a| > 0 {}
method M(s: nat, a: seq<int>) returns (v:int) {v:= s - |a|;}
