type Seats = nat
type Chairs = Seats
type Id<T> = T
type Group = seq<int>
method Direct(s: nat, a: Group) requires s - |a| != 0 {}
method Left(s: Seats, a: Group) requires s   /* space */-|a| != 0 {}
method Nested(s: Chairs, a: Group) requires s - |a| != 0 {}
method Mixed(s: Chairs, t: int) requires s - t != 0 {}
method OtherOrder(t: int, s: Chairs) requires t - s != 0 {}
method NatLeft(t: nat, s: Chairs) requires t - s != 0 {}
method Both(s: Id<nat>, t: Chairs) requires s - t != 0 {}
method OpenLeft(s: Chairs, a: Group) requires |a| - s != 0 {}
method Neg(s: Chairs) requires s + (-1) != 0 {}
method Guarded(s: Chairs, a: Group) requires s >= |a| && s - |a| != 0 {}
method ReturnInt(s: Chairs) returns (r: int) { r := s - 1; }
method ReturnAlias(s: Chairs) returns (r: Chairs) { r := s - 1; }
method IntContext(s: Chairs) returns (r: int) { r := 1 - s; }
method Inferred(s: Chairs) { var x := s; assert x - 1 == x - 1; }
method Element(s: seq<Chairs>) requires |s| > 0 requires s[0] - 1 != 0 {}
function Identity(s: Chairs): Chairs { s }
method FunctionResult(s: Chairs) requires Identity(s) - 1 != 0 {}
