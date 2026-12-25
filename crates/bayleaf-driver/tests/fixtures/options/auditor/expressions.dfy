datatype R = Ok | Bad { predicate IsFailure() { Bad? } function PropagateFailure(): R { this } }
function Z(): R { Ok }
function H(x: int := (assume 0 == 1; 3)): int { x }
method A1(s: set<int>) returns (r: R) { var f :| assume f > 3; }
method A2(s: set<int>) returns (r: R) { :- assume Z(); }
method A3(s: set<int>) returns (r: R) { assert forall x: int {:nowarn} :: (assume 1 == 1; forall y: int {:nowarn} :: (assume 2 == 2; true)); }
method A4(s: set<int>) returns (r: R) { ghost var q := set x: int | x in s && (assume 1 == 1; true) :: (assume 2 == 2; x); }
method A5(s: set<int>) returns (r: R) { var q := (x: int) requires (assume 3 == 3; true) => (assume 2 == 2; x); }
method A6(s: set<int>) returns (r: R) { var q := var z := (assume 3 == 3; 3); if (assume 4 == 4; true) then z else (assume 5 == 5; 1); }
method A7(s: set<int>) returns (r: R) { match Z() { case Ok => assume 1 == 1; case Bad => assume 2 == 2; } var z := match Z() { case Ok => assume 3 == 3; 1 case Bad => assume 4 == 4; 2 }; }
method A8(s: set<int>) returns (r: R) { var a: array<int> := new int[3](i => (assume 1 == 1; 3)); a[(assume 2 == 2; 0)] := (assume 3 == 3; 1); var b, c := (assume 4 == 4; 1), (assume 5 == 5; 1); b, c := (assume 6 == 6; 1), 3; }
method B2(s: set<int>) returns (r: R) requires (assume 1 == 1; true) modifies (assume 2 == 2; {}) ensures (assume 3 == 3; true) decreases (assume 4 == 4; 3) { return (assume 5 == 5; Ok); }
method B3(s: set<int>) returns (r: R) { calc { (assume 1 == 1; 1); { assume 2 == 2; } 1; } print (assume 3 == 3; 1); expect (assume 4 == 4; true), (assume 5 == 5; "x"); assert (assume 6 == 6; true); assume {:axiom} (assume 7 == 7; true); { assume 8 == 8; } label L: assume 9 == 9; }
method B4(s: set<int>) returns (r: R) { forall x: int | x in s && (assume 1 == 1; true) ensures (assume 2 == 2; true) { assume 3 == 3; } modify (assume 4 == 4; {}); var (p, q) := (assume 5 == 5; (1, 2)); assert true by { assume 6 == 6; } }
predicate PQ() { exists x: int {:trigger PR(x)} :: x in {1} && x == PR(x) && (assume 2 == 2; true) }
function PR(x: int): int { x }
