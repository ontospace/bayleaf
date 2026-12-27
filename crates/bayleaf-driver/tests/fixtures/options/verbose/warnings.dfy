class C { var x: int constructor() modifies this { } }
method A() { var x: int := 3; assume x == 3; assert exists y: int :: y == 3 ==> y == 4; }
least lemma L(x: nat) decreases x { }
method {:timeLimitMultiplier 2} {:timeLimit 3} B() { }
