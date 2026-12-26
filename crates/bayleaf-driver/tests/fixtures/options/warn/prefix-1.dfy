least predicate EP(x: int)
  requires assume 1 == 1; true
{ assume 2 == 2; true }
greatest lemma EL(x: int)
  requires assume 3 == 3; true
  ensures assume 4 == 4; true
  decreases assume 5 == 5; 5
{ assume 6 == 6; var z := assume 7 == 7; 3; assume 8 == 8; while true assume 9 == 9; }
least lemma E0(x: int) ensures assume 3 == 3; true
greatest predicate EQ(x: int) requires assume 1 == 1; true
greatest lemma E1() { assert {:only} true; assert old(1) == 1; assert!(false); forall x: int {:nowarn} ensures true { } forall x: int {:nowarn} | x == 1 { assert true; } while true }
