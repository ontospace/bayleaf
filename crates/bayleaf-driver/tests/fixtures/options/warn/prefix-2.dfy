least lemma EL(x: int)
  requires assume 3 == 3; true
  ensures assume 4 == 4; true
  decreases assume 5 == 5; 5
{ assume 6 == 6; while true assume 9 == 9; while false }
greatest lemma GL(x: int)
  requires assume 3 == 3; true
  ensures assume 4 == 4; true
  ensures assume 7 == 7; EP(x)
  decreases assume 5 == 5; 5
greatest predicate EP(x: int)
method Z() { while true assume 1 == 1; assert old(1) == 1; }
