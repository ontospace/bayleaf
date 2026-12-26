module M { class C { method N(s: set<int>) requires true ensures true { assert forall x :: x in s ==> x == x; } } trait T { method P() } }
function {:verify true} F(x: int): int { x } abstract module A { lemma L() ensures false }
