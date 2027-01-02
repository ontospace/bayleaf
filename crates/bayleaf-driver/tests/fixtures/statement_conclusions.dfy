predicate Both(b:bool,c:bool) { assume {:axiom} b; b && c }
lemma Guarded(b:bool,c:bool) requires c ensures Both(b,c) {}
lemma Whole(b:bool,c:bool) ensures Both(b,c) {}
predicate Test(x:int) { calc { x; == x+1; } x==x+1 }
lemma Fault(x:int) ensures Test(x) {}
predicate AssumeValue(b:bool) { assume {:axiom} b; b }
lemma AsValue(x:bool) { var b := AssumeValue(x); assert b; }
lemma Nested(x:bool) { assert (assert x by { } x); }
