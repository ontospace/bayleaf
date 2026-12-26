ghost function F4(): int { L4(); 1 }
lemma L4() ensures false { var x := F4(); assert false; }
ghost function F5(n: nat): int { if n > 0 then F5(n - 1) else (L5(n); 1) }
lemma L5(n: nat) ensures false { assert F5(n) == 1; }
method L6() returns (ghost q: int) { q := F6(); } 
ghost function F6(): int { L7(); 1 }
lemma L7() ensures F6() == 1
