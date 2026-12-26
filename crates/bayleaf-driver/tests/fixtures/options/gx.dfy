ghost method G(n: int) { expect n > 0, "a"; }
ghost method H(n: int) { print n, 1; }
method K(ghost n: int) { if n > 0 { print 2; expect true; } }
method Z() { var z: int; z :| z == 4; var y :| y == 3; var a: int; var b: int; a, b :| a == b; }
lemma L() { expect true; }
function F(): int { var x := 3; expect x > 2; x }
