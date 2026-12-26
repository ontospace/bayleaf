module L {
method P() { print 3; }
  method Q() { assume {:axiom} true; }
  method R(x: nat) { if x > 3 { print 4; } assume x > 3; }
}
