type {:axiom} First
module {:axiom} M1 { class {:axiom} C1 { } module {:verify false} Inner { method {:axiom} I() } lemma {:axiom} Z1() }
class {:axiom} Second { var {:axiom} f: int var {:axiom} g: int, h: int const {:axiom} k: int constructor Named() ensures false }
import opened M1
@Axiom lemma At() ensures false
@VerifyOnly method AtOnly() { }
@AssumeCrossModuleTermination class ACM { }
module Rep { trait {:termination false} {:axiom} TA { } trait {:termination true} TB { } }
method {:verify true} V1() ensures 1 == 1
method {:extern} {:verify false} V2() requires true ensures true
function {:extern} V3(): int
function {:extern} {:axiom} V4(): int ensures true
function {:axiom} {:only} V5(): int
ghost function V6(): int ensures true
method C(x: int, s: set<int>) { calc { x; } calc { 1; == { assume 1 == 1; } (assume 2 == 2; 1); == 1; } if x == 1 { assume 3 == 3; } else if (assume 4 == 4; true) { assume 5 == 5; } else { assume 6 == 6; }
  assert forall y: int :: y in s ==> (y == y && (assume 7 == 7; true));
  assert !exists y: int :: y in s && y != y && (assume 8 == 8; true);
  forall y | y in s ensures y == y && (assume 9 == 9; true) ensures (assume 10 == 10; true) { }
  modify {} ; hide *; reveal V6; var a :| (assume 11 == 11; true) && a == 1;
  var m := match x { case 1 => 2 case _ => assume 12 == 12; 3 };
  label L: { assume 13 == 13; } assert L2: (assume 14 == 14; true);
  while x > 1 decreases x invariant true { break; } }
method Star() decreases * { while true decreases * { } }
opaque function Op(): int ensures (assume 16 == 16; true) { 1 }
method UseCall() returns (z: int) { z := Two(assume 17 == 17; 1); var q := new Second.Named(); }
method Two(a: int) returns (z: int) { opaque ensures (assume 18 == 18; true) { assume 19 == 19; } z := 1; }
