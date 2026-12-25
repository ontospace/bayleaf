include "inc.dfy"
abstract module Abs { lemma NoB() ensures 1 == 2 method P() { assume 1 == 1; } lemma {:axiom} Q() }
module Lib refines Abs { lemma {:axiom} LA() ensures 1 == 2
  class {:axiom} K { var x: int method {:only} M() { assume {:axiom} false; } constructor {:axiom} () { assume false; } method {:only} N() decreases * { while true decreases * { assume false; } } }
  trait {:termination false} T { function {:extern} F(n: nat): nat requires n > 0 ensures F(n) == 1 method {:extern} G(n: nat) returns (m: nat) }
  method Conc(c: K) reads {:assume_concurrent} c modifies {:assume_concurrent} c { }
  datatype {:axiom} D = D1 { function E(): int { assume 1 == 1; assume 2 == 2; 3 } const k := (assume 3 == 3; 4) }
  type {:axiom} S = x: int | (assume 0 == 0; x == 0)
  iterator It() yields (x: int) ensures false { assume false; }
}
@AssumeCrossModuleTermination trait TT { }
method Free(s: set<int>) { forall i | i in s ensures i == i; while true decreases 1 assert {:only} true; assert {:only} 1 == 1 by { assume 5 == 5; } expect true; }
function ByM(): int { 1 } by method { assume 7 == 7; return 1; }
method {:verify false} VV() { assume false; }
lemma Free2() ensures forall x: int {:nowarn} :: (assume x == x; true)
least lemma LL() ensures 1 == 1 { assume 9 == 9; }
least predicate LP() { assume 8 == 8; true }
const cc: int := assume 6 == 6; 1
