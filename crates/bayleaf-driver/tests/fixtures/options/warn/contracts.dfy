lemma L1() ensures 1 == 1 ensures true
function F1(): (r: int) ensures {:axiom} r == 1 ensures r > 0 && r == 1
method {:axiom} M1() ensures false
method {:extern} E1() returns (n: nat)
method {:extern} E2(n: nat) { }
function {:extern} E3(): int requires false { 1 }
method {:extern} {:axiom} E4() ensures 1 == 1
method {:extern} E5() returns (c: C)
method {:extern} E5a() returns (c: C?)
method {:extern} E6() returns (c: int -> int, d: int)
method {:extern} E7() returns (c: int ~> int)
method {:compile false} {:extern} E8() ensures 1 == 1 { }
twostate lemma TL() ensures 2 == 2
least lemma LL() ensures 2 == 2
greatest predicate GP()
ghost predicate P() ensures P() ==> true
twostate predicate TP() ensures TP() ==> true
ghost function {:verify false} VF(): int { 3 }
method {:verify true} VT() { }
lemma {:verify false} VL() ensures false
class C { constructor() ensures true constructor {:verify false} X() { } var f: int static method S() ensures true }
trait T { var tf: int method Q() ensures 1 == 1 static method SQ() ensures 1 == 1 function QF(): int ensures 1 == 1 lemma {:verify false} QV() }
abstract module Ab { lemma L() ensures false method {:extern} Em() returns (n: nat) lemma {:verify false} AV() }
module B refines Ab { lemma L() ensures false { assume {:axiom} false; } }
module Bc refines Ab { }
iterator It() ensures false
