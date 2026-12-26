module A.B { class {:axiom} C { method {:axiom} M() const {:axiom} k: int ghost const {:axiom} g: int constructor () ensures true } }
module {:extern} X { method {:extern} E(x: int) requires x > 0 }
iterator {:axiom} It() { }
lemma L() ensures false
trait {:termination false} T { ghost predicate P() ensures P() }
datatype {:axiom} D = D1
