method {:axiom} TrustedAxiom(x: int)
  ensures x == x

method {:extern} ExternalCall(x: int)
  ensures x > 0

method BadAssume() {
  assume false;
}

lemma BodylessLemma(x: int)
  ensures x == x

method PlainEnsure(x: int) returns (y: int)
  ensures y == x
{
  y := x;
}

method Diverge()
  decreases *
{
}
