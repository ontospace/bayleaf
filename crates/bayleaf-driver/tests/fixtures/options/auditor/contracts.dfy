trait Printable {
  method Render() returns (s: string)
    ensures |s| >= 0
}

method {:axiom} TrustedAxiom(x: int)
  ensures x == x

method {:extern} ExternalCall(x: int)
  ensures x > 0

method {:verify false} UncheckedMethod() {
  assume false;
}

datatype Status = Ok | Fail {
  predicate IsFailure() { Fail? }
  function PropagateFailure(): Status { this }
}

method DivergingLoop(n: int)
  decreases *
{
  var x: int :| assume x > 0;
  x :| assume x > 1;
  :- assume Ok;
  while true
    decreases *
  {
    break;
  }
}

lemma BodylessLemma(x: int)
  ensures x == x

method PlainEnsure(x: int) returns (y: int)
  ensures y == x
{
  y := x;
}
