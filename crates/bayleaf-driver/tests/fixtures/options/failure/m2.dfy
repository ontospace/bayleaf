class Old { var b: bool
  method IsFailure() returns (r: bool) { return false; }
  function PropagateFailure(): int { 1 }
  function Extract(): int { 1 }
}
class C { }
method G(o: Old) returns (r: int) {
  var x :- o;
  var y :- expect o;
  return 1;
}
method H(o: C) returns (r: int) { var x :- o; }
