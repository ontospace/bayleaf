class Old2 { var b: bool
  function IsFailure(): bool { false }
  method PropagateFailure() returns (r: int) { return 1; }
  method Extract() returns (r: int) { return 1; }
}
class Old3 { var b: bool
  predicate IsFailure() { b }
  function PropagateFailure(): int { 1 }
}
class Old4 { var b: bool
  predicate IsFailure() { b }
  method Extract() returns (r: int) { return 1; }
}
method Get() returns (o: Old2, k: int)
method Get2() returns (o: Old3, k: int)
method G(o: Old2, p: Old3, q4: Old4) returns (r: int) {
  var x :- o;
  x :- o;
  var z, y :- Get();
  var q :- expect o;
  var q2: int :- assert o;
  var w :- assume {:axiom} q4;
  :- p;
  var u :- Get2();
  return 3;
}
class Old5<T> { var b: bool
  predicate IsFailure() { b }
  function PropagateFailure(): int { 1 }
  method Extract() returns (r: int) { return 1; }
}
trait Tr { }
datatype Dt = Dt { predicate IsFailure() { true } function PropagateFailure(): int { 1 } method Extract() returns (r: int) { return 1; } }
method GG(o: Old5<int>, p: Tr, q: Dt, o2: Old5?<nat>) returns (r: int) {
  var y :- q;
  var x :- o;
  var a :- o2;
  return 1;
}
