datatype St = Ok(v: int) | Bad {
  predicate IsFailure() { Bad? }
  function PropagateFailure(): St { Bad }
  function Extract(): int requires Ok? { v }
}
datatype Sv = Ok2 | Bad2 {
  predicate IsFailure() { Bad2? }
  function PropagateFailure(): Sv { Bad2 }
}
method M1() returns (s: St) { s := Ok(3); }
method M2() returns (s: St, t: int) { s := Ok(3); t := 4; }
method M3() returns (s: Sv, t: int, u: bool) { s := Ok2; t := 4; u := true; }
method Ma() {
  var a, b :- expect M2();
  print a, " ", b, "\n";
  var c, d :- expect M3();
  print c, " ", d, "\n";
  a, b :- expect M2();
  print a + b, "\n";
  var e :- expect Ok(7);
  print e, "\n";
  var f, g :- expect Ok(1), 5;
  print f, g, "\n";
  :- expect Ok2;
}
method Main() { Ma(); }
