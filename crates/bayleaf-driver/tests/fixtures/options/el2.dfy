datatype St = Ok(v: int) | Bad {
  predicate IsFailure() { Bad? }
  function PropagateFailure(): St { Bad }
  function Extract(): int requires Ok? { v }
}
datatype Sv = Ok2 | Bad2 {
  predicate IsFailure() { Bad2? }
  function PropagateFailure(): Sv { Bad2 }
}
datatype No = No(v: int)
datatype Half = Half(v: int) { predicate IsFailure() { true } }
method M0() { }
method M1() returns (s: St) { s := Ok(3); }
method M2() returns (s: St, t: int) { s := Ok(3); t := 4; }
method V1() returns (s: Sv) { s := Ok2; }
method V3() returns (s: Sv, t: int, u: bool) { s := Ok2; t := 4; u := true; }
method N1() returns (s: No) { s := No(3); }
method H1() returns (s: Half) { s := Half(3); }
method A() {
  var a, b :- expect M1();
  var c :- expect M2();
  var d, e, f :- expect V3();
  var g :- expect V1();
  :- expect M1();
  :- expect M2();
  :- expect V3();
  var h :- expect N1();
  var i :- expect H1();
  var j :- expect M0();
  var k :- expect 5;
  var l, m :- expect Ok(3);
  var n :- expect Ok(3), 4;
  var o :- expect Ok2;
  var p, q :- expect Ok2, 5;
  :- expect Ok2, 5;
  
}
