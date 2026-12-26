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
method A() returns (r: St) {
  var a, b :- M1();
  var c :- M2();
  var d, e, f :- V3();
  var g :- V1();
  :- M1();
  :- M2();
  :- V3();
  var h :- N1();
  var i :- H1();
  var j :- M0();
  var k :- 5;
  var l, m :- Ok(3);
  var n :- Ok(3), 4;
  var o :- Ok2;
  var p, q :- Ok2, 5;
  :- Ok2, 5;
  return Ok(1);
}
