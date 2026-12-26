datatype R = Ok(b: bool) | No {
  predicate IsFailure() { No? }
  function PropagateFailure(): R { this }
  function Extract(): bool requires Ok? { b }
  predicate Mem(c: bool) { c &&
    b ==> c }
}
method N(b: bool) returns (r: R) { return Ok(b); }
const k: bool := true &&
   false ==> true
type T = b: bool | b &&
   b ==> b witness true
function Fail(a: bool, b: bool): R {
  var x :- Ok(a &&
    b ==> a);
  Ok(x &&
  a ==> b)
}
function Such(a: bool, b: bool): bool {
  var x :| x == a &&
    (b ==> a);
  assert a &&
    b ==> a || !a;
  var f := (y: bool) requires a &&
     b ==> y => y &&
     a ==> b;
  var g := set z: bool {:trigger Tr(z)} | z &&
      a ==> b :: z &&
      a ==> b;
  a == (b &&
    a ==> b) == b
} by method {
  assume {:axiom} false &&
    a ==> b;
  return a;
}
method Stmts(a: bool, b: bool, r: array<bool>) returns (o: R)
  modifies if a then {r} else {} +
    {r}
{
  forall i {:trigger Ti(i)} | 0 <= i < r.Length && a &&
    b ==> false ensures b &&
     a ==> a {
    assert a &&
       b ==> a;
  }
  forall i | 0 <= i < r.Length { r[i] := a &&
     b ==> a; }
  calc {
    a &&
      b ==> a;
    { assert a &&
      b ==> a; }
    b &&
      a ==> b;
  ==>
    true && a &&
      a ==> b || true;
  }
  match a && (b &&
    b ==> a)
  case true => assert a &&
     b ==> a;
  case _ => assert a &&
     b ==> a;
}
predicate Tr(z: bool) { z }
predicate Ti(i: int) { true }
