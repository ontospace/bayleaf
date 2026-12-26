module M {
  datatype Res = Ok(v: int) | Err {
    predicate IsFailure() { Err? }
    function PropagateFailure(): Res requires IsFailure() { Err }
    function Extract(): int requires !IsFailure() { v }
  }
  method Get(x: int) returns (r: Res) ensures x > 0 ==> r.Ok? { if x > 0 { r := Ok(x); } else { r := Err; } }
  method {:testEntry} D(x: int) returns (r: Res)
    requires x > 5
  {
    var v :- Get(x);
    print v;
    r := Ok(v);
  }
}
