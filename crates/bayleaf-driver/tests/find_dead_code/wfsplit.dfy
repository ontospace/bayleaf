module M {
  function F(x: int): int { x }
  method {:testEntry} P(x: int, s: seq<int>) returns (r: int) {
    r := 1;
    assume {:axiom} (forall i: int :: 0 <= i < |s| ==> s[i] > 0) && x > 100;
    assume {:axiom} x < 0;
    r := 2;
  }
  method {:testEntry} Q(x: int) returns (r: int) {
    r := 1;
    assume {:axiom} x > 100;
    assume {:axiom} x < 0;
    r := 2;
  }
  method {:testEntry} R(x: int) returns (r: int) {
    r := 1;
    assume {:axiom} (if x > 5 then x < 3 else x > 5);
    r := 2;
  }
  method {:testEntry} S(x: int) returns (r: int) {
    r := 1;
    assume {:axiom} (var q := x; q > q);
    r := 2;
  }
  method {:testEntry} T(x: int) returns (r: int) {
    r := 1;
    assume {:axiom} !(exists y: int {:trigger F(y)} :: F(y) == x);
    r := 2;
  }
}
