module M {
  function H(x: int): int { x }
  method {:testEntry} P(a: bool, b: bool, c: bool) returns (r: bool) {
    r := a && (b && c);
    r := a ==> b ==> c;
    r := (a || b) && c;
    r := if a then (H(1)) == 1 else (H(2) == 2);
    r := if a then (if b then b else c) == c else H(2) + H(3) == 2;
    r := if a then ((b && c)) else (((b || c)));
    r := match a case true => (b && c) case false => H(4) == (H(3));
    print r;
  }
}
