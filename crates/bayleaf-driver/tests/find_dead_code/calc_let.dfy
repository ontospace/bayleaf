module M {
  method {:testEntry} C(a: int, b: int) returns (r: int) {
    calc { a + b; == b + a; }
    assert a == a by { assert b == b; }
    r := var y := a; y + 1;
  }
}
