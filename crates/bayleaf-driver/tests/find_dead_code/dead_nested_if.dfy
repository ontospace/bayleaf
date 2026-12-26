module M {
  method {:testEntry} A(x: int) returns (r: int) {
    if x > 0 {
      if x < 0 {
        r := 1;
      }
    }
    assert x > 100;
    r := 4;
  }
}
