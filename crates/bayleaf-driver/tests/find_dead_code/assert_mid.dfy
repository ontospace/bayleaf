module M {
  method {:testEntry} A(x: int) returns (r: int)
  {
    r := 1;
    assert x > 5;
    print r;
    if x == 4 {
      print x;
    }
    assert false;
    r := 3;
    print r;
  }
}
