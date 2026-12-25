module M {
  method {:testEntry} W(n: int) returns (r: int)
    decreases *
  {
    var i := 0;
    r := 5;
    while i != n
      decreases *
    {
      i := i + 1;
    }
    if r != 5 {
      r := 6;
    }
    print r;
  }
}
