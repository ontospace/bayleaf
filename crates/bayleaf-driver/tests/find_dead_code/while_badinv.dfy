module M {
  method {:testEntry} W(n: int) returns (r: int)
  {
    var i := 0;
    r := 0;
    while i < n
      invariant i == 7
    {
      r := 1;
      i := i + 1;
    }
    print r;
    print i;
  }
}
