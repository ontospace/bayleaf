module M {
  method {:testEntry} W(n: int) returns (r: int)
  {
    var i := 0;
    while i < n
      invariant i > 3 && i < 3
    {
      i := i + 1;
    }
    r := 2;
    print r;
  }
}
