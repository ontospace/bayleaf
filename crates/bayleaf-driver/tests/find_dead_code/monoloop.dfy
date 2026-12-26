module M {
  method {:testEntry} W(n: int) returns (r: int)
  {
    var i := 5;
    r := 0;
    while i < n
    {
      if i < 3 { return 1; }
      i := i + 1;
    }
    if i < 2 { print i; }
    print r;
  }
}
