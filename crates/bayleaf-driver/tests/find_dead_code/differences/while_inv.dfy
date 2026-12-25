module M {
  method {:testEntry} W(n: int) returns (r: int)
    requires n >= 0
  {
    var i := 0;
    r := 0;
    while i < n
      invariant 0 <= i <= n
    {
      i := i + 1;
      r := r + i;
      print r;
    }
    if i > n {
      r := -1;
    }
    print r;
  }
}
