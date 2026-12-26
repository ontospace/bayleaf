module M {
  method {:testEntry} E(n: int) returns (r: int)
  {
    r := 0;
    var i: int := 0;
    while i < n
      invariant 0 <= i
      invariant r == 2 * i
    {
      var j := 0;
      while j < 2
        invariant 0 <= j <= 2
        invariant r == 2 * i + j
      {
        r := r + 1;
        j := j + 1;
      }
      i := i + 1;
      if r % 2 == 1 { print r; }
    }
    if r < 0 { print r; }
    print r;
  }
}
