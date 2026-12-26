module M {
  method {:testEntry} F(n: int) returns (r: int)
    requires n > 0
  {
    r := 0;
    for i := 0 to n
      invariant r >= 0
    {
      if i < 0 {
        r := -1;
      }
      r := r + 1;
      print r;
    }
    if r < 0 {
      print r;
    }
    print r;
  }
}
