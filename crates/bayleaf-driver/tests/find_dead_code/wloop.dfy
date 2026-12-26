module M {
  method {:testEntry} W(n: int, b: bool) returns (r: int)
    decreases *
    requires n > 0
  {
    r := 0;
    var i := 0;
    while i < n && r >= 0
      invariant r >= 0 && i <= n
      decreases n - i
    {
      i := i + 1;
      if i == 3 { continue; }
      if i > n { print i; }
      if b { break; }
      r := r + (if i > 2 then 1 else 2);
    }
    if r < 0 { return 5; }
    print r;
    while true
      decreases *
    {
      print i;
      if b { return 3; }
    }
  }
}
