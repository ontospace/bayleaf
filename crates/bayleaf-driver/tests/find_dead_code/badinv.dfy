module M {
  method {:testEntry} W(n: int, k: int) returns (r: int)
  {
    var i := 0;
    r := 0;
    while i < n
      invariant i == 7
    {
      r := 1;
      return;
    }
  }
}
