module M {
  method {:testEntry} Loop(n: nat) returns (r: int) {
    var i := 0;
    r := 0;
    while i < n
      invariant 0 <= i <= n
    {
      if i > n {
        r := 7;
      }
      i := i + 1;
    }
  }
}
