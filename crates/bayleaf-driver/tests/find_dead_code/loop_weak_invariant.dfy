module M {
  method {:testEntry} Loop(n: int) returns (r: int) {
    var i := 0;
    r := 0;
    while i < n
      invariant 0 <= i
    {
      if i < 0 {
        r := 7;
      }
      i := i + 1;
    }
  }
}
