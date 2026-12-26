module M {
  method {:testEntry} W(n: int) returns (r: int)
  {
    var i := 0;
    r := 0;
    while i < n
    {
      if i == 3 {
        break;
      }
      if i == 4 {
        i := i + 1;
        continue;
      }
      i := i + 1;
      r := i;
    }
    print r;
  }
}
