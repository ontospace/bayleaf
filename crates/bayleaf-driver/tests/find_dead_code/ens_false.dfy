module M {
  method {:testEntry} Q(y: int) returns (r: int)
    ensures false
    ensures r > 100
  {
    r := 1;
    if y > 0 {
      r := 2;
    }
    print r;
  }
}
