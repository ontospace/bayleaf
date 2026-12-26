module M {
  method {:testEntry} E(x: int) returns (r: int)
    requires x > 0
  {
    if x < 0 {
      return 1;
    }
    if x == 3 {
      return 2;
    }
    r := 3;
    print r;
  }
}
