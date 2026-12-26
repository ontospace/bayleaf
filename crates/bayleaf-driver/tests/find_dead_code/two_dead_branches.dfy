module M {
  method {:testEntry} Dead(x: int) returns (r: int)
    requires x > 0
  {
    r := 0;
    if x < 0 {
      r := 1;
      print r;
    }
    if x == 5 && x == 6 {
      r := 3;
    }
    print r;
  }
}
