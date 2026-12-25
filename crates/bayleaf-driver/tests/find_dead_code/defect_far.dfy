module M {
  method {:testEntry} D(x: int) returns (r: int)
    requires x > 0
  {
    if x < 0 {
      r := 1;
    }
    print x;
    if x < -5 {
      print 9;
    } else {
      print 8;
    }
  }
}
