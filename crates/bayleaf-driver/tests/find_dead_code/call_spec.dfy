module M {
  method Help(x: int) returns (r: int)
    requires x > 0
    ensures r == x + 1
  {
    r := x + 1;
  }
  method {:testEntry} Main2(y: int) returns (r: int)
    requires y > 3
  {
    r := Help(y);
    if r == 2 {
      r := 0;
      print r;
    }
    print r;
  }
}
