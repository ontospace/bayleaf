module M {
  method {:testInline} Help(x: int) returns (r: int) {
    if x > 5 {
      r := 1;
    } else {
      r := 2;
    }
    if r == 3 {
      r := 4;
      print r;
    }
  }
  method {:testEntry} Main2(y: int) returns (r: int)
    requires y < 3
  {
    r := Help(y);
    r := Help(y + 1);
    print r;
  }
}
