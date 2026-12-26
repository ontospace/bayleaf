module M {
  method {:testEntry} Main2(n: int) returns (r: int)
    requires n > 0
  {
    var a := new int[n];
    r := 1;
    print r;
  }
}
