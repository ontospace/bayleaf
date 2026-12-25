module M {
  method {:testEntry} Main2(n: int) returns (r: int)
    requires n > 0
  {
    var a := new int[n];
    a[0] := 5;
    r := a[0];
    if r != 5 {
      r := 1;
      print r;
    }
    var i, j := 0, n;
    i, j := j, i;
    if i == j { print i; }
    print r;
  }
}
