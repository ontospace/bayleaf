module M {
  method {:testEntry} F(n: int) returns (r: int)
    requires n > 0
  {
    var x: int :| x > n;
    if x < 0 {
      print x;
    }
    var y := *;
    if y == 1 { r := 4; } else if y == 2 { r := 5; }
    if * { r := 3; }
    print r;
    { r := 7; }
    print r;
  }
}
