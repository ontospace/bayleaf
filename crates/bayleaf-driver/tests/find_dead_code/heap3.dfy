module M {
  class Cell { var v: int constructor(x: int) { v := x; } method Set(x: int) modifies this ensures v == x { v := x; } }
  method {:testEntry} Main2(n: int) returns (r: int)
    requires n > 0
  {
    var c := new Cell(n);
    c.v := 5;
    if c.v == 4 { print c.v; }
    c.Set(3);
    r := c.v;
    if r == 4 { print r; }
    print r;
  }
}
