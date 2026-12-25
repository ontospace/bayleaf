module M {
  class Cell { var v: int constructor() { v := 0; } }
  method {:testEntry} Main2(c: Cell) returns (r: int)
  {
    r := c.v;
    if r != c.v { r := 1; print r; }
    print r;
  }
}
