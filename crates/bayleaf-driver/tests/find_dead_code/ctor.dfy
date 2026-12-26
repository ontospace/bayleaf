module M {
  class Cell {
    var v: int
    constructor {:testEntry} (x: int)
      requires x > 0
    {
      if x < 0 {
        v := 1;
      }
      v := x;
      new;
      print v;
    }
    constructor {:testEntry} Named(x: int)
      requires x > 0
    {
      v := x;
      if x < 0 {
        v := 1;
      }
      new;
      print v;
    }
  }
}
