module M {
  method {:testEntry} D(x: int) returns (r: int)
    requires x > 0
  {
    if x < 0 {
      r := 1;
    } else if x == 5 {
      r := 2;
    } else { 
      r := 3;
    }
  }
}
