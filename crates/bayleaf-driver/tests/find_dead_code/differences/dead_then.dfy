module M {
  method {:testEntry} Dead(x: int) returns (r: int)
    requires x > 0
  {
    if x < 0 {
      r := 1;
    } else {
      r := 2;
    }
  }
}
