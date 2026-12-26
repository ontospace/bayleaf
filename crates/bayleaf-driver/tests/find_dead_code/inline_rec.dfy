module M {
  method {:testInline 2} Rec(n: int) returns (r: int)
    decreases n
    requires n >= 0
  {
    if n == 0 {
      r := 0;
    } else {
      r := Rec(n - 1);
      r := r + 1;
    }
    print r;
  }
  method {:testEntry} Main2(y: int) returns (r: int)
    requires y > 0
  {
    r := Rec(y);
    if y > 1 {
      r := 5;
      print r;
    }
    print r;
  }
}
