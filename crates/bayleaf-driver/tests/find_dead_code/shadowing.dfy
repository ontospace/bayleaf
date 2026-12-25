module M {
  method {:testEntry} E(x: int) returns (r: int)
  {
    r := 0;
    {
      var x := 5;
      if x < r { print x; }
      r := x;
    }
    if x > 0 { return; } else if x < 0 { r := 2; return; }
    if x != 0 { print x; }
    print r;
    return;
  }
  method {:testEntry} V() { print "a"; print "b"; }
  method {:testEntry} W(b: bool) returns (r: string) { if b { r := "x"; } else { r := "y"; } if r == "z" { print r; } }
}
