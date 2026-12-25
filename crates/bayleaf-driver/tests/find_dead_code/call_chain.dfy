module M {
  method Swap(a: int, b: int) returns (x: int, y: int)
    ensures x == b && y == a
  { x, y := b, a; }
  method {:testInline} Abs(a: int) returns (x: int)
  { if a < 0 { return -a; } return a; }
  method {:testEntry} E(a: int, b: int) returns (r: int, s: int)
    requires a < b
  {
    r, s := Swap(a, b);
    if r < s { print "dead"; }
    r := Abs(a);
    if r < 0 { s := 7; }
    var t := Abs(r);
    if t != r { s := 9; }
    print s;
  }
}
