module M {
  datatype L = Nil | Cons(h: int, t: L)
  function {:testInline} Len(l: L): int { match l case Nil => 0 case Cons(_, t) => 1 + Len(t) }
  method {:testEntry} E(l: L, k: int) returns (r: int) {
    r := Len(l);
    if r == 0 && l.Cons? { print "no"; }
    match l {
      case Nil => print 0;
      case Cons(h, Nil) => if h > 3 { r := 1; } else { r := 2; }
      case Cons(h, Cons(g, _)) => if h == g && h != g { r := 3; }
    }
    print r;
  }
}
