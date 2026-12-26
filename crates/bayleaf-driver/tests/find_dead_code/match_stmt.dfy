module M {
  datatype D = A | B(v: int) | C(w: int, t: bool)
  method {:testEntry} X(d: D) returns (r: int)
    requires !d.A?
  {
    match d
    case A =>
      r := 0;
      print r;
    case B(v) =>
      r := v;
      print r;
    case C(w, t) =>
      if t && w > 0 {
        r := w;
      } else {
        r := 0;
      }
      print r;
    print "done";
  }
}
