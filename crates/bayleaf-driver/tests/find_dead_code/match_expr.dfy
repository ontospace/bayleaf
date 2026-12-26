module M {
  datatype D = A | B(v: int) | C(w: int, t: bool)
  function {:testEntry} X(d: D): int
    requires !d.A?
  {
    match d
    case A => 0
    case B(v) => v
    case C(w, t) => if t then w else 0
  }
}
