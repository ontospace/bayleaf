module M {
  datatype D = A(b: bool) | C(w: int, t: bool)
  method {:testEntry} C1(a: bool, d: D) returns (r: int)
  {
    match a {
      case true => r := 1;
      case false => r := 2;
    }
    match d {
      case A(true) => r := 1;
      case A(false) => r := 2;
      case C(w, true) => r := 3;
      case C(_, _) => r := 4;
    }
    match a
    case false => print r;
    case _ => print d;
    print a;
  }
}
