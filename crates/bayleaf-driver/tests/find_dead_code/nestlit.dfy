module M {
  datatype D = A(b: bool, c: bool) | C(w: int, t: bool)
  method {:testEntry} C1(d: D, a: bool, k: int) returns (r: int)
    requires 1 <= k <= 2
  {
    match (a, k > 1)
    case (true, false) => r := 1;
    case (false, false) => r := 2;
    case (x, true) => r := 3;
    match d {
      case A(true, true) => r := 1;
      case A(false, _) => r := 2;
      case A(true, false) => r := 3;
      case C(w, true) => r := 3;
      case C(_, _) => r := 4;
    }
    match k {
      case 1 => r := 1;
      case 2 => r := 2;
    }
  }
}
