datatype Color = Red | Green | Mix(a: Color, b: Color)
datatype Box<T> = Box(t: T) | None
module In { datatype E = P | Q  function H(e: E): int { match e case P => 1 case Q() => 2 } }
class K {
  method M(c: Color) {
    match c {
      case Red =>
        match c { case Red => case Green => case Mix(Red, Mix(Green, _)) => case _ => }
      case Green() =>
      case Mix(Red, x) =>
      case Mix(_, _) =>
    }
  }
}
function F(c: Color): int {
  match c
  case Red | Green => 1
  case Mix(Green, Red()) => (match c case Red => 1 case _ => 2)
  case _ => 3
}
method T(c: Color, p: (Color, int)) requires c == (match c case Red => Red case _ => c) {
  match p { case (Red, 1) => case (Green, n) => case _ => }
  match (c, c) { case (Red, Green) => case _ => }
  var Box(z) := Box(3);
  { var c := 1; }
  assert (match c case Red => 1 case _ => 1) == 1;
}
method Aft(x: int) { { var x := 1; } }
