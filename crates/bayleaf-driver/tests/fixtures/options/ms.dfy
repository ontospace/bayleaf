datatype D = A | B
function Id<T>(x: T): T { x }
method M() {
  var o := 3;
  match o { case 3 => case _ => }
  var p := 2.5;
  match p { case 2.5 => case _ => }
  var q := o + 1;
  match q { case 4 => case _ => }
  var r := A;
  match r { case A => case B => }
  var s := Id(o);
  match s { case 1 => case _ => }
  var u := match o { case 3 => 1 case _ => 2 };
  var c := 'a';
  match c { case 'a' => case _ => }
}
method N() {
  var a;
  match a { case 3 => case _ => }
  a := 4;
}
method O() {
  var b;
  match b { case A => case B => }
  b := A;
}
