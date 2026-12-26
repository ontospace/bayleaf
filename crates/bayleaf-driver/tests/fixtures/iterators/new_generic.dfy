module A { class E0 { } class E1<X> { constructor Z(x: X) { } method Ini() { } } }
method N() {
  var a := new A.E0();
  var b := new A.E1<int>();
  var c := new A.E1<int>.Q();
  var d := new A.E1.R(3);
  var e := new A.E1.Z;
}
