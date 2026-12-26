module A { class E0 { var x: int } class E1<X> { constructor Z(x: X) { } method Ini() { } } }
class E6 { constructor A() { } method Init() { } ghost method Gh() { } lemma Le() { } }
class E7 { var x: int method Init() { } method Two() { } }
method N() {
  var a := new A.E0;
  var b := new A.E1<int>.Ini();
  var c := new E6.Init();
  var d := new E6.A();
  d := new E6;

  var g := new E7.Two();
  var h: E6 := new E6;
  var i := new object;
}
