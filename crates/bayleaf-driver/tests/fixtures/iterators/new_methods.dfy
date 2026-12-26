class E6 { constructor A() { } method Init() { } ghost method Gh() { } lemma Le() { } }
class E7 { var x: int method Init() { } ghost method Gh() { } lemma Le() { } }
method N() {
  var c := new E6.Init();
  var g := new E7.Gh();
  var h := new E7.Le();
  var i := new object;
}
