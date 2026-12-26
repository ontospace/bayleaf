class E0 { }
class E1 { constructor (t: (int, int)) { } }
class E2 { constructor (n: int) { } constructor N(n: int := 3) { } }
class E3 { constructor () { } }
class E4 { constructor Named() { } }
class E5 { var x: int method Init() { } }
method M() {
  var a := new E0;
  var b := new E1((1, 2));
  var c := new E2.N();
  var d := new E3();
  var e := new E4.Named();
  var f := new E5.Init();
  var g := new E3;
}
method N() {
  var a := new E0();
  var c := new E2;
  var c2 := new E2();
  var d := new E4();
  var e := new E4.Named;
  var e2 := new E2.N;
  var f := new E5();
  var g := new E1(1, 2);
}
