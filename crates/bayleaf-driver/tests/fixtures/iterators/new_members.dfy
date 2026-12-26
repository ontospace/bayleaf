class E5 { var x: int method Init() { } method Out() returns (r: int) { } static method St() { } ghost method Gh() { } lemma Le() { } function Fn(): int { 3 } }
class E6 { constructor A() { } method Init() { } }
trait T { }
method N(e: E5) {
  var c := new E5.Out();
  var d := new E5.St();
  var f := new E5.Gh();
  var g := new E5.Le();
  var h := new E5.Fn();
  var i := new E5.x();
  var j := new E5.Zz();
  var k := new T();
  var l := new T;
  var m := new int;
  var n := new int();
  var o := new E6.Init();
}
