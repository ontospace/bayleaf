class E2 { constructor (n: int) { } constructor N(n: int := 3) { } }
class E3 { constructor () { } }
class E5 { var x: int method Init() { } method Out() returns (r: int) { } static method St() { } ghost method Gh() { } lemma Le() { } function Fn(): int { 3 } }
trait T { }
iterator It(n: int := 3) yields (y: int)
method N() {
  var c := new E2;
  var g := new E3;
  var i := new It;
}
