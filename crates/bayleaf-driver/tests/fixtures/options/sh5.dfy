iterator It(x: int) yields (y: int) { var x := 3; var y := 4; yield 5; }
trait Tr { var z: int method m(z: int) { var z := 3; } }
class Cl extends Tr { constructor (z: int) { var z := 4; new; var z := 5; } method k() { var z := 3; } }
datatype D = D(a: int) { function g(a: int): int { var a := 3; a } method mm() { var a := 3; var D := 4; } const cc := var a := 1; a }
module M { const w := 3 method z(w: int) { var w := 3; } module N { method z(w: int) { var w := 4; } } }
