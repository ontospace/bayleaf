include "lib.dfy"
datatype D = D1(x: nat := 3 - 4) | D2 { static method SM() { } }
iterator I1() yields (r: int) { yield 1; assert false; }
iterator I2(n: nat) yields (r: int) { yield n; }
method TwoErr(x: int) { assert x > 2; assert x > 3; }
greatest predicate P(x: int) { P(x + 1) }
greatest lemma GL(x: int) ensures P(x) { assert x > 3; }
least lemma LL(x: int) ensures x == x { assert x > 5; }
twostate lemma TS() { assert false; }
class C { var a: int constructor (n: nat) { a := n; } constructor K() ensures a == 1 { } }
newtype Pos = x: int | x > 0 witness 0 { const h: Pos := 0 }
type Sub = x: int | x > 0 witness 0
module M { method InM() { assert 1 > 2; } }
