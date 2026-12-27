module A {
  method Z() { }
  const k: int := 3
  const u: int
  type S = x: int | x > 3 witness 4
  type T = int
  type O
  newtype N = x: int | 0 <= x < 9
  newtype M = int
  datatype D = D1(x: int) | D2(y: int := 3) { function G(): int { 1 } method H() { assert false; } }
  class C { var f: int constructor () { } method Q() { } const h: int := 1 / 0 }
  trait T1 { function P(): int method R() function P2(): int { 3 } }
  class E extends T1 { function P(): int { 2 } method R() { } }
  least predicate L(x: int) { x == 0 || L(x - 1) }
  greatest lemma GL(x: int) { }
  iterator It(n: int) yields (r: int) { yield 1; }
  method NoBody() ensures 1 == 1
  function NoBodyF(): int
  lemma {:verify false} LV() { assert false; }
  function BM(): int { 1 } by method { return 1; }
  module In { method W() { assert false; } }
}
method Y() { }
module Bb refines A { method Extra() { } }
