class C<T> {
  method M<T>(x: T) {}
  function F<T>(x: T): T { x }
  var x: int
  method N() { var x := 1; }
}
datatype DD<U> = DD(u: U) {
  function F<U>(u: U): U { u }
}
trait Tr<V> { method M<V>(v: V) }
type Ab<W> { method M<W>(v: W) }

method {:warnShadowing false} Off(x: int) { { var x := 1; } }
method {:warnShadowing true} On(x: int) { { var x := 1; } }
method After(x: int) { { var x := 1; } }

iterator It(x: int) yields (y: int) {
  { var x := 1; }
  { var y := 1; }
}
lemma L(x: int) {
  calc {
    x;
    { var x := 1; }
    x;
  }
  label Q: { var x := 1; }
  assert x == x by { var x := 1; }
}
method Same() {
  var a, b := 1, 2;
  { var a, b := 3, 4; }
  { var a: int; var b :| b == 1; }
  { var (a, b) := (1, 2); }
}
module Inner {
  const x := 1
  method M() { var x := 2; }
}
