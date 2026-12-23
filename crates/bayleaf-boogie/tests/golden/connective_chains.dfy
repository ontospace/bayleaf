datatype Color = Red | Green | Blue(v: int)
class Cell { var data: int }

function P(x: int): bool requires x > 0 { x > 3 }
predicate Even(x: int) { x % 2 == 0 }

ghost predicate PlainAnd(s: seq<int>, a: int, b: int) {
  |s| > 3 && s[0] > a && s[1] / a > b && P(s[2]) && s[3] % b == 0
}
ghost predicate PlainOr(s: seq<int>, a: int, b: int) {
  |s| <= 3 || s[0] > a || s[1] / a > b || P(s[2]) || s[3] % b == 0
}
ghost predicate ImpliesRight(s: seq<int>, a: int, b: int) {
  |s| > 3 ==> s[0] > a ==> s[1] / a > b ==> P(s[2])
}
ghost predicate ImpliesLeft(s: seq<int>, a: int, b: int) {
  ((|s| > 3 ==> s[0] > a) ==> s[1] / a > b) ==> P(s[2])
}
ghost predicate ExpliesChain(s: seq<int>, a: int, b: int) {
  P(s[2]) <== s[1] / a > b <== s[0] > a <== |s| > 3
}
ghost predicate ExpliesNested(s: seq<int>, a: int, b: int) {
  P(s[2]) <== (s[1] / a > b <== (s[0] > a && |s| > 3 && a > 0))
}
ghost predicate Mixed(s: seq<int>, a: int, b: int) {
  ((|s| > 3 && s[0] > a) || s[1] / a > b) && (P(s[2]) || s[3] > 0) ==> s[1] % b == 0
}
ghost predicate Literals(s: seq<int>, a: int) {
  (true && s[0] > a && true && s[1] > a) || false || s[2] / a > 0 || (false || s[3] > 0) || s[4] > 0
}
ghost predicate LiteralImplies(s: seq<int>, a: int) {
  ((true ==> s[0] > a) ==> s[1] > a) && s[2] / a > 0 && P(s[3])
}
ghost predicate NegatedSpine(s: seq<int>, a: int) {
  !(s[0] > a) || !(s[1] > a) || !P(s[2]) || s[3] > 0
}
ghost predicate Quantified(s: seq<int>, a: int, b: int) {
  |s| > 3 && (forall i :: 0 <= i < |s| ==> s[i] / a > b) && s[0] > a
    && (exists j :: 0 <= j < |s| && s[j] % a == 0) && P(s[1]) && s[2] / b > 0
}
ghost predicate QuantifiedOr(s: seq<int>, a: int, b: int) {
  (exists j :: 0 <= j < |s| && s[j] % a == 0) || s[0] > a
    || (forall i :: 0 <= i < |s| ==> s[i] / a > b) || P(s[1])
}
ghost predicate Lets(s: seq<int>, a: int, b: int) {
  (var x := s[0]; x / a > 0) && s[1] > a && (var y, z := s[2], b; y / z > 0) && P(s[3]) && s[4] > 0
}
ghost predicate SuchThatFirst(s: seq<int>, a: int) {
  (var x :| x > a; x / a > 0) && s[1] > a && P(s[2]) && s[3] / a > 0
}
ghost predicate SuchThatMiddle(s: seq<int>, a: int) {
  s[0] > a && s[1] > a && (var x :| x > a; x / a > 0) && P(s[2]) && s[3] / a > 0
}
ghost predicate SuchThatLast(s: seq<int>, a: int) {
  s[0] > a || s[1] > a || P(s[2]) || (var x :| x > a; x / a > 0)
}
ghost predicate CompFirst(s: seq<int>, a: int) {
  |set x | 0 <= x < 10 && x > a| > 0 && s[1] > a && P(s[2]) && s[3] / a > 0
}
ghost predicate CompMiddle(s: seq<int>, a: int) {
  s[0] > a && |set x | 0 <= x < 10 && x > a| > 0 && s[1] > a && P(s[2]) && s[3] / a > 0
}
ghost predicate CompLast(s: seq<int>, a: int) {
  (s[0] > a ==> s[1] > a) && P(s[2]) && |set x | 0 <= x < 10 && x > a| > 0
}
ghost predicate MapAndSeqComp(s: seq<int>, a: int) {
  s[0] > a && (map x | 0 <= x < 10 :: x + a)[3] > 0 && s[1] > a && seq(5, i => i + a)[2] > 0 && P(s[2]) && s[3] / a > 0
}
ghost predicate LambdaFirst(s: seq<int>, a: int) {
  ((x: int) => x + a)(3) > 0 && s[1] > a && P(s[2]) && s[3] / a > 0
}
ghost predicate LambdaMiddle(s: seq<int>, a: int) {
  s[0] > a && ((x: int) => x * a)(3) > 0 && s[1] > a && P(s[2]) && s[3] / a > 0
}
ghost predicate LambdaLast(s: seq<int>, a: int) {
  s[0] > a || P(s[2]) || s[3] / a > 0 || ((x: int) => x - a)(3) > 0
}
ghost predicate FunctionValue(f: int -> bool, s: seq<int>, a: int) {
  s[0] > a && f == Even && f(s[1]) && P(s[2]) && s[3] / a > 0
}
ghost predicate StringFirst(t: string, s: seq<int>, a: int) {
  t == "first" && s[1] > a && P(s[2]) && s[3] / a > 0
}
ghost predicate StringMiddle(t: string, s: seq<int>, a: int) {
  s[0] > a && t != "middle" && s[1] > a && s != [1, 2, 3, 4] && P(s[2]) && s[3] / a > 0
}
ghost predicate StringLast(t: string, s: seq<int>, a: int) {
  s[0] > a && P(s[2]) && s[3] / a > 0 && t == "last"
}
ghost predicate StatementExpr(s: seq<int>, a: int) {
  s[0] > a && (assert s[1] > 0; s[1] > a) && P(s[2]) && s[3] / a > 0
}
ghost predicate Heap(c: Cell, d: Cell?, s: seq<int>, a: int) reads c, d {
  d != null && d.data > a && c.data / d.data > 0 && P(s[2]) && s[3] / a > 0
}
twostate predicate TwoState(c: Cell, s: seq<int>, a: int) reads c {
  old(c.data) > a && c.data / old(c.data) > 0 && P(s[2]) && s[3] / a > 0
}
ghost predicate BitVectors(x: bv8, y: bv8, z: bv0, s: seq<int>) {
  x / y > 1 && x & y == 0 && (x << 1) != y && x.RotateLeft(2) >= y && z == z && z + z <= z && s[0] > 0 && P(s[1])
}
ghost predicate Relations(c: Color, d: Color, u: set<int>, v: set<int>, m: map<int, int>, r: real, s: seq<int>) {
  c != d && c.Blue? && c.v > 0 && u <= v && u !! v && 3 in u && 4 !in m && u + v > u && m[3] > 0
    && r / r >= 1.0 && s <= s + s && 'a' < 'b' && (c == d <==> u == v) && (s decreases to s[1..]) && s[0] > 0
}
method M(s: seq<int>, a: int, b: int) returns (r: bool)
  requires |s| > 5 && a > 0 && s[0] / a > 0 && (forall i :: 0 <= i < |s| ==> s[i] > 0) && P(s[1])
  ensures r ==> s[0] > a && s[1] / a > b && P(s[2])
{
  r := s[0] > a && s[1] / a > b && P(s[2]) && ((x: int) => x + a)(3) > 0 && s[3] / a > 0;
  assert r || s[0] / a > 0 || P(s[1]) || |set x | 0 <= x < 10 && x > a| > 0;
}
