predicate A(a: bool, b: bool, c: bool)
  requires a &&
           b ==> c
  ensures A(a, b, c) ==>
    a &&
  b
  decreases if a then 1 else
      2 +
    3
{
  a &&
  b ==>
    c
}
predicate B(a: bool, b: bool, c: bool) {
  && a
  && b ==> c
}
predicate C(a: bool, b: bool, c: bool) {
  a ==>
    b &&
  c
}
predicate D(a: bool, b: bool, c: bool) {
  a <==
    b ||
  (c && b ==>
     a &&
   b)
}
predicate E(a: bool, b: bool, c: bool) {
  a &&
  b <==> c
}
predicate F(s: seq<int>) {
  forall i :: 0 <= i < |s| ==> s[i] == 0 &&
  s[i] == 3
}
predicate G(s: seq<int>) {
  exists i ::
    0 <= i < |s| && s[i] == 0 &&
  s[i] == 3
}
function H(s: seq<int>): int {
  var x := if |s| == 0 then 2 else 3
    + 4;
    x +
  5
}
function I(s: int): int {
  match s
  case 0 => 4
  case 1 => 5 +
    6
  case _ => 5 +
    6
}
function J(s: int): int {
  match s {
  case 0 => 4
  case _ => 5 +
    6
  }
}
method M(a: bool, b: bool, c: bool, s: seq<bool>) {
  var x := a &&
           b ==> c;
  var y :=
    a &&
    b ==> c;
  assert x ==> (a &&
    b);
  if a &&
     b ==> c {
     x := a && b &&
       c ==> b;
  }
  while a &&
     b ==> c
     invariant a &&
     b ==> c
     decreases if a then 3 else 4 +
      7
  { x := false; break; }
  print a &&
    b ==> c, 3;
  assert a &&
    b ==> c by { assert b &&
    b ==> c; }
}
