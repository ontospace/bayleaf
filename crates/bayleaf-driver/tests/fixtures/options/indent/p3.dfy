include "p1.dfy"
include "p2.dfy"
class Cl {
  var f: bool
  constructor (a: bool, b: bool) ensures a &&
      b ==> a {
    f := a &&
      b ==> a;
    new;
    f := b &&
      b ==> a;
  }
}
method More(a: bool, b: bool, r: array<bool>) returns (o: R)
  decreases *
{
  var z :- N(a &&
    b ==> a);
  z :- N(a &&
    b ==> b);
  var c := new Cl(a &&
    b ==> a, b);
  var q := N(a &&
    b ==> z);
  var w :| w ==> a &&
    b;
  if { case a &&
      b ==> a => assert a &&
        b ==> a;
     case true => }
  while decreases * {
    case a &&
      b ==> a => break;
  }
  label L: { assert a &&
     b ==> a; }
  expect a &&
     b ==> a, if a then "a" else "b" +
    "c";
  o := *; 
  var t := new bool[2](i => i == 0 &&
     b ==> a);
  var u, v := a &&
     b ==> a, b &&
     a ==> b;
  assert forall i {:trigger Ti(i)} | 0 <= i < 2 :: i == 0 &&
    a;
  return No;
}
iterator It(a: bool, b: bool) yields (c: bool) requires a &&
     b ==> a ensures a &&
     b ==> a {
  yield a &&
     b ==> a;
}
least predicate LP(a: bool, b: bool) { a &&
   b ==> LP(a, b) }
least lemma LL(a: bool, b: bool) requires LP(a, b) ensures a &&
   a ==> a { assert b &&
     b ==> b; }
module RA { method Q(a: bool) ensures a &&
     a ==> a {} method Q2(a: bool) requires a &&
     a ==> a method Q3(a: bool) { assert a &&
       a ==> a; } }
module RB refines RA { method Q2 ... { assert a &&
       a ==> a; } method Q3 ... { ...; assert a &&
         a ==> a; } }
