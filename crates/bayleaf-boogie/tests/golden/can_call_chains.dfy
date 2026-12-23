class Cell { var data: int }

function F(x: int): int { x + 1 }
predicate P(x: int) { x > 3 }
predicate Q(x: int, y: int) requires x > 0 { x > y }
predicate Same<T(==)>(x: T, y: T) { x == y }
ghost predicate ReadsCell(c: Cell) reads c { c.data > 0 }

ghost predicate AndCalls(a: int, b: int) { P(a) && P(b) && a > 0 && Q(a, b) && F(a) > b && P(F(b)) }
ghost predicate OrCalls(a: int, b: int) { P(a) || P(b) || a <= 0 || Q(a, b) || F(a) > b || P(F(b)) }
ghost predicate ImpliesRight(a: int, b: int) { a > 0 ==> P(b) ==> Q(a, b) ==> P(F(a)) }
ghost predicate ImpliesLeft(a: int, b: int) { ((a > 0 ==> P(b)) ==> P(a)) ==> P(F(a)) }
ghost predicate ExpliesTop(a: int, b: int) { P(F(a)) <== P(b) <== P(a) <== a > 0 }
ghost predicate ExpliesInSpine(a: int, b: int) { (P(a) <== P(b) <== a > 0) && P(F(a)) && P(F(b)) && b > 0 && P(a + b) }
ghost predicate EquivInSpine(a: int, b: int) { (P(a) <==> P(b)) && P(F(a)) && P(F(b)) && P(a + b) }
ghost predicate Mixed(a: int, b: int) { ((a > 0 && P(a)) || P(b)) && (P(F(a)) || P(F(b))) ==> P(a + b) }
ghost predicate RightNested(a: int, b: int) { a > 0 && (P(a) && (P(b) || P(F(a)))) && P(a + b) && P(a - b) }
ghost predicate Literals(a: int, b: int) { (true && P(a) && true && P(b)) || false || P(F(a)) || (false || P(F(b))) || P(a + b) }
ghost predicate LiteralImplies(a: int, b: int) { ((true ==> P(a)) ==> P(b)) && P(F(a)) && P(F(b)) }
ghost predicate Negated(a: int, b: int) { !P(a) || !P(b) || !(a > b) || !P(F(a)) || P(F(b)) }
ghost predicate Generic(a: int, b: int, s: seq<int>) { Same(a, b) && Same(s, [a]) && Same(true, a > b) && P(a) }

ghost predicate CompFirst(a: int, b: int) { |set x | 0 <= x < 10 && x > a| > 0 && P(a) && P(b) && P(F(a)) }
ghost predicate CompMiddle(a: int, b: int) { P(a) && a > b && |set x | 0 <= x < 10 && P(x)| > 0 && P(b) && P(F(a)) && P(F(b)) }
ghost predicate CompMiddleOr(a: int, b: int) { P(a) || a > b || |set x | 0 <= x < 10 && x > b| > 0 || P(b) || P(F(a)) }
ghost predicate CompImplies(a: int, b: int) { ((|set x | 0 <= x < 10 && x > b| > 0 ==> P(a)) ==> P(b)) ==> P(F(a)) }
ghost predicate CompLast(a: int, b: int) { P(a) && P(b) && |set x | 0 <= x < 10 && x > a| > 0 }
ghost predicate TwoComps(a: int, b: int) {
  |set x | 0 <= x < 10 && x > a| > 0 && P(a) && (map x | 0 <= x < 10 :: x + b)[3] > 0 && P(b) && P(F(a))
}
ghost predicate SeqComp(a: int, b: int) { P(a) && seq(5, i => i + a)[2] > 0 && P(b) && P(F(a)) }
ghost predicate LambdaMiddle(a: int, b: int) { P(a) && ((x: int) => x * a)(3) > 0 && P(b) && P(F(a)) }
ghost predicate StringMiddle(t: string, a: int, b: int) { P(a) && t != "middle" && P(b) && t != "other" && P(F(a)) }
ghost predicate FunctionValue(f: int -> bool, a: int, b: int) { P(a) && f == P && f(a) && P(b) && P(F(a)) }

ghost predicate LetFirst(a: int, b: int) { (var x := F(a); P(x) && x > b) && P(a) && P(b) && P(F(b)) }
ghost predicate LetMiddle(a: int, b: int) { P(a) && (var x, y := F(a), b; x > y && P(x) && P(y)) && P(b) && P(F(b)) }
ghost predicate LetLast(a: int, b: int) { P(a) && P(b) && (var x := F(a); x > 0 && P(b) && P(x)) }
ghost predicate LetComp(a: int, b: int) { P(a) && (var x := |set y | 0 <= y < 10 && y > a|; x > 0 && P(x) && P(b)) && P(b) && P(F(b)) }
ghost predicate SuchThatFirst(a: int, b: int) { (var x :| x > a; P(x)) && P(a) && P(b) && P(F(a)) }
ghost predicate SuchThatMiddle(a: int, b: int) { P(a) || (var x :| x > a; P(x)) || P(b) || P(F(a)) || P(F(b)) }

ghost predicate BoundFirst(s: seq<int>, a: int, b: int) {
  forall i :: 0 <= i < |s| && P(a) && P(b) && P(F(a)) ==> P(s[i])
}
ghost predicate BoundMiddle(s: seq<int>, a: int, b: int) {
  exists i :: P(a) && P(b) && a > b && 0 <= i < |s| && P(s[i]) && P(F(a)) && P(F(b))
}
ghost predicate BoundLast(s: seq<int>, a: int, b: int) {
  P(a) && (forall i | 0 <= i < |s| :: P(a) || a > b || P(b) || P(F(a)) || P(i)) && P(b) && P(F(b))
}
ghost predicate BoundLet(s: seq<int>, a: int, b: int) {
  forall i :: 0 <= i < |s| ==> (var x, y := s[i], F(a); a > b && P(y) && P(b) && P(x) && P(a))
}
ghost predicate Conditional(a: int, b: int) {
  if P(a) && P(b) && a > b then P(F(a)) && a > 0 && P(F(b)) && P(a + b) else P(a) || b > 0 || P(a - b)
}

ghost predicate Heap(c: Cell, d: Cell?, a: int) reads c, d {
  d != null && ReadsCell(d) && c.data > a && ReadsCell(c) && P(c.data) && P(d.data)
}
twostate predicate TwoState(c: Cell, a: int) reads c {
  old(c.data) > a && ReadsCell(c) && P(c.data) && P(old(c.data)) && P(a)
}
ghost predicate Recursive(n: nat, a: int) decreases n {
  P(a) && n > 0 && P(n) && Recursive(n - 1, a) && P(F(a)) && |set x | 0 <= x < n && x > a| > 0 && Recursive(n - 1, F(a)) && P(F(n))
}
predicate Even(n: nat) { n == 0 || (n > 1 && P(n) && !Odd(n - 1) && P(F(n))) }
predicate Odd(n: nat) { n > 0 && P(n) && Even(n - 1) && P(F(n)) }
ghost predicate CallsRecursive(n: nat, a: int) { Even(n) && P(a) && Odd(n) && P(F(a)) }
