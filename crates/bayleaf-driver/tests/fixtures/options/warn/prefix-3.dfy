least predicate P(x: int, y: int)
greatest predicate Q(x: int, y: int)
least lemma L(x: int, y: int) requires P(x, y) { var x := 1; }
greatest lemma G<T>(x: int, y: int) requires x == y ensures Q(x, y) { var y := 1; assume 1 == 1; { var x := 1; while true } }
greatest lemma G2(x: int) ensures Q(x, x) { G2(x); }
greatest lemma G3(x: int) ensures Q(x, x)
greatest lemma G4() ensures Q(1, 1) { }
class C { greatest lemma {:warnShadowing false} G5(x: int) ensures Q(x, 1) { } greatest lemma {:auto_generated} G6(x: int) ensures Q(x, 1) { assume 1 == 1; } }
greatest lemma G7[nat](x: int) ensures Q3(x) { }
greatest predicate Q3[nat](x: int)
greatest lemma G8[ORDINAL](x: int) ensures Q(x, 1) { }
