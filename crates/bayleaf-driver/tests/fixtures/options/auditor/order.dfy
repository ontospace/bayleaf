module A { module A1 { import X lemma {:axiom} a1() } lemma {:axiom} a() }
module X { module X1 { lemma {:axiom} x1() } lemma {:axiom} x() }
module Y { module Y1 { module Y2 { lemma {:axiom} y2() } lemma {:axiom} y1() } module Y3 { lemma {:axiom} y3() } }
module A.K { lemma {:axiom} ak() }
module Z { lemma {:axiom} z() }
