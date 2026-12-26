datatype A = A1(b: B) datatype B = B1(a: A)
datatype L = Cons(int, L)
datatype G<T> = G1(G<T>) | G2(T, G<int>)
datatype Ok = Ok1 | Ok2(Ok)
codatatype S = S1(S)
datatype R = R1(s: seq<R>)
datatype Tu = Tu1((int, Tu))
module M { export e1 export Fx function Fx(): int { 1 } export provides Fx }
module N { export Fx function Fy(): int { 1 } }
lemma {:induction y, x} I1(x: nat, y: nat) ensures x + y >= 0 { }
lemma {:induction 3} I2(x: nat) ensures x >= 0 { }
class CI { lemma {:induction x, this} I4(x: nat) ensures x >= 0 { } }
lemma I5() ensures forall x: nat, y: nat {:induction y, x} {:nowarn} :: x + y >= 0 { }
lemma I6() ensures forall x: nat {:induction 3} {:nowarn} :: x >= 0 { }
datatype Fail = Fail1 | Fail2 { predicate IsFailure() { true } }
