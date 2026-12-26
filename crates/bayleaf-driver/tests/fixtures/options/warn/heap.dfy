trait T { var t: int const c: int }
class C extends T { var u: int const d: int
  method M(o: C, p: T, q: object, y: seq<int>, m: map<int, int>) returns (r: int, r2: int) requires o != this
    ensures old(o.t) == 1 || old(o.c) == 1 || old(p.t) == 1 || old(o.u) == 1 || old(o.d) == 1
    ensures old(allocated(q)) ensures old(y[0]) == 1 ensures old(m[1]) == 1  ensures old(|y|) == 1
  { r := 1; var a := new int[3]; var mat := new int[3, 3]; var k := 0; var (v1, v2) := (1, 2); var w: int :| w == 1;
    while k < 3 invariant old(o.u) == o.d
    while k < v1 + v2 invariant w == 1 decreases 3 - k, r2
    while a[..] == [] modifies a
    while mat[0, 0] == 1
    while a.Length == mat.Length0
    while a == a modifies {}
    while exists k {:nowarn} :: k == 3 invariant k == 3
    while k == 1 && (var z := r; z == 1)
    while (assert r2 == 1; k == 1)
    while o.t == 1
    while F() == 1
    while S(k) == 1
    while { case k == 1 => } 
    while
      invariant k == 0
    { case k == 1 => k := 1; }
    forall i | 0 <= i < 3 ensures a[i] == 1
    modify a;
  }
  function F(): int { 1 }
  static function S(k: int): int
  ghost function RS(): int reads * 
  lemma X() ensures RS() == old(RS()) ensures old(F()) == 1 ensures old(this) == this ensures old(this.u) == 1 
  twostate lemma X2() ensures old(1 + 1) == 2 { }
  twostate function X3(): int
}
iterator It(p: int, c: C) yields (e: int) ensures old(p) == 1 { while e == p while c.u == 1 { } }
method Lab() decreases * { label A: while true decreases * }
method Els(b: bool) { if b { while b } else { while !b } assert {:only} b; }
method {:only} {:extern} Ao() 
@VerifyOnly method Bo() {  }
const {:only} Co: int := 1
function {:only} Fo(): int { assert {:only} true; 1 }
