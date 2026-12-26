class C { var f: int const k: int
  method M(a: array<int>, p: int) returns (r: int) modifies this decreases *
  { var x := 3; var g := (y: int) => y; ghost var z := 1;
    while x > 0
    while x > r invariant p > 0 decreases x - r
    while f > 0 invariant k > 0
    while * modifies this
    while k > 0
    for i := 0 to 10
    for i := r to x invariant a[0] > 0
    for i := 0 to * decreases * 
    while g(1) == 2 invariant z > 0 invariant exists q: int {:nowarn} :: q == x
    while a.Length > x
    while H(x) > 1
    while HR() > 1 invariant fresh(a) 
    while var xx := x; xx > 0
    { }
  }
  function H(n: int): int
  function HR(): int reads this
  method O(a: array<int>, x: int) returns (r: int) ensures old(x) == x ensures old(f) == f ensures old(a[0]) == 1 ensures old(this) == this ensures old(k) == 1
  { var v := 1; label L: assert old@L(v) == 1; assert old@L(f) == f; assert old(a.Length) == 1; assert old(HR()) == HR(); assert old(H(1)) == H(1); }
}
method N(b: bool) { assert!(b); assert !(b); assert!b; assert !b; assert!(b) by { } assert {:only} b; assert {:only "before"} b; assert {:only "after"} b; assert {:only "x"} b; assert {:only 3} b; }
method {:only} Oy() { }
method {:only "x"} Oz() { }
