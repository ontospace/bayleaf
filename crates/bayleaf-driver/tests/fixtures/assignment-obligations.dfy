class C {
 var a: int
 method write() { a := 2; }
 method callW() { write(); }
 method frame(c:C?) modifies c`a {}
}
method M(a:array<int>, c:C?, x:int, m:map<int,int>) {
 a[0] := m[x];
 c.a := x;
 var y := new int[x];
 var z:nat := x;
 var b:bv8 := x as bv8;
 var s := seq(x, i=>i);
}
method Decr(x:nat) decreases x { Decr(x); }
method Loop(x:int) { while x>0 decreases x {} }
