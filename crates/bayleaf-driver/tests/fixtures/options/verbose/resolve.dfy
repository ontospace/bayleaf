class C { var x: int constructor() modifies this { } }
method Loops(c: C) modifies c {
  forall i | 0 <= i < 3 ensures true { }
  assert true by {
    while c.x > 0 modifies c { }
    for i := 0 to 3 modifies c { }
    while { case c.x > 0 => } 
  }
}
ghost function F(): int { 1 }
method Ghosts() returns (r: int) {
  r := F();
  ghost var g := 3;
  print g;
  assume false;
  var n := null;
}
