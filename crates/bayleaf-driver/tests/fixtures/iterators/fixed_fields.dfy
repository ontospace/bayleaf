iterator It(k: int) yields (x: int) { yield 3; }
method U() modifies {} {
  var iter := new It(15);
  iter.k := 12;
  iter.x := 12;
  iter.xs := [];
  iter._new := {};
}
