method Prefix(xs: seq<int>) {
  var i := 0;
  while i < |xs|
    invariant 0 <= i
    invariant i <= |xs| + 1
    invariant forall j :: 0 <= j < i ==> xs[j] == xs[j]
  {
    i := i + 1;
  }
  assert i == |xs|;
}
