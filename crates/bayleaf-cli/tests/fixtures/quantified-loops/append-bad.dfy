method Copy(xs: seq<int>) returns (ys: seq<int>)
  ensures ys == xs
{
  ys := [];
  var i := 0;
  while i < |xs|
    invariant i == |ys| && i <= |xs|
    invariant forall j :: 0 <= j < i ==> ys[j] <= xs[j]
    invariant forall k :: 0 <= k < i ==> ys[k] >= xs[k]
  {
    ys := ys + [xs[i] + 1];
    i := i + 1;
  }
}
