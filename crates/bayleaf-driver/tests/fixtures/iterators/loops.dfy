iterator L(n: nat) yields (y: nat) yield ensures y < n ensures |ys| == n
{ var i := 0; while i < n invariant i <= n invariant |ys| == i { yield i; i := i + 1; } }
iterator L2(n: nat) yields (y: nat) { var i := 0; while i < n { yield i; } }
iterator L3(n: nat) yields (y: nat) { var i := 0; while i < n { } }
iterator L4(n: nat) yields (y: nat) { while true { yield 1; } }
iterator L5(n: nat) yields (y: nat) { for i := 0 to n invariant |ys| == i { yield i; } assert |ys| == n; }
method Use() {
  var it := new L(3);
  assert it.Valid(); assert it.ys == [];
  var more := it.MoveNext();
  if more { assert it.y < 3; assert it.ys == [it.y]; more := it.MoveNext(); } else { assert |it.ys| == 3; }
  assert it.n == 3;
}
method Bad() {
  var it := new L(3);
  var more := it.MoveNext();
  more := it.MoveNext();
}
