method A(n: nat) {
  var i := 0;
  while i < n
    invariant i == 0
    invariant (i == 0)
    invariant i <= n && i == 0
  { i := i + 1; }
}
method B(n: nat) {
  var k := 0;
  for i := 0 to n
    invariant k == i
  { }
}
method C(n: nat) {
  var i := 0;
  while i < n
    invariant i == 0
  { i := i + 1; }
}
method D(k: int) requires k == 3 { }
method E(k: int) { D(k); assert k == 1; }
function F(k: int): int requires k == 3 { 1 }
method G(k: int) { var a := F(k); }
