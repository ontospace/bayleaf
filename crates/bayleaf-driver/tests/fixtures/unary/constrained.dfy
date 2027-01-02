method Later(x: int) {
  var p: bool := !false;
  var q := !2;
  var r: bv4 := q;
  var t: int := -(4 + 5);
  var u: int := -x;
  var n: real := -1.5;
  assert p && r == 13 && t == -9 && u == -x && n == -1.5;
}
