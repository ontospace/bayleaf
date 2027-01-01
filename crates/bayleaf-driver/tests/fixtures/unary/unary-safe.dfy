method Valid(v: bool, a: int, n: nat, z: real, x: bv4) {
  var f: fp64 := -0.0;
  var g: fp32 := -1.0;
  var v0: bv0 := -0;
  var w: bv4 := -7;
  var y: bv4 := !3;
  var k := !1;
  var m: bv4 := k;
  assert f.IsNegative;
  assert w == 9 && y == 12 && m == 14;
  assert !2 == 13 as bv4;
  assert !!x == x && --x == x && !!v == v;
  assert --a == a && -n <= 0 && --z == z;
}
