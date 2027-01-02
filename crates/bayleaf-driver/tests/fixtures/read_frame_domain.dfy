class R {
  var x: R
  constructor() ensures x == this { x := this; }
}
function F(r: R, b: bool): int requires b reads if b then {r} else {r.x} { 0 }
method Test(b: bool) {
  var r := new R();
  var f := F;
  var q := new R();
  r.x := q;
  assert f.requires(r,b) ==> q !in f.reads(r,b);
  if !b { assert false; }
}
method Main() { Test(false); }
