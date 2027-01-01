method Signed() {
  var x: fp64 := -0.0;
  var y: fp32 := -1.0;
}
method Dynamic(x: fp64) {
  var a := -x;
}
method Checked(x: fp32) requires !x.IsNaN {
  var y := -x;
}
method Grouped() {
  var x: fp64 := -(1.0);
}
