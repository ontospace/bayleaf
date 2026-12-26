method Frames<X>(f: X -> set<object>, g: int -> int) {
  var u := () reads ((x: X) => f(x)) => 25;
  var v := () reads (g) => 25;
  var w := () reads (5) => 25;
  var z := () reads ( 5) => 25;
}
