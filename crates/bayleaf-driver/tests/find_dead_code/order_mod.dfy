module B {
  import A
  method {:testEntry} B1(x: int) returns (r: int) { r := x; }
  module In {
  method {:testEntry} In1(x: int) returns (r: int) { r := x; }
  }
  method {:testEntry} B2(x: int) returns (r: int) { r := x; }
}
module Z {
  method {:testEntry} Z1(x: int) returns (r: int) { r := x; }
}
module A {
  method {:testEntry} A1(x: int) returns (r: int) { r := x; }
 datatype K = X {
  method {:testEntry} K1(x: int) returns (r: int) { r := x; }
 }
  method {:testEntry} A2(x: int) returns (r: int) { r := x; }
}
