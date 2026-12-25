module A {
  export E provides P1
  export provides P2
  method {:testEntry} P1(x: int) returns (r: int) { r := x; }
  method {:testEntry} P2(x: int) returns (r: int) { r := x; }
  method {:testEntry} P3(x: int) returns (r: int) { r := x; }
}
module B {
 export
   extends F
 export F reveals *
  method {:testEntry} Q1(x: int) returns (r: int) { r := x; }
}
module C {
 export reveals D
 datatype D = X {
  method {:testEntry} D1(x: int) returns (r: int) { r := x; }
 }
  method {:testEntry} C1(x: int) returns (r: int) { r := x; }
 module N {
  method {:testEntry} N1(x: int) returns (r: int) { r := x; }
}
}
module Z {
 export provides D, D.Z1
 datatype D = X {
  method {:testEntry} Z1(x: int) returns (r: int) { r := x; }
  method {:testEntry} Z2(x: int) returns (r: int) { r := x; }
 }
}
module Y { export A provides Y1 export Y reveals Y2
  method {:testEntry} Y1(x: int) returns (r: int) { r := x; }
 function {:testEntry} Y2(x: int): int { x }
  method {:testEntry} Y3(x: int) returns (r: int) { r := x; }
}
