module Outer {
  method {:testEntry} O1(x: int) returns (r: int) { r := x; }
 module Inner {
  method {:testEntry} I1(x: int) returns (r: int) { r := x; }
 }
}
