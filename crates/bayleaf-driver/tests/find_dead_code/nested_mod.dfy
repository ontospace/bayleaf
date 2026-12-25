module A {
  module Inner {
    method {:testEntry} Deep(x: int) returns (r: int) { r := x; if x < x { print x; } print r; }
  }
  method {:testEntry} Top(x: int) returns (r: int) { r := x; }
}
