module A {
  export provides Pub
  method {:testEntry} Pub(x: int) returns (r: int) { r := x; }
  method {:testEntry} Priv(x: int) returns (r: int) { r := x; if x < x { print x; } }
}
module B {
  import A
  method {:testEntry} Q(x: int) returns (r: int) { r := A.Pub(x); if r > x { print r; } print r; }
}
