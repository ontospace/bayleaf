class C {
  var f: int ~> int
  method H(g: int ~> int) modifies this { this.f := g; }
}
