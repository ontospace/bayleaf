class Node { var next: Node? var v: int constructor () { next := null; } 
  method Mk() returns (r: Node) { r := this; }
  function Id<T>(t: T): T { t }
  method A() decreases * { var d := this; var e := d; d := next; if e == null { print 1; } }
  method B() decreases * { var d := Mk(); while d != null decreases * { d := d.next; } }
  method C() { var d := this; var p := (d, 1); d := next; if p.0 == null { print 1; } }
  method D() { var s := {this}; s := s + {next}; if null in s { print 1; } }
  method E() { var d := this; var i := Id(d); d := next; if i == null { print 1; } }
  method F() { var d := this; var e: Node := d; if d == null { } if e == null { } }
  method G() { var d := this; ghost var z := var w := d; w == null; d := next; }
  method H() { var d := this; if d == null { } if this == null { } }
  method I() { var d := Mk(); if d == null { } }
  method J() { var d, e := this, next; if d == null { } d := e; }
  method K(q: seq<Node>) { var d := this; var i := 3; while i > 0 decreases if d == null then 0 else i { i := i - 1; d := next; } var x := q; if null in x { } }
}
