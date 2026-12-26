module M {
  lemma {:testEntry} L(x: int, y: int) requires x < y ensures x + 1 <= y {
    if x == y { assert false; } else { assert x < y; }
    calc { x + 1; <= { assert x < y; } y; }
  }
  ghost method {:testEntry} G(x: int) { ghost var y := x; if y > x { y := 1; } y := 3; }
}
