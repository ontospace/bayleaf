module M {
  lemma {:testEntry} L(x: int)
    requires x > 0
    ensures x * x > 0
  {
    if x < 0 {
      assert x == 1;
    }
    assert x >= 1;
  }
}
