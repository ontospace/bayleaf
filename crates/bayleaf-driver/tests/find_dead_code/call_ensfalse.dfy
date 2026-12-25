module M {
  lemma Bad()
    ensures false
  {
    assume {:axiom} false;
  }
  method {:testEntry} Main2(y: int) returns (r: int)
  {
    r := 1;
    if y > 0 {
      Bad();
      r := 2;
      print r;
    }
    print r;
  }
}
