module M {
  method {:testEntry} D(s: seq<int>) returns (r: int)
  {
    if forall i :: 0 <= i < |s| ==> s[i] > 0 {
      r := 1;
    }
    print r;
  }
}
