module M {
  method {:testEntry} D(s: seq<int>) returns (r: int)
    requires |s| > 2 && forall i :: 0 <= i < |s| ==> s[i] > 0
  {
    assert s[0] > 0;
    if s[1] < 0 {
      r := 1;
      print r;
    }
    forall i | 0 <= i < |s| ensures s[i] >= 0 { assert s[i] > 0; }
    r := |s|;
    if r == 2 { r := 4; }
    print r;
  }
}
