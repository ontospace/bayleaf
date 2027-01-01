method Remove(m: map<int, bool>, keys: set<int>) {
  var r := m - keys;
  assert forall x :: x in r <==> x in m && x !in keys;
  assert forall x | x in r :: r[x] == m[x];
}
lemma RemoveInfinite(m: imap<int, bool>, keys: set<int>) {
  var r := m - keys;
  assert forall x :: x in r <==> x in m && x !in keys;
  assert forall x | x in r :: r[x] == m[x];
}
method Guarded(m: map<int, bool>, d: map<int, set<int>>, n: int) {
  if n in d {
    var r := m - d[n];
    assert n in r ==> n !in d[n];
  }
}
method Unguarded(m: map<int, bool>, d: map<int, set<int>>, n: int) {
  var r := m - d[n];
}
method Wrong() {
  var r := map[0 := true] - {0};
  assert 0 in r;
}
