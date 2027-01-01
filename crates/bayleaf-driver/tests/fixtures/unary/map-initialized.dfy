method Remove(m: map<int, bool>, keys: set<int>) {
  var left, right;
  left, right := m, keys;
  var rest := left - right;
  assert forall k :: k in rest <==> k in m && k !in keys;
}
