newtype M = m: map<int,bool> | 0 in m witness map[0:=true]
method M2(m: M, keys: set<int>) {
  if 0 !in keys { var y := m - keys; assert 0 in y; }
}
