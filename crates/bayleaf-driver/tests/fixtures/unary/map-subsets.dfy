newtype Table = map<int, bool>
newtype Keys = set<int>
newtype Required = x: map<int, bool> | 0 in x witness map[0 := true]
method Remove(table: Table, keys: Keys) {
  var cleared := table - keys;
}
method Retain(table: Required, keys: set<int>) {
  var cleared := table - keys;
}
