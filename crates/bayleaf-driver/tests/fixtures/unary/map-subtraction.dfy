method M(m: map<int, bool>, im: imap<int, bool>, other: iset<int>, wrong: set<bool>, ok: set<int>, b: bool) {
  if false {
    var never := m - other;
  }
  var a := m - wrong;
  var k := im - {false};
  if b {
    var d := m - (im);
  } else {
    var useful := im - ok;
  }
}
