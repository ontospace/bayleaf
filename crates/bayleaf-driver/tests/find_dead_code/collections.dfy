module M {
  method {:testEntry} E(s: seq<int>, m: map<int, int>, t: set<int>) returns (r: int)
    requires |s| > 0
  {
    r := s[0];
    if |s| == 0 { r := 1; print r; }
    if 3 in m && m[3] == 4 { r := 2; }
    if 5 in t { r := 3; }
    var q := s[1..];
    if |q| > |s| { print q; }
    if s == [] { print s; }
    print r;
  }
}
