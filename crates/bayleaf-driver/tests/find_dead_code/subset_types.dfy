module M {
  newtype T = x: int | 0 <= x < 100
  type Pos = x: int | x > 0 witness 1
  datatype O = O(v: int) {
    method {:testEntry} Get(k: int) returns (r: int) { if v > k && k > v { return 0; } return v; }
    function {:testEntry} Two(k: int): int { if k > v then v else if k == v then 0 else k }
  }
  method {:testEntry} E(p: Pos, o: O) returns (r: int) { r := p; if p <= 0 { print p; } r := o.v; print r; }
}
