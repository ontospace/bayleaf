module M {
  method {:testEntry} {:testInline} A(n: int) returns (r: int) {
    if n > 0 { r := 1; } else { r := 2; }
  }
  method {:testEntry} B(n: int) returns (r: int) {
    r := A(n);
  }
}
