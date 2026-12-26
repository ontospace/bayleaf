module M {
  method {:testInline} Help(x: int) returns (r: int) {
    if x > 5 { r := 1; } else { r := 2; }
  }
  method {:testEntry} Main2(y: int) returns (r: int)
    requires y < 3
  {
    r := Help(y);
  }
}
