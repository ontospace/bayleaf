module M {
  method {:testInline} Help(x: int) returns (r: int) { r := 1; }
  function {:testInline} HF(x: int): int { 1 }
  method {:testInline 0} H0(x: int) returns (r: int) { r := 1; }
  method {:testEntry} Main2(y: int) returns (r: int)
  {
    r := 1;
  }
}
