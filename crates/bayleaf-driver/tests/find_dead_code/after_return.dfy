module M {
  method {:testEntry} E(x: int) returns (r: int)
  {
    r := 1;
    return;
    r := 2;
    print r;
  }
}
