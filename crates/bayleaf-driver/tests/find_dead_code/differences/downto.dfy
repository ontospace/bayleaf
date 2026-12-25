module M {
  method {:testEntry} E(n: int) returns (r: int)
    decreases *
  {
    r := n;
    while r > 0
      decreases *
    {
      if r == 7 { break; }
      r := r - 1;
    }
    if r > 0 && r != 7 { print r; }
    for i := 10 downto 0 { if i > 10 { print i; } r := i; }
    print r;
  }
}
