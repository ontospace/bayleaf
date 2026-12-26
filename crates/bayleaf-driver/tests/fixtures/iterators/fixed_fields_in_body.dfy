iterator D(c: int) yields (x: int)
  decreases c, true
{
  _decreases1 := false;
  assert _decreases0 == c;
  c := 3;
  xs := [];
}
