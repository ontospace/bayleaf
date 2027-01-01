method Foo(x:int) returns (r:int)
  ensures r == x
{
  assert x < 0;
  r:= x+1;
}
method Bar(a:int) {
  assert a==12;
}
