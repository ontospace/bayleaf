ghost predicate P(x: int, y: int)
ghost predicate Q(y: int)
ghost predicate Test(n: int)
{
  var pivot := n;
  var key := pivot + 1;
  forall x {:trigger P(x, key)} {:trigger Q(x)} :: P(x, key) || Q(x)
}
lemma Use(n: int, x: int)
  requires Test(n)
  ensures P(x, n + 1) || Q(x)
{}
