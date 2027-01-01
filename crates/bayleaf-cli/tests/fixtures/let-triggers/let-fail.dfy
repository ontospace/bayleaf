ghost predicate P(x: int, y: int)
ghost predicate Q(y: int)
ghost predicate Test(guard: bool)
{
  var pivot := if guard then 1 else 2;
  var key := pivot + 1;
  forall x {:trigger P(x, key)} {:trigger Q(x)} :: P(x, key) || Q(x)
}
lemma Use(guard: bool, x: int)
  requires Test(guard)
  ensures P(x, (if guard then 1 else 2) + 1) && Q(x)
{}
