function Product(factor: real, count: nat): real
  decreases count
{
  if count == 0 then 1.0 else factor * Product(factor, count - 1)
}

lemma {:induction copies} Extend(factor: real, copies: nat, tail: nat)
  ensures Product(factor, copies) * Product(factor, tail) == Product(factor, copies + tail)
{}
