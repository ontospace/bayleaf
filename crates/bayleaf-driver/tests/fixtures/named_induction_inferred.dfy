function Raise(base: real, count: nat): real {
  if count == 0 then 1.0 else base * Raise(base, count - 1)
}

lemma {:induction k} Combine(base: real, k: nat, offset: nat)
  ensures Raise(base, k) * Raise(base, offset) == Raise(base, k + offset)
{}
