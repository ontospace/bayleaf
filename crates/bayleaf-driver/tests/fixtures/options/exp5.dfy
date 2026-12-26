function F(n: int): int { expect n > 0; n }
function G(n: int): int { expect n > 0, "positive"; n + 1 }
ghost function H(n: int): int { expect n > 0; n }
method Main() { print F(1), G(2), "\n"; }
