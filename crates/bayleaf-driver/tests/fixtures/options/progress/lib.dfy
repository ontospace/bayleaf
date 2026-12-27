module L { method InL() { assert false; }
}
method YL(x: int) requires x > 0 { assert x > 1; }
