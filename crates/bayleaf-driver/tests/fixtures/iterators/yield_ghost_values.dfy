ghost function G(): int { 3 }
ghost const c: int := 3
iterator I() yields (ghost y: int) ensures false { yield G(); }
iterator J() yields (ghost y: int, z: int) { yield c, 1; assert y == 3 && z == 1; }
