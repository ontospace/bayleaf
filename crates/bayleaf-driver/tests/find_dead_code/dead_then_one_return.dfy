module M { method {:testEntry} m(x: int, y: int) returns (r: int) { if x > 3 && x < 2 { r := 9; } if y > 10 { r := 1; } else { return; } } }
