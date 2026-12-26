module M { method {:testEntry} m(x: int, y: int) returns (r: int) ensures r >= 0 { r := 0; if x > 3 && x < 2 { r := 9; } r := 7; } }
