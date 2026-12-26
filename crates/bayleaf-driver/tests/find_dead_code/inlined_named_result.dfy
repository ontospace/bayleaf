module M { function {:testInline} f(x: int): (res: int) { if x > 2 then x else 4 } method {:testEntry} m(x: int) returns (r: int) { r := f(x); if r < 3 { r := 1; } r := 2; } }
