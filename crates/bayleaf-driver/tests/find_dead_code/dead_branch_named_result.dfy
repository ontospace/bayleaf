module M { function {:testEntry} f(x: int): (r: int) ensures r > 0 { if x > 3 then 1 else if x > 5 then 2 else 3 } }
