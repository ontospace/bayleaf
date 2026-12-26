module M { predicate {:testEntry} f(x: int) { if x > 3 then x > 2 else if x > 5 then false else x > 1 } }
