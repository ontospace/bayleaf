iterator Rec(n: nat) yields (y: int) { if n > 0 { var r := new Rec(n - 1); var m := r.MoveNext(); } }
iterator Rec2(n: nat) yields (y: int) { var r := new Rec2(n); var m := r.MoveNext(); }
iterator Shrink() yields (y: int) { _new := {}; }
iterator Grow(o: object) yields (y: int) { _new := {o}; }
