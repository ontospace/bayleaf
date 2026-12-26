module M {
  method {:testEntry} P(x: int, y: int) returns (r: int) {
    var a := if x > 0 then (x) else (y);
    var b := if x > 1 then (x) + 1 else ((y));
    var c := x > 2 && (y > 2);
    var d := match x case 1 => (y) case _ => (x + 1);
    var e := var q := (x); (q);
    r := a + b;
    print c, d, e;
  }
}
