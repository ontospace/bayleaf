module M {
  method {:testEntry} E(x: int, y: int) returns (r: int)
  {
    var a := if x > 0 then (if x < 0 then 1 else 2) else 3;
    var b := x > 0 ==> x > -1;
    if !b { print a; }
    r := match x { case 0 => 1 case 1 => if y == 0 then 5 else 6 case _ => 7 };
    var c := x == 1 && (y == 2 || y == 3);
    if c && r == 5 { print c; }
    print r;
  }
}
