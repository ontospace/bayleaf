function F(x: int := match 1 case 1 => 1 case 1 => 3 case _ => 4): (r: int)
  requires match x case 1 => true case 1 => true case _ => true
  reads (match x case 1 => {} case 1 => {} case _ => {})
{ 1 }
method M(x: int := match 1 case 1 => 1 case 1 => 3 case _ => 4) returns (r: int)
  requires match x case 1 => true case 1 => true case _ => true
  decreases match x case 1 => 1 case 1 => 3 case _ => 4
{ }
