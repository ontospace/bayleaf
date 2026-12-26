function F(x: int): (r: int)
  requires match x case 1 => true case 1 => true case _ => true
  requires match x case 1 => true case 1 => true case _ => true
  reads (match x case 1 => {} case 1 => {} case _ => {})
  ensures match x case 1 => true case 1 => true case _ => true
  decreases match x case 1 => 1 case 1 => 3 case _ => 4
{ match x case 1 => 1 case 1 => 3 case _ => 4 }
method M(x: int) returns (r: int)
  requires match x case 1 => true case 1 => true case _ => true
  requires match x case 1 => true case 1 => true case _ => true
  modifies (match x case 1 => {} case 1 => {} case _ => {})
  ensures match x case 1 => true case 1 => true case _ => true
  decreases match x case 1 => 1 case 1 => 3 case _ => 4
{ 
  while x < (match x case 1 => 1 case 1 => 3 case _ => 4)
    invariant match x case 1 => true case 1 => true case _ => true
    decreases match x case 1 => 1 case 1 => 3 case _ => 4
    modifies (match x case 1 => {} case 1 => {} case _ => {})
  { var z := match x case 1 => 1 case 1 => 3 case _ => 4;
    var y := match x case 1 => 1 case 1 => 3 case _ => 4; }
  if (match x case 1 => true case 1 => true case _ => true)
  { var z := match x case 1 => 1 case 1 => 3 case _ => 4; }
  else { var z := match x case 1 => 1 case 1 => 3 case _ => 4; }
}
