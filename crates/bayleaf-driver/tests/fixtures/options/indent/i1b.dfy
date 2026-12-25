include "i4.dfy"
method I1(o: int) { match o case 1 => case 1 => case _ => 
  assume o == 1; }
function J1(o: int): int { match o case 1 => 1 case 1 => 2 case _ => 3 }
