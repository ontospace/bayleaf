method Check(chooseLeft: bool)
{
  var values := [1, 2];
  if chooseLeft {
    assert forall i :: 0 <= i < |values| ==> values[i] >= 1;
  } else {
    assert forall j :: 0 <= j < |values| ==> values[j] <= 2;
  }
}
