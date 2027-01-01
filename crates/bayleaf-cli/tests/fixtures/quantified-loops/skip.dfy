datatype Row = Missing | Entry(value: int)
method Visit(rows: seq<Row>)
{
  var i := 0;
  while i < |rows|
    invariant 0 <= i <= |rows|
    invariant forall j :: 0 <= j < i ==> rows[j].Entry? || rows[j].Missing?
  {
    var row := rows[i];
    if row.Missing? { i := i + 1; continue; }
    var n := row.value;
    i := i + 1;
  }
}
