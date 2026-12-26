class NoCtor { var x: int }
class {:extern} Ext { var x: int }
class Consts { const c := 3 }
class ConstNoInit { const c: int }
class Empty { }
class Ctor { var x: int constructor () { x := 1; } }
class Anon { var x: int constructor Init() { x := 1; } }
trait T { var y: int }
class FromTrait extends T { }
class GhostF { ghost var g: int }
iterator It(n: int) yields (r: int) { yield 1; }
iterator Gh(n: int) { }
method M(a: array<int>, b: bool, c: Ctor) modifies a, c {
  var x: int := *;
  var y :| y == 3;
  var z: int;
  z := *;
  z :| z == 4;
  c.x := *;
  if * { }
  if { case b => case !b => }
  if { case true => }
  if k :| k == 3 { }
  if { case k :| k == 3 => }
  var i := 0;
  while * { }
  while i < 0 { }
  while { case i < 0 => }
  while { case i < 0 => case false => }
  modify c;
  modify c { }
  var f := new int[3];
  var g := new int[3](_ => 0);
  forall j | 0 <= j < a.Length { a[j] := *; }
  var s := set q | 0 <= q < 3;
  var t := var w :| w == 3; w;
  ghost var gg := *;
  ghost var gh :| gh == 2;
  if gg == 1 { gg := *; if * { } }
}
lemma L(c: Ctor) {
  var y :| y == 3;
  if * { }
  if { case true => case false => }
  while * { }
}
method N() returns (r: int) { }
method P() returns (r: Ctor) { var q: int; return *; }
method Q() { var x, y := *, 3; x, y :| x == y; var u: int; u := u; }
