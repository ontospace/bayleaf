//! Trait calls in generated Rust to classes and datatypes that the trait type does not determine.
//! The expected text is the output of Dafny 4.11.0. Its Rust backend compiles only some of these
//! programs; for the others it is the output of its Python backend.

mod audit_support;

use audit_support::{MANAGED, check, check_with, cli};
use bayleaf_core::ExitValue;
/// The program of the report: the class has a type parameter that the trait does not mention.
#[test]
fn trait_without_the_type_parameter_of_the_class() {
    check(
        &["rs"],
        r#"trait Base { function Tag(): int }
class G<Y> extends Base { var y: Y constructor (y: Y) { this.y := y; } function Tag(): int { 9 } }
method Show(t: Base) { print t.Tag(), "\n"; }
method Main() { var a := new G<bool>(true); Show(a); }
"#,
        "9\n",
    );
}

/// Dafny's Rust backend compiles this program and gives this output.
#[test]
fn same_class_with_different_type_arguments() {
    check_with(
        &["rs"],
        &[
            "--type-system-refresh=false",
            "--general-newtypes=false",
            "--general-traits=legacy",
        ],
        r#"trait Named { function Hits(): int reads this  method Bump(k: int) returns (o: int) modifies this }
trait Conv<X> { function To(x: X): X }
class W<T, U> extends Named { var t: T var u: U var h: int constructor (t: T, u: U) { this.t := t; this.u := u; h := 2; } method P() { print t, " ", u, "\n"; } function Hits(): int reads this { h * 10 } method Bump(k: int) returns (o: int) modifies this { o := h; h := h + k; } }
class V<T> extends Conv<seq<T>> { var t: T constructor (t: T) { this.t := t; } function To(x: seq<T>): seq<T> { x + x } }
method Q<T>(t: T) { print t, "\n"; }
method Show(n: Named) modifies n { var o := n.Bump(3); print o, " ", n.Hits(), "\n"; }
method C(c: Conv<seq<int>>) { print c.To([1]), "\n"; }
method Main() { var w := new W<seq<char>, int>(['q'], 3); w.P(); Q("ab"); Q(["ab"]); Show(w); Show(w); print w.h, "\n"; var y := new W<bool, char>(true, 'c'); Show(y); y.P(); var v := new V<int>(1); C(v); }
"#,
        "q 3\nab\n[ab]\n2 50\n5 80\n8\n2 50\ntrue 'c'\n[1, 1]\n",
    );
}

/// Fields, mutable state, collections, `is`, `as` and equality. Dafny's Python backend reads the
/// constant `id` of the trait as 0; the text has the value that the constructor gives.
#[test]
fn state_and_identity_behind_traits() {
    check_with(
        &["rs"],
        &[
            "--type-system-refresh=false",
            "--general-newtypes=false",
            "--general-traits=legacy",
        ],
        r#"trait Named { const id: int function Name(): string }
trait Shape extends Named {
  function Hits(): int reads this
  method Hit(k: int) returns (old_: int, now: int) modifies this
  function Area(): int reads this
  function Twice(): int reads this { Area() + Area() }
  method Report() { print Name(), " ", Area(), " ", Hits(), " ", id, "\n"; }
}
class Pair<A, B(0)> extends Shape {
  var hits: int
  function Hits(): int reads this { hits }
  var a: A
  var b: B
  constructor (a: A, b: B, i: int) { this.a := a; this.b := b; id := i; hits := 0; }
  function Name(): string { "Pair" }
  function Area(): int reads this { hits * 10 + id }
  method Hit(k: int) returns (old_: int, now: int) modifies this { old_ := hits; hits := hits + k; now := hits; }
}
class Plain extends Shape {
  var hits: int
  function Hits(): int reads this { hits }
  constructor () { id := 7; hits := 0; }
  function Name(): string { "Plain" }
  function Area(): int reads this { 1 }
  method Hit(k: int) returns (old_: int, now: int) modifies this { old_ := hits; hits := hits - k; now := hits; }
}
trait Conv<T> { function To(x: T): T  method Put(x: T) returns (r: seq<T>) }
class Box<Y, Z> extends Conv<Z> {
  var y: Y
  constructor (y: Y) { this.y := y; }
  function To(x: Z): Z { x }
  method Put(x: Z) returns (r: seq<Z>) { r := [x, x]; }
}
class SeqBox<Y> extends Conv<seq<Y>> {
  var y: Y
  constructor (y: Y) { this.y := y; }
  function To(x: seq<Y>): seq<Y> { x + x }
  method Put(x: seq<Y>) returns (r: seq<seq<Y>>) { r := [x, [y]]; }
}
method Main() {
  var p := new Pair<bool, int>(true, 5, 3);
  var q := new Pair<seq<int>, bool>([1, 2], true, 4);
  var z := new Plain();
  var s: seq<Shape> := [p, q, z, p];
  for i := 0 to |s| { var o, n := s[i].Hit(i + 1); print o, " ", n, " ", s[i].Twice(), "\n"; s[i].Report(); }
  q.hits := 50;
  print q.hits, " ", s[1].Hits(), " ", s[1].Area(), "\n";
  print s[0] == s[3], " ", s[0] == s[1], " ", s[0] == p, "\n";
  var o: object := p;
  print o is Shape, " ", s[0] is object, " ", o is Plain, " ", o is Named, "\n";
  var ob: object := s[2]; var back := ob as Plain;
  print back.hits, " ", back == z, "\n";
  var nm: Named := s[1]; print nm.Name(), nm.id, " ", nm is Shape, "\n";
  var sh := nm as Shape; var u, v := sh.Hit(1); print u, v, "\n";
  var c1: Conv<int> := new Box<bool, int>(false);
  var c2: Conv<int> := new Box<string, int>("s");
  var c3: Conv<seq<int>> := new SeqBox<int>(5);
  var r1 := c1.Put(3); var r2 := c2.Put(4); var r3 := c3.Put([8]);
  print r1, r2, r3, c1.To(1), c3.To([2]), "\n";
  var m := map[1 := s[0], 2 := s[2]]; print m[1].Name(), m[2].Name(), |set x <- s :: x|, "\n";
}
"#,
        "0 1 26\nPair 13 1 3\n0 2 48\nPair 24 2 4\n0 -3 2\nPlain 1 -3 7\n1 5 106\nPair 53 5 3\n50 50 504\ntrue false true\ntrue true false true\n-3 true\nPair4 true\n5051\n[3, 3][4, 4][[8], [5]]1[2, 2]\nPairPlain3\n",
    );
}

/// Traits that extend traits, generic traits, and `this` in an inherited member. The text of a
/// `seq<char>` in generic code is that of Dafny's Rust backend.
#[test]
fn traits_that_extend_traits() {
    check_with(
        &["rs"],
        &[
            "--type-system-refresh=false",
            "--general-newtypes=false",
            "--general-traits=legacy",
        ],
        r#"trait Sink { method Accept(n: int) returns (r: int) modifies this  function Id(): int  method Me() returns (s: Sink) { s := this; } }
trait Named extends Sink { const lbl: string  function Full(): string { lbl + "!" }  method Say() { var i := Id(); print Full(), i, "\n"; } }
trait Pairing<A, B> extends Named { function Left(): A reads this  function Right(): B reads this  method Swap(b: B) returns (o: B) modifies this }
class Cell<A, B, C> extends Pairing<A, seq<B>> {
  var a: A  var b: seq<B>  const c: C  var n: int
  constructor (a: A, b: seq<B>, c: C, l: string) { this.a := a; this.b := b; this.c := c; this.lbl := l; n := 0; }
  method Accept(k: int) returns (r: int) modifies this { n := n + k; r := n; }
  function Id(): int { 4 }
  function Left(): A reads this { a }
  function Right(): seq<B> reads this { b }
  method Swap(b: seq<B>) returns (o: seq<B>) modifies this { o := this.b; this.b := b; }
}
class Wrap<T> extends Sink {
  const inner: Sink  const t: T
  constructor (i: Sink, t: T) { inner := i; this.t := t; }
  method Accept(n: int) returns (r: int) modifies this { print "w", t, " "; r := n; }
  function Id(): int { 10 }
  method Nest(k: nat) returns (s: Sink) decreases k { if k == 0 { s := this; } else { var w := new Wrap<int>(this, k); s := w; } }
}
class Mono extends Sink { constructor () {} method Accept(n: int) returns (r: int) modifies this { r := -n; } function Id(): int { 1 } }
method All(s: seq<Sink>) modifies set x <- s :: x { for i := 0 to |s| { var r := s[i].Accept(i + 1); print s[i].Id(), ":", r, " "; } print "\n"; }
method Main() {
  var a := new Cell<int, bool, char>(1, [true], 'z', "one");
  var b := new Cell<string, int, Sink>("s", [7, 8], a, "two");
  var m := new Mono();
  var w := new Wrap<(int, bool)>(m, (3, false));
  var x := new Wrap<seq<char>>(w, ['q']);
  All([a, b, m, w, x, a]);
  a.Say(); var n: Named := b; n.Say(); print n.lbl, |n.lbl|, "\n";
  var p: Pairing<int, seq<bool>> := a; var o := p.Swap([false, false]); print o, p.Right(), a.b, p.Left(), "\n";
  var q: Pairing<string, seq<int>> := b; o := p.Swap([]); var o2 := q.Swap([]); print o, o2, q.Left(), q.Right(), "\n";
  var me := n.Me(); print me == b, me == n, me == a, me.Id(), "\n";
  var ob: object := me; print ob is Named, ob is Mono, ob is Sink, "\n"; if ob is Named { print (ob as Named).lbl, "\n"; }
  var k := {a as Sink, b, m, a, me}; print |k|, a as Sink in k, x as Sink in k, "\n";
  var mp := map[me := 1, m := 2]; print mp[b], |mp|, "\n";
  var nst := x.Nest(2); var rr := nst.Accept(5); print rr, nst.Id(), "\n";
  var bc: Sink := b.c; var r9 := bc.Accept(100); print r9, a.n, "\n";
}
"#,
        "4:1 4:2 1:-3 w(3, false) 10:4 wq 10:5 4:7 \none!4\ntwo!4\ntwo3\n[true][false, false][false, false]1\n[false, false][7, 8]s[]\ntruetruefalse4\ntruefalsetrue\ntwo\n3truefalse\n12\nw2 510\n107107\n",
    );
}

/// Members with their own type parameters.
#[test]
fn generic_members_of_traits() {
    check(
        &["rs"],
        r#"datatype Opt<T> = None | Some(v: T)
class Obj { var k: int constructor (k: int) { this.k := k; } }
trait Gen {
  function Wrap<X>(x: X): Opt<X>
  function Many<X, Z>(xs: seq<X>, m: map<int, Z>, t: (X, Z)): (seq<Z>, X)
  function App<X, Z>(f: X -> Z, x: X): Z
  method First<X(0)>(s: seq<X>) returns (x: X, n: int)
  method Uniq<X(==)>(s: seq<X>) returns (r: set<X>)
}
class G<Y> extends Gen {
  var y: Y
  constructor (y: Y) { this.y := y; }
  function Wrap<X>(x: X): Opt<X> { Some(x) }
  function Many<X, Z>(xs: seq<X>, m: map<int, Z>, t: (X, Z)): (seq<Z>, X) { ([t.1] + (if 1 in m then [m[1]] else []), if |xs| > 0 then xs[0] else t.0) }
  function App<X, Z>(f: X -> Z, x: X): Z { f(x) }
  method First<X(0)>(s: seq<X>) returns (x: X, n: int) { n := |s|; if n > 0 { x := s[0]; } else { var d: X; x := d; } }
  method Uniq<X(==)>(s: seq<X>) returns (r: set<X>) { r := set e | e in s; print y, " "; }
}
class H<Y, W> extends Gen {
  var w: W
  constructor (w: W) { this.w := w; }
  function Wrap<X>(x: X): Opt<X> { None }
  function Many<X, Z>(xs: seq<X>, m: map<int, Z>, t: (X, Z)): (seq<Z>, X) { ([], t.0) }
  function App<X, Z>(f: X -> Z, x: X): Z { f(x) }
  method First<X(0)>(s: seq<X>) returns (x: X, n: int) { n := -1; if |s| > 1 { x := s[1]; } else { var d: X; x := d; } }
  method Uniq<X(==)>(s: seq<X>) returns (r: set<X>) { r := {}; }
}
method Use<Q(==,0)>(g: Gen, q: Q, o: Obj) {
  print g.Wrap(q), g.Many([q], map[1 := 5], (q, 6)), g.App((z: Q) => (z, z), q), "\n";
  var f, n := g.First<Q>([]); print n, " ";
  var u := g.Uniq([q, q]); print |u|, q in u, "\n";
  var k := g.Wrap(o); if k.Some? { k.v.k := k.v.k + 1; print k.v == o, "\n"; }
}
method Main() {
  var o := new Obj(7);
  var g: Gen := new G<bool>(true); var h: Gen := new G<int>(12); var i: Gen := new H<int, real>(2.5);
  Use(g, 1, o); Use(h, true, o); Use(i, 1.5, o); Use(g, {2, 1}, o);
  var z, n := h.First<int>([]); print z, n, "\n"; z, n := i.First([4, 5]); print z, n, o.k, "\n";
}
"#,
        "Opt.Some(1)([6, 5], 1)(1, 1)\n0 true 1true\ntrue\nOpt.Some(true)([6, 5], true)(true, true)\n0 12 1true\ntrue\nOpt.None([], 1.5)(1.5, 1.5)\n-1 0false\nOpt.Some({1, 2})([6, 5], {1, 2})({1, 2}, {1, 2})\n0 true 1true\ntrue\n00\n5-110\n",
    );
}

#[test]
fn datatypes_and_classes_behind_one_trait() {
    check_with(
        &["rs"],
        &["--type-system-refresh", "--general-traits=datatype"],
        r#"trait Tr { function Size(): int  function Kind(): string { "k" + (if Size() > 1 then "big" else "small") } }
datatype Opt<A, B> extends Tr = None | Some(a: A, b: B) { function Size(): int { if None? then 0 else 2 } }
class G<Y> extends Tr { var y: Y constructor (y: Y) { this.y := y; } function Size(): int { 1 } }
method Main() {
  var a: Tr := Opt<int, bool>.Some(1, true); var b: Tr := Opt<string, char>.None; var c: Tr := new G<real>(1.5);
  var s := [a, b, c];
  for i := 0 to 3 { print s[i].Size(), s[i].Kind(), "\n"; }
  print |s|, "\n";
}
"#,
        "2kbig\n0ksmall\n1ksmall\n3\n",
    );
}

/// Dafny's Rust backend rejects the cast of a type parameter to its bound.
#[test]
fn cast_of_a_bounded_type_parameter() {
    let flags = [
        "run",
        "--no-verify",
        "--target",
        "rs",
        "--enforce-determinism",
    ];
    let args = [&flags[..], &["--type-system-refresh", "--stdin"]].concat();
    for (src, coercion) in [
        (
            r#"trait An { function N(): int }
class Cat<Z> extends An { var z: Z constructor (z: Z) { this.z := z; } function N(): int { 5 } }
class Dog extends An { constructor () { } function N(): int { 6 } }
method Call<T extends An>(t: T) { print (t as An).N(), "\n"; }
class Hold<T extends An> { var t: T constructor (t: T) { this.t := t; } method Go() { var a := t as An; print a.N(), "\n"; } }
method Main() { var c := new Cat<int>(1); Call(c); var d := new Dog(); Call(d); var h := new Hold<Cat<int>>(c); h.Go(); var x: An := c; Call(x); }
"#,
            "_T to ::dafny_runtime::Object<dyn crate::_module::An>",
        ),
        (
            r#"module M { module N { trait An<Q> { function N(): int } class C extends An<int> { constructor () {} function N(): int { 1 } } } }
module K { import M.N method Call<T_a extends N.An<int>>(t: T_a) { print (t as N.An<int>).N(), "\n"; } }
method Main() { var c := new M.N.C(); K.Call(c); }
"#,
            "_T_a to ::dafny_runtime::Object<dyn crate::M::N::An<::dafny_runtime::DafnyInt>>",
        ),
        (
            r#"trait An { function N(): int }
method Obj<T extends object>(t: T) { var o := t as object; print o == o, "\n"; }
class C extends An { constructor () {} function N(): int { 1 } }
method Main() { var c := new C(); Obj(c); }
"#,
            "_T to ::dafny_runtime::Object<dyn ::dafny_runtime::Any>",
        ),
    ] {
        let (exit, out) = cli(&args, Some(src));
        assert_eq!(
            out,
            format!(
                "{}(0,-1): Error: Unsupported Invalid Operation: <i>Coercion from {coercion}</i> not yet implemented\n",
                audit_support::NOT_VERIFIED
            )
        );
        assert_eq!(exit, ExitValue::CompileError);
    }
}

/// Dafny's Rust code for such a program does not compile. Before, the program stopped at the call.
#[test]
fn an_array_of_the_type_parameter_of_a_method() {
    let src = r#"trait Ar { method Fill<Z>(a: array<Z>, z: Z) modifies a function Tg(): int }
class Ar1<E> extends Ar {
  constructor () {}
  function Tg(): int { 3 }
  method Fill<Z>(a: array<Z>, z: Z) modifies a { if a.Length > 0 { a[0] := z; } }
}
method Main() { var x := new Ar1<int>(); var t: Ar := x; print t.Tg(), "\n"; var a := new int[2](_ => 0); t.Fill(a, 7); print a[0], "\n"; }
"#;
    check(MANAGED, src, "3\n7\n");
    let (exit, out) = audit_support::run_target("rs", &[], src);
    assert!(out.contains("`Ar.Fill` has an array"), "{out}");
    assert_eq!(exit, ExitValue::CompileError);
}
