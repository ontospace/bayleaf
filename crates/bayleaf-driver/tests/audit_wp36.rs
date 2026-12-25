//! Output parity of compiled programs with Dafny 4.11.0: `this`, traits and iterators in generated
//! Rust and Java (WP-36).

mod audit_support;

use audit_support::{ALL, MANAGED, check, check_files};
use bayleaf_core::ExitValue;

/// BUG-C-006: a function value of a datatype member keeps a copy of `this`.
#[test]
fn bug_c_006_closure_captures_this() {
    check(
        ALL,
        r#"datatype D = D(v: int) {
  function Adder(): int -> int {
    x => x + v
  }
}
method Main() {
  var f := D(3).Adder();
  print f(1), "\n";
}
"#,
        "4\n",
    );
}

/// BUG-C-006: closures and method values of datatypes, newtypes, classes and codatatypes.
#[test]
fn bug_c_006_closures_of_all_owners() {
    check(
        MANAGED,
        r#"datatype D = D(v: int) | E {
  const c: int := 7
  function Adder(): int -> int requires D? { x => x + v + c }
  function Nested(): int -> (int -> int) requires D? { x => y => x + y + this.v + this.Twice(2) }
  function Twice(n: int): int { 2 * n + c }
  function Value(): int -> int { Twice }
  function Value2(): int -> int { this.Twice }
  function Use(f: int -> int): int { f(1) + Twice(1) }
  method M() returns (f: int -> int) { f := x => x + Twice(x); var g := () => this; print g(), "\n"; }
}
newtype N = x: int | 0 <= x < 100 {
  function Plus(): int -> int { y => y + this as int }
  function Val(y: int): int { y + this as int }
  function Both(): int { Plus()(1) + (this as int) + this.Val(1) }
}
class C {
  var f: int
  constructor (n: int) { f := n; }
  function Get(): () -> int reads this { var g := f; () => g }
  method Obj() returns (o: () ~> int) { o := () reads this => f; f := f + 1; }
}
datatype G<T(==)> = G(t: T) { function Has(): T -> bool { x => x == t } }
codatatype S = Cons(h: int, t: S)
datatype Src = Src(n: int) { function Up(): S { Cons(n, Src(n + 1).Up()) } function Rep(): S { Cons(n, Rep()) } }
method Main() {
  var d := D(3);
  print d.Adder()(1), " ", d.Nested()(1)(2), " ", d.Value()(5), " ", d.Value2()(5), " ", d.Use(d.Adder()), "\n";
  var f := d.M(); print f(4), "\n";
  var n: N := 9; print n.Plus()(1), " ", n.Both(), "\n";
  var c := new C(4); var o := c.Obj(); print c.Get()(), " ", o(), "\n";
  print G(3).Has()(3), G(4).Has()(5), "\n";
  print Src(5).Up().t.t.h, " ", Src(8).Rep().t.t.h, "\n";
}
"#,
        "11 17 17 17 20\nD.D(3)\n19\n10 29\n5 5\ntruefalse\n7 8\n",
    );
}

/// BUG-C-007: Dafny rejects a trait with a field in Rust.
#[test]
fn bug_c_007_trait_with_mutable_field() {
    check_files(
        "run",
        &["rs"],
        &[],
        &[(
            "t.dfy",
            r#"trait T extends object { var f: int }
class C extends T { constructor () {} }
method Set(s: set<T>)
  modifies s
{
  forall o | o in s { o.f := 5; }
}
method Main() { var t := new C(); Set({t}); print t.f, "\n"; }
"#,
        )],
        &[],
        "t.dfy(1,29): Error: Unsupported Invalid Operation: <i>Create Getter Setter</i>\n  |\n1 | trait T extends object { var f: int }\n  |                              ^\n\n",
        ExitValue::CompileError,
    );
}

/// BUG-C-039: Dafny rejects iterators in Java.
#[test]
fn bug_c_039_iterator_in_java() {
    check_files(
        "run",
        &["java"],
        &[],
        &[(
            "t.dfy",
            r#"iterator G(k: int) yields (x: int)
{
  print "body ";
  x := 10; yield;
  x := 30; yield;
}
method Main() decreases * {
  var g := new G(0);
  print "made ";
  var more := g.MoveNext();
  while more decreases * { print g.x, " "; more := g.MoveNext(); }
  print "\n";
}
"#,
        )],
        &[],
        "t.dfy(1,9): Error: Feature not supported for this compilation target: Iterators\n  |\n1 | iterator G(k: int) yields (x: int)\n  |          ^\n\n",
        ExitValue::CompileError,
    );
}

/// BUG-C-037, BUG-C-038: Dafny rejects iterators in Rust. The text is that of Dafny's Rust backend
/// for `Feature.Iterators`; with `--enforce-determinism`, Dafny's resolver rejects them first.
#[test]
fn bug_c_037_038_iterators_in_rust() {
    let files = &[(
        "t.dfy",
        "iterator Gen() yields (x: int) { yield 1; }\nmethod Main() { }\n",
    )];
    let expected = "t.dfy(1,9): Error: since yield parameters are initialized arbitrarily, iterators are forbidden by the --enforce-determinism option\n  |\n1 | iterator Gen() yields (x: int) { yield 1; }\n  |          ^^^\n\n1 resolution/type errors detected in t.dfy\n";
    check_files(
        "run",
        &["rs"],
        &[],
        files,
        &[],
        expected,
        ExitValue::DafnyError,
    );
}
