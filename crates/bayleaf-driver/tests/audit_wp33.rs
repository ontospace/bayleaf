//! Output parity of compiled programs with Dafny 4.11.0: declaration order, names, traits of
//! datatypes and default values (WP-33).

mod audit_support;

use audit_support::{ALL, MANAGED, check, check_files, check_with};
use bayleaf_core::ExitValue;

/// BUG-C-026: the constraint of a subset type filters the values of a comprehension.
#[test]
fn bug_c_026_constraint_of_subset_type_can_use_membership() {
    check(
        ALL,
        r#"type T = x: int | x in {1,3,5} witness 1
method Main() {
  var s := set x: T | 0 <= x < 7;
  print |s|, "\n";
}
"#,
        "3\n",
    );
}

/// BUG-C-026: calls, quantifiers and other subset types in a constraint.
#[test]
fn bug_c_026_constraints_of_nested_types() {
    check(
        MANAGED,
        r#"function Odd(x: int): bool { x % 2 == 1 }
type T1 = x: int | Odd(x) witness 1
type T2 = x: int | x in {1,3,5} witness 1
type T3 = s: seq<int> | |s| == 2 && forall i :: 0 <= i < |s| ==> s[i] > 0 witness [1, 1]
type T4 = x: T1 | x > 2 witness 3
newtype T5 = x: int | 0 <= x < 20 && (var y := x / 3; y != 2) 
datatype O = N | S(x: int)
type T6 = o: O | o.S? && (match o { case N => false case S(z) => z > 1 }) witness S(2)
type T7 = m: map<int, int> | 1 in m && m[1] == 2 witness map[1 := 2]
method Main() {
  print |set x: T1 | 0 <= x < 7|, |set x: T2 | 0 <= x < 7|, |set x: T4 | 0 <= x < 9|, "\n";
  print |set x: T3 | x in {[1,2],[0,1],[3],[4,5]}|, "\n";
  print forall x: T1 :: 0 <= x < 7 ==> x % 2 == 1, exists x: T4 :: x in {1, 2} , "\n";
}
"#,
        "333\n2\ntruefalse\n",
    );
}

/// BUG-C-027: a constant can come before the constants that it uses.
#[test]
fn bug_c_027_constant_before_its_dependency() {
    check(
        ALL,
        r#"const first: int := table[0]
const table: seq<int> := [42, 2, 3]
method Main() { print first, "\n"; }
"#,
        "42\n",
    );
}

/// BUG-C-027: the dependency goes through functions, types and static members.
#[test]
fn bug_c_027_constant_depends_through_function() {
    check(
        MANAGED,
        r#"const A: int := F(2) + C0.z
function F(n: nat): int { if n == 0 then B else G(n - 1) }
function G(n: nat): int { if n == 0 then B * 2 else F(n - 1) }
const B: int := |tbl| + D0.q
const tbl: seq<int> := seq(3, i => H(i))
function H(i: int): int { i + base }
const base: int := 100
class C0 { static const z: int := D0.Mk().q0 }
datatype D0 = D0(q0: int) { static function Mk(): D0 { D0(H(1)) } static const q: int := 1000 }
type W = x: int | x > late witness late + 1
const late: int := 50
const dflt: seq<W> := Dfl()
function Dfl(): seq<W> { [late + 9] }
method Main() { print A, " ", B, " ", tbl, " ", C0.z, " ", dflt, "\n"; var a := new W[2]; print a[0], "\n"; }
"#,
        "1104 1003 [100, 101, 102] 101 [59]\n51\n",
    );
}

/// BUG-C-028: an assignment to a ghost field of a trait has no code.
#[test]
fn bug_c_028_assignment_to_inherited_ghost_field() {
    let src = r#"trait Tr extends object {
  ghost var g: int
  var h: int
}
class C extends Tr {
  method M()
    modifies this
  {
    g := g + 1;
    h := h + 1;
  }
}
method Main() {
  var c := new C;
  c.h := 0;
  c.M();
  print c.h, "\n";
}
"#;
    check(MANAGED, src, "1\n");
    check_files(
        "run",
        &["rs"],
        &[],
        &[("t.dfy", src)],
        &[],
        "t.dfy(14,11): Error: Unsupported Invalid Operation: Creation of object of type C requires a constructor\n   |\n14 |   var c := new C;\n   |            ^^^\n\n",
        ExitValue::CompileError,
    );
}

/// BUG-C-029: the default of a datatype is its grounding constructor.
#[test]
fn bug_c_029_default_is_the_grounding_constructor() {
    check(
        MANAGED,
        r#"datatype D = A(x: int) | B
datatype L = Cons(h: int, t: L) | Nil
datatype T2 = Node(l: T2, r: T2) | Leaf(v: int) | Tip
datatype M1 = MA(m: M2) | MB(i: int, b: bool)
datatype M2 = MC(m: M1) | MD(n: M2)
datatype P<X> = PA(x: X) | PB(y: int)
datatype Q<X> = QA(p: P<X>) | QB
datatype Gh = ghost GA | GB(x: int)
codatatype S = SC(h: int, t: S)
method Main() {
  var a := new D[1]; print a[0], "\n";
  var b := new L[1]; print b[0], "\n";
  var c := new T2[1]; print c[0], "\n";
  var d := new M1[1]; print d[0], "\n";
  var e := new M2[1]; print e[0], "\n";
  var f := new P<bool>[1]; print f[0], "\n";
  var g := new Q<real>[1]; print g[0], "\n";
  var h: Gh; h := GB(4); print h, "\n";
}
"#,
        "D.A(0)\nL.Nil\nT2.Leaf(0)\nM1.MB(0, false)\nM2.MC(M1.MB(0, false))\nP.PB(0)\nQ.QA(P.PB(0))\n4\n",
    );
}

/// BUG-C-016: declarations of an included file.
#[test]
fn bug_c_016_trait_from_included_file() {
    check_files(
        "run",
        ALL,
        &[],
        &[
            (
                "repro.dfy",
                r#"include "lib.dfy"
method Main() { var t: T := new C(); t.M(); }
"#,
            ),
            (
                "lib.dfy",
                r#"trait T { method M() }
class C extends T { method M() { print "C.M\n"; } constructor() {} }
"#,
            ),
        ],
        &[],
        "C.M\n",
        ExitValue::Success,
    );
}

/// BUG-C-017: a witness that calls a function of an included file.
#[test]
fn bug_c_017_witness_from_included_file() {
    check_files(
        "run",
        MANAGED,
        &[],
        &[
            (
                "repro.dfy",
                r#"include "lib2.dfy"
class C {
  var f: Small
  constructor () {}
}
method Main() {
  var c := new C();
  print c.f, "\n";
  var a := new Small[1];
  print a[0], "\n";
}
"#,
            ),
            (
                "lib2.dfy",
                r"function W(): int { 5 }
type Small = x: int | 10 <= x < 20 witness W() + 5
",
            ),
        ],
        &[],
        "10\n10\n",
        ExitValue::Success,
    );
}

/// BUG-C-040: `is` for datatypes that extend a trait.
#[test]
fn bug_c_040_type_test_of_datatype_with_trait() {
    check_with(
        ALL,
        &["--type-system-refresh", "--general-traits=datatype"],
        r#"trait T {}
datatype D extends T = D
datatype E extends T = E
method Main() {
  var t: T := E;
  print t is D, " ", t is E, "\n";
}
"#,
        "false true\n",
    );
}

/// BUG-C-041, BUG-C-042: a datatype has the constants of its traits.
#[test]
fn bug_c_041_042_datatype_inherits_constants() {
    check_with(
        ALL,
        &["--type-system-refresh", "--general-traits=datatype"],
        r#"trait T {
  const c: int := 7
}
datatype D extends T = D
method Main() {
  var t: T := D;
  print t.c, "\n";
}
"#,
        "7\n",
    );
}

/// BUG-C-041, BUG-C-042: constants, functions and methods through more than one trait.
#[test]
fn bug_c_041_042_datatype_inherits_through_generic_traits() {
    check_with(
        MANAGED,
        &["--type-system-refresh", "--general-traits=datatype"],
        r#"trait Base { const b: int := 3  function Tag(): int }
trait T<X> extends Base {
  const c: int := 7
  const d: int := c + b + Get()
  const e: seq<X> := []
  function Get(): int { 10 }
  method Say(p: string) { print p, c, " ", Get(), " ", Tag(), "\n"; }
}
datatype D extends T<bool> = D | D2(v: int) { function Tag(): int { if D2? then v else 0 } }
datatype G<Y> extends T<Y> = G(y: Y) { function Tag(): int { 9 } }
class K extends T<int> { constructor () {} function Tag(): int { 5 } }
method Show(t: Base) {
  print t.b, " ", t.Tag(), " ", t is D, " ", t is K, "\n";
  if t is D { var x := t as D; print x, " ", x.c, x.d, x.e, "\n"; x.Say("x"); }
}
method Main() {
  var t: T<bool> := D;
  print t.c, " ", t.d, " ", t.e, "\n";
  t.Say("t");
  Show(D); Show(D2(4)); Show(G(1.5));
  var k := new K(); Show(k);
  var g: T<char> := G('a'); print g.c, g.d, g.e, "\n"; g.Say("g");
  print D2(8).d, G(1).e, "\n";
}
"#,
        "7 20 []\nt7 10 0\n3 0 true false\nD.D 720[]\nx7 10 0\n3 4 true false\nD.D2(4) 720[]\nx7 10 4\n3 9 false false\n3 5 false true\n720\ng7 10 9\n20[]\n",
    );
}

/// BUG-C-045: a type with the name of the file.
#[test]
fn bug_c_045_datatype_named_as_the_file() {
    check_files(
        "run",
        MANAGED,
        &[],
        &[(
            "Shade.dfy",
            r#"datatype Shade = Red | Green
method Main() { print Red, "\n"; }
"#,
        )],
        &[],
        "Shade.Red\n",
        ExitValue::Success,
    );
}

/// BUG-C-050: a destructor with the name `self`.
#[test]
fn bug_c_050_destructor_named_self() {
    check(
        MANAGED,
        r#"datatype D = D(self: int)
method Main() {
  var d := D(1);
  print d.self, "\n";
}
"#,
        "1\n",
    );
}

/// BUG-C-054: a datatype, its constructor and its field with the same name.
#[test]
fn bug_c_054_datatype_and_field_with_the_same_name() {
    check(
        &["js", "py", "java", "cs"],
        r#"datatype Id = Id(Id: int)
method Main() {
  var d := Id(3);
  print d.Id, "\n";
}
"#,
        "3\n",
    );
}

/// BUG-C-054: a field with the name of its class.
#[test]
fn bug_c_054_field_named_as_the_class() {
    check(
        MANAGED,
        r#"class Node {
  var Node: int
  constructor () { Node := 1; }
}
method Main() {
  var n := new Node();
  print n.Node, "\n";
}
"#,
        "1\n",
    );
}
