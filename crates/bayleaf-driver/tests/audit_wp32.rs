//! Output parity of compiled programs with Dafny 4.11.0: evaluation order, loop exits and binder
//! domains (WP-32).

mod audit_support;

use audit_support::{ALL, MANAGED, check, check_with};

/// BUG-C-003, BUG-C-033, BUG-C-046, BUG-C-047: `A <== B` evaluates `B` first.
#[test]
fn bug_c_003_033_046_047_explies_evaluates_right_side_first() {
    check(
        ALL,
        r#"method Main() {
  var d := 0; var s: seq<int> := []; var j := 5;
  print 10 / d > 1 <== d != 0, "\n";
  var e := s[j] == 0 <== 0 <= j < |s|; print e, "\n";
  print s[j] == 0 <== j < |s| <== false, "\n";
  print (true <== true), (false <== true), (true <== false), (false <== false), "\n";
}
"#,
        "true\ntrue\ntrue\ntruefalsetruetrue\n",
    );
}

/// BUG-C-002, BUG-C-043, BUG-C-048, BUG-C-049: a chain stops at the first false link.
#[test]
fn bug_c_002_043_048_049_chain_stops_at_first_false_link() {
    check(
        ALL,
        r#"method Main() {
  var d := 0; var s: seq<int> := [];
  print 0 < d <= 10 / d < 100, "\n";
  print 1 <= |s| <= s[0] <= 10, "\n";
  var e: seq<int> := [5];
  print 1 <= |e| <= e[0] <= 10, "\n" ;
}
"#,
        "false\nfalse\ntrue\n",
    );
}

/// A chain of `!!` compares each operand with the union of all operands before it.
#[test]
fn bug_b_110_disjoint_chain_uses_all_pairs() {
    check(
        ALL,
        r#"method Main() {
  var a, b, c := {1}, {2}, {1};
  print a !! b !! c, a !! b, a !! b !! {3}, a !! b !! {3} !! {2}, a !! b !! {3} !! {4}, "\n";
  var x, y, z := multiset{1}, multiset{2}, multiset{1,1};
  print x !! y !! z, x !! y, x !! y !! multiset{3}, x !! y !! multiset{3} !! y, "\n";
  print a == a != b, a <= a < {1,2} <= {1,2}, 1 == 1 == 1, "\n";
}
"#,
        "falsetruetruefalsetrue\nfalsetruetruefalse\ntruetruetrue\n",
    );
}

/// BUG-C-015, BUG-C-030, BUG-C-031, BUG-C-032: exits skip labelled blocks, and a `*` guard is false.
#[test]
fn bug_c_015_030_031_032_loop_exits_and_star_guards() {
    check(
        MANAGED,
        r#"method Main() {
  var x := 0;
  if * { x := x + 1; }
  if * { x := x + 10; } else { x := x + 100; }
  if * { x := x + 1000; } else if * { x := x + 2000; }
  if { case true => x := x + 5; case x > 3 => x := x + 7; }
  var i := 0;
  while * decreases 3 - i { if i >= 3 { break; } i := i + 1; }
  label Q: while * decreases 3 - i { if i >= 3 { break Q; } i := i + 1; }
  while { case i < 2 => i := i + 1; case 2 <= i < 5 => i := i + 2; }
  print x, " ", i, "\n";
}
"#,
        "1015 6\n",
    );
    check(
        ALL,
        r#"method M0() {
  var n := 0;
  while n < 3 { n := n + 1; label L: { var m := 0; while m < 2 { m := m + 1; break break; } print "inner-after ", n, "\n"; } print "outer-body ", n, "\n"; }
  print "done ", n, "\n";
  n := 0;
  while n < 3 { n := n + 1; label L: { if n == 1 { break; } print "in ", n, "\n"; } print "body ", n, "\n"; }
  print "done ", n, "\n";
  n := 0;
  while n < 4 { n := n + 1; label L: { if n == 1 { break L; } if n == 2 { continue; } if n == 4 { break; } print "in ", n, "\n"; } print "body ", n, "\n"; }
  print "done ", n, "\n";
}
method M1() {
  for i := 0 to 4 { label L: { label M: { if i == 1 { continue; } if i == 2 { break M; } if i == 3 { break; } } print "aM ", i, "\n"; if i == 0 { break L; } print "aL ", i, "\n"; } print "e ", i, "\n"; }
}
method M2() {
  for i := 4 downto 0 { label L: { for j := 0 to 3 { label K: { if i == 3 { break continue; } if j == 1 { break L; } if i == 1 { break break; } } print i, j, "\n"; } } print "e ", i, "\n"; }
}
method M3() {
  var n: int := 0;
  n := 2;
  label O: while true { if n == 0 { break O; } print n, "\n"; n := n - 2; label W: { match n { case 0 => break W; case _ => continue; } } }
}
method M4() {
  var k: int := 0;
  while k < 3 { k := k + 1; match k { case 1 => continue; case 2 => break; case _ => } print "k", k, "\n"; }
  print "end", k, "\n";
}
method Main() { M0(); M1(); M2(); M3(); M4(); }
"#,
        "done 1\ndone 1\nbody 1\nin 3\nbody 3\ndone 4\naM 0\ne 0\naM 2\naL 2\ne 2\n20\ne 2\n2\nend2\n",
    );
}

/// BUG-C-018: receivers and indices of call targets are evaluated before the call.
#[test]
fn bug_c_018_call_targets_are_evaluated_before_the_call() {
    check(
        MANAGED,
        r#"class Counter { var n: int  var f: int  constructor () ensures n == 0 { n := 0; } }
method Get(c: Counter) returns (v: int) modifies c { c.n := c.n + 1; v := 10; }
method Two(c: Counter) returns (v: int, w: int) modifies c { c.n := c.n + 1; v := 10; w := 20; }
function Id(c: Counter): Counter { print_("id", c) }
function print_(s: string, c: Counter): Counter { c }
method Main() {
  var c := new Counter();
  var arr := new int[5](i => 0);
  arr[c.n] := Get(c);
  print arr[..], " ", c.n, "\n";
  var m := new int[3,3]((i, j) => 0);
  m[c.n, c.n - 1] := Get(c);
  print m[1,0], m[2,1], " ", c.n, "\n";
  var cs := new Counter[4](i => c);
  var d := new Counter();
  cs[2] := d;
  cs[c.n].f := Get(c);
  print d.f, c.f, "\n";
  c.n := 0;
  arr[c.n], arr[c.n + 1] := Two(c);
  print arr[..], "\n";
  c.n := 0;
  var x: int;
  arr[c.n + 2], x := Two(c);
  print arr[..], x, "\n";
}
"#,
        "[10, 0, 0, 0, 0] 1\n100 2\n100\n[10, 20, 0, 0, 0]\n[10, 20, 10, 0, 0]20\n",
    );
}

/// BUG-C-025, BUG-C-044: a domain keeps all other conjuncts, and tests the type before them.
#[test]
fn bug_c_025_044_binder_domains_keep_conjuncts_and_test_types_first() {
    check(
        MANAGED,
        r#"type Pos = x: int | x > 0 witness 1
type Small = x: int | 0 < x < 100 && 50 / x > 0 witness 1
newtype N = x: int | 0 <= x < 10
trait T {}
class A extends T { var v: int  constructor (v: int) { this.v := v; } }
method Main() {
  var s: set<int> := {0};
  print set x: Pos | x in s && 10 / x > 1, "\n";
  print (set x | x in [1,2,3] && x in [2]), exists x | x in [1,2] && x in [3] :: true, "\n";
  print set x: Pos | x in {0, 5} && x in {0,5,6} && 10 / x > 1 :: x + 1, "\n";
  print map x: Pos | x in {0, 5} && 10 / x > 1 :: 100 / x, "\n";
  print forall x: Pos | x in {0, 5} :: 10 / x > 1, forall x: Pos :: x in {0, 5} ==> 10 / x > 1, exists x: Pos :: x in {0,5} && 10 / x > 1, "\n";
  print set x: Pos | -2 <= x < 3 && 10 / x > 1, "\n";
  var z: Pos :| z in {0, 5} && 10 / z > 1; print z, "\n";
  print set x: Small | x in {0, 5, 51, 200}, "\n";
  print set x, y | x in {1,2} && y in {x, 3} && y in {3} && x in {2} :: (x, y), "\n";
  print set x | x in {1,2,3} && x in {2,3} && x !in {3}, "\n";
  var arr := new int[6](i => 0);
  forall i: Pos | i in {0, 5} && 10 / i > 1 { arr[i] := 1; }
  print arr[..], "\n";
  var mm := map[1 := 2, 3 := 4];
  print set k | k in mm && k in mm.Values + {1}, "\n";
}
"#,
        "{}\n{2}false\n{6}\nmap[5 := 20]\ntruetruetrue\n{1, 2}\n5\n{5}\n{(2, 3)}\n{2}\n[0, 0, 0, 0, 0, 1]\n{1}\n",
    );
}

/// BUG-C-023: `--unicode-char:false` gives all UTF-16 code units.
#[test]
fn bug_c_023_char_domain_follows_unicode_char() {
    check_with(
        MANAGED,
        &["--unicode-char:false"],
        r#"method Main() {
  print exists c: char :: c as int == 0xD800; print "\n";
  print exists c: char :: c as int == 0x10000; print "\n";
  print exists c: char :: c as int == 0xFFFF; print "\n";
  print |set c: char | c as int < 70|, "\n";
}
"#,
        "true\nfalse\ntrue\n70\n",
    );
}

/// BUG-C-018: the Rust backend of Dafny reads an array and its indices after the call.
#[test]
fn bug_c_018_call_targets_in_rust() {
    check(
        &["rs"],
        r#"class Counter { var n: int  var f: int  constructor () ensures n == 0 { n := 0; f := 0; } }
method Get(c: Counter) returns (v: int) modifies c { c.n := c.n + 1; v := 10; }
method Two(c: Counter) returns (v: int, w: int) modifies c { c.n := c.n + 1; v := 10; w := 20; }
function Id(c: Counter): Counter { print_("id", c) }
function print_(s: string, c: Counter): Counter { c }
method Main() {
  var c := new Counter();
  var arr := new int[5](i => 0);
  arr[c.n] := Get(c);
  print arr[..], " ", c.n, "\n";
  var m := new int[3,3]((i, j) => 0);
  m[c.n, c.n - 1] := Get(c);
  print m[1,0], m[2,1], " ", c.n, "\n";
  var cs := new Counter[4](i => c);
  var d := new Counter();
  cs[2] := d;
  cs[c.n].f := Get(c);
  print d.f, c.f, "\n";
  c.n := 0;
  arr[c.n], arr[c.n + 1] := Two(c);
  print arr[..], "\n";
  c.n := 0;
  var x: int;
  arr[c.n + 2], x := Two(c);
  print arr[..], x, "\n";
}
"#,
        "[0, 10, 0, 0, 0] 1\n010 2\n100\n[0, 10, 20, 0, 0]\n[0, 10, 20, 10, 0]20\n",
    );
}

/// BUG-C-018: the parts of a target that the call changes through the heap.
#[test]
fn bug_c_018_call_targets_that_the_call_changes() {
    let src = r#"class C { var n: int  var f: int var a: array<int> constructor () ensures n == 0 && fresh(a) && a.Length == 6 { n := 0; f := 0; a := new int[6](i => 0); } }
method Get(c: C) returns (v: int) modifies c { c.n := c.n + 1; v := 10; }
method Two(c: C) returns (v: int, w: int) modifies c { c.n := c.n + 1; v := 10; w := 20; }
method Swap(c: C, b: array<int>) returns (v: int) modifies c { c.a := b; c.n := c.n + 1; v := 7; }
method Main() {
  var c := new C(); var a1 := new int[4](i => 1); var a2 := new int[4](i => 2); var a3 := new int[4](i => 3);
  var aa := new array<int>[3](i => if i == 0 then a1 else if i == 1 then a2 else a3);
  aa[c.n][c.n] := Get(c);
  print a1[..], a2[..], a3[..], "\n";
  c.n := 0; var old_a := c.a; var b := new int[6](i => 5);
  c.a[c.n] := Swap(c, b);
  print old_a[..], b[..], "\n";
  c.n := 0; var cs := new C[3](i => c); var d := new C(); var e := new C(); cs[1] := d; cs[2] := e;
  cs[c.n].f, cs[c.n + 1].f := Two(c);
  print c.f, " ", d.f, " ", e.f, "\n";
  c.n := 0; c.f := 0; d.f := 0; e.f := 0;
  cs[c.n].f, a1[c.n] := Two(c);
  print c.f, " ", d.f, " ", e.f, a1[..], "\n";
  c.n := 0;
  aa[c.n] := Mk(c, a3);
  print aa[0] == a3, aa[1] == a3, "\n";
  c.n := 0; var i := 0;
  c.n := 0;
  c.n, a3[if c.n < 4 then c.n else 3] := Two(c);
  print a3[..], c.n, "\n";
  c.n := 0;
  a1[c.n] := Get(c);
  print a1[..], "\n";
  a1[c.n], a1[c.n - 1] := 40, 41;
  print a1[..], "\n";
}
method Mk(c: C, a: array<int>) returns (r: array<int>) modifies c { c.n := c.n + 1; r := a; }
"#;
    check(
        MANAGED,
        src,
        "[10, 1, 1, 1][2, 2, 2, 2][3, 3, 3, 3]\n[7, 0, 0, 0, 0, 0][5, 5, 5, 5, 5, 5]\n10 20 0\n10 0 0[20, 1, 1, 1]\ntruefalse\n[20, 3, 3, 3]10\n[10, 1, 1, 1]\n[41, 40, 1, 1]\n",
    );
    check(
        &["rs"],
        src,
        "[1, 1, 1, 1][2, 10, 2, 2][3, 3, 3, 3]\n[0, 0, 0, 0, 0, 0][5, 7, 5, 5, 5, 5]\n10 20 0\n10 0 0[1, 20, 1, 1]\nfalsetrue\n[3, 3, 3, 20]10\n[1, 10, 1, 1]\n[41, 40, 1, 1]\n",
    );
}

/// BUG-C-018: a target reads a local variable after the call that assigns it.
#[test]
fn bug_c_018_call_targets_with_assigned_locals() {
    let src = r#"class C { var n: int constructor () { n := 0; } }
method Two(c: C) returns (v: nat, w: int) modifies c { c.n := c.n + 1; v := 1; w := 20; }
method Pair() returns (a: array<int>, w: int) { a := new int[3](i => 9); w := 5; }
method Main() {
  var c := new C(); var i := 0; var a := new int[3](i => 0);
  i, a[i] := Two(c);
  print i, a[..], "\n";
  var b := a; i := 0;
  a, a[i] := Pair();
  print a[..], b[..], "\n";
  i := 0; i, a[i + 0] := Two(c); print a[..], "\n";
  a[i], i := 7, 0; print a[..], i, "\n";
  i, a[i] := 2, 8; print a[..], i, "\n";
  var j: nat := 0; var m := new int[3, 3]((x, y) => 0);
  j, m[j, j] := Two(c); print m[0, 0], m[1, 1], "\n";
}
"#;
    check(
        MANAGED,
        src,
        "1[0, 20, 0]\n[5, 9, 9][0, 20, 0]\n[20, 9, 9]\n[20, 7, 9]0\n[8, 7, 9]2\n020\n",
    );
    check(
        &["rs"],
        src,
        "1[0, 20, 0]\n[5, 9, 9][0, 20, 0]\n[5, 20, 9]\n[5, 7, 9]0\n[8, 7, 9]2\n020\n",
    );
}

/// BUG-C-018: the target of `new C()` when the constructor changes the heap.
#[test]
fn bug_c_018_targets_of_new_objects() {
    let src = r#"class C { var n: nat var os: array<D?> constructor () ensures fresh(os) { n := 0; os := new D?[4](_ => null); } }
class D { var id: int constructor (c: C, k: int) modifies c { id := k; new; c.n := c.n + 1; } }
class E { var next: D? var other: D? constructor () { next := null; other := null; } }
method Show(a: array<D?>) { var i := 0; while i < a.Length { if a[i] == null { print "-"; } else { print a[i].id; } i := i + 1; } print "\n"; }
function Num(c: C): nat reads c { c.n }
datatype R = Ok(v: int) | Bad { predicate IsFailure() { Bad? } function PropagateFailure(): R { this } function Extract(): int requires Ok? { v } }
method Try(c: C) returns (r: R) modifies c { c.n := c.n + 1; r := Ok(7); }
method Main() {
  var c := new C(); var a := new D?[4](_ => null);
  a[c.n] := new D(c, 1); Show(a);
  c.n := 0; a[Num(c)] := new D(c, 4); Show(a);
  c.n := 0; c.os[c.n] := new D(c, 5); Show(c.os);
  var e0 := new E(); var e1 := new E(); var es := new E[2](i => if i == 0 then e0 else e1);
  c.n := 0; es[c.n].next := new D(c, 8); print e0.next == null, e1.next == null, "\n";
  e0.other := new D(c, 9); print e0.other.id, "\n";
  var b := new int[4](_ => 0); c.n := 0; var r := Go(c, b); print b[..], r, "\n";
}
method Go(c: C, b: array<int>) returns (r: R) requires b.Length == 4 modifies c, b { c.n := 0; b[c.n] :- Try(c); r := Bad; }
"#;
    check(
        MANAGED,
        src,
        "1---\n4---\n5---\nfalsetrue\n9\n[7, 0, 0, 0]R.Bad\n",
    );
    check(
        &["rs"],
        src,
        "-1--\n-4--\n-5--\nfalsetrue\n9\n[7, 0, 0, 0]R.Bad\n",
    );
}

/// BUG-C-003: statements after which the end of a method cannot be reached.
#[test]
fn bug_c_003_returns_at_the_end_of_all_statements() {
    check(
        MANAGED,
        r#"datatype T = A | B(n: int)
method Endless() returns (r: int) decreases * { for i := 0 to * { if i == 5 { return i; } } }
method Down() returns (r: int) decreases * { for i := 3 downto * { if i == -2 { return i; } } }
method NoBreak(x: int) returns (r: int) decreases * { while true decreases * { if x == 0 { return 1; } else { return 2; } } }
method Cases(x: int) returns (r: int) { if { case x < 0 => return -1; case x >= 0 => return 1; } }
method Mat(t: T) returns (r: int) { match t { case A => return 0; case B(n) => return n; } }
method Mat2(t: T) returns (r: int) { match t { case A => return 0; case B(_) => } r := 5; }
method Lab(x: int) returns (r: int) { label L: { if x > 0 { break L; } return 3; } r := 4; }
method Blk(x: int) returns (r: int, s: int) { { if x > 0 { return 1, 2; } else { { return 3, 4; } } } }
method Two(x: int) returns (r: int) { if x == 0 { return 0; } else if x == 1 { return 10; } else { return 20; } }
method Main() decreases * {
  var a := Endless(); var b := Down(); var c := NoBreak(0); var d := Cases(-4); var e := Mat(B(9)); var f := Mat2(B(1));
  var g := Lab(0); var h := Lab(1); var i, j := Blk(0); var k := Two(1);
  print a, b, c, d, e, f, g, h, i, j, k, "\n";
}
"#,
        "5-21-195343410\n",
    );
}

/// BUG-C-018, BUG-C-025: targets, quantifiers and endless loops in one program.
#[test]
fn bug_c_025_order_and_binders_together() {
    let src = r#"class C { var n: nat constructor () { n := 0; } }
class D { constructor (c: C) modifies c { c.n := c.n + 1; } }
predicate P(x: int) { x > 0 }
method Endless() returns (r: int) decreases * {
  for i := 0 to * { if i == 5 { return i; } }
}
method Endless2() decreases * {
  var k := 0;
  while true decreases * { k := k + 1; if k == 3 { break; } }
  print k, "\n";
  for i := 10 downto * { if i == -2 { break; } }
  label L: while true decreases * { while true decreases * { break L; } }
  print "end\n";
}
method Main() decreases * {
  var c := new C(); var d0 := new D(c); var arr := new D[3](_ => d0);
  c.n := 0;
  arr[c.n] := new D(c); print arr[0] == d0, arr[1] == d0, c.n, "\n";
  var s := {1, 2, 3}; var q := [4, 0];
  print forall x :: x in q ==> P(x), exists x :: x in q && !P(x), "\n";
  var r := Endless(); print r, "\n"; Endless2();
  var m := map[1 := {2, 1}, 0 := {}]; print m[1 := m[0]], " ", forall k | k in m :: k in m[k], "\n";
}
"#;
    check(
        &["js", "go"],
        src,
        "falsetrue1\nfalsetrue\n5\n3\nend\nmap[1 := {}, 0 := {}] false\n",
    );
    check(
        &["py", "java", "cs"],
        src,
        "falsetrue1\nfalsetrue\n5\n3\nend\nmap[0 := {}, 1 := {}] false\n",
    );
}

/// BUG-C-018: arrays that a function fills with `null`.
#[test]
fn bug_c_018_arrays_of_null() {
    check_with(
        &["js", "py", "go", "cs"],
        &[
            "--type-system-refresh=false",
            "--general-newtypes=false",
            "--general-traits=legacy",
        ],
        r#"class D { var id: int constructor (k: int) { id := k; } }
trait T { function F(): int }
class K extends T { constructor () {} function F(): int { 3 } }
method Main() {
  var d := new D(4); var k := new K();
  var a := new D?[3](_ => null); a[1] := d; print a[0] == null, a[1] == d, a[1].id, "\n";
  var m := new D?[2, 2]((x, y) => null); m[1, 0] := d; print m[0, 0] == null, m[1, 0].id, "\n";
  var t := new T?[2](_ => null); t[0] := k; print t[1] == null, t[0].F(), "\n";
  var o := new object?[2](_ => null); o[0] := d; print o[1] == null, o[0] == d, "\n";
  var b := new D[2](_ => d); print b[1].id, "\n";
  var e := new T[2](_ => k); print e[1].F(), "\n";
  var aa := new array?<int>[2](_ => null); aa[1] := new int[1](_ => 6); print aa[0] == null, aa[1][0], "\n";
}
"#,
        "truetrue4\ntrue4\ntrue3\ntruetrue\n4\n3\ntrue6\n",
    );
}

/// BUG-C-018: arrays of `null` in Rust. The Rust code of Dafny for this program does not compile, so
/// the expected text is that of its other targets.
#[test]
fn bug_c_018_arrays_of_null_in_rust() {
    check_with(
        &["rs"],
        &[
            "--type-system-refresh=false",
            "--general-newtypes=false",
            "--general-traits=legacy",
        ],
        r#"class D { var id: int constructor (k: int) { id := k; } }
trait T { function F(): int }
class K extends T { constructor () {} function F(): int { 3 } }
method Main() {
  var d := new D(4); var k := new K();
  var a := new D?[3](_ => null); a[1] := d; print a[0] == null, a[1] == d, a[1].id, "\n";
  var m := new D?[2, 2]((x, y) => null); m[1, 0] := d; print m[0, 0] == null, m[1, 0].id, "\n";
  var t := new T?[2](_ => null); t[0] := k; print t[1] == null, t[0].F(), "\n";
  var o := new object?[2](_ => null); o[0] := d; print o[1] == null, o[0] == d, "\n";
  var b := new D[2](_ => d); print b[1].id, "\n";
  var e := new T[2](_ => k); print e[1].F(), "\n";
  var aa := new array?<int>[2](_ => null); aa[1] := new int[1](_ => 6); print aa[0] == null, aa[1][0], "\n";
}
"#,
        "truetrue4\ntrue4\ntrue3\ntruetrue\n4\n3\ntrue6\n",
    );
}
