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

/// BUG-C-023, BUG-C-044: a domain keeps all other conjuncts, and tests the type before them.
#[test]
fn bug_c_023_044_binder_domains_keep_conjuncts_and_test_types_first() {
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

/// BUG-C-025: `--unicode-char:false` gives all UTF-16 code units.
#[test]
fn bug_c_025_char_domain_follows_unicode_char() {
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
