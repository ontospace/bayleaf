//! Output parity of compiled programs with Dafny 4.11.0: iterators, UTF-16 strings and real numbers
//! (WP-38).

mod audit_support;

use audit_support::{ALL, MANAGED, check, check_files, check_with};
use bayleaf_core::ExitValue;

/// BUG-C-034: the body of a Go iterator runs only when `MoveNext` is called.
#[test]
fn bug_c_034_iterator_body_is_lazy() {
    check(
        &["go"],
        r#"iterator Count(n: nat) yields (x: int)
{
  print "start\n";
  var i := 0;
  while i < n {
    print "produce ", i, "\n";
    yield i;
    i := i + 1;
  }
}
method Main() decreases * {
  var it := new Count(2);
  print "constructed\n";
  var more := it.MoveNext();
  if more { print "got ", it.x, "\n"; }
}
"#,
        "constructed\nstart\nproduce 0\ngot 0\n",
    );
}

/// BUG-C-034, BUG-C-039: an iterator runs up to its next `yield`.
#[test]
fn bug_c_034_039_iterators() {
    check(
        &["go", "js", "py", "cs"],
        r#"class Cell { var v: int constructor (n: int) { v := n; } }
iterator Count(n: nat, c: Cell) yields (x: int, y: string)
  modifies c
{
  print "start\n";
  var i := 0;
  while i < n {
    print "produce ", i, " cell ", c.v, "\n";
    c.v := c.v + 1;
    yield i, "s";
    if i == 2 { yield; }
    i := i + 1;
  }
  print "end\n";
}
iterator Forever() yields (x: nat) { x := 0; while true { yield x + 1; } }
iterator None<T(0)>(t: T) yields (x: T) { }
method Main() decreases * {
  var c := new Cell(5);
  var it := new Count(5, c);
  print "constructed ", it.n, "\n";
  var more := it.MoveNext(); c.v := 100;
  while more decreases * { print "got ", it.x, it.y, " ", c.v, "\n"; more := it.MoveNext(); }
  var f := new Forever(); more := f.MoveNext(); more := f.MoveNext(); print more, " ", f.x, "\n";
  var g := new None(3); more := g.MoveNext(); print more, "\n";
  var two := new Count(1, c); more := two.MoveNext(); print more, "\n"; more := two.MoveNext(); print more, "\n";
}
"#,
        "constructed 5\nstart\nproduce 0 cell 5\ngot 0s 100\nproduce 1 cell 100\ngot 1s 101\nproduce 2 cell 101\ngot 2s 102\ngot 2s 102\nproduce 3 cell 102\ngot 3s 103\nproduce 4 cell 103\ngot 4s 104\nend\ntrue 2\nfalse\nstart\nproduce 0 cell 104\ntrue\nend\nfalse\n",
    );
}

/// BUG-C-034: a halt in the body of an iterator halts the program.
#[test]
fn bug_c_034_halt_in_an_iterator() {
    check_files(
        "run",
        &["js", "py", "cs"],
        &[],
        &[(
            "t.dfy",
            r#"iterator It() yields (x: int) { yield 1; expect false, "in iterator"; }
method Main() decreases * {
  var it := new It(); var m := it.MoveNext(); print it.x, "\n"; m := it.MoveNext(); print "no\n";
}
"#,
        )],
        &[],
        "1\n[Program halted] t.dfy(1,41): in iterator\n",
        ExitValue::CompileError,
    );
}

/// BUG-C-039: an iterator can have no end.
#[test]
fn bug_c_039_endless_iterator() {
    check(
        &["go"],
        r#"iterator F() yields (x: int) { while true { yield 7; } }
method Main() { var it := new F(); var more := it.MoveNext(); print more, " ", it.x, "\n"; }
"#,
        "true 7\n",
    );
}

/// BUG-C-011: strings with `--unicode-char:false`.
#[test]
fn bug_c_011_utf16_strings() {
    check_with(
        ALL,
        &["--unicode-char:false"],
        r#"method Main() {
  var s := "é€";
  print |s|, " ", s, "\n";
  print s[0] == 'é', "\n";
}
"#,
        "2 é€\ntrue\n",
    );
}

/// BUG-C-011: surrogate pairs with `--unicode-char:false`.
#[test]
fn bug_c_011_utf16_surrogates() {
    let src = r#"method Main() {
  var s := "a\ud83d\ude00é€";
  print |s|, " ", s, " ", s[1..3], " ", s[3] == 'é', " ", s[1] == '\ud83d', " ", s[1 := 'x'][2 := 'y'], "\n";
  print |"é😀"|, " ", "é😀" == "\u00e9\ud83d\ude00", " ", "é😀"[1] as int, "\n";
}
"#;
    check_with(
        &["js", "java", "cs"],
        &["--unicode-char:false"],
        src,
        "5 a😀é€ 😀 true true axyé€\n3 true 55357\n",
    );
    check_with(
        &["py"],
        &["--unicode-char:false"],
        src,
        "5 a😀é€ 😀 true true axyé€\n2 false 128512\n",
    );
    check_with(
        &["go"],
        &["--unicode-char:false"],
        src,
        "5 a��é€ �� true true axyé€\n3 true 55357\n",
    );
}

/// BUG-C-009: the sum of reals has the smallest common denominator.
#[test]
fn bug_c_009_real_sum() {
    check(
        MANAGED,
        r#"method Main() {
  print 1.0/6.0 + 1.0/4.0, "\n";
  print 1.0/6.0 - 1.0/4.0, "\n";
}
"#,
        "(5.0 / 12.0)\n(-1.0 / 12.0)\n",
    );
}

/// BUG-C-010: real numbers of all targets.
#[test]
fn bug_c_010_real_numbers() {
    check(
        MANAGED,
        r#"method Main() {
  print 1.0/6.0 + 1.0/4.0, "\n";
  print 1.0/6.0 - 1.0/4.0, "\n";
}
"#,
        "(5.0 / 12.0)\n(-1.0 / 12.0)\n",
    );
}

/// BUG-C-009, BUG-C-010: all operations of reals.
#[test]
fn bug_c_009_010_real_operations() {
    let src = r#"method P(a: real, b: real) requires b != 0.0 { print a + b, " ", a - b, " ", b - a, " ", a * b, " ", a / b, " ", -a, " ", a.Floor, "\n"; }
method Main() {
  P(1.0/6.0, 1.0/4.0); P(1.0/6.0, 1.0/3.0); P(1.0/6.0, 5.0/6.0); P(0.5, 0.25); P(1.0/3.0, 1.5); P(0.0/7.0, 3.0/9.0);
  P(1.0/3.0 - 2.0/6.0, 3.0/9.0); P(-7.0/14.0, 0.1); P(2.0, -3.5); P(10.0/4.0, 6.0/4.0); P(0.10, 1.90); P(1000000000000000000000.5, 1.0/7.0);
  print 1.0/6.0 + 1.0/4.0 == 5.0/12.0, 1.0/3.0 < 0.34, 2.0/4.0 as real, " ", (1.0/3.0 + 1.0/3.0 + 1.0/3.0), " ", (4.0/2.0) as int, "\n";
  var s := [0.1, 0.2, 0.3]; print s[0] + s[1] + s[2], " ", s[0] + s[1] == s[2], "\n";
}
"#;
    check(
        &["js", "java", "cs"],
        src,
        "(5.0 / 12.0) (-1.0 / 12.0) (1.0 / 12.0) (1.0 / 24.0) (4.0 / 6.0) (-1.0 / 6.0) 0\n(3.0 / 6.0) (-1.0 / 6.0) (1.0 / 6.0) (1.0 / 18.0) (3.0 / 6.0) (-1.0 / 6.0) 0\n(6.0 / 6.0) (-4.0 / 6.0) (4.0 / 6.0) (5.0 / 36.0) (6.0 / 30.0) (-1.0 / 6.0) 0\n0.75 0.25 -0.25 0.125 2.000 -0.5 0\n(55.0 / 30.0) (-35.0 / 30.0) (35.0 / 30.0) (15.0 / 30.0) (10.0 / 45.0) (-1.0 / 3.0) 0\n(3.0 / 9.0) (-3.0 / 9.0) (3.0 / 9.0) 0.0 0.0 0.0 0\n(3.0 / 9.0) (-3.0 / 9.0) (3.0 / 9.0) 0.0 0.0 0.0 0\n(-28.0 / 70.0) (-42.0 / 70.0) (42.0 / 70.0) (-7.0 / 140.0) (-70.0 / 14.0) (7.0 / 14.0) -1\n-1.5 5.5 -5.5 -7.0 (-20.0 / 35.0) -2.0 2\n4.00 1.00 -1.00 3.7500 (40.0 / 24.0) -2.50 2\n2.0 -1.8 1.8 0.19 (10.0 / 190.0) -0.1 0\n(70000000000000000000045.0 / 70.0) (70000000000000000000025.0 / 70.0) (-70000000000000000000025.0 / 70.0) (10000000000000000000005.0 / 70.0) 7000000000000000000003.5 -1000000000000000000000.5 1000000000000000000000\ntruetrue0.50 (3.0 / 3.0) 2\n0.6 true\n",
    );
    check(
        &["py", "go"],
        src,
        "(5.0 / 12.0) (-1.0 / 12.0) (1.0 / 12.0) (1.0 / 24.0) (2.0 / 3.0) (-1.0 / 6.0) 0\n0.5 (-1.0 / 6.0) (1.0 / 6.0) (1.0 / 18.0) 0.5 (-1.0 / 6.0) 0\n1.0 (-2.0 / 3.0) (2.0 / 3.0) (5.0 / 36.0) 0.2 (-1.0 / 6.0) 0\n0.75 0.25 -0.25 0.125 2.0 -0.5 0\n(11.0 / 6.0) (-7.0 / 6.0) (7.0 / 6.0) 0.5 (2.0 / 9.0) (-1.0 / 3.0) 0\n(1.0 / 3.0) (-1.0 / 3.0) (1.0 / 3.0) 0.0 0.0 0.0 0\n(1.0 / 3.0) (-1.0 / 3.0) (1.0 / 3.0) 0.0 0.0 0.0 0\n-0.4 -0.6 0.6 -0.05 -5.0 0.5 -1\n-1.5 5.5 -5.5 -7.0 (-4.0 / 7.0) -2.0 2\n4.0 1.0 -1.0 3.75 (5.0 / 3.0) -2.5 2\n2.0 -1.8 1.8 0.19 (1.0 / 19.0) -0.1 0\n(14000000000000000000009.0 / 14.0) (14000000000000000000005.0 / 14.0) (-14000000000000000000005.0 / 14.0) (2000000000000000000001.0 / 14.0) 7000000000000000000003.5 -1000000000000000000000.5 1000000000000000000000\ntruetrue0.5 1.0 2\n0.6 true\n",
    );
}
