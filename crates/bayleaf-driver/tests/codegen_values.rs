//! Values and orders that differ between a direct translation and Dafny 4.11.0.

// `{:test}` is a Dafny attribute.
#![allow(clippy::literal_string_with_formatting_args)]

mod audit_support;

use audit_support::{ALL, MANAGED, check, check_files};
use bayleaf_core::ExitValue;

#[test]
fn real_literals_with_an_exponent() {
    check(
        ALL,
        r#"const c := 2.5e-3
method Main() { print 1e3, " ", 1.5e2 + 0.5, " ", 2e0 == 2.0, " ", 1_000.25e1, " ", 15e-1, " ", 1.25e-4, " ", c, " ", 0e5, " ", 1.0e0, " ", 12.345e2, " ", 1e20.Floor, "\n"; }
"#,
        "1000.0 150.5 true 10002.5 1.5 0.000125 0.0025 0.0 1.0 1234.5 100000000000000000000\n",
    );
}

/// Dafny's Go code gives a wrong remainder for the minimum of a native type.
#[test]
fn go_modulo_of_the_native_minimum() {
    let src = r#"newtype i8 = x: int | -128 <= x < 128
newtype i16 = x: int | -0x8000 <= x < 0x8000
newtype i32 = x: int | -0x8000_0000 <= x < 0x8000_0000
newtype i64 = x: int | -0x8000_0000_0000_0000 <= x < 0x8000_0000_0000_0000
newtype big = x: int | -200 <= x < 200
method Main() {
  var a: i8 := -128; var bs: seq<i8> := [1, 2, 3, -3, 100, -100, 127, -127, -128];
  for i := 0 to |bs| { print a % bs[i], " ", ","; if bs[i] != -128 { print (-7 as i8) % bs[i], ";"; } }
  var b: i16 := -0x8000; var m: i16 := 30000; print b % 3, " ", b % m, " ", b % -m, "\n";
  var c: i32 := -0x8000_0000; var m3: i32 := 2000000000; print c % 3, " ", c % m3, "\n";
  var d: i64 := -0x8000_0000_0000_0000; var m4: i64 := 9000000000000000000; print d % 3, " ", d % m4, " ", d % -7, "\n";
  var e: big := -128; print e % 3, " ", (-7 as i8) % (-128 as i8), "\n";
}
"#;
    check(
        &["go"],
        src,
        "0 ,0;0 ,1;5 ,2;5 ,2;-128 ,93;-128 ,93;-128 ,120;-128 ,120;0 ,5 -32768 -32768\n5 -2147483648\n5 -9223372036854775808 8\n1 121\n",
    );
    check(
        &["js", "py", "java", "cs"],
        src,
        "0 ,0;0 ,1;1 ,2;1 ,2;72 ,93;72 ,93;126 ,120;126 ,120;0 ,1 27232 27232\n1 1852516352\n1 8776627963145224192 6\n1 121\n",
    );
}

/// Dafny's Python code loses the value of a trait constant whose name is a Python word.
#[test]
fn python_words_as_trait_constants() {
    let src = r#"trait T extends object { const id: int const len: int const range: int const lambda: int const normal: int const None: int const str: string const self: int const a_b: int const a': int var pass: int const list: seq<int> }
class C extends T { const global: int constructor () { id := 1; len := 2; range := 3; lambda := 4; normal := 5; None := 6; str := "s"; self := 7; a_b := 8; a' := 9; pass := 10; list := [11]; global := 13; } }
method Main() { var c := new C(); print c.id, " ", c.len, " ", c.range, " ", c.lambda, " ", c.normal, " ", c.None, " ", c.str, " ", c.self, " ", c.a_b, " ", c.a', " ", c.pass, " ", c.list, " ", c.global, "\n"; }
"#;
    check(&["py"], src, "0 0 0 0 5 0  7 8 9 10 [] 13\n");
    check(&["js"], src, "1 2 3 4 5 6 s 7 8 9 10 [11] 13\n");
}

fn check_test_order(src: &str, names: &[&str]) {
    let expected = names.join(": PASSED\n") + ": PASSED\n";
    check_files(
        "test",
        &["js"],
        &[],
        &[("t.dfy", src)],
        &[],
        &expected,
        ExitValue::Success,
    );
}

/// A module comes after the modules in it and after the modules that it imports.
#[test]
fn order_of_tests() {
    check_test_order(
        r"module A { import B method {:test} ta() { print B.x; } }
module B { const x := 1 method {:test} tb() { } module C { method {:test} tc() { } } module D { import C method {:test} td() { } } module E { method {:test} te() { } } }
module F { method {:test} tf() { } module G { method {:test} tg() { } module H { method {:test} th() { } } } }
module I { import F.G method {:test} ti() { } }
module J { module K { import L method {:test} tk() { } } module L { method {:test} tl() { } } method {:test} tj() { } }
method {:test} tz() { }
".replace("print B.x;", "").as_str(),
        &["B.C.tc", "B.D.td", "B.E.te", "B.tb", "A.ta", "F.G.H.th", "F.G.tg", "F.tf", "I.ti", "J.L.tl", "J.K.tk", "J.tj", "tz"],
    );
    check_test_order(
        r"module X { module X1 { method {:test} x1() {} } import Y method {:test} x() {} module X2 { import X3 method {:test} x2() {} } module X3 { import R = Q method {:test} x3() {} } }
module Y { method {:test} y() {} }
module Q { method {:test} q() {} }
module S { import T.U method {:test} s() {} }
module T { module V { method {:test} tv() {} } module U { method {:test} tu() {} } }
",
        &[
            "X.X1.x1", "Y.y", "Q.q", "X.X3.x3", "X.X2.x2", "X.x", "T.V.tv", "T.U.tu", "S.s",
        ],
    );
}

/// A search with an endless inner loop must give the outer variable its next value. Dafny tries 5
/// values of each variable first and then twice as many, so its choice depends on the bounds.
#[test]
fn such_that_with_endless_ranges() {
    check(
        MANAGED,
        r#"predicate Thirteen(x: int) { x == 13 }
method Main() {
  var x, y;
  x, y :| 12 <= x < y && Thirteen(x);
  print "x=", x, " y=", y, "\n";
  var b;
  x, b, y :| 12 <= x < y && Thirteen(x) && b;
  print x, " ", y, " ", b, "\n";
  var p: nat, q: nat :| p + q == 25 && p > 11;
  print p, " ", q, "\n";
  var u: int, v: int :| u * v == -91 && u > 6;
  print u, " ", v, "\n";
}
"#,
        "x=13 y=14\n13 14 true\n12 13\n13 -7\n",
    );
    check(
        MANAGED,
        r#"type Big = x: int | x >= 7 witness 8
newtype N5 = x: int | x >= 5 witness 5
method Main() {
  var a: nat, b: nat :| a > 11 && b > 3 && a + b == 30;
  var c, d :| c > 3 && c > 11 && d > 12 && d > 5 && c + d == 40;
  var e: Big, f: Big :| 9 < e && f > 2 && e + f == 40;
  var g: int, h: int :| g < 50 && g < 20 && h < 7 && g >= h - 100 && g + h == 9;
  var i: N5, j: int :| i > 8 && i as int + j == 40;
  var k: nat, l: nat :| 3 < k < l && k + l == 40;
  print a, " ", c, " ", e, " ", g, " ", i, " ", k, "\n";
}
"#,
        "12 12 10 19 9 4\n",
    );
}

/// The default value of a type can be a ghost constructor. It prints as `null` and has members.
#[test]
fn default_values_with_ghost_constructors() {
    check(
        MANAGED,
        r#"datatype Half = ghost G(x: int) | C(y: int, z: int) {
  const K: int := 5
  function F(): int { 4 }
  function H(n: int): int { if n <= 0 then K else H(n - 1) }
  method M() returns (r: int) { r := F() + K; }
  static function S(): int { 6 }
}
datatype Un = ghost U { function F(): int { 7 } }
datatype Gen<T> = ghost GG | GC(t: T) | GD { function F(): int { 8 } }
codatatype Co = ghost X | Y(c: Co) { function F(): int { 9 } }
method Main() {
  var h: Half := *; print h.F(), " ", h.H(2), " ", h.K, " ", h.S(); var m := h.M(); print " ", m, "\n";
  var u: Un := *; print u.F(), " ", u, "\n";
  var g: Gen<int> := *; print g.F(), " ", g, "\n";
  var hs: seq<Half> := [h]; print hs[0].F(), " ", h == h, " ", hs[0] == h, "\n";
  var f := h.H; print f(1), "\n";
  var a := new Half[2]; print a[0].F(), " ", a[0], "\n";
}
"#,
        "4 5 5 6 9\n7 null\n8 null\n4 true true\n5\n4 null\n",
    );
    check(
        MANAGED,
        r#"datatype AllGhost = ghost Ctor0 | ghost Ctor1 {
  const N := 13
  predicate Is(n: nat) { N == n }
}
method Main() {
  var r: AllGhost;
  if ag: AllGhost :| ag.Is(13) { r := ag; print "yes\n"; } else { r := *; print "no\n"; }
  var s := [r];
  print |s|, "\n";
  print r.N, "\n";
}
"#,
        "yes\n1\n13\n",
    );
}

/// A destructor takes a recursive field out of a value that other values share.
#[test]
fn destructor_of_a_shared_recursive_field() {
    check(
        ALL,
        r#"datatype Tree = Leaf(n: int) | Node(left: Tree, right: Tree)
function Left(t: Tree): Tree requires t.Node? { t.left }
method Main() {
  var t := Node(Node(Leaf(1), Leaf(2)), Leaf(3));
  var u := t;
  var Node(a, b) := t;
  print t.left.right.n, " ", Left(u).left, " ", a.left, " ", b, " ", (var Node(x, _) := u; x.right), "\n";
}
"#,
        "2 Tree.Leaf(1) Tree.Leaf(1) Tree.Leaf(3) Tree.Leaf(2)\n",
    );
}

/// Rust keeps integers in three forms, and they change at 64 and at 128 bits.
#[test]
fn integers_at_the_borders_of_64_and_128_bits() {
    let expected = "315076643
9223372036854775808 0 -4611686018427387905 1 85070591730234615865843651857942052864 -170141183460469231731687303715884105728 9223372036854775808 -9223372036854775809
170141183460469231731687303715884105728 2 56713727820156410577229101238628035243 1 2 true -170141183460469231731687303715884105729
true 1 -41-3141
";
    check(
        ALL,
        r#"function Pow(n: nat): int { if n == 0 then 1 else 2 * Pow(n - 1) }
method Main() {
  var p := Pow(63);
  var q := Pow(127);
  var xs := [0, 1, -1, 7, -7, p - 1, p, p + 1, -p + 1, -p, -p - 1, 2 * p, -2 * p, q - 1, q, q + 1, -q + 1, -q, -q - 1, 2 * q];
  var sum := 0;
  for i := 0 to |xs| {
    for j := 0 to |xs| {
      var a, b := xs[i], xs[j];
      sum := (sum * 31 + (a + b) + 3 * (a - b) + 5 * (a * b)) % 1_000_000_007;
      if b != 0 {
        assert b != 0;
        var d, m := a / b, a % b;
        expect 0 <= m && a == b * d + m && (m < b || m < -b);
        sum := (sum * 31 + d + 7 * m) % 1_000_000_007;
      }
      sum := sum * 2 + (if a < b then 1 else 0) + (if a == b then 5 else 0);
    }
  }
  print sum, "\n";
  print -p / -1, " ", -p % -1, " ", (-p - 1) / 2, " ", (-p - 1) % 2, " ", p * p, " ", -p * p * 2, " ", p - 1 + 1, " ", -p - 1, "\n";
  print -q / -1, " ", -q % 10, " ", (-q - 1) / -3, " ", (q + 1) - q, " ", (2 * q) / q, " ", q * q / q == q, " ", -q - 1, "\n";
  print {p, p + 0, q - q + p} == {p}, " ", map[q := 1][q + 1 - 1], " ", -7 / 2, -7 % 2, 7 / -2, 7 % -2, -7 / -2, -7 % -2, "\n";
}
"#,
        expected,
    );
}

/// In C# and Java, the hash code of a real depends on its denominator, so a set can have equal
/// elements.
#[test]
fn equal_reals_in_collections() {
    let src = r#"method Main() { print |{1.0, 2.0 / 2.0, 0.5, 5.0 / 10.0}|, "\n"; print {1.0, 2.0 / 2.0}, "\n"; print 1.0 == 2.0 / 2.0, " ", 2.0 / 2.0 in {1.0}, "\n"; print |map[1.0 := 1, 2.0 / 2.0 := 2]|, "\n"; print multiset{1.0, 2.0 / 2.0}, "\n"; print {1.0} == {2.0 / 2.0}, " ", {0.5} <= {5.0 / 10.0}, "\n"; print {0.5 + 0.5}, 1.50, 0.5 + 0.5 in {1.0}, "\n"; var s := {1.0, 1.00}; print |s|, "\n"; print (1.0, 2) == (2.0 / 2.0, 2), |{(1.0, 2), (2.0 / 2.0, 2)}|, "\n"; }
"#;
    let expected = "3
{1.0, 1.0}
true false
2
multiset{1.0, 1.0}
false true
{1.0}1.5false
1
true2
";
    check(&["cs", "java"], src, expected);
}

/// Java's native types have a sign. Dafny prints the correct value only if it knows the type.
#[test]
fn native_values_in_java_collections() {
    let src = r#"newtype U8 = x: int | 0 <= x < 256
newtype U16 = x: int | 0 <= x < 65536
newtype U32 = x: int | 0 <= x < 0x1_0000_0000
newtype U64 = x: int | 0 <= x < 0x1_0000_0000_0000_0000
datatype D = D(b: bv8, u: U8)
method P<T>(t: T) { print t, " ", [t], "\n"; }
method Main() { var bs := [1 as bv8, 255]; print bs, {bs[1]}, bs[1], "\n"; P(bs[1]); print D(200, 200), (200 as bv8, 2), "\n"; print [200 as U8], 200 as U8, " ", {250 as U8}, "\n"; P(200 as U8);
 print [0xffff as bv16], 0xffff as bv16, " ", [0xffff_ffff as bv32], 0xffff_ffff as bv32, " ", [0xffff_ffff_ffff_ffff as bv64], 0xffff_ffff_ffff_ffff as bv64, "\n";
 print [0xffff as U16], 0xffff as U16, " ", [0xffff_ffff as U32], 0xffff_ffff as U32, " ", [0xffff_ffff_ffff_ffff as U64], 0xffff_ffff_ffff_ffff as U64, "\n"; var m := map[200 as bv8 := 201 as bv8]; print m, multiset{200 as bv8}, "\n"; var a := new bv8[1](_ => 200); print a[0], "\n"; P(0xffff as bv16); P(0xffff_ffff as bv32); P(0xffff_ffff_ffff_ffff as bv64); P(0xfff as bv12); P(0x7f_ffff as bv23); P(128 as bv7 - 1);}
"#;
    let expected = "[1, -1]{-1}255
-1 [-1]
D.D(-56, -56)(-56, 2)
[-56]200 {-6}
-56 [-56]
[-1]65535 [-1]4294967295 [-1]18446744073709551615
[-1]65535 [-1]4294967295 [-1]18446744073709551615
map[-56 := -55]multiset{-56}
200
-1 [-1]
-1 [-1]
-1 [-1]
4095 [4095]
8388607 [8388607]
127 [127]
";
    check(&["java"], src, expected);
    let without_sign = "[1, 255]{255}255
255 [255]
D.D(200, 200)(200, 2)
[200]200 {250}
200 [200]
[65535]65535 [4294967295]4294967295 [18446744073709551615]18446744073709551615
[65535]65535 [4294967295]4294967295 [18446744073709551615]18446744073709551615
map[200 := 201]multiset{200}
200
65535 [65535]
4294967295 [4294967295]
18446744073709551615 [18446744073709551615]
4095 [4095]
8388607 [8388607]
127 [127]
";
    check(&["js", "go", "cs", "py"], src, without_sign);
}

/// `{:main}` wins against the name `Main`.
#[test]
fn the_attribute_main_wins() {
    let src = "method {:main} Foo() { print 1; } method Main() { print 2; }";
    check(ALL, src, "1");
}

/// `dafny test` has its own main method and does not check the one of the program.
#[test]
fn tests_run_with_any_main_method() {
    let src = "method Main(x: int) { print 1; }\nmethod {:test} T() { print 2; }\n";
    let files = [("t.dfy", src)];
    check_files(
        "test",
        ALL,
        &[],
        &files,
        &[],
        "T: 2PASSED\n",
        ExitValue::Success,
    );
}

/// The modules come in Dafny's order, and the files that the program includes come last.
#[test]
fn errors_in_included_files() {
    let files = [
        (
            "t.dfy",
            "include \"b.dfy\"\nmodule Z { method P() }\nmethod Main() { print 2; }\n",
        ),
        ("b.dfy", "method IA()\nmodule IM { type IX }\ntype IY\n"),
    ];
    let expected = "t.dfy(2,18): Error: Method Z._default.P has no body so it cannot be compiled
b.dfy(2,17): Error: Abstract type ('IM.IX') cannot be compiled; perhaps make it a type synonym or use :extern.
b.dfy(1,7): Error: Method _module._default.IA has no body so it cannot be compiled
b.dfy(3,5): Error: Abstract type ('_module.IY') cannot be compiled; perhaps make it a type synonym or use :extern.
Translation was aborted because errors were found
";
    let exit = ExitValue::CompileError;
    check_files(
        "run",
        MANAGED,
        &["--show-snippets:false"],
        &files,
        &[],
        expected,
        exit,
    );
}
