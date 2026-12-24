//! Output parity of compiled programs with Dafny 4.11.0: numbers in generated Rust (WP-35).

mod audit_support;

use audit_support::{ALL, check, check_files};
use bayleaf_core::ExitValue;

/// BUG-C-001: `int` has no size limit.
#[test]
fn bug_c_001_integers_have_any_size() {
    check(
        ALL,
        r#"function Fact(n: nat): int { if n == 0 then 1 else n * Fact(n-1) }
method Main() { print Fact(40), "\n"; }
"#,
        "815915283247897734345611269596115894272000000000\n",
    );
}

/// BUG-C-001: literals above 128 bits.
#[test]
fn bug_c_001_large_literals() {
    check(
        ALL,
        r#"method Main() { var x := 1000000000000000000000000000000000000000000; print x, "\n"; }
"#,
        "1000000000000000000000000000000000000000000\n",
    );
}

/// BUG-C-001: all operators, also where a small value becomes large and the reverse.
#[test]
fn bug_c_001_arithmetic_at_the_edge_of_128_bits() {
    check(
        &["py", "go", "java", "cs", "rs"],
        r#"function Pow(b: int, n: nat): int { if n == 0 then 1 else b * Pow(b, n - 1) }
newtype Big = x: int | -Two200() <= x < Two200()
function Two200(): int { Pow(2, 200) }
method Div(a: int, b: int) requires b != 0 {
  print a / b, " ", a % b, " ", (a / b) * b + a % b == a, "\n";
}
method Main() {
  var m := Pow(2, 127);
  print m - 1, " ", m, " ", -m, " ", -m - 1, "\n";
  print m - m, " ", (m + m) - m - 1, " ", -(-m), " ", m * -1, "\n";
  Div(m, 7); Div(-m, 7); Div(m, -7); Div(-m, -7); Div(-m, -1); Div(7, m); Div(-7, m); Div(-7, -m);
  Div(Pow(10, 60) + 3, Pow(10, 30)); Div(-Pow(10, 60) - 3, Pow(10, 30)); Div(-Pow(10, 60), Pow(10, 30));
  print m < m + 1, m <= m, m > -m, -m >= m, m == m + 0, m != 5, "\n";
  print {m, m + 1 - 1, 5} == {5, m}, " ", |{m, m + 1 - 1, 5}|, " ", m in map[m := 1], "\n";
  var big: Big := 3; big := big * 1000000000000000000000000000000000000000; print big, " ", big as int + 1, "\n";
  var s := [1, 2, 3]; var i := m - m + 1; print s[i], s[..i], s[i := m], "\n";
  var c := 'a'; print c as int + m, " ", ((c as int + m) - m) as char, "\n";
  var b: bv64 := 0xFFFF_FFFF_FFFF_FFFF; print b, " ", b + 1, " ", b * b, " ", b as int * b as int, " ", !b, " ", b ^ 5, " ", b >> 60, " ", b << 60, "\n";
  var t: bv8 := 200; print t + 100, " ", t - 201, " ", -t, " ", t / 7, " ", t % 7, " ", t & 15, " ", t | 7, " ", t as bv128 as int, " ", (t as int + 1) as bv8, "\n";
  var ms := multiset{m, m, 1}; print ms[m], " ", |ms|, "\n";
  var k: int := 0; for j := 0 to 5 { k := k * 1000000000000 + j; } print k, "\n";
  match k { case 0 => print "zero\n"; case -5 => print "neg\n"; case _ => print "other\n"; }
  print seq(3, n => n * m), " ", (set x | -2 <= x < 3 :: x * m) == {m, -m, 0, 2 * m, -2 * m}, "\n";
  print forall x :: m <= x < m + 3 ==> x > m - 1, " ", exists x :: m <= x < m + 3 && x == m + 2, "\n";
}
"#,
        "170141183460469231731687303715884105727 170141183460469231731687303715884105728 -170141183460469231731687303715884105728 -170141183460469231731687303715884105729\n0 170141183460469231731687303715884105727 170141183460469231731687303715884105728 -170141183460469231731687303715884105728\n24305883351495604533098186245126300818 2 true\n-24305883351495604533098186245126300819 5 true\n-24305883351495604533098186245126300818 2 true\n24305883351495604533098186245126300819 5 true\n170141183460469231731687303715884105728 0 true\n0 7 true\n-1 170141183460469231731687303715884105721 true\n1 170141183460469231731687303715884105721 true\n1000000000000000000000000000000 3 true\n-1000000000000000000000000000001 999999999999999999999999999997 true\n-1000000000000000000000000000000 0 true\ntruetruetruefalsetruetrue\ntrue 2 true\n3000000000000000000000000000000000000000 3000000000000000000000000000000000000001\n2[1][1, 170141183460469231731687303715884105728, 3]\n170141183460469231731687303715884105825 'a'\n18446744073709551615 0 1 340282366920938463426481119284349108225 0 18446744073709551610 15 17293822569102704640\n44 255 56 28 4 8 207 200 201\n2 3\n1000000000002000000000003000000000004\nother\n[0, 170141183460469231731687303715884105728, 340282366920938463463374607431768211456] true\ntrue true\n",
    );
}

/// BUG-C-004: literal patterns for strings.
#[test]
fn bug_c_004_005_patterns_with_literals() {
    check(
        ALL,
        r#"datatype L = Nil | Cons(h: int, t: L)
method Main() {
  match Cons(0, Nil) {
    case Cons(0, Nil) => print "a\n";
    case _ => print "b\n";
  }
}
"#,
        "a\n",
    );
}

/// BUG-C-005: negative literals and strings in patterns.
#[test]
fn bug_c_005_negative_literal_patterns() {
    check(
        ALL,
        r#"method Main() {
  var x: int := -1;
  match x {
    case -1 => print "neg\n";
    case _ => print "other\n";
  }
}
"#,
        "neg\n",
    );
}

/// BUG-C-005: a string literal in a constructor pattern.
#[test]
fn bug_c_005_string_in_constructor_pattern() {
    check(
        ALL,
        r#"method Main() {
  var s: string := "ab";
  match s {
    case "ab" => print "ab\n";
    case _ => print "other\n";
  }
}
"#,
        "ab\n",
    );
}

/// BUG-C-008: the full range of `bv128`.
#[test]
fn bug_c_008_bv128() {
    check(
        ALL,
        r#"method Main() {
  var x: bv128 := 0xFFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF;
  print x, " ", x > 0, " ", x >> 1, "\n";
}
"#,
        "340282366920938463463374607431768211455 true 170141183460469231731687303715884105727\n",
    );
}

/// BUG-C-008: Dafny rejects bit-vectors above 128 bits in Rust.
#[test]
fn bug_c_008_wide_bit_vector_is_not_supported() {
    let files = &[(
        "wide.dfy",
        r#"method Main() {
  var z: bv200 := 1;
  print z << 150, "\n";
}
"#,
    )];
    check_files(
        "run",
        &["js", "py", "go", "cs"],
        &[],
        files,
        &[],
        "1427247692705959881058285969449495136382746624\n",
        ExitValue::Success,
    );
    check_files("run", &["java"], &[], files, &[], "0\n", ExitValue::Success);
    check_files(
        "run",
        &["rs"],
        &[],
        files,
        &[],
        "wide.dfy(2,9): Error: Unsupported Invalid Operation: <i>Type name for bv200 (Microsoft.Dafny.BitvectorType)</i>\n  |\n2 |   var z: bv200 := 1;\n  |          ^^^^^\n\n",
        ExitValue::CompileError,
    );
}

/// BUG-C-008: Dafny rejects rotations of bit-vectors in Rust.
#[test]
fn bug_c_008_rotation_is_not_supported() {
    let files = &[(
        "rot.dfy",
        r#"method Main() {
  var b: bv64 := 0xFFFF_FFFF_FFFF_FFF1;
  print b.RotateLeft(3), " ", b.RotateRight(5), "\n";
}
"#,
    )];
    check_files(
        "run",
        &["js", "py", "java", "cs"],
        &[],
        files,
        &[],
        "18446744073709551503 10376293541461622783\n",
        ExitValue::Success,
    );
    check_files(
        "run",
        &["rs"],
        &[],
        files,
        &[],
        "rot.dfy(3,8): Error: Feature not supported for this compilation target: Bitvector RotateLeft/RotateRight functions. To continue despite this issue, you can compile with the option --emit-uncompilable-code\n  |\n3 |   print b.RotateLeft(3), \" \", b.RotateRight(5), \"\\n\";\n  |         ^\n\n",
        ExitValue::CompileError,
    );
}

/// BUG-C-001: Dafny rejects the update of a multiset and the domain of all subsets in Rust.
#[test]
fn bug_c_001_operations_without_rust_support() {
    check_files(
        "run",
        &["rs"],
        &[],
        &[(
            "t.dfy",
            r#"method Main() {
  var m := multiset{1, 1};
  print |m[1 := 5]|, "\n";
}
"#,
        )],
        &[],
        "t.dfy(3,9): Error: Unsupported Invalid Operation: <i>EmitIndexCollectionUpdate for multiset<int></i>\n  |\n3 |   print |m[1 := 5]|, \"\\n\";\n  |          ^\n\n",
        ExitValue::CompileError,
    );
}

/// BUG-C-010: real numbers in Rust. The Rust code of Dafny for this program does not compile, so the
/// expected text is that of its other targets.
#[test]
fn bug_c_010_real_numbers_in_rust() {
    check(
        &["rs"],
        r#"method Main() {
  print 1.0/6.0 + 1.0/4.0, "\n";
  print 1.0/6.0 - 1.0/4.0, "\n";
}
"#,
        "(5.0 / 12.0)\n(-1.0 / 12.0)\n",
    );
}
