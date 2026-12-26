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
    let src = r#"function Pow(b: int, n: nat): int { if n == 0 then 1 else b * Pow(b, n - 1) }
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
"#;
    check(
        &["js"],
        src,
        "170141183460469231731687303715884105727 170141183460469231731687303715884105728 -170141183460469231731687303715884105728 -170141183460469231731687303715884105729\n0 170141183460469231731687303715884105727 170141183460469231731687303715884105728 -170141183460469231731687303715884105728\n24305883351495604533098186245126300818 2 true\n-24305883351495604533098186245126300819 5 true\n-24305883351495604533098186245126300818 2 true\n24305883351495604533098186245126300819 5 true\n170141183460469231731687303715884105728 0 true\n0 7 true\n-1 170141183460469231731687303715884105721 true\n1 170141183460469231731687303715884105721 true\n1000000000000000000000000000000 3 true\n-1000000000000000000000000000001 999999999999999999999999999997 true\n-1000000000000000000000000000000 0 true\ntruetruetruefalsetruetrue\ntrue 2 true\n3000000000000000000000000000000000000000 3000000000000000000000000000000000000001\n2[1][1, 170141183460469231731687303715884105728, 3]\n170141183460469231731687303715884105825 'a'\n18446744073709551615 0 1 340282366920938463426481119284349108225 0 18437736874454810618 15 17293822569102704640\n44 255 56 28 4 8 207 200 201\n2 3\n1000000000002000000000003000000000004\nother\n[0, 170141183460469231731687303715884105728, 340282366920938463463374607431768211456] true\ntrue true\n",
    );
    check(
        &["py", "go", "java", "cs", "rs"],
        src,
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

/// BUG-C-008: bit operations. In JavaScript and Java the results of Dafny are not always the mathematical ones.
#[test]
fn bug_c_008_bit_operations_of_all_widths() {
    let src = r#"method Main() {
  var a: bv64 := 0xFFFF_FFFF_FFFF_FFFF; var b: bv64 := 5; var c: bv64 := 0x1234_5678_9ABC_DEF0; var h: bv64 := 0x8000_0000_0000_0001;
  print a ^ b, " ", b ^ a, " ", c ^ a, " ", c ^ h, " ", a ^ a, " ", c ^ b, "\n";
  print a & c, " ", a | b, " ", !c, " ", c & h, " ", c | h, " ", c << 60, " ", c >> 7, "\n";
  var d: bv53 := 0x1F_FFFF_FFFF_FFFF; var e: bv54 := 0x3F_FFFF_FFFF_FFFF; var f: bv100 := 0xF_FFFF_FFFF_FFFF_FFFF_FFFF_FFFF; var g: bv33 := 0x1_0000_0003;
  print d ^ 5, " ", e ^ 5, " ", f ^ 5, " ", g ^ 5, " ", f & 0xFF_FFFF_FFFF_FFFF_FFFF, " ", f | 1, " ", !f, " ", f << 40, " ", f >> 40, "\n";
  var z: bv200 := 1; var y: bv200 := 0x1234_5678_9ABC_DEF0_1234_5678_9ABC_DEF0;
  var n := 150; print z << n, " ", z << 31, " ", z << 32, " ", z << 63, " ", z << 64, " ", z << 100, " ", y >> 100, " ", y << 70, " ", y ^ z, " ", !y, "\n";
}
"#;
    check(
        &["js"],
        src,
        "18437736874454810618 18437736874454810618 17131692984216264975 10529415927093321457 0 1306043890238545653\n1306043890238545648 18437736874454810623 17134975606245761295 0 10529415927093321457 0 10248191152060861\n-6 9007199254740986 -9007199254740998 6 4722357475670390472703 -9007199254740993 0 1267650600228229400397191577600 1152921504606846975\n1427247692705959881058285969449495136382746624 2147483648 4294967296 9223372036854775808 18446744073709551616 1267650600228229401496703205376 19088743 28567787453493160082400239443888060554566698503171012034560 -3782615552778587515068687 1606938044258990275541937894483959335787338200465122330353935\n",
    );
    check(
        &["py", "cs"],
        src,
        "18446744073709551610 18446744073709551610 17134975606245761295 10535140504318566129 0 1311768467463790325\n1311768467463790320 18446744073709551615 17134975606245761295 0 10535140504318566129 0 10248191152060861\n9007199254740986 18014398509481978 1267650600228229401496703205370 4294967302 4722366482869645213695 1267650600228229401496703205375 0 1267650600228229400397191577600 1152921504606846975\n1427247692705959881058285969449495136382746624 2147483648 4294967296 9223372036854775808 18446744073709551616 1267650600228229401496703205376 19088743 28567787453493160082400239443888060554566698503171012034560 24197857203266734864793317670504947441 1606938044258990275541937894483959335787338200465122330353935\n",
    );
    check(
        &["java"],
        src,
        "18446744073709551610 18446744073709551610 17134975606245761295 10535140504318566129 0 1311768467463790325\n1311768467463790320 18446744073709551615 17134975606245761295 0 10535140504318566129 0 10248191152060861\n9007199254740986 18014398509481978 1267650600228229401496703205370 4294967302 4722366482869645213695 1267650600228229401496703205375 0 1267650600228229400397191577600 1152921504606846975\n0 2147483648 4294967296 9223372036854775808 18446744073709551616 1267650600228229401496703205376 19088743 28567787453493160082400239443888060554566698503171012034560 24197857203266734864793317670504947441 1606938044258990275541937894483959335787338200465122330353935\n",
    );
}

/// BUG-C-008: shift counts of wide bit-vectors.
#[test]
fn bug_c_008_shift_counts() {
    let src = r#"method Main() {
  var z: bv200 := 5; var n := 150; var w: bv64 := 3; var v: bv8 := 3; var u: bv32 := 9; var t: bv16 := 300;
  print z << n, " ", z >> 130, " ", (z << 100) >> 129, " ", (z << 100) << 200, "\n";
  print w << 40, " ", w << v, " ", v << 3, " ", v >> 1, " ", u << 31, " ", u >> 31, " ", u << 32, " ", w << 64, " ", w >> 64, " ", t << 9, " ", t >> 16, "\n";
  var x: bv300 := 1; print x << 200, " ", x << 255, " ", x << 256, " ", x << 300, " ", (x << 127) >> 128, " ", x << (200 as bv300), " ", x << (200 as bv8), " ", x << (150 as bv64), "\n";
}
"#;
    check(
        &["js", "py", "go", "cs"],
        src,
        "7136238463529799405291429847247475681913733120 0 0 0\n3298534883328 24 24 1 2147483648 0 0 0 0 22528 0\n1606938044258990275541962092341162602522202993782792835301376 57896044618658097711785492504343953926634992332820282019728792003956564819968 115792089237316195423570985008687907853269984665640564039457584007913129639936 0 0 1606938044258990275541962092341162602522202993782792835301376 1606938044258990275541962092341162602522202993782792835301376 1427247692705959881058285969449495136382746624\n",
    );
    check(
        &["java"],
        src,
        "0 425352958651173079329218259289710264320 1078397866686025591786680603480785226945485776901622899244144409968640 87960930222080\n3298534883328 24 24 1 2147483648 0 0 0 0 22528 0\n1606938044258990275541962092341162602522202993782792835301376 57896044618658097711785492504343953926634992332820282019728792003956564819968 115792089237316195423570985008687907853269984665640564039457584007913129639936 0 0 1606938044258990275541962092341162602522202993782792835301376 1606938044258990275541962092341162602522202993782792835301376 1427247692705959881058285969449495136382746624\n",
    );
}

/// BUG-C-008: rotation, conversion and arithmetic after bit operations.
#[test]
fn bug_c_008_rotation_and_conversion() {
    let src = r#"method Main() {
  var a: bv32 := 0xFFFF_0001; var b: bv40 := 0x80_0000_00F1; var c: bv7 := 0x55; var m := a & 0xF000_0000;
  print a & a, " ", a | 1, " ", !a, " ", a ^ 1, " ", m >> 4, " ", m << 2, " ", m + 1, " ", m - 1, " ", m * 3, " ", m / 7, " ", m % 7, " ", m < 5, " ", m == 0xF000_0000, " ", m as int, " ", m as bv40, " ", m as real, "\n";
  print m.RotateLeft(3), " ", m.RotateRight(3), " ", a.RotateLeft(0), " ", a.RotateLeft(32), " ", b.RotateLeft(9), " ", b.RotateRight(9), " ", c.RotateLeft(3), " ", c.RotateRight(2), "\n";
  print c & 0xF, " ", c | 2, " ", !c, " ", c ^ 0x7F, " ", c >> 3, " ", c << 3, " ", b & 0xFF, " ", !b, " ", -a, " ", 'a' as bv8, " ", 7.0 as bv8, " ", 200 as bv8, "\n";
}
"#;
    audit_support::check_with(
        &["js"],
        &[
            "--type-system-refresh=false",
            "--general-newtypes=false",
            "--general-traits=legacy",
        ],
        src,
        "-65535 -65535 65534 -65536 4278190080 3221225472 4026531841 4026531839 3489660928 -38347923 5 true false -268435456 -268435456 -268435456.0\n2147483648 -33554432 4294901761 4294901761 123648 518617300992 45 53\n5 87 42 42 10 40 241 549755813646 65535 97 7 200\n",
    );
    audit_support::check_with(
        &["py", "java", "cs"],
        &[
            "--type-system-refresh=false",
            "--general-newtypes=false",
            "--general-traits=legacy",
        ],
        src,
        "4294901761 4294901761 65534 4294901760 251658240 3221225472 4026531841 4026531839 3489660928 575218834 2 false true 4026531840 4026531840 4026531840.0\n2147483655 503316480 4294901761 4294901761 123648 518617300992 45 53\n5 87 42 42 10 40 241 549755813646 65535 97 7 200\n",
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
