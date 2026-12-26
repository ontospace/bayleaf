//! Output parity of compiled programs with Dafny 4.11.0: halts, program arguments and `test`
//! (WP-34).

// The programs in the strings are Dafny code with braces.
#![allow(clippy::literal_string_with_formatting_args)]

mod audit_support;

use audit_support::{MANAGED, check, check_files};
use bayleaf_core::ExitValue;

/// BUG-C-012, BUG-C-013, BUG-C-014, BUG-C-036, BUG-D-007: a failed `expect` halts the program
/// with its location and message, and with exit code 3.
#[test]
fn bug_c_012_013_014_036_d_007_failed_expect_halts() {
    let files = &[(
        "t.dfy",
        r#"module A.B {
  method Main() {
    print "a\n";
    expect 1 == 2, "boom";
  }
}
"#,
    )];
    check_files(
        "run",
        MANAGED,
        &[],
        files,
        &[],
        "a\n[Program halted] t.dfy(4,4): boom\n",
        ExitValue::CompileError,
    );
    check_files(
        "run",
        &["rs"],
        &[],
        files,
        &[],
        "a\n\nLeft:\n1\nRight:\n2",
        ExitValue::CompileError,
    );
}

/// BUG-D-007: the message is any expression, and it is evaluated only after a failure.
#[test]
fn bug_d_007_message_can_be_any_value() {
    check_files(
        "run",
        MANAGED,
        &[],
        &[(
            "t.dfy",
            r#"datatype E = E(n: int, s: string)
function Bad(d: int): int requires d != 0 { 10 / d }
method Main() {
  var z := 0;
  expect z == 0 || Bad(z) == 1, "not used";
  expect z == 0;
  expect z == 1, E(3, "x");
}
"#,
        )],
        &[],
        "[Program halted] t.dfy(7,2): E.E(3, \"x\")\n",
        ExitValue::CompileError,
    );
}

/// BUG-C-035, BUG-D-001: `Main` gets the program name and the arguments.
#[test]
fn bug_c_035_d_001_program_arguments() {
    let files = &[(
        "t.dfy",
        r#"method Main(args: seq<string>) { if |args| > 0 { print args[1..], |args|, "\n"; } }
"#,
    )];
    check_files(
        "run",
        &["js"],
        &[],
        files,
        &["a", "b c", "/y", "-z", "--", "--no-verify", "x.dfy"],
        "['a'],['b', ' ', 'c'],['/', 'y'],['-', 'z'],['-', '-', 'n', 'o', '-', 'v', 'e', 'r', 'i', 'f', 'y'],['x', '.', 'd', 'f', 'y']7\n",
        ExitValue::Success,
    );
    check_files(
        "run",
        &["py", "go", "java", "cs"],
        &[],
        files,
        &["a", "b c", "/y", "-z", "--", "--no-verify", "x.dfy"],
        "[['a'], ['b', ' ', 'c'], ['/', 'y'], ['-', 'z'], ['-', '-', 'n', 'o', '-', 'v', 'e', 'r', 'i', 'f', 'y'], ['x', '.', 'd', 'f', 'y']]7\n",
        ExitValue::Success,
    );
    check_files(
        "run",
        &["rs"],
        &[],
        files,
        &["a", "b c", "/y", "-z", "--", "--no-verify", "x.dfy"],
        "[a, b c, /y, -z, --no-verify, x.dfy]7\n",
        ExitValue::Success,
    );
}

/// BUG-D-001: `run` gives an unknown option to the program and prints a note.
#[test]
fn bug_d_001_unknown_option_is_an_argument() {
    check_files(
        "run",
        &["py"],
        &[],
        &[(
            "t.dfy",
            r#"method Main(args: seq<string>) { if |args| > 0 { print args[1..], |args|, "\n"; } }
"#,
        )],
        &["--foo", "b"],
        "Argument --foo is not a Dafny option so it was interpreted as an argument to the user program, even though it starts with '--'. Move this argument to after a `--` token to silence this message.\n\nDafny program verifier did not attempt verification\n[['-', '-', 'f', 'o', 'o'], ['b']]3\n",
        ExitValue::Success,
    );
}

/// BUG-C-014, BUG-D-007: the output and exit code of `dafny test`.
#[test]
fn bug_c_014_test_command_prints_results() {
    check_files(
        "test",
        MANAGED,
        &[],
        &[(
            "tests.dfy",
            r#"method {:test} A() { expect 1 == 1; print "in A\n"; }
method {:test} B() { print "in B\n"; expect 1 == 2, "boom"; }
method {:test} C() { expect false; }
"#,
        )],
        &[],
        "A: in A\nPASSED\nB: in B\nFAILED\n\ttests.dfy(2,37): boom\nC: FAILED\n\ttests.dfy(3,21): expectation violation\n[Program halted] tests.dfy(1,0): Test failures occurred: see above.\n\n",
        ExitValue::CompileError,
    );
}

/// BUG-D-007: a test that returns a failure value fails.
#[test]
fn bug_d_007_test_command_with_result_values() {
    check_files(
        "test",
        MANAGED,
        &[],
        &[(
            "fail.dfy",
            r#"datatype R = Ok(v: int) | Err(m: string) { predicate IsFailure() { Err? } function PropagateFailure(): R { this } function Extract(): int requires Ok? { v } }
method {:test} A() returns (r: R) { r := Ok(1); }
method {:test} B() returns (r: R) { r := Err("bad"); }
module M { class C { static method {:test} T() { print "t"; } } method {:test} U() { expect 1 == 2, 5; } }
"#,
        )],
        &[],
        "M.U: FAILED\n\tfail.dfy(4,85): 5\nM.C.T: tPASSED\nA: PASSED\nB: FAILED\n\tR.Err(\"bad\")\n[Program halted] fail.dfy(1,0): Test failures occurred: see above.\n\n",
        ExitValue::CompileError,
    );
}

/// BUG-C-014: all tests pass, also those of an included file.
#[test]
fn bug_c_014_test_command_success() {
    check_files(
        "test",
        MANAGED,
        &[],
        &[
            (
                "t.dfy",
                r#"// comment
include "lib.dfy"
method {:test} Q() { print "q"; }
module Y { method {:test} Ty() {} }
class K { static method {:test} Ks() {} }
"#,
            ),
            (
                "lib.dfy",
                r"method {:test} InLib() { }
",
            ),
        ],
        &[],
        "Y.Ty: PASSED\nQ: qPASSED\nInLib: PASSED\nK.Ks: PASSED\n",
        ExitValue::Success,
    );
}

/// BUG-C-035: the arguments, and strings in other values, print as in Dafny.
#[test]
fn bug_c_035_print_of_the_arguments() {
    let files = &[(
        "t.dfy",
        r#"method Show(args: seq<string>) { print args, " ", [args], " ", args + ["z"], " ", args[..1], " ", args[0 := "q"], " ", |args|, " ", args == args[..], "\n"; }
method Main(args: seq<string>) { if |args| > 2 { print args[1..], " ", args[1], " ", args[1..] + ["k"], "\n"; Show(args[1..]); var m := args[1..]; print (m, 1), " ", {m}, " ", map[1 := m], "\n"; } }
"#,
    )];
    check_files(
        "run",
        &["js"],
        &[],
        files,
        &["a", "b c"],
        "['a'],['b', ' ', 'c'] a [['a'], ['b', ' ', 'c'], ['k']]\n['a'],['b', ' ', 'c'] [['a'],['b', ' ', 'c']] [['a'], ['b', ' ', 'c'], ['z']] ['a'] ['q'],['b', ' ', 'c'] 2 true\n(['a'],['b', ' ', 'c'], 1) {['a'],['b', ' ', 'c']} map[1 := ['a'],['b', ' ', 'c']]\n",
        ExitValue::Success,
    );
    check_files(
        "run",
        &["py", "go", "java", "cs"],
        &[],
        files,
        &["a", "b c"],
        "[['a'], ['b', ' ', 'c']] a [['a'], ['b', ' ', 'c'], ['k']]\n[['a'], ['b', ' ', 'c']] [[['a'], ['b', ' ', 'c']]] [['a'], ['b', ' ', 'c'], ['z']] [['a']] [['q'], ['b', ' ', 'c']] 2 true\n([['a'], ['b', ' ', 'c']], 1) {[['a'], ['b', ' ', 'c']]} map[1 := [['a'], ['b', ' ', 'c']]]\n",
        ExitValue::Success,
    );
    check_files(
        "run",
        &["rs"],
        &[],
        files,
        &["a", "b c"],
        "[a, b c] a [a, b c, k]\n[a, b c] [[a, b c]] [a, b c, z] [a] [q, b c] 2 true\n([a, b c], 1) {[a, b c]} map[1 := [a, b c]]\n",
        ExitValue::Success,
    );
}

/// BUG-C-035: strings in other values print without quotes in Rust.
#[test]
fn bug_c_035_nested_strings() {
    check(
        &["rs"],
        r#"datatype D = D(s: string, n: int)
method Main() {
  var e: string := ""; var x := ["ab", "c", ""]; var y := ['a', 'b'];
  print x, " ", D("x", 1), " ", ('a', "b"), " ", y, " ", [y], " ", {"q"}, " ", map["k" := "v"], " ", ["a" + "b"], " ", ["abc"[1..]], " ", [e], "\n";
  print x[0], " ", x[0][0], " ", [x[0][0]], " ", seq(2, i => 'z'), " ", [seq(2, i => 'z')], "\n";
}
"#,
        "[ab, c, ] D.D(x, 1) ('a', b) ab [ab] {q} map[k := v] [ab] [bc] []\nab 'a' a zz [zz]\n",
    );
}

/// BUG-D-007: failure values of a generic datatype and of a class, and a result without IsFailure.
#[test]
fn bug_d_007_test_results_of_generic_and_class_types() {
    check_files(
        "test",
        &["js", "py", "go", "cs"],
        &[],
        &[(
            "t.dfy",
            r#"datatype Outcome<T> = Good(v: T) | Bad(m: string) { predicate IsFailure() { Bad? } function PropagateFailure(): Outcome<T> { this } function Extract(): T requires Good? { v } }
class K { const b: bool constructor(b: bool) { this.b := b; } predicate IsFailure() reads this { b } }
type Sub = o: Outcome<int> | o.Bad? witness Bad("w")
newtype N = x: int | 0 <= x { predicate IsFailure() { this == 3 } }
method {:test} G1() returns (r: Outcome<int>) { r := Good(1); }
method {:test} G2() returns (r: Outcome<string>) { r := Bad("x"); }
method {:test} G3() returns (k: K) { k := new K(true); }
method {:test} G4() returns (k: K?) { k := new K(true); }
method {:test} G5() returns (k: K?) { k := new K(false); }
method {:test} G6() returns (n: int) { n := 3; }
method {:test} G8() returns (s: Sub) { s := Bad("sub"); }
method {:test} G9() returns (n: N) { n := 3; }
"#,
        )],
        &[],
        "G1: PASSED\nG2: FAILED\n\tOutcome.Bad(\"x\")\nG3: PASSED\nG4: FAILED\n\t_module.K\nG5: PASSED\nG6: PASSED\nG8: PASSED\nG9: FAILED\n\t3\n[Program halted] t.dfy(1,0): Test failures occurred: see above.\n\n",
        ExitValue::CompileError,
    );
}
