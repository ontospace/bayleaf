//! Output parity of compiled programs with Dafny 4.11.0: halts, program arguments and `test`
//! (WP-34).

mod audit_support;

use audit_support::{MANAGED, check_files};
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
        "[['-', '-', 'f', 'o', 'o'], ['b']]3\n",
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
                r#"method {:test} InLib() { }
"#,
            ),
        ],
        &[],
        "Y.Ty: PASSED\nQ: qPASSED\nInLib: PASSED\nK.Ks: PASSED\n",
        ExitValue::Success,
    );
}
