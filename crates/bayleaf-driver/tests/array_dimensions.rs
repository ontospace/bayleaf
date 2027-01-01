//! The implicit dimension in an array display has the same obligations as
//! the corresponding explicit dimension. Count the real isolated checks.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn check(source: &str, expected: ExitValue, diagnostics: &str) {
    let opts = parse_cli_args([
        "verify",
        "--stdin",
        "--no-cache",
        "--isolate-assertions",
        "--cores:1",
    ])
    .expect("verification options");
    let mut out = Vec::new();
    let code = run_with_options(&opts, Some(source.to_owned()), &mut out);
    let output = String::from_utf8(out).expect("diagnostics");
    assert_eq!(code, expected, "{output}");
    assert_eq!(output, diagnostics);
}

#[test]
fn explicit_implicit_and_empty_displays_verify_their_sizes_and_contents() {
    let source = r"method Build(x: int) {
  var a := new int[] [x, x + 1];
  var b := new int[2] [x, x + 1];
  var c := new int[] [];
  assert a.Length == 2 && b.Length == 2 && c.Length == 0;
  assert a[1] == b[1];
}
";
    check(
        source,
        ExitValue::Success,
        "\nDafny program verifier finished with 17 verified, 0 errors\n",
    );
}

#[test]
fn display_size_errors_point_to_the_dimension_and_preserve_element_checks() {
    let source = r"method Wrong() {
  var a := new int[1] [0, 1];
}
method Unknown(n: int)
  requires n >= 0
{
  var values := new int[n] [23, 42];
}
method Negative() {
  var a := new int[-1];
}
method Element() {
  var adjusted := new nat[] [0, -1];
}
method Divide(x: int) {
  var normalized := new int[] [10 / x];
}
";
    check(
        source,
        ExitValue::VerificationError,
        r"<stdin>(2,19): Error: given array size must agree with the number of expressions in the initializing display (2)
  |
2 |   var a := new int[1] [0, 1];
  |                    ^

<stdin>(7,24): Error: given array size must agree with the number of expressions in the initializing display (2)
  |
7 |   var values := new int[n] [23, 42];
  |                         ^

<stdin>(10,19): Error: array size could not be proved to be non-negative
   |
10 |   var a := new int[-1];
   |                    ^

<stdin>(13,32): Error: value does not satisfy the subset constraints of 'nat'
   |
13 |   var adjusted := new nat[] [0, -1];
   |                                 ^

<stdin>(16,34): Error: possible division by zero
   |
16 |   var normalized := new int[] [10 / x];
   |                                   ^


Dafny program verifier finished with 7 verified, 5 errors
",
    );
}
