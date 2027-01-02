//! The return point for a terminal branch depends on whether there are
//! checks after the join, including definite assignment of result parameters.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn verify(src: &str, relaxed: bool, exit: ExitValue, diagnostics: &str) {
    let mut args = vec!["verify", "--no-cache", "--stdin"];
    if relaxed {
        args.push("--relax-definite-assignment");
    }
    let opts = parse_cli_args(args).expect("verify options");
    let mut output = Vec::new();
    assert_eq!(
        run_with_options(&opts, Some(src.to_owned()), &mut output),
        exit
    );
    assert_eq!(String::from_utf8(output).expect("diagnostics"), diagnostics);
}

#[test]
fn result_assignment_precedes_the_shared_postcondition() {
    let src = "method Choose(b:bool) returns (x:int)
  ensures x == 1
{
  if b {x := 0;} else {x := 1;}
}
";
    verify(
        src,
        false,
        ExitValue::VerificationError,
        "<stdin>(3,0): Error: a postcondition could not be proved on this return path
  |
3 | {
  | ^

<stdin>(2,12): Related location: this is the postcondition that could not be proved
  |
2 |   ensures x == 1
  |             ^^


Dafny program verifier finished with 0 verified, 1 error
",
    );
    verify(
        &src.replace("x := 0;", "return 0;"),
        false,
        ExitValue::VerificationError,
        "<stdin>(4,8): Error: a postcondition could not be proved on this return path
  |
4 |   if b {return 0;} else {x := 1;}
  |         ^^^^^^^^^

<stdin>(2,12): Related location: this is the postcondition that could not be proved
  |
2 |   ensures x == 1
  |             ^^


Dafny program verifier finished with 0 verified, 1 error
",
    );
    verify(
        src,
        true,
        ExitValue::VerificationError,
        "<stdin>(4,7): Error: a postcondition could not be proved on this return path
  |
4 |   if b {x := 0;} else {x := 1;}
  |        ^

<stdin>(2,12): Related location: this is the postcondition that could not be proved
  |
2 |   ensures x == 1
  |             ^^


Dafny program verifier finished with 0 verified, 1 error
",
    );
    verify(
        &src.replace("x := 0;", "x := 1;"),
        false,
        ExitValue::Success,
        "\nDafny program verifier finished with 1 verified, 0 errors\n",
    );
}

#[test]
fn untracked_exits_use_the_block_or_loop_token() {
    verify(
        "method Braces(b:bool)
  ensures b
{
  if b {} else {}
}
method Exit(b:bool)
  ensures b
{
  while false {}
}
",
        false,
        ExitValue::VerificationError,
        "<stdin>(4,15): Error: a postcondition could not be proved on this return path
  |
4 |   if b {} else {}
  |                ^

<stdin>(2,10): Related location: this is the postcondition that could not be proved
  |
2 |   ensures b
  |           ^

<stdin>(9,2): Error: a postcondition could not be proved on this return path
  |
9 |   while false {}
  |   ^^^^^

<stdin>(7,10): Related location: this is the postcondition that could not be proved
  |
7 |   ensures b
  |           ^


Dafny program verifier finished with 0 verified, 2 errors
",
    );
}
