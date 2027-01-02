//! The literal recursive definition is available to ground real calls.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

const DEFINITION: &str = r"function Raise(x: real, n: nat): real {
  if n == 0 then 1.0 else x * Raise(x, n - 1)
}
";

const LIFT: &str = r"
method Lift(x: real, n: nat) returns (v: real)
  ensures v == Raise(x, n)
{
  v := Raise(x, n);
}
";

fn check(body: &str, exit: ExitValue, diagnostics: &str) {
    let opts = parse_cli_args(["verify", "--stdin", "--no-cache"]).expect("verification options");
    let mut out = Vec::new();
    let code = run_with_options(&opts, Some(format!("{DEFINITION}{body}")), &mut out);
    let output = String::from_utf8(out).expect("diagnostics");
    assert_eq!(code, exit, "{output}");
    assert_eq!(output, diagnostics);
}

#[test]
fn real_arguments_reach_the_recursive_call_through_a_method_postcondition() {
    let body = format!(
        "{LIFT}method Sample() {{
  var result := Lift(2.0, 5);
  assert result == 32.0;
}}
"
    );
    for sample in [
        body.clone(),
        body.replace("2.0, 5", "-2.0, 5").replace("== 32", "== -32"),
    ] {
        check(
            &sample,
            ExitValue::Success,
            "\nDafny program verifier finished with 3 verified, 0 errors\n",
        );
    }
    check(
        &body.replace("32.0", "31.0"),
        ExitValue::VerificationError,
        r"<stdin>(12,2): Error: assertion could not be proved
   |
12 |   assert result == 31.0;
   |   ^^^^^^


Dafny program verifier finished with 2 verified, 1 error
",
    );
}

#[test]
fn literal_arithmetic_and_a_symbolic_product_preserve_their_values() {
    check(
        &format!(
            "{LIFT}method Sample(x: real) {{
  var result := Lift(1.0 + 1.0, 5);
  assert result == 32.0;
  assert Raise(-2.0*1.0, 5) == -32.0;
  assert Raise(1.0/2.0, 3) == 0.125;
  assert Raise(x, 1) == 1.0*x;
}}
"
        ),
        ExitValue::Success,
        "\nDafny program verifier finished with 3 verified, 0 errors\n",
    );
}

#[test]
fn integer_to_real_conversions_preserve_sign_and_value() {
    let body = "method Sample(i: int) {
  assert ((i + 1) as real) == (i as real) + 1.0;
  assert (-2 as real) == -2.0;
}
";
    check(
        body,
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n",
    );
    check(
        &body.replace("== -2.0", "== 2.0"),
        ExitValue::VerificationError,
        r"<stdin>(6,2): Error: assertion could not be proved
  |
6 |   assert (-2 as real) == 2.0;
  |   ^^^^^^


Dafny program verifier finished with 1 verified, 1 error
",
    );
}

#[test]
fn fractional_base_still_rejects_a_rounded_result() {
    check(
        "method Sample() { assert Raise(1.5, 4) == 5.0625; }\n",
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n",
    );
    check(
        "method Sample() { assert Raise(1.5, 4) == 5.0; }\n",
        ExitValue::VerificationError,
        r"<stdin>(4,39): Error: assertion could not be proved
  |
4 | method Sample() { assert Raise(1.5, 4) == 5.0; }
  |                                        ^^


Dafny program verifier finished with 1 verified, 1 error
",
    );
}
