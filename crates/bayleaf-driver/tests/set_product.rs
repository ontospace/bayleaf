//! Regression for a set image under a function and a recursive product over that image.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn verify(source: &str) -> (ExitValue, String) {
    let opts = parse_cli_args([
        "verify",
        "--stdin",
        "--no-cache",
        "--verification-time-limit:10",
    ])
    .expect("verification options");
    let mut out = Vec::new();
    let code = run_with_options(&opts, Some(source.to_owned()), &mut out);
    (code, String::from_utf8(out).expect("diagnostics"))
}

#[test]
fn equal_capture_values_and_reassociated_recursive_products() {
    let (code, output) = verify(
        r"ghost function Measure(s: set<int>): int

lemma Prefix(a: array<int>, n: int)
  requires n == a.Length
  ensures Measure(set i | 0 <= i < n :: a[i]) ==
          Measure(set j | 0 <= j < a.Length :: a[j])
{}

ghost function Fold(xs: set<int>): int {
  if xs == {} then 1 else
    var first :| first in xs;
    first * Fold(xs - {first})
}

lemma Remove(xs: set<int>, key: int)
  requires key in xs
  ensures Fold(xs - {key}) * key == Fold(xs)
{
  if xs != {} {
    var head :| head in xs && head * Fold(xs - {head}) == Fold(xs);
    if head == key {} else {
      calc {
        Fold(xs);
        head * Fold(xs - {head});
        { Remove(xs - {head}, key); }
        head * key * Fold(xs - {head} - {key});
        { assert xs - {key} - {head} == xs - {head} - {key}; }
        head * key * Fold(xs - {key} - {head});
        key * head * Fold(xs - {key} - {head});
        { Remove(xs - {key}, head); }
        key * Fold(xs - {key});
      }
    }
  }
}
",
    );
    assert_eq!(code, ExitValue::Success, "{output}");
    assert_eq!(
        output,
        "\nDafny program verifier finished with 4 verified, 0 errors\n"
    );
}

#[test]
fn different_capture_values_and_a_changed_factor_fail() {
    let (code, output) = verify(
        r"ghost function Measure(s: set<int>): int

lemma Prefix(a: array<int>, n: int)
  requires n + 1 == a.Length
  ensures Measure(set i | 0 <= i < n :: a[i]) ==
          Measure(set j | 0 <= j < a.Length :: a[j])
{}

lemma WrongFactor(x: int, y: int, z: int)
  requires x == 2 && y == 3 && z == 5
  ensures x * y * z == x * (z * x)
{}
",
    );
    assert_eq!(code, ExitValue::VerificationError, "{output}");
    assert_eq!(
        output,
        r"<stdin>(7,0): Error: a postcondition could not be proved on this return path
  |
7 | {}
  | ^

<stdin>(5,46): Related location: this is the postcondition that could not be proved
  |
5 |   ensures Measure(set i | 0 <= i < n :: a[i]) ==
  |                                               ^^

<stdin>(12,0): Error: a postcondition could not be proved on this return path
   |
12 | {}
   | ^

<stdin>(11,20): Related location: this is the postcondition that could not be proved
   |
11 |   ensures x * y * z == x * (z * x)
   |                     ^^


Dafny program verifier finished with 1 verified, 2 errors
"
    );
}
