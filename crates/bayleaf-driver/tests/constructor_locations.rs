//! Use the resolved constructor name when reporting a failed return path.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn verify(source: &str) -> (ExitValue, String) {
    let opts = parse_cli_args(["verify", "--stdin", "--no-cache", "--show-snippets:true"])
        .expect("verify options");
    let mut out = Vec::new();
    let status = run_with_options(&opts, Some(source.to_owned()), &mut out);
    (status, String::from_utf8(out).expect("diagnostics"))
}

#[test]
fn mixed_constructors_direct_qualified_and_let_bound() {
    let source = "datatype Parcel = Package(n: int) | Empty
function Local(): (v: Parcel)
  ensures v.Empty?
{ Package(1) }
function Qualified(): (v: Parcel)
  ensures v.Empty?
{ Parcel.Package(2) }
function Nested(): (v: Parcel)
  ensures v.Empty?
{ var k := 3; Package(k) }
function Call(): (v: Parcel)
  ensures v.Empty?
{ Local() }
";
    assert_eq!(
        verify(source),
        (
            ExitValue::VerificationError,
            "<stdin>(4,2): Error: a postcondition could not be proved on this return path
  |
4 | { Package(1) }
  |   ^^^^^^^

<stdin>(3,12): Related location: this is the postcondition that could not be proved
  |
3 |   ensures v.Empty?
  |             ^^^^^^

<stdin>(7,9): Error: a postcondition could not be proved on this return path
  |
7 | { Parcel.Package(2) }
  |          ^^^^^^^

<stdin>(6,12): Related location: this is the postcondition that could not be proved
  |
6 |   ensures v.Empty?
  |             ^^^^^^

<stdin>(10,14): Error: a postcondition could not be proved on this return path
   |
10 | { var k := 3; Package(k) }
   |               ^^^^^^^

<stdin>(9,12): Related location: this is the postcondition that could not be proved
  |
9 |   ensures v.Empty?
  |             ^^^^^^


Dafny program verifier finished with 1 verified, 3 errors
"
            .to_string()
        )
    );
    assert_eq!(
        verify(&source.replace("v.Empty?", "v.Package?")),
        (
            ExitValue::Success,
            "\nDafny program verifier finished with 4 verified, 0 errors\n".to_string()
        )
    );
}

#[test]
fn mixed_constructors_branch_selection() {
    let source = "datatype Parcel = Package(n: int) | Empty
function Branch(b: bool): (v: Parcel)
  ensures v.Empty?
{ if b then Package(1) else Parcel.Package(0) }
";
    assert_eq!(
        verify(source),
        (
            ExitValue::VerificationError,
            "<stdin>(4,35): Error: a postcondition could not be proved on this return path
  |
4 | { if b then Package(1) else Parcel.Package(0) }
  |                                    ^^^^^^^

<stdin>(3,12): Related location: this is the postcondition that could not be proved
  |
3 |   ensures v.Empty?
  |             ^^^^^^


Dafny program verifier finished with 0 verified, 1 error
"
            .to_string()
        )
    );
    assert_eq!(
        verify(&source.replace("v.Empty?", "v.Package?")),
        (
            ExitValue::Success,
            "\nDafny program verifier finished with 1 verified, 0 errors\n".to_string()
        )
    );
}
