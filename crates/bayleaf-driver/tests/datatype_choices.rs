//! Nullary constructors in assign-such-that. Output from pinned Dafny.
//! Both the success cases and the remaining diagnostics matter here.

mod audit_support;

use audit_support::cli;
use bayleaf_core::ExitValue;

#[test]
fn constructor_choices_keep_payload_and_distinctness_obligations() {
    let source = "datatype Color = Red | Custom(n: int) | Blue
datatype Single = Only
datatype Generic<T> = Left | Middle(t: T) | Right
datatype One<T> = Leaf | Branch(t: T)
datatype Outer = OuterCase | Nested(color: Color)
method Distinct() { var a: Color, b: Color :| a != b; }
method Same() { var a: Color, b: Color :| a == b; }
method DifferentGeneric() { var a: Generic<bool>, b: Generic<bool> :| a != b; }
method NotEnough() { var a: Single, b: Single :| a != b; }
method NoSuchPair() { var a: Color, b: Color :| a == b && a != b; }
method NeedsPayload() { var a: Color :| a.Custom?; }
method NoDefault() { var a: One<int>, b: One<int> :| a != b; }
method MultipleTypes() { var a: Outer, b: Color :| a.OuterCase? && b.Blue?; }
method Contradiction() { var a: Generic<bool>, b: Generic<bool> :| a.Left? && b.Left? && a != b; }
";
    let (status, actual) = cli(
        &[
            "verify",
            "--stdin",
            "--no-cache",
            "--show-snippets:false",
            "--cores:1",
        ],
        Some(source),
    );
    let message =
        "cannot establish the existence of LHS values that satisfy the such-that predicate";
    #[allow(
        clippy::literal_string_with_formatting_args,
        reason = "the diagnostic quotes a Dafny trigger attribute"
    )]
    let note = ". Note, no trigger was found for the such-that predicate, which may be the reason the proof failed. To give a trigger explicitly, use the {:trigger} attribute. For more information, see the section on quantifier instantiation rules in the reference manual.";
    let expected = format!(
        "<stdin>(9,46): Error: {message}{note}
<stdin>(10,45): Error: {message}{note}
<stdin>(11,37): Error: {message}
<stdin>(12,50): Error: {message}{note}
<stdin>(14,64): Error: {message}

Dafny program verifier finished with 4 verified, 5 errors
"
    );
    assert_eq!(status, ExitValue::VerificationError);
    assert_eq!(actual, expected);
}
