//! Byte-for-byte output from the pinned Dafny verifier, including related locations.
use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

#[test]
fn isolated_conjuncts_keep_their_locations_even_when_one_is_true() {
    let source = "method Strict(x:nat) { assert true && -x < 0; }
method Positive() { assert true && true; }
";
    let opts = parse_cli_args([
        "verify",
        "--no-cache",
        "--stdin",
        "--isolate-assertions",
        "--show-snippets:false",
        "--type-system-refresh=false",
        "--general-newtypes=false",
        "--general-traits=legacy",
    ])
    .expect("verify options");
    let mut out = Vec::new();
    assert_eq!(
        run_with_options(&opts, Some(source.to_owned()), &mut out),
        ExitValue::VerificationError
    );
    assert_eq!(String::from_utf8(out).expect("UTF-8 output"),
        "<stdin>(1,38): Error: result of operation could not be proved to satisfy subset type constraint for 'nat'
<stdin>(1,41): Error: assertion could not be proved

Dafny program verifier finished with 4 verified, 2 errors
"
    );
}

#[test]
fn true_operands_do_not_hide_the_position_of_failed_assertions() {
    let source = "method M(x:int) { assert true ==> x < 0; }
method N(x:int) { assert x < 0 <== true; }
method P(x:int) { assert x < 0 && true; }
";
    let opts = parse_cli_args(["verify", "--no-cache", "--stdin", "--show-snippets:false"])
        .expect("verify options");
    let mut out = Vec::new();
    assert_eq!(
        run_with_options(&opts, Some(source.to_owned()), &mut out),
        ExitValue::VerificationError
    );
    assert_eq!(
        String::from_utf8(out).expect("UTF-8 output"),
        "<stdin>(1,36): Error: assertion could not be proved
<stdin>(2,27): Error: assertion could not be proved
<stdin>(3,27): Error: assertion could not be proved

Dafny program verifier finished with 0 verified, 3 errors
"
    );
}

#[test]
fn multi_diagnostic_output_matches_dafny_with_and_without_snippets() {
    for (flag, expected) in [
        (
            "--show-snippets:true",
            include_str!("fixtures/assert-diagnostics.txt"),
        ),
        (
            "--show-snippets:false",
            include_str!("fixtures/assert-diagnostics.compact.txt"),
        ),
    ] {
        let opts = parse_cli_args([
            "verify",
            "--no-cache",
            "--use-basename-for-filename",
            flag,
            "tests/fixtures/assert-diagnostics.dfy",
        ])
        .expect("valid flags");
        let mut out = Vec::new();
        assert_eq!(
            run_with_options(&opts, None, &mut out),
            ExitValue::VerificationError
        );
        assert_eq!(String::from_utf8(out).expect("UTF-8 output"), expected);
    }
}

#[test]
fn check_location_and_frame_before_rhs_definedness() {
    for (path, expected) in [
        (
            "tests/fixtures/assignment-writes.dfy",
            include_str!("fixtures/assignment-writes.txt"),
        ),
        (
            "tests/fixtures/assignment-obligations.dfy",
            include_str!("fixtures/assignment-obligations.txt"),
        ),
    ] {
        let opts = parse_cli_args([
            "verify",
            "--cores",
            "1",
            "--no-cache",
            "--use-basename-for-filename",
            "--show-snippets:false",
            path,
        ])
        .expect("valid verification options");
        let mut out = Vec::new();
        assert_eq!(
            run_with_options(&opts, None, &mut out),
            ExitValue::VerificationError
        );
        assert_eq!(String::from_utf8(out).expect("UTF-8 output"), expected);
    }
}
