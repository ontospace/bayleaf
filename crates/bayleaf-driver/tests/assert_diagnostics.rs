//! Byte-for-byte output from the pinned Dafny verifier, including related locations.
use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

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
