//! End-to-end operator checks. The expected logs come from the pinned Dafny
//! verifier with basename diagnostics and warnings enabled, except for the
//! two internal errors documented in `KNOWN_BUGS.md`.

use std::path::PathBuf;

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn check(name: &str, exit: ExitValue) {
    check_mode(name, exit, false);
}

fn check_mode(name: &str, exit: ExitValue, legacy: bool) {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/unary")
        .join(format!("{name}.dfy"));
    let mut args = vec![
        "verify",
        "--allow-warnings",
        "--use-basename-for-filename",
        "--no-cache",
    ];
    let extension = if legacy {
        args.extend(["--type-system-refresh:false", "--general-newtypes:false"]);
        "legacy.expect"
    } else {
        "expect"
    };
    args.push(path.to_str().expect("fixture path"));
    let opts = parse_cli_args(args).expect("verify options");
    let mut log = Vec::new();
    let actual = run_with_options(&opts, None, &mut log);
    let out = String::from_utf8(log).expect("UTF-8 verification log");
    assert_eq!(actual, exit, "{out}");
    let expected = std::fs::read_to_string(path.with_extension(extension)).expect("oracle output");
    assert_eq!(out, expected, "{name}");
}

#[test]
fn each_unary_operator_checks_its_resolved_operand() {
    check("invalid-unary", ExitValue::DafnyError);
}

#[test]
fn literal_recovery_preserves_enclosing_assignment_diagnostics() {
    check("unary-context", ExitValue::DafnyError);
}

#[test]
fn legacy_confirms_the_result_before_defaulting_unbound_numbers() {
    check_mode("unary-context", ExitValue::DafnyError, true);
    check_mode("interleaved", ExitValue::DafnyError, true);
    check_mode("constrained", ExitValue::Success, true);
}

#[test]
fn confirmations_follow_registration_in_each_member_after_late_operand_inference() {
    check("interleaved", ExitValue::DafnyError);
    check("constrained", ExitValue::Success);
}

#[test]
fn bitvector_literals_must_fit_before_applying_the_operator() {
    check("unary-range", ExitValue::DafnyError);
}

#[test]
fn later_uses_constrain_the_bit_width_and_signed_literals_preserve_zero() {
    check("unary-safe", ExitValue::Success);
}

#[test]
fn runtime_fp_negation_checks_nan_even_when_negative_literals_need_no_guard() {
    check("unary-fp", ExitValue::VerificationError);
}

#[test]
fn removal_requires_a_finite_set_with_the_correct_key_type_even_in_dead_code() {
    check("map-subtraction", ExitValue::DafnyError);
    check("map-types", ExitValue::DafnyError);
}

#[test]
fn inferred_map_operands_fail_resolution_before_emitting_malformed_boogie() {
    check("map-open", ExitValue::DafnyError);
    check("map-late", ExitValue::DafnyError);
    check("map-initialized", ExitValue::Success);
}

#[test]
fn removal_preserves_surviving_entries_and_checks_the_operand_access_guard() {
    check("map-domains", ExitValue::VerificationError);
}

#[test]
fn removal_can_invalidate_a_predicate_on_the_whole_map() {
    check("map-subsets", ExitValue::VerificationError);
    check("newtypeguard", ExitValue::Success);
    check("newtypeunsafe", ExitValue::VerificationError);
}

#[test]
fn empty_default_witnesses_must_satisfy_their_collection_predicates() {
    check("map-witness", ExitValue::VerificationError);
}
