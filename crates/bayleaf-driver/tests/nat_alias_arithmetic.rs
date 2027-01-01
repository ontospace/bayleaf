use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn verify(source: &str, flags: &[&str]) -> (ExitValue, String) {
    let opts = parse_cli_args(
        ["verify", "--stdin", "--no-cache"]
            .into_iter()
            .chain(flags.iter().copied()),
    )
    .expect("verification options");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, Some(source.to_owned()), &mut out);
    (
        exit,
        String::from_utf8(out).expect("UTF-8 verification log"),
    )
}

#[test]
fn refreshed_integer_pretypes_preserve_nat_synonyms() {
    let source = include_str!("fixtures/nat_aliases/arithmetic.dfy");
    let (exit, output) = verify(source, &[]);
    let failures: Vec<_> = output
        .lines()
        .filter_map(|line| line.split_once("): Error: "))
        .map(|(location, message)| {
            (
                location.rsplit_once('(').expect("source position").1,
                message,
            )
        })
        .collect();
    let message =
        "result of operation could not be proved to satisfy subset type constraint for 'nat'";
    let locations = [
        "6,56", "7,46", "8,43", "11,46", "12,50", "13,36", "15,54", "16,59", "18,50", "19,62",
        "21,54",
    ];
    assert_eq!(exit, ExitValue::VerificationError, "{output}");
    assert_eq!(
        failures,
        locations.map(|location| (location, message)),
        "{output}"
    );
}

#[test]
fn legacy_arithmetic_uses_the_base_type_of_direct_nat_synonym_inputs() {
    let source = include_str!("fixtures/nat_aliases/legacy.dfy");
    let (exit, output) = verify(
        source,
        &["--type-system-refresh=false", "--general-newtypes=false"],
    );
    assert_eq!(exit, ExitValue::Success, "{output}");
    assert!(
        output.contains("Dafny program verifier finished with 1 verified, 0 errors"),
        "{output}"
    );
}

const LEGACY: &[&str] = &[
    "--show-snippets:false",
    "--type-system-refresh=false",
    "--general-newtypes=false",
    "--general-traits=legacy",
];

const NAT_OPERATION: &str =
    "result of operation could not be proved to satisfy subset type constraint for 'nat'";

#[test]
fn legacy_negation_checks_the_subset_and_the_asserted_comparison() {
    let original = include_str!("fixtures/unary/unary-safe.dfy");
    let strict = original.replace("-n <= 0", "-n < 0");
    let range = format!("<stdin>(13,21): Error: {NAT_OPERATION}\n");
    let comparison = "<stdin>(13,24): Error: assertion could not be proved\n";
    for (source, flags, errors, count) in [
        (original, LEGACY, range.clone(), "1 error"),
        (&strict, LEGACY, format!("{range}{comparison}"), "2 errors"),
        (
            &strict,
            &["--show-snippets:false"][..],
            comparison.to_owned(),
            "1 error",
        ),
    ] {
        let (exit, output) = verify(source, flags);
        assert_eq!(exit, ExitValue::VerificationError, "{output}");
        assert_eq!(
            output,
            format!("{errors}\nDafny program verifier finished with 0 verified, {count}\n")
        );
    }
}

#[test]
fn legacy_negation_checks_both_synthetic_zero_and_result() {
    // For Nonzero only the zero in 0 - n violates the constraint. For
    // Floor zero is admissible, but the result may be negative.
    let source = "type Nonzero = n:int | n != 0 witness 1
type Floor = x:real | x >= 0.0 witness 0.0
method Check(n:Nonzero) { assert -n != 0; }
method Ratio(t:Floor) { assert -t <= 0.0; }
";
    let (exit, output) = verify(source, LEGACY);
    assert_eq!(exit, ExitValue::VerificationError, "{output}");
    assert_eq!(
        output,
        "<stdin>(3,33): Error: result of operation could not be proved to satisfy subset type constraint for 'Nonzero'
<stdin>(4,31): Error: result of operation could not be proved to satisfy subset type constraint for 'Floor'

Dafny program verifier finished with 2 verified, 2 errors
"
    );
    let (exit, output) = verify(source, &[]);
    assert_eq!(exit, ExitValue::Success, "{output}");
    assert!(output.contains("4 verified, 0 errors"), "{output}");
}

#[test]
fn a_negated_intermediate_keeps_the_subset_of_an_inferred_element_type() {
    let source = "method Check(amounts: seq<nat>) requires |amounts| > 0 && amounts[0] == 0 {
  assert -(amounts[0] - 1) == 1;
}
";
    let (exit, output) = verify(source, LEGACY);
    assert_eq!(exit, ExitValue::VerificationError, "{output}");
    assert_eq!(
        output,
        format!(
            "<stdin>(2,22): Error: {NAT_OPERATION}\n\nDafny program verifier finished with 1 verified, 1 error\n"
        )
    );
    let valid = source.replace("== 0 {", "== 1 {").replace("== 1;", "== 0;");
    for (source, flags) in [(valid.as_str(), LEGACY), (source, &[][..])] {
        let (exit, output) = verify(source, flags);
        assert_eq!(exit, ExitValue::Success, "{output}");
        assert!(output.contains("2 verified, 0 errors"), "{output}");
    }
}

#[test]
fn declared_nat_can_be_negated_at_zero_and_arithmetic_can_widen_to_int() {
    let source = "method Zero(n:nat) requires n == 0 { assert -n == 0; }
method Values(n:nat, s:seq<int>) {
  assert -(n + 1) < 0 && -(n as int) <= 0 && -|s| <= 0;
}
";
    let (exit, output) = verify(source, LEGACY);
    assert_eq!(exit, ExitValue::Success, "{output}");
    assert!(output.contains("2 verified, 0 errors"), "{output}");
}

#[test]
fn a_quantified_conversion_does_not_supply_a_fact_to_the_next_check() {
    let source = include_str!("fixtures/nat_aliases/quantified.dfy");
    let (exit, output) = verify(source, &[]);
    assert_eq!(exit, ExitValue::VerificationError, "{output}");
    let positions: Vec<_> = output
        .lines()
        .filter_map(|line| line.split_once("): Error: "))
        .map(|(location, message)| {
            assert_eq!(
                message,
                "result of operation could not be proved to satisfy subset type constraint for 'nat'"
            );
            location.rsplit_once('(').expect("source position").1
        })
        .collect();
    assert_eq!(positions, ["4,35", "5,13"], "{output}");
}

#[test]
fn multiset_counts_do_not_inherit_the_element_synonym() {
    let source = r"type Label = nat
lemma EqualCount(b:multiset<Label>, k:Label)
  requires b[k] == 1
{
  assert k in b;
}
method BelowZero(b: multiset<Label>, k: Label)
  requires b[k] - 1 < 0
{}
method Value(s: seq<Label>)
  requires |s| > 0
  requires s[0] - 1 < 0
{}
";
    let (exit, output) = verify(source, &[]);
    assert_eq!(exit, ExitValue::VerificationError, "{output}");
    assert!(output.contains("(12,16): Error: result of operation could not be proved to satisfy subset type constraint for 'nat'"), "{output}");
    assert!(output.contains("1 verified, 1 error"), "{output}");
}
