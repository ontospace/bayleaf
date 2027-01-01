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
