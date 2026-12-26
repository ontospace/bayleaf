//! Iterators and `new`. The `.expect` files are the output of Dafny 4.11.0 for
//! `dafny verify --show-snippets:false --use-basename-for-filename`.

use std::fs;
use std::path::PathBuf;

use bayleaf_core::parse_cli_args;
use bayleaf_driver::run_with_options;

/// The lines with an error, and the summary. Resolution errors are complete; for a proof
/// obligation this is only the line, because the texts and columns have their own tests.
fn outcome(output: &str) -> Vec<String> {
    let is_resolution =
        output.contains("errors detected in") || output.contains("error detected in");
    let mut errors: Vec<String> = (output.lines())
        .filter(|line| line.contains(": Error"))
        .map(|line| match line.split_once(',') {
            Some((place, _)) if !is_resolution => place.to_owned(),
            // The column of `a.f` depends only on the token that stands for the expression.
            Some((place, rest)) if rest.contains("LHS of assignment must denote") => {
                format!("{place}: LHS of assignment must denote a mutable field")
            }
            _ => line.to_owned(),
        })
        .collect();
    errors.sort();
    let is_summary =
        |line: &&str| line.starts_with("Dafny program verifier") || line.contains("detected in");
    errors.extend(output.lines().filter(is_summary).map(str::to_owned));
    errors
}

/// Compares all fixtures whose name starts with `prefix`.
fn check(prefix: &str) {
    let folder = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/iterators");
    let mut count = 0;
    for entry in fs::read_dir(&folder).expect("read the fixture") {
        let path = entry.expect("read the fixture").path();
        let name = path
            .file_stem()
            .expect("read the fixture")
            .to_string_lossy()
            .into_owned();
        if !name.starts_with(prefix) || path.extension().is_none_or(|ext| ext != "dfy") {
            continue;
        }
        count += 1;
        let file = path.to_string_lossy().into_owned();
        let args = [
            "verify",
            "--no-cache",
            "--show-snippets:false",
            "--use-basename-for-filename",
            "--type-system-refresh=false",
            "--general-newtypes=false",
            "--general-traits=legacy",
            &file,
        ];
        let opts = parse_cli_args(args.map(str::to_owned)).expect("read the fixture");
        let mut out = Vec::new();
        run_with_options(&opts, None, &mut out);
        let actual = outcome(&String::from_utf8(out).expect("read the fixture"));
        let expected =
            outcome(&fs::read_to_string(path.with_extension("expect")).expect("read the fixture"));
        assert_eq!(actual, expected, "{name}");
    }
    assert!(count > 0, "no fixture for {prefix}");
}

#[test]
fn the_body_of_an_iterator_is_checked() {
    check("body_");
}

#[test]
fn yield_keeps_only_the_frame() {
    check("yield_");
}

#[test]
fn the_specification_of_an_iterator_is_checked() {
    check("specifications");
}

#[test]
fn the_parts_of_a_specification_are_well_formed() {
    check("well_");
}

#[test]
fn loops_with_yield_terminate() {
    check("loops");
}

#[test]
fn recursive_iterators_terminate() {
    check("recursion_");
}

#[test]
fn lemmas_and_functions_form_a_cycle() {
    check("lemma_");
}

#[test]
fn clients_know_the_specification() {
    check("c");
}

#[test]
fn attributes_and_named_clauses() {
    check("attributes_");
}

#[test]
fn iterators_have_resolution_errors() {
    check("resolution");
}

#[test]
fn default_values_are_checked_two_times() {
    check("default_");
}

#[test]
fn a_by_method_does_not_check_default_values() {
    check("by_");
}

#[test]
fn new_follows_the_rules_of_dafny() {
    check("new_");
}

#[test]
fn only_yield_parameters_can_be_assigned() {
    check("fixed_fields");
}

#[test]
fn yield_assigns_the_yield_parameters() {
    check("yield_values");
}

/// The error is at the start of the body, not at the name of the iterator.
#[test]
fn the_postcondition_error_is_at_the_body() {
    let program = "iterator G(x: int) yields (y: int)\n  ensures |ys| == 2\n{\n  yield 3;\n}\n";
    let opts = parse_cli_args(["verify", "--no-cache", "--stdin"]).expect("parse opts");
    let mut out = Vec::new();
    run_with_options(&opts, Some(program.to_owned()), &mut out);
    let output = String::from_utf8(out).expect("read the output");
    let error = "(3,0): Error: a postcondition could not be proved on this return path";
    assert!(output.contains(error), "{output}");
}
