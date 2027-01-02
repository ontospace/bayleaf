//! Existential binding guards through the public verifier.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn verify(source: &str) -> (ExitValue, String) {
    let opts = parse_cli_args(["verify", "--stdin", "--no-cache", "--show-snippets:false"])
        .expect("verify options");
    let mut out = Vec::new();
    let status = run_with_options(&opts, Some(source.to_owned()), &mut out);
    (status, String::from_utf8(out).expect("diagnostics"))
}

fn succeeds(source: &str, count: usize) {
    assert_eq!(
        verify(source),
        (
            ExitValue::Success,
            format!("\nDafny program verifier finished with {count} verified, 0 errors\n")
        )
    );
}

fn rejects(source: &str, diagnostic: &str) {
    assert_eq!(
        verify(source),
        (
            ExitValue::VerificationError,
            format!(
                "<stdin>{diagnostic}\n\nDafny program verifier finished with 0 verified, 1 error\n"
            )
        )
    );
}

#[test]
fn multiplicities_cover_all_paths_for_a_nonempty_sequence() {
    let partition = "lemma Partition<T>(xs: seq<T>)
  requires |xs| > 0
  ensures exists y :: multiset(xs)[y] > 0
{
  if a :| multiset(xs)[a] > 1 {
  } else if b :| multiset(xs)[b] == 1 {
  } else if c :| multiset(xs)[c] == 0 {}
}
";
    succeeds(partition, 1);
    rejects(
        &partition.replace("|xs| > 0", "|xs| >= 0"),
        "(7,38): Error: a postcondition could not be proved on this return path
<stdin>(3,10): Related location: this is the postcondition that could not be proved",
    );

    let duplicate = "lemma Repeated<U>(entries: seq<U>)
  requires |entries| > 0
  requires !(exists y :: multiset(entries)[y] == 1)
  ensures exists y :: multiset(entries)[y] > 1
{
  if a :| multiset(entries)[a] > 1 {
  } else if c :| multiset(entries)[c] == 0 {}
}
";
    succeeds(duplicate, 1);
    rejects(
        &duplicate.replace(
            "|entries| > 0\n  requires !(exists y :: multiset(entries)[y] == 1)",
            "|entries| == 1",
        ),
        "(6,43): Error: a postcondition could not be proved on this return path
<stdin>(3,10): Related location: this is the postcondition that could not be proved",
    );
}

#[test]
fn empty_subtype_excludes_only_the_true_branch() {
    let source = "type Empty = v: int | false witness *
lemma EmptyChoice() {
  if x: Empty :| x in [0] { assert false; }
  else { assert false; }
}
";
    rejects(source, "(4,9): Error: assertion could not be proved");
    succeeds(
        &source.replace("else { assert false;", "else { assert true;"),
        1,
    );
}

#[test]
fn every_tuple_is_possible_and_bindings_are_local() {
    let source = "lemma Unchanged(x: int)
  requires x == 5
{
  if x: int :| x in [0, 1] {
    assert x == 0 || x == 1;
  }
  assert x == 5;
}
lemma Tuple() {
  if lo: nat, hi: nat :| lo in [0] && hi in [0] {
    assert lo == 0 && hi == 0;
  }
}
";
    succeeds(source, 2);
    rejects(
        "lemma Tuple() {
  if lo: nat, hi: nat :| lo in [0] && hi in [1,2] {
    assert hi == 2;
  }
}
",
        "(3,4): Error: assertion could not be proved",
    );
}

#[test]
fn predicate_must_be_well_defined_for_every_typed_choice() {
    let guard = "lemma UndefinedGuard() {
  if q: int :| 5 / q == 1 {}
}
";
    rejects(guard, "(2,17): Error: possible division by zero");
    succeeds(&guard.replace("5 / q", "q != 0 && 5 / q"), 1);
}
