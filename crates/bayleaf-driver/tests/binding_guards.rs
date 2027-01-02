//! Existential binding guards through the public verifier.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn verify(source: &str) -> (ExitValue, String) {
    verify_with(source, &[])
}

fn verify_with(source: &str, extra: &[&str]) -> (ExitValue, String) {
    let args = ["verify", "--stdin", "--no-cache", "--show-snippets:false"];
    let opts =
        parse_cli_args(args.into_iter().chain(extra.iter().copied())).expect("verify options");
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

#[test]
fn an_empty_type_argument_preserves_the_negative_edge() {
    // A generic T has no implicit witness. The caller can instantiate T
    // at the empty subset, so the lemma body must fail verification.
    let claim = "type Empty = v: int | false witness *
lemma NoChoice<T>()
  ensures exists x: T :: true
{
  if y: T :| true {} else { assert false; }
}
lemma Contradiction() {
  NoChoice<Empty>();
  assert false;
}
";
    for (source, failure, count) in [
        (
            claim.to_owned(),
            "(5,28): Error: assertion could not be proved",
            1,
        ),
        (
            claim
                .replace("x: T :: true", "x: T :: x in [x]")
                .replace("y: T :| true", "y: T :| y in [y]"),
            "(5,32): Error: assertion could not be proved",
            1,
        ),
        (
            "lemma Arbitrary<T>() ensures exists x: T :: true\n{}\n".to_owned(),
            "(2,0): Error: a postcondition could not be proved on this return path",
            0,
        ),
        (
            "lemma Choice<T, U>(witnessT: T) {
  if x: T, y: U :| true {} else { assert false; }
}
"
            .to_owned(),
            "(2,34): Error: assertion could not be proved",
            0,
        ),
        (
            "lemma FromCollection<T>(xs:seq<T>)
  requires |xs| >= 0
{
  if y: T :| true {} else { assert false; }
}
"
            .to_owned(),
            "(4,28): Error: assertion could not be proved",
            0,
        ),
    ] {
        let (status, text) = verify_with(&source, &["--allow-warnings"]);
        assert_eq!(status, ExitValue::VerificationError, "{text}");
        assert!(text.contains(&format!("<stdin>{failure}")), "{text}");
        assert!(
            text.ends_with(&format!("finished with {count} verified, 1 error\n")),
            "{text}"
        );
    }
}

#[test]
fn generic_witnesses_require_evidence() {
    let source = "lemma FromValue<T>(x: T) {
  if y: T :| true {} else { assert false; }
}
lemma FromInput<T>(xs: seq<T>)
  requires |xs| > 0
{
  if y: T :| true {} else { assert false; }
}
lemma Nonempty<T(00)>() {
  if y: T :| true {} else { assert false; }
}
lemma FromAssumption<T>()
  requires exists x: T :: true
{
  if y: T :| true {} else { assert false; }
}
";
    let (status, text) = verify_with(source, &["--allow-warnings"]);
    assert_eq!(status, ExitValue::Success, "{text}");
    assert!(
        text.ends_with("finished with 4 verified, 0 errors\n"),
        "{text}"
    );
}

#[test]
fn an_ordinary_existential_read_is_not_a_binding_declaration() {
    let source = "lemma Existential<U>(xs: seq<U>)
  requires 0 < |xs|
  ensures exists y :: multiset(xs)[y] > 0
{
  if exists x :: multiset(xs)[x] == 0 {}
}
";
    succeeds(source, 1);
    let (status, text) = verify(&source.replace("[y] > 0", "[y] > 1"));
    assert_eq!(status, ExitValue::VerificationError, "{text}");
    assert!(
        text.contains("Related location: this is the postcondition that could not be proved"),
        "{text}"
    );
    assert!(
        text.ends_with("finished with 0 verified, 1 error\n"),
        "{text}"
    );
}

#[test]
fn such_that_implication_preserves_empty_type_soundness() {
    let base = "function Count<T(==)>(a: seq<T>, s: int, t: int, x: T): int
  requires 0 <= s <= t <= |a|
{
  if s == t then 0 else Count(a, s, t - 1, x) + if a[t - 1] == x then 1 else 0
}
method PickFromExists<T(==, 00)>(a: seq<T>)
{
  ghost var b := exists c :: Count(a, 0, |a|, c) > 0;
  ghost var w :| b ==> Count(a, 0, |a|, w) > 0;
}
";
    succeeds(base, 2);
    let possibly_empty = base.replace("<T(==, 00)>", "<T(==)>");
    let (status, text) = verify(&possibly_empty);
    assert_eq!(status, ExitValue::VerificationError, "{text}");
    assert!(
        text.contains(
            "cannot establish the existence of LHS values that satisfy the such-that predicate"
        ),
        "{text}"
    );
    assert!(
        text.ends_with("finished with 1 verified, 1 error\n"),
        "{text}"
    );
}
