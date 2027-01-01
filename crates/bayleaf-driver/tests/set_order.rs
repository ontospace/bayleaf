//! Set witnesses, proper inclusion, and the fallthrough path of a postcondition.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

const MISSING_WITNESS: &str =
    "cannot establish the existence of LHS values that satisfy the such-that predicate";

fn check(source: &str, code: ExitValue, expected: &str) {
    let opts = parse_cli_args(["verify", "--stdin", "--no-cache", "--show-snippets:false"])
        .expect("verification options");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, Some(source.to_owned()), &mut out);
    let actual = String::from_utf8(out).expect("diagnostics");
    assert_eq!(exit, code, "{actual}");
    assert_eq!(actual, expected);
}

#[test]
fn a_difference_witness_needs_an_element_distinct_from_the_removed_one() {
    let source = r"method Pick(Q: set<int>, x: int) returns (y: int)
  requires x in Q && Q != {x}
  ensures y in Q && y != x
{
  y :| y in Q - {x};
}
";
    let missing = format!(
        "<stdin>(5,4): Error: {MISSING_WITNESS}\n\nDafny program verifier finished with 0 verified, 1 error\n"
    );
    check(source, ExitValue::VerificationError, &missing);
    check(
        &source.replace("Q != {x}", "Q == {x}"),
        ExitValue::VerificationError,
        &missing,
    );
    let proven = source.replace("  y :|", "  assert |Q - {x}| + 1 == |Q|;\n  y :|");
    check(
        &proven,
        ExitValue::Success,
        "\nDafny program verifier finished with 1 verified, 0 errors\n",
    );
    check(
        &proven.replace("y != x", "y == x"),
        ExitValue::VerificationError,
        "<stdin>(4,0): Error: a postcondition could not be proved on this return path\n<stdin>(3,22): Related location: this is the postcondition that could not be proved\n\nDafny program verifier finished with 0 verified, 1 error\n",
    );
}

#[test]
fn only_a_strict_subset_decreases() {
    let source = r"lemma Strict(a: set<int>, b: set<int>)
  requires a <= b && a != b
{
  assert a < b;
}
";
    check(
        source,
        ExitValue::Success,
        "\nDafny program verifier finished with 1 verified, 0 errors\n",
    );
    check(
        &source.replace("a != b", "a == b"),
        ExitValue::VerificationError,
        "<stdin>(4,2): Error: assertion could not be proved\n\nDafny program verifier finished with 0 verified, 1 error\n",
    );
}

#[test]
fn maximum_needs_the_relationship_between_the_set_and_the_remainder() {
    let source = r"lemma HasGreatest(s: set<int>)
  requires s != {}
  ensures exists v :: v in s && forall w :: w in s ==> w <= v
{
  var a :| a in s;
  var rest := s - {a};
  if rest != {} {
    HasGreatest(rest);
    var m :| m in rest && forall w :: w in rest ==> w <= m;
    var candidate := if m < a then a else m;
    assert candidate in s;
    assert forall x :: x in s ==> x <= candidate;
  }
}
";
    check(
        source,
        ExitValue::VerificationError,
        "<stdin>(7,2): Error: a postcondition could not be proved on this return path\n<stdin>(3,10): Related location: this is the postcondition that could not be proved\n<stdin>(12,4): Error: assertion could not be proved\n\nDafny program verifier finished with 0 verified, 2 errors\n",
    );
    let proof = source.replace(
        "  if rest != {} {",
        r"  assert s == rest + {a};
  if rest == {} {
    assert forall x :: x in s ==> x <= a;
  } else {",
    );
    check(
        &proof,
        ExitValue::Success,
        "\nDafny program verifier finished with 1 verified, 0 errors\n",
    );
}

#[test]
fn display_witnesses_must_satisfy_the_other_conjuncts() {
    let source = r"method Display(p: int) returns (t: int)
{
  t :| t in [p,p+1,p+2,p+3,p+4,p+5,p+6,p+7] && t == p;
}
method Distinct()
{
  var n: real :| n in [1.0, 2.0] && n != 1.0;
  assert n == 2.0;
}
";
    check(
        source,
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n",
    );
    check(
        &source.replace("t == p", "t < p"),
        ExitValue::VerificationError,
        &format!(
            "<stdin>(3,4): Error: {MISSING_WITNESS}. Note, no trigger was found for the such-that predicate, which may be the reason the proof failed. To give a trigger explicitly, use the {{:trigger}} attribute. For more information, see the section on quantifier instantiation rules in the reference manual.\n\nDafny program verifier finished with 1 verified, 1 error\n"
        ),
    );
}

#[test]
fn terminal_branches_check_the_postcondition_on_each_reachable_path() {
    let source = r"method Branch(b: bool)
  ensures b
{
  if b { assert b; }
}
";
    let at = |column| {
        format!(
            "<stdin>(4,{column}): Error: a postcondition could not be proved on this return path\n<stdin>(2,10): Related location: this is the postcondition that could not be proved\n\nDafny program verifier finished with 0 verified, 1 error\n"
        )
    };
    check(source, ExitValue::VerificationError, &at(2));
    check(
        &source.replace("ensures b", "ensures !b"),
        ExitValue::VerificationError,
        &at(7),
    );
    check(
        &source.replace("ensures b", "ensures b || !b"),
        ExitValue::Success,
        "\nDafny program verifier finished with 1 verified, 0 errors\n",
    );
}
