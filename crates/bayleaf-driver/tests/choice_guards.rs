//! A valid let-such-that expression carries its chosen values into function calls.
//! Its existence check runs in the original context, before those values are used.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn check(source: &str, flags: &[&str], exit: ExitValue, expected: &str) {
    let args = ["verify", "--stdin", "--no-cache", "--show-snippets:false"];
    let opts = parse_cli_args(args.into_iter().chain(flags.iter().copied())).expect("options");
    let mut bytes = Vec::new();
    let code = run_with_options(&opts, Some(source.to_owned()), &mut bytes);
    let out = String::from_utf8(bytes).expect("diagnostics");
    assert_eq!(code, exit, "{out}");
    assert_eq!(out, expected);
}

const TOP: &str = r"lemma HasTop(s: set<int>)
  requires s != {}
  ensures exists v :: v in s && forall w :: w in s ==> w <= v
{
  var a :| a in s;
  var rest := s - {a};
  assert s == rest + {a};
  if rest == {} {
    assert forall x :: x in s ==> x <= a;
  } else {
    HasTop(rest);
    var m :| m in rest && forall w :: w in rest ==> w <= m;
    var high := if m < a then a else m;
    assert high in s;
    assert forall x :: x in s ==> x <= high;
  }
}

ghost function Top(s: set<int>): int
  requires s != {}
{
  HasTop(s);
  var v :| v in s && forall w :: w in s ==> w <= v;
  v
}

lemma Check(s: set<int>, z: int)
  requires z in s
  ensures Top(s) in s && z <= Top(s)
{}
";

#[test]
fn callers_can_use_a_choice_justified_by_a_lemma() {
    for source in [
        TOP.to_owned(),
        TOP.replace("HasTop", "ExistsLast")
            .replace("Top", "Last")
            .replace(" && z <= Last(s)", ""),
    ] {
        check(
            &source,
            &[],
            ExitValue::Success,
            "\nDafny program verifier finished with 4 verified, 0 errors\n",
        );
    }
}

#[test]
fn membership_does_not_imply_a_strict_bound() {
    // A singleton set has no larger member.
    check(
        &TOP.replace("z <= Top(s)", "z < Top(s)"),
        &[],
        ExitValue::VerificationError,
        r"<stdin>(30,0): Error: a postcondition could not be proved on this return path
<stdin>(29,27): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 3 verified, 1 error
",
    );
}

#[test]
fn an_unreachable_choice_gives_no_membership_fact() {
    check(
        r"ghost function Value(s: set<int>): int {
  if s == {} then 5 else
    var x :| x in s; x
}
lemma Correct() { assert Value({}) == 5; }
lemma Wrong() { assert Value({}) != 5; }
",
        &[],
        ExitValue::VerificationError,
        "<stdin>(6,16): Error: assertion could not be proved\n\nDafny program verifier finished with 2 verified, 1 error\n",
    );
}

const MISSING: &str =
    "cannot establish the existence of LHS values that satisfy the such-that predicate";

#[test]
fn selecting_a_map_item_does_not_prove_an_arbitrary_value_is_in_the_map() {
    let source = r"method Read(cache: map<int,int>) returns (value:int)
  requires |cache| > 0
  ensures value in cache.Values
{
  var pair :| pair in cache.Items;
  value := pair.1;
}
";
    check(
        source,
        &[],
        ExitValue::Success,
        "\nDafny program verifier finished with 1 verified, 0 errors\n",
    );
    check(
        &source.replace("pair.1;", "pair.1 + 1;"),
        &[],
        ExitValue::VerificationError,
        "<stdin>(4,0): Error: a postcondition could not be proved on this return path\n\
         <stdin>(3,16): Related location: this is the postcondition that could not be proved\n\
         \nDafny program verifier finished with 0 verified, 1 error\n",
    );
}

#[test]
fn map_items_supply_a_typed_pair_only_when_the_map_is_nonempty() {
    let source = r"method First(cache: map<int,(int,int)>) returns (key: int)
  requires |cache| > 0
  ensures key in cache
{
  var candidates := cache.Items;
  var entry :| entry in candidates;
  key := entry.0;
}
";
    check(
        source,
        &[],
        ExitValue::Success,
        "\nDafny program verifier finished with 1 verified, 0 errors\n",
    );
    check(
        &source.replace("ensures key in", "ensures key !in"),
        &[],
        ExitValue::VerificationError,
        "<stdin>(4,0): Error: a postcondition could not be proved on this return path\n\
         <stdin>(3,14): Related location: this is the postcondition that could not be proved\n\
         \nDafny program verifier finished with 0 verified, 1 error\n",
    );
    let options =
        parse_cli_args(["verify", "--stdin", "--no-cache"]).expect("verification options");
    let mut out = Vec::new();
    let empty = source.replace("|cache| > 0", "|cache| == 0");
    let exit = run_with_options(&options, Some(empty), &mut out);
    assert_eq!(exit, ExitValue::VerificationError);
    assert_eq!(
        String::from_utf8(out).expect("diagnostics"),
        format!(
            r"<stdin>(6,12): Error: {MISSING}
  |
6 |   var entry :| entry in candidates;
  |             ^^^^^^^^^^^^^^^^^^^^^^^


Dafny program verifier finished with 0 verified, 1 error
"
        ),
    );
}

const TRIGGER: &str = ". Note, no trigger was found for the such-that predicate, which may be the reason the proof failed. To give a trigger explicitly, use the {:trigger} attribute. For more information, see the section on quantifier instantiation rules in the reference manual.";

#[test]
fn multiple_witnesses_share_one_predicate() {
    check(
        r"ghost function Middle(s: set<int>): int
  requires s != {}
{
  var x, y :| x in s && y in s && x <= y;
  y
}
lemma Use(s: set<int>) requires s != {} ensures Middle(s) in s {}
",
        &[],
        ExitValue::Success,
        "\nDafny program verifier finished with 3 verified, 0 errors\n",
    );
    check(
        r"ghost function Impossible(s: set<int>): int
  requires s != {}
{
  var x, y :| x in s && y !in s && x == y;
  y
}
",
        &[],
        ExitValue::VerificationError,
        &format!(
            "<stdin>(4,2): Error: {MISSING}\n\nDafny program verifier finished with 0 verified, 1 error\n"
        ),
    );
}

#[test]
fn a_missing_witness_cannot_prove_itself_or_hide_a_sibling_failure() {
    let source = r"ghost function Impossible(n: int): int {
  var i :| n < i < n + 1; i
}
";
    check(
        &format!("{source}lemma Sibling() {{ assert false; }}\n"),
        &[],
        ExitValue::VerificationError,
        &format!(
            "<stdin>(2,2): Error: {MISSING}{TRIGGER}\n<stdin>(4,18): Error: assertion could not be proved\n\nDafny program verifier finished with 0 verified, 2 errors\n"
        ),
    );
    check(
        source,
        &["--manual-triggers"],
        ExitValue::VerificationError,
        &format!(
            "<stdin>(2,2): Error: {MISSING}\n\nDafny program verifier finished with 0 verified, 1 error\n"
        ),
    );
}

#[test]
fn the_trigger_must_cover_every_bound_variable() {
    for (src, at, note) in [
        (
            "lemma Missing(s: set<int>) {\n  var x:int, y:int :| x in s && y < y;\n}\n",
            "2,19",
            TRIGGER,
        ),
        (
            "lemma L() {\n  var i:int;\n  i :| i < 0 && i > 0;\n}\n",
            "3,4",
            TRIGGER,
        ),
        (
            "lemma Missing(s: set<int>) requires s == {} {\n  var x:int;\n  x :| x in s;\n}\n",
            "3,4",
            "",
        ),
    ] {
        check(
            src,
            &[],
            ExitValue::VerificationError,
            &format!(
                "<stdin>({at}): Error: {MISSING}{note}\n\nDafny program verifier finished with 0 verified, 1 error\n"
            ),
        );
    }
}
