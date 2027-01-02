//! The same collection comparisons occur in guards, predicates and heap updates.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn check(source: &str, expected: ExitValue, diagnostics: &str) {
    let opts = parse_cli_args(["verify", "--stdin", "--no-cache", "--show-snippets:false"])
        .expect("verification options");
    let mut out = Vec::new();
    let code = run_with_options(&opts, Some(source.to_owned()), &mut out);
    let output = String::from_utf8(out).expect("diagnostics");
    assert_eq!(code, expected, "{output}");
    assert_eq!(output, diagnostics);
}

#[test]
fn moving_a_sequence_head_preserves_multiplicities() {
    let source = r"method Move(remaining: seq<int>, output: seq<int>) returns (r: seq<int>, leftover: seq<int>)
  requires remaining != []
  ensures multiset(remaining) + multiset(output) == multiset(r) + multiset(leftover)
{
  var x := remaining[0];
  assert remaining == remaining[0..1] + remaining[1..];
  r := output + [x];
  leftover := remaining[1..];
}
";
    check(
        source,
        ExitValue::Success,
        "\nDafny program verifier finished with 1 verified, 0 errors\n",
    );
    check(
        &source.replace("output + [x]", "output + [x, x]"),
        ExitValue::VerificationError,
        r"<stdin>(4,0): Error: a postcondition could not be proved on this return path
<stdin>(3,49): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 0 verified, 1 error
",
    );
}

#[test]
fn an_unrelated_field_write_preserves_the_empty_child_set() {
    let source = r"class Branch {
  var children: set<Branch>
  var marked: bool
  predicate Empty() reads this { children == {} }
  method Signal()
    requires Empty()
    modifies this
  {
    marked := true;
    assert children == {};
  }
}
";
    check(
        source,
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n",
    );
    check(
        &source.replace("marked := true;", "children := {this};"),
        ExitValue::VerificationError,
        r"<stdin>(10,4): Error: assertion could not be proved

Dafny program verifier finished with 1 verified, 1 error
",
    );
}

#[test]
fn multiset_updates_preserve_other_counts_and_adjust_cardinality() {
    check(
        r"lemma Updates(s: multiset<int>, key: int, other: int, count: nat)
  requires key != other
{
  var updated := s[key := count];
  assert updated[key] == count;
  assert updated[other] == s[other];
  assert |s[key := count]| - count == |s| - s[key];
}
lemma Removes(s: multiset<int>, key: int) {
  var updated := s[key := 0];
  assert key !in updated;
}
lemma Wrong(s: multiset<int>, key: int, count: nat) {
  assert s[key := count][key] == count + 1;
}
lemma Negative(s: multiset<int>, key: int) {
  var updated := s[key := -1];
}
",
        ExitValue::VerificationError,
        r"<stdin>(14,2): Error: assertion could not be proved
<stdin>(17,26): Error: new number of occurrences could not be proved to be non-negative

Dafny program verifier finished with 2 verified, 2 errors
",
    );
}

#[test]
fn multiset_updates_preserve_extensionality_without_assuming_equal_sizes() {
    check(
        r"lemma Counts(s: multiset<int>, k: int) {
  var doubled := s[k := s[k] + 2];
  assert |doubled| == |s| + 2;
  assert doubled[k := s[k]] == s;
}
lemma WrongCard(s: multiset<int>, k: int) {
  assert |s[k := 0]| == |s|;
}
lemma WrongValue(s: multiset<int>, k: int) {
  assert s[k := s[k] + 1] == s;
}
",
        ExitValue::VerificationError,
        r"<stdin>(7,2): Error: assertion could not be proved
<stdin>(10,2): Error: assertion could not be proved

Dafny program verifier finished with 1 verified, 2 errors
",
    );
}
