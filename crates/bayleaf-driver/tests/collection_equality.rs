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
