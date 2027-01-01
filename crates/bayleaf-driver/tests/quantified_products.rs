//! A product in a quantifier pattern must still match after inlining a let binding.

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

const LAST: &str = r"function Last(xs: seq<int>, n: int): int
  requires 0 < n * 2 <= |xs|
  requires forall i :: 0 <= i < n ==> xs[i * 2] >= 0
{
  var i := n - 1;
  var x := xs[i * 2];
  assert x >= 0;
  x
}
";

#[test]
fn a_quantified_product_matches_a_compound_index() {
    for source in [
        LAST.to_owned(),
        LAST.replace("  var i := n - 1;\n", "")
            .replace("xs[i * 2];", "xs[(n - 1) * 2];")
            .replace("* 2", "* 3")
            .replace("xs", "values"),
    ] {
        check(
            &source,
            ExitValue::Success,
            "\nDafny program verifier finished with 1 verified, 0 errors\n",
        );
    }
}

#[test]
fn a_quantified_lower_bound_allows_equality() {
    // n = 1 and xs = [0, 0] satisfy both preconditions.
    check(
        &LAST.replace("assert x >= 0", "assert x > 0"),
        ExitValue::VerificationError,
        "<stdin>(7,2): Error: assertion could not be proved\n\nDafny program verifier finished with 0 verified, 1 error\n",
    );
}

const STORE: &str = r"datatype Store = Store(n: int, log: seq<int>, mem: seq<int>, first: map<int,int>)
predicate Valid(s: Store) {
  0 <= s.n * 2 <= |s.log| &&
  (forall o :: o in s.first ==> 0 <= o < |s.mem|) &&
  (forall i :: 0 <= i < s.n ==> s.log[i * 2] in s.first)
}
function Last(s: Store, n: int, v: int): seq<int>
  requires Valid(s)
  requires 0 < n <= s.n
{
  var i := n - 1;
  var off := s.log[i * 2];
  var m := s.mem[off := v];
  assert off in s.first;
  m
}
";

#[test]
fn a_strided_log_entry_supplies_the_sequence_update_bound() {
    check(
        STORE,
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n",
    );
}

#[test]
fn a_shorter_quantified_range_leaves_the_last_update_unchecked() {
    // Store(1, [9, 0], [], map[]) satisfies the shorter range when n = 1.
    check(
        &STORE.replace("i < s.n ==>", "i < s.n - 1 ==>"),
        ExitValue::VerificationError,
        r"<stdin>(13,17): Error: index out of range
<stdin>(14,2): Error: assertion could not be proved

Dafny program verifier finished with 1 verified, 2 errors
",
    );
}
