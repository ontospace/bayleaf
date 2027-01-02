//! Pinned Dafny omits an inferred hypothesis whose trigger needs an additional binder.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

#[test]
fn an_inferred_hypothesis_must_have_a_trigger_without_new_binders() {
    let source = r"function Prefix(xs: seq<int>, size: nat): int
  requires size <= |xs|
{
  if size == 0 then 0 else xs[0] + Prefix(xs[1..], size - 1)
}

lemma Missing(xs: seq<int>, k: nat)
  requires k < |xs|
  ensures Prefix(xs, k) + xs[k] == Prefix(xs, k + 1)
{}

lemma WithProof(xs: seq<int>, k: nat)
  requires k < |xs|
  ensures Prefix(xs, k) + xs[k] == Prefix(xs, k + 1)
{
  if k > 0 { WithProof(xs[1..], k - 1); }
}

lemma WithDifferentValues(xs: seq<int>, k: nat)
  requires k < |xs|
  ensures Prefix(xs, k) + xs[k] == Prefix(xs, k + 1) + 1
{}
";
    let opts = parse_cli_args(["verify", "--stdin", "--no-cache", "--show-snippets:false"])
        .expect("verification options");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, Some(source.to_owned()), &mut out);
    let output = String::from_utf8(out).expect("diagnostics");
    assert_eq!(exit, ExitValue::VerificationError, "{output}");
    assert_eq!(
        output,
        r"<stdin>(10,0): Error: a postcondition could not be proved on this return path
<stdin>(9,32): Related location: this is the postcondition that could not be proved
<stdin>(22,0): Error: a postcondition could not be proved on this return path
<stdin>(21,32): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 5 verified, 2 errors
"
    );
}
