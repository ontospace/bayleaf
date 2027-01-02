//! Integer display domains in quantified obligations, checked by the public driver.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn verify(src: &str) -> (ExitValue, String) {
    let opts = parse_cli_args(["verify", "--no-cache", "--show-snippets:false", "--stdin"])
        .expect("verify options");
    let mut output = Vec::new();
    let exit = run_with_options(&opts, Some(src.to_owned()), &mut output);
    (exit, String::from_utf8(output).expect("diagnostics"))
}

#[test]
fn finite_domains_preserve_aliases_and_filtered_tuples() {
    let src = "method Order(v: array<real>, a: nat, b: nat, c: nat) returns (first: int, second: int)
  requires a < v.Length && b < v.Length && c < v.Length
  requires a != b && b != c && a != c
  ensures exists i, j, k | i in {a,b,c} && j in {a,b,c} && k in {a,b,c} && i != j && j != k && k != i ::
    v[i] >= v[j] >= v[k] && i == first && j == second
{
  if v[a] >= v[b] {
    if v[c] > v[a] { first, second := c, a; }
    else if v[c] > v[b] { first, second := a, c; }
    else { first, second := a, b; }
  } else if v[c] > v[b] { first, second := c, b; }
  else if v[c] > v[a] { first, second := b, c; }
  else { first, second := b, a; }
}
";
    let ok = (
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n".to_owned(),
    );
    assert_eq!(verify(src), ok);
    assert_eq!(
        verify(
            &src.replace("Order", "Ranked")
                .replace("{a,b,c}", "{c,b,a,b}")
        ),
        ok
    );
}

#[test]
fn a_failed_bound_cannot_prove_the_following_assertion() {
    let src = "lemma Defined(xs: array<int>)
  requires xs.Length == 1
{
  assert forall i | i in {0,1} :: xs[i] == 0;
}
";
    assert_eq!(
        verify(src),
        (
            ExitValue::VerificationError,
            "<stdin>(4,2): Error: assertion could not be proved
<stdin>(4,36): Error: index out of range

Dafny program verifier finished with 1 verified, 2 errors
"
            .to_owned()
        )
    );
    assert_eq!(
        verify(&src.replace("== 1", "== 2\n  requires xs[0] == 0 && xs[1] == 0")),
        (
            ExitValue::Success,
            "\nDafny program verifier finished with 2 verified, 0 errors\n".to_owned()
        )
    );
}
