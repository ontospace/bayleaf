//! Multiplicities for symbolic multiset displays.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn verify(src: &str, exit: ExitValue, expected: &str) {
    let opts = parse_cli_args(["verify", "--no-cache", "--show-snippets:false", "--stdin"])
        .expect("verify options");
    let mut out = Vec::new();
    assert_eq!(
        run_with_options(&opts, Some(src.to_owned()), &mut out),
        exit
    );
    assert_eq!(String::from_utf8(out).expect("diagnostics"), expected);
}

#[test]
fn equality_counts_each_repeated_key_even_when_symbols_alias() {
    let src = "lemma Occurrences(x:char, y:char)
  requires x != y
{
  assert multiset{x,x,y} == multiset{y,x,x};
}
";
    let good = "\nDafny program verifier finished with 1 verified, 0 errors\n";
    let bad = "<stdin>(4,2): Error: assertion could not be proved

Dafny program verifier finished with 0 verified, 1 error
";
    verify(src, ExitValue::Success, good);
    let changed = src.replace("{y,x,x}", "{y,y,x}");
    verify(&changed, ExitValue::VerificationError, bad);
    verify(&changed.replace(" != ", " == "), ExitValue::Success, good);
    verify(
        &src.replace("{y,x,x}", "{x,y,x,y}"),
        ExitValue::VerificationError,
        bad,
    );
}

#[test]
fn updates_must_preserve_the_permutation() {
    let src = "method Exchange(a:string) returns (b:string)
  requires |a| == 2
  ensures |b| == |a|
  ensures multiset{a[0],a[1]} == multiset{b[0],b[1]}
{
  b := a[0 := a[1]][1 := a[0]];
}
";
    verify(
        src,
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n",
    );
    verify(
        &src.replace("1 := a[0]", "1 := a[1]"),
        ExitValue::VerificationError,
        "<stdin>(5,0): Error: a postcondition could not be proved on this return path
<stdin>(4,30): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 1 verified, 1 error
",
    );
}

#[test]
fn nested_displays_keep_independent_keys() {
    let src = "lemma Compare<T>(a:T, b:T)
{
  assert multiset{a == b, multiset{a,b} == multiset{b,a}} == multiset{true, a == b};
}
";
    verify(
        src,
        ExitValue::Success,
        "\nDafny program verifier finished with 1 verified, 0 errors\n",
    );
    verify(
        &src.replace("multiset{b,a}", "multiset{a,a}"),
        ExitValue::VerificationError,
        "<stdin>(3,2): Error: assertion could not be proved

Dafny program verifier finished with 0 verified, 1 error
",
    );
}
