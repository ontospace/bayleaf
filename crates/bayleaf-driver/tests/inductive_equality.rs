//! Inductive equality keeps sequence reads visible to quantified search contracts.
use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn verify(source: &str) -> (ExitValue, String) {
    let opts = parse_cli_args([
        "verify",
        "--stdin",
        "--no-cache",
        "--show-snippets:false",
        "--unicode-char:false",
        "--allow-deprecation",
        "--solver-option=O:smt.arith.solver=6",
    ])
    .expect("verify options");
    let mut out = Vec::new();
    let status = run_with_options(&opts, Some(source.to_owned()), &mut out);
    (status, String::from_utf8(out).expect("diagnostics"))
}

#[test]
fn datatype_sequence_search_checks_bound_and_length() {
    let program = "
module Search {

  datatype Option<T> = None | Null | Some(value: T)

  function Defined(xs: seq<Option<string>>, i: nat): (result: bool)
    requires (i <= |xs|)
    decreases (|xs| - i)
  {
    ((i == |xs|) || ((true && ((i > 0) ==> ((0 <= i) && (i < |xs|)))) && (((i > 0) && (xs[i] == xs[i])) || Defined(xs, (i + 1)))))
  }

  function Locate(xs: seq<Option<string>>, i: nat): (result: int)
    requires (i <= |xs|)
    requires Defined(xs, i)
    ensures ((result == -1) || ((i <= result) && (result < |xs|)))
    ensures ((result >= 0) ==> ((true && ((result > 0) ==> ((0 <= result) && (result < |xs|)))) && ((result > 0) && (xs[result] == xs[result]))))
    ensures (forall k: nat :: (((i <= k) && (k < result)) ==> !(((true && ((k > 0) ==> ((0 <= k) && (k < |xs|)))) && ((k > 0) && (xs[k] == xs[k]))))))
    ensures ((result == -1) ==> (forall k: nat :: (((i <= k) && (k < |xs|)) ==> !(((true && ((k > 0) ==> ((0 <= k) && (k < |xs|)))) && ((k > 0) && (xs[k] == xs[k])))))))
    decreases (|xs| - i)
  {
    (if (i == |xs|) then -1 else (if ((true && ((i > 0) ==> ((0 <= i) && (i < |xs|)))) && ((i > 0) && (xs[i] == xs[i]))) then i else Locate(xs, (i + 1))))
  }

  function Chosen(input: seq<Option<string>>): (result: int)
    requires (forall index: int :: ((((0 <= index) && (index < |input|)) && (0 <= index && index < |input|)) ==> !(input[index].Null?)))
    requires (|input| > 1)
    ensures (result == 1)
  {
    Locate(input, 0)
  }

}
";
    assert_eq!(
        verify(program),
        (
            ExitValue::Success,
            "\nDafny program verifier finished with 3 verified, 0 errors\n".to_owned()
        )
    );
    for wrong in [
        program.replace("result == 1", "result == 2"),
        program.replace("|input| > 1", "|input| > 0"),
    ] {
        assert_eq!(
            verify(&wrong),
            (
                ExitValue::VerificationError,
                "<stdin>(30,10): Error: a postcondition could not be proved on this return path
<stdin>(28,20): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 2 verified, 1 error
"
                .to_owned()
            )
        );
    }
}

#[test]
fn recursive_search_without_an_indexed_requirement_keeps_the_reference_diagnostic() {
    // The pinned verifier cannot establish the caller's postcondition from
    // these contracts. This checks the diagnostic, not a counterexample.
    let program = "datatype Packet = Empty | Full(x:int)
function Defined(s: seq<Packet>, i:nat): bool
  requires i <= |s|
  decreases |s| - i
{ i == |s| || (i > 0 && s[i] == s[i]) || Defined(s, i+1) }
function Locate(s: seq<Packet>, i:nat): (r:int)
  requires i <= |s|
  requires Defined(s, i)
  ensures r == -1 || i <= r < |s|
  ensures r >= 0 ==> r > 0
  ensures forall k:nat :: i <= k < (if r < 0 then |s| else r) ==> !(k > 0 && s[k] == s[k])
  decreases |s| - i
{ if i == |s| then -1 else if i > 0 && s[i] == s[i] then i else Locate(s, i+1) }
function First(s: seq<Packet>): (r:int)
  requires |s| > 1
  ensures r == 1
{ Locate(s, 0) }
";
    let separate = program.replace("  ensures forall k:nat :: i <= k < (if r < 0 then |s| else r) ==> !(k > 0 && s[k] == s[k])", "  ensures forall k:nat :: i <= k < r ==> !(k > 0 && s[k] == s[k])
  ensures r == -1 ==> forall k:nat :: i <= k < |s| ==> !(k > 0 && s[k] == s[k])");
    for (source, line) in [(program, 17), (separate.as_str(), 18)] {
        assert_eq!(
            verify(source),
            (
                ExitValue::VerificationError,
                format!("<stdin>({line},8): Error: a postcondition could not be proved on this return path
<stdin>({},12): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 2 verified, 1 error
", line - 1)
            )
        );
    }
}

#[test]
fn sequence_instances_respect_guards_labels_and_distinct_receivers() {
    let program = "method Safe(s:seq<int>, i:nat)
  requires forall k:int :: 0 <= k < |s| ==> (k % 2 == 0 ==> s[k] != 0)
  requires i < |s|
  requires i % 2 == 0
{
  assert s[i] != 0;
}
";
    let reordered = "method Safe(s:seq<int>, i:nat)
  requires i < |s|
  requires forall k:int :: 0 <= k < |s| ==> (k % 2 == 0 ==> s[k] != 0)
  requires i % 2 == 0
{
  assert s[i] != 0;
}
";
    let other = "method Unsafe(s:seq<int>, t:seq<int>, i:nat)
  requires forall k:int :: 0 <= k < |s| ==> (k % 2 == 0 ==> s[k] != 0)
  requires i < |s| && i < |t|
  requires i % 2 == 0
{
  assert t[i] != 0;
}
";
    let hidden = program.replace("requires forall", "requires L: forall");
    let shown = hidden.replace("  assert", "  reveal L;\n  assert");
    for source in [program, reordered, shown.as_str()] {
        assert_eq!(
            verify(source),
            (
                ExitValue::Success,
                "\nDafny program verifier finished with 2 verified, 0 errors\n".to_owned()
            )
        );
    }
    let unguarded = program.replace("  requires i % 2 == 0\n", "");
    for (source, line) in [(unguarded.as_str(), 5), (hidden.as_str(), 6), (other, 6)] {
        assert_eq!(
            verify(source),
            (
                ExitValue::VerificationError,
                format!(
                    "<stdin>({line},2): Error: assertion could not be proved\n\nDafny program verifier finished with 1 verified, 1 error\n"
                )
            )
        );
    }
}
