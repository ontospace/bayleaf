//! Heap succession in the core theory and in the verification of successive writes.

use bayleaf_boogie::{BoogieProgram, build_core_theory, format_boogie_program};
use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

#[test]
fn heap_axioms_have_the_guards_and_triggers_of_the_pinned_prelude() {
    // The normal printer displays the embedded prelude instead of these generated axioms.
    let actual = format_boogie_program(&BoogieProgram {
        decls: build_core_theory(true),
        ..BoogieProgram::default()
    });
    assert!(!actual.contains("$HeapSucc(h, h)"));
    assert!(actual.contains(
        "{ update(h, r, f, x) } ($IsGoodHeap(update(h, r, f, x)) ==> $HeapSucc(h, update(h, r, f, x)))"
    ));
    assert!(actual.contains(
        "{ $HeapSucc(a, b), $HeapSucc(b, c) } ((a != c) ==> (($HeapSucc(a, b) && $HeapSucc(b, c)) ==> $HeapSucc(a, c)))"
    ));
    assert!(actual.contains(
        "{ $HeapSucc(h, k) } ($HeapSucc(h, k) ==> (forall o: ref :: { read(k, o, alloc) } (Unbox_Bool(read(h, o, alloc)) ==> Unbox_Bool(read(k, o, alloc))))"
    ));
}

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
fn old_and_new_references_remain_allocated_across_updates() {
    let source = r"class Cell {
  var n: int
}

method Distinguish(previous: Cell)
  modifies previous
{
  var current := new Cell;
  current.n := 5;
  previous.n := 11;
  assert allocated(current) && allocated(previous);
  assert fresh(current) && !fresh(previous);
}
";
    check(
        source,
        ExitValue::Success,
        "\nDafny program verifier finished with 1 verified, 0 errors\n",
    );
    check(
        &source.replace("!fresh(previous)", "fresh(previous)"),
        ExitValue::VerificationError,
        r"<stdin>(12,27): Error: assertion could not be proved

Dafny program verifier finished with 0 verified, 1 error
",
    );
}

#[test]
fn quantified_array_bounds_and_membership_establish_the_maximum_after_a_call() {
    let source = r"method Peak(xs: array<nat>) returns (n: int)
  requires xs.Length > 0
  ensures forall j :: 0 <= j < xs.Length ==> n >= xs[j]
  ensures n in xs[..]
{
  n := xs[0];
  var i := 0;
  while i < xs.Length
    invariant 0 <= i <= xs.Length
    invariant forall j :: 0 <= j < i ==> n >= xs[j]
    invariant n in xs[..]
  {
    if n < xs[i] { n := xs[i]; }
    i := i + 1;
  }
}

method Check() {
  var xs := new nat[][1,2,3,50,5,51];
  var n := Peak(xs);
  assert n == 51;
}
";
    check(
        source,
        ExitValue::Success,
        "\nDafny program verifier finished with 3 verified, 0 errors\n",
    );
    check(
        &source
            .replace("1,2,3,50,5,51", "2,11")
            .replace("n == 51", "n == 11"),
        ExitValue::Success,
        "\nDafny program verifier finished with 3 verified, 0 errors\n",
    );
    check(
        &source.replace("n == 51", "n == 50"),
        ExitValue::VerificationError,
        r"<stdin>(21,2): Error: assertion could not be proved

Dafny program verifier finished with 2 verified, 1 error
",
    );
}
