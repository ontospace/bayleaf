//! A typed heap slot keeps its box in a slice. A generic constructor stores
//! its field in a box, which can have a rank without holding a datatype.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn check(source: &str, exit: ExitValue, diagnostics: &str) {
    check_with_snippets(source, exit, diagnostics, false);
}

fn check_with_snippets(source: &str, exit: ExitValue, diagnostics: &str, snippets: bool) {
    let options = parse_cli_args([
        "verify",
        "--stdin",
        "--no-cache",
        if snippets {
            "--show-snippets:true"
        } else {
            "--show-snippets:false"
        },
        "--verification-time-limit:10",
    ])
    .expect("verification options");
    let mut out = Vec::new();
    let code = run_with_options(&options, Some(source.to_owned()), &mut out);
    let output = String::from_utf8(out).expect("diagnostics");
    assert_eq!(code, exit, "{output}");
    assert_eq!(output, diagnostics);
}

fn verified(source: &str, count: u32) {
    check(
        source,
        ExitValue::Success,
        &format!("\nDafny program verifier finished with {count} verified, 0 errors\n"),
    );
}

#[test]
fn an_array_element_occurs_in_the_slice_of_the_same_heap() {
    let snapshot = r"method Snapshot(a: array<int>, i: int)
  requires 0 <= i < a.Length
  modifies a
  ensures old(a[i]) in old(a[..])
{
  a[i] := 7;
}
";
    verified(snapshot, 2);
    check(
        &snapshot.replace("old(a[..])", "a[..]"),
        ExitValue::VerificationError,
        r"<stdin>(5,0): Error: a postcondition could not be proved on this return path
<stdin>(4,20): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 1 verified, 1 error
",
    );
    verified(
        r"lemma FromValue(a: array<int>, i: int, x: int)
  requires 0 <= i < a.Length
  requires x == a[i]
  ensures x in a[..]
{}
",
        2,
    );
}

#[test]
fn a_negative_write_must_satisfy_the_element_refinement() {
    let source = r"method Store(a: array<nat>, i: nat)
  modifies a
  requires i < a.Length
  ensures a[i] == 0
{ a[i] := -0; }
";
    verified(source, 2);
    check_with_snippets(
        &source.replace("-0", "-23"),
        ExitValue::VerificationError,
        r"<stdin>(5,10): Error: value does not satisfy the subset constraints of 'nat'
  |
5 | { a[i] := -23; }
  |           ^


Dafny program verifier finished with 1 verified, 1 error
",
        true,
    );
}

#[test]
fn mixed_array_element_sorts_do_not_force_ints_into_boolean_boxes() {
    let source = r"lemma Mixed(a: array<int>, b: array<bool>)
  requires a.Length > 3 && b.Length > 0
  requires a[0] == 0 && a[1] == 1 && a[2] == 2
  ensures a[0] in a[..] && b[0] in b[..]
  ensures 21 == 42
{}
";
    check(
        source,
        ExitValue::VerificationError,
        r"<stdin>(6,0): Error: a postcondition could not be proved on this return path
<stdin>(5,13): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 1 verified, 1 error
",
    );
    verified(&source.replace("21 == 42", "a[2] == 2"), 2);
}

#[test]
fn an_inductive_value_outranks_its_own_generic_fields() {
    let source = r"datatype Chain<A> = End | Next(x: A, tail: Chain<A>)
lemma Child<A>(x: A, y: A)
  ensures x < Chain<A>.Next(x, Chain<A>.End)
{}
";
    verified(source, 1);
    check(
        &source.replace("x <", "y <"),
        ExitValue::VerificationError,
        r"<stdin>(4,0): Error: a postcondition could not be proved on this return path
<stdin>(3,12): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 0 verified, 1 error
",
    );
    let constructor = "Chain<A>.Next(x, Chain<A>.End)";
    let pair = source.replace(constructor, "(x,y)");
    verified(&pair, 1);
    verified(&pair.replace("x < (x,y)", "(x,y) > x"), 1);
    check(
        &source.replace(constructor, "y"),
        ExitValue::DafnyError,
        r"<stdin>(3,12): Error: arguments to rank comparison must be datatypes (got A and A)
1 resolution/type errors detected in <stdin>
",
    );
    check(
        &source.replace(constructor, "y").replace("x <", "x <="),
        ExitValue::DafnyError,
        r"<stdin>(3,12): Error: arguments to <= must be of a numeric type, bitvector type, ORDINAL, char, a sequence type, or a set-like type (instead got A)
1 resolution/type errors detected in <stdin>
",
    );
}

#[test]
fn recursive_members_are_smaller_than_the_containing_value() {
    let source = r"datatype Chain<A> = End | Next(x: A, tail: Chain<A>)
ghost function Items<A>(s: Chain<A>): set<A>
  ensures forall x :: x in Items(s) ==> x < s
{
  match s
  case End => {}
  case Next(x, tail) => {x} + Items(tail)
}
";
    verified(source, 1);
    check(
        &source.replace("x < s", "!(x < s)"),
        ExitValue::VerificationError,
        r"<stdin>(7,28): Error: a postcondition could not be proved on this return path
<stdin>(3,10): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 0 verified, 1 error
",
    );
    check(
        &source.replace("x < s", "x < End"),
        ExitValue::DafnyError,
        r"<stdin>(3,44): Error: the type ('Chain<?3>') of this expression is underspecified
1 resolution/type errors detected in <stdin>
",
    );
}

#[test]
fn cyclic_streams_keep_destructors_without_an_inductive_rank() {
    let source = r"codatatype Stream<T> = S(head: T, tail: Stream<T>)
datatype D = N | W(x: D)
lemma Cycle<A>(x: A, s: Stream<A>)
  requires s == S(x, s)
  ensures N < W(N)
  ensures s.head == x
{}
";
    verified(source, 1);
    check(
        &source.replace("s.head == x", "21 == 42"),
        ExitValue::VerificationError,
        r"<stdin>(7,0): Error: a postcondition could not be proved on this return path
<stdin>(6,13): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 0 verified, 1 error
",
    );
}
