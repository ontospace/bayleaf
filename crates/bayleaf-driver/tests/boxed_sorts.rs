//! A shared empty set can cause a Boolean comprehension to see integer boxes.
//! Before sort guards, reboxing those three integers as Booleans proved false.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn verify(source: &str) -> (ExitValue, String) {
    let opts = parse_cli_args([
        "verify",
        "--stdin",
        "--no-cache",
        "--verification-time-limit:10",
    ])
    .expect("verification options");
    let mut out = Vec::new();
    let code = run_with_options(&opts, Some(source.to_owned()), &mut out);
    (code, String::from_utf8(out).expect("diagnostics"))
}

const MIXED: &str = r"ghost predicate Truth(b:bool) { b }
lemma Mixed()
{
  var ints: set<int> := {};
  assert 0 !in ints && 1 !in ints && 2 !in ints;
  var bs := set b: bool | Truth(b);
  assert true in (bs + {});
";

#[test]
fn mixed_sorts_cannot_prove_a_false_equality_alongside_valid_obligations() {
    let source = format!("{MIXED}  assert 21 == 42;\n}}\n\n{TYPED}");
    let (code, output) = verify(&source);
    assert_eq!(code, ExitValue::VerificationError, "{output}");
    assert_eq!(
        output,
        r"<stdin>(8,2): Error: assertion could not be proved
  |
8 |   assert 21 == 42;
  |   ^^^^^^


Dafny program verifier finished with 2 verified, 1 error
"
    );
}

#[test]
fn the_boolean_filter_contains_exactly_true() {
    let (code, output) = verify(&format!("{MIXED}  assert bs == {{true}};\n}}\n"));
    assert_eq!(code, ExitValue::Success, "{output}");
    assert_eq!(
        output,
        "\nDafny program verifier finished with 1 verified, 0 errors\n"
    );
}

#[test]
fn map_keys_cannot_gain_a_filtered_boolean() {
    let (code, output) = verify(
        r"ghost predicate IsSet(b: bool) { b }
lemma BooleanKeys()
{
  var blank: set<int> := {};
  assert 13 !in blank && 42 !in blank && 7 !in blank;
  var table := map b: bool | IsSet(b) :: b;
  assert true in (table.Keys + {});
  assert false in table;
}
",
    );
    assert_eq!(code, ExitValue::VerificationError, "{output}");
    assert_eq!(
        output,
        r"<stdin>(8,2): Error: assertion could not be proved
  |
8 |   assert false in table;
  |   ^^^^^^


Dafny program verifier finished with 0 verified, 1 error
"
    );
}

const TYPED: &str = r"lemma Typed(xs: seq<int>, m: map<int,bool>, s: set<int>, a: array<int>)
  requires |xs| > 0 && 7 in m && s != {} && a.Length > 0
{
  assert xs[0] in xs;
  assert m[7] in m.Values;
  var v :| v in s;
  assert a[0] in a[..];
}
";

#[test]
fn concrete_and_quantified_slots_recover_the_typed_witness() {
    let source = format!(
        "{TYPED}
lemma Every()
{{
  assert forall s:seq<int> :: |s| > 0 ==> s[0] in s;
}}
"
    );
    let (code, output) = verify(&source);
    assert_eq!(code, ExitValue::Success, "{output}");
    assert_eq!(
        output,
        "\nDafny program verifier finished with 3 verified, 0 errors\n"
    );
}

#[test]
fn opaque_and_bitvector_witnesses_preserve_only_their_own_memberships() {
    let (code, output) = verify(
        r"type Color
lemma Domains(k: Color, cs: seq<Color>, bits: seq<bv4>, trueSet: set<bool>)
  requires |bits| > 0 && |cs| > 0 && true in trueSet
{
  assert bits[0] in bits;
  assert cs[0] in cs;
  assert k in (cs + [k]);
  assert false in trueSet;
}
",
    );
    assert_eq!(code, ExitValue::VerificationError, "{output}");
    assert_eq!(
        output,
        r"<stdin>(8,2): Error: assertion could not be proved
  |
8 |   assert false in trueSet;
  |   ^^^^^^


Dafny program verifier finished with 0 verified, 1 error
"
    );
}

#[test]
fn generic_destructors_recover_only_the_instantiated_field() {
    let (code, output) = verify(
        r"datatype Tree<T> = Leaf(value: T) | Node(l: Tree<T>, r: Tree<T>)
lemma Recover(t: Tree<int>)
  requires t.Leaf?
{
  assert t == Leaf(t.value);
}
lemma MixedTrees(t: Tree<bool>, u: Tree<int>)
  requires t.Leaf? && u.Leaf?
{
  assert t == Leaf(t.value) && u == Leaf(u.value);
  assert t.value;
}
",
    );
    assert_eq!(code, ExitValue::VerificationError, "{output}");
    assert_eq!(
        output,
        r"<stdin>(11,2): Error: assertion could not be proved
   |
11 |   assert t.value;
   |   ^^^^^^


Dafny program verifier finished with 1 verified, 1 error
"
    );
}

/// A generic call result can pass straight to another boxed slot. Unboxing
/// a result and constructing a different box loses the link to Map's body.
#[test]
fn an_erased_function_result_can_be_a_generic_constructor_argument() {
    let source = r"codatatype Chain<T> = End | Link(head: T, tail: Chain<T>)
datatype Func<T> = Mk(T)
ghost function Call<T>(f: Func<T>, x: T): T
ghost function Map<T>(f: Func<T>, xs: Chain<T>): Chain<T> {
  match xs
  case End => End
  case Link(x, tail) => Link(Call(f,x), Map(f,tail))
}
lemma Law<A>(f:Func<Chain<A>>, x:Chain<A>, xs:Chain<Chain<A>>)
  ensures Map(f, Link(x, xs)) == Link(Call(f,x), Map(f,xs))
{}
";
    let (code, output) = verify(source);
    assert_eq!(code, ExitValue::Success, "{output}");
    assert_eq!(
        output,
        "\nDafny program verifier finished with 1 verified, 0 errors\n"
    );
    let (code, output) =
        verify(&source.replace("Link(Call(f,x), Map(f,xs))", "Link(x, Map(f,xs))"));
    assert_eq!(code, ExitValue::VerificationError, "{output}");
    assert!(
        output.contains("<stdin>(11,0): Error: a postcondition could not be proved"),
        "{output}"
    );
    assert!(
        output.contains("<stdin>(10,30): Related location:"),
        "{output}"
    );
    assert!(output.ends_with("0 verified, 1 error\n"), "{output}");
}

#[test]
fn a_checked_generic_call_preserves_its_result_through_a_local() {
    let source = r"datatype Item = Item(n:int)
datatype Cell<T> = Cell(x:T)
ghost function Next<T>(x:T): T
lemma Twice(seed:Item) {
  var step := Next(seed);
  assert Cell(Next(step)) == Cell(Next(Next(seed)));
}
";
    let (code, output) = verify(source);
    assert_eq!(code, ExitValue::Success, "{output}");
    assert_eq!(
        output,
        "\nDafny program verifier finished with 1 verified, 0 errors\n"
    );
    let (code, output) = verify(&source.replace("Next(step)", "step"));
    assert_eq!(code, ExitValue::VerificationError, "{output}");
    assert!(
        output.contains("<stdin>(6,2): Error: assertion could not be proved"),
        "{output}"
    );
    let (code, output) = verify(&source.replace("(x:T): T", "(x:T): T requires false"));
    assert_eq!(code, ExitValue::VerificationError, "{output}");
    assert!(
        output.contains("<stdin>(5,18): Error: function precondition could not be proved"),
        "{output}"
    );
    assert!(
        output.contains("<stdin>(3,40): Related location:"),
        "{output}"
    );
}
