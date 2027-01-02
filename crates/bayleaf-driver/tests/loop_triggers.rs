//! Quantified loop invariants and recursive function postconditions.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn check(source: &str, expected: ExitValue, diagnostics: &str) {
    let opts = parse_cli_args([
        "verify",
        "--stdin",
        "--no-cache",
        "--verification-time-limit:20",
    ])
    .expect("verification options");
    let mut out = Vec::new();
    let code = run_with_options(&opts, Some(source.to_owned()), &mut out);
    let output = String::from_utf8(out).expect("diagnostics");
    assert_eq!(code, expected, "{output}");
    assert_eq!(output, diagnostics);
}

const PREFIX: &str = r"method Ripple(x: array<bool>, y: array<bool>, start: int)
  requires 0 <= start <= x.Length == y.Length
{
  var out := new bool[x.Length];
  var pos := start;
  var carry := false;
  while pos < out.Length
    invariant start <= pos <= out.Length
    invariant carry == (pos > start && ((x[pos-1] || y[pos-1]) && !(out[pos-1] && (x[pos-1] != y[pos-1]))))
    invariant forall k :: start <= k < pos ==>
      out[k] == ((x[k] != y[k]) != (k > start && ((x[k-1] || y[k-1]) && !(out[k-1] && (x[k-1] != y[k-1])))))
  {
    out[pos] := (x[pos] != y[pos]) != carry;
    carry := (x[pos] || y[pos]) && !(out[pos] && (x[pos] != y[pos]));
    pos := pos + 1;
  }
}
";

#[test]
fn a_guarded_predecessor_covers_the_whole_prefix() {
    check(
        PREFIX,
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n",
    );
}

#[test]
fn changing_the_bit_written_still_fails_maintenance() {
    check(
        &PREFIX.replace("!= carry;", "== carry;"),
        ExitValue::VerificationError,
        r"<stdin>(10,14): Error: this invariant could not be proved to be maintained by the loop
 Related message: loop invariant violation
   |
10 |     invariant forall k :: start <= k < pos ==>
   |               ^^^^^^


Dafny program verifier finished with 1 verified, 1 error
",
    );
}

#[test]
fn invariant_messages_belong_to_entry_and_maintenance_only() {
    check(
        r#"method Entry() {
  var i := 0;
  while i < 2
    invariant i > 0
  { i := i + 1; }
}
method Maintain() {
  var k := 0;
  while k < 2
    invariant k == 0
  { k := k + 1; }
}
method Custom() {
  var k := 0;
  while k < 2
    invariant {:error "violated"} k == 0
  { k := k + 1; }
}
method Separate(a: array<int>) {
  assert forall j :: 0 <= j < a.Length ==> a[j] < 0;
}
"#,
        ExitValue::VerificationError,
        r#"<stdin>(4,16): Error: this loop invariant could not be proved on entry
 Related message: loop invariant violation
  |
4 |     invariant i > 0
  |                 ^

<stdin>(10,16): Error: this invariant could not be proved to be maintained by the loop
 Related message: loop invariant violation
   |
10 |     invariant k == 0
   |                 ^^

<stdin>(16,36): Error: this invariant could not be proved to be maintained by the loop
 Related message: violated
   |
16 |     invariant {:error "violated"} k == 0
   |                                     ^^

<stdin>(20,2): Error: assertion could not be proved
   |
20 |   assert forall j :: 0 <= j < a.Length ==> a[j] < 0;
   |   ^^^^^^


Dafny program verifier finished with 0 verified, 4 errors
"#,
    );
}

#[test]
fn related_locations_show_the_quantifier_keyword() {
    check(
        r"method Bad(a: array<int>)
  ensures forall i :: 0 <= i < a.Length ==> a[i] == 0
  ensures exists j :: 0 <= j < a.Length && a[j] == 1
{}
",
        ExitValue::VerificationError,
        r"<stdin>(4,0): Error: a postcondition could not be proved on this return path
  |
4 | {}
  | ^

<stdin>(2,10): Related location: this is the postcondition that could not be proved
  |
2 |   ensures forall i :: 0 <= i < a.Length ==> a[i] == 0
  |           ^^^^^^

<stdin>(4,0): Error: a postcondition could not be proved on this return path
  |
4 | {}
  | ^

<stdin>(3,10): Related location: this is the postcondition that could not be proved
  |
3 |   ensures exists j :: 0 <= j < a.Length && a[j] == 1
  |           ^^^^^^


Dafny program verifier finished with 1 verified, 2 errors
",
    );
}

const PACK: &str = r"function Pack(a: array<bool>, n: nat): bv4
  requires a.Length == 4
  requires n < a.Length
  reads a
  decreases n
  ensures forall k :: 0 <= k < n ==>
    (Pack(a, k) >> k) & 1 == (if a[k] then 1 else 0)
{
  var bit: bv4 := if a[n] then 1 else 0;
  if n == 0 then bit else (bit << n) + Pack(a, n - 1)
}

method Read(a: array<bool>, k: nat)
  requires a.Length == 4 && k < 3
  ensures (Pack(a, k) >> k) & 1 == (if a[k] then 1 else 0)
{
  var packed := Pack(a, 3);
}
";

fn lowered(source: &str) -> String {
    use bayleaf_boogie::{format_boogie_program, translate_to_boogie};
    use bayleaf_core::{DafnyOptions, SourceMap};
    use bayleaf_resolve::resolve_units;
    use bayleaf_rewrite::rewrite_program;
    use bayleaf_syntax::load_program_with_includes;

    let opts = DafnyOptions::default();
    let mut sources = SourceMap::new();
    let loaded = load_program_with_includes(&mut sources, &[], Some(source.to_owned()), &opts);
    assert!(loaded.diagnostics.is_empty(), "{:?}", loaded.diagnostics);
    let resolved = resolve_units(&loaded.units, &opts).expect("resolve");
    let rewritten = rewrite_program(&resolved, &opts);
    format_boogie_program(&translate_to_boogie(&rewritten, &opts))
}

#[test]
fn product_index_and_plain_index_both_instantiate_the_loop_invariant() {
    let source = r"method Interleave(s: seq<int>, x: int) returns (v: seq<int>)
  ensures |v| == 2 * |s|
  ensures forall i :: 0 <= i < |s| ==> v[2*i] == x && v[2*i + 1] == s[i]
{
  v := [];
  for i := 0 to |s|
    invariant 0 <= i <= |s|
    invariant |v| == 2 * i
    invariant forall j :: 0 <= j < i ==> v[2*j] == x && v[2*j + 1] == s[j]
  {
    v := v + [x, s[i]];
  }
}
";
    let program = lowered(source);
    let pattern = program
        .lines()
        .find(|line| line.contains("maintained by the loop") && line.contains("forall "))
        .and_then(|line| line.split_once(" } ("))
        .expect("quantified maintenance check")
        .0;
    assert_eq!(pattern.matches("{ Seq#Index(").count(), 2, "{pattern}");
    assert!(pattern.contains(", Mul("), "{pattern}");
    check(
        source,
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n",
    );
    check(
        &source.replace("[x, s[i]]", "[x, x]"),
        ExitValue::VerificationError,
        r"<stdin>(9,14): Error: this invariant could not be proved to be maintained by the loop
 Related message: loop invariant violation
  |
9 |     invariant forall j :: 0 <= j < i ==> v[2*j] == x && v[2*j + 1] == s[j]
  |               ^^^^^^


Dafny program verifier finished with 1 verified, 1 error
",
    );
}

#[test]
fn lifted_array_reads_keep_every_distinct_trigger_pair() {
    let program = lowered(PREFIX);
    let entry = program
        .lines()
        .find(|line| {
            line.contains("invariant could not be proved on entry") && line.contains("forall ")
        })
        .expect("quantified entry obligation");
    // Three current reads and three previous reads form nine distinct pairs.
    assert_eq!(entry.matches("{ read(").count(), 9, "{entry}");
    assert_eq!(entry.matches(", read(").count(), 9, "{entry}");
}

#[test]
fn each_read_of_one_of_three_indices_can_supply_the_trigger() {
    let source = r"method Reads(a: array<int>, b: array<int>, c: array<int>)
  requires 0 < a.Length && 0 < b.Length && 1 < c.Length
  requires c[0] == 7
  requires forall k, i, j ::
    0 <= k < 1 && 1 <= i < c.Length && 0 <= j < b.Length && i - j == 1 ==>
    c[i] == b[j] && c[k] == a[k]
{
  assert c[1] == b[0];
}
";
    let bpl = lowered(source);
    let precondition = bpl
        .lines()
        .find(|line| line.contains("assume (forall ") && line.contains(":: { read("))
        .expect("quantified array precondition");
    assert_eq!(precondition.matches("{ read(").count(), 2, "{precondition}");
    assert_eq!(precondition.matches(", read(").count(), 4, "{precondition}");
    let success = "\nDafny program verifier finished with 2 verified, 0 errors\n";
    check(source, ExitValue::Success, success);
    check(&source.replace("c[0]", "a[0]"), ExitValue::Success, success);
    let error = r"<stdin>(8,2): Error: assertion could not be proved
  |
8 |   assert c[1] == b[0];
  |   ^^^^^^


Dafny program verifier finished with 1 verified, 1 error
";
    check(
        &source.replace("k < 1", "k < 0"),
        ExitValue::VerificationError,
        error,
    );
    check(
        &source.replace("c[1] == ", "c[1] != "),
        ExitValue::VerificationError,
        &error.replace("==", "!="),
    );
}

#[test]
fn a_shift_by_the_width_fits_but_loses_the_low_bit() {
    let source = r"lemma Shift(n: nat)
  requires n < 10
  ensures ((1 as bv10) << n) >> n == 1
{}
";
    let bpl = lowered(source);
    // Both shifts use the checked four-bit amount, zero extended to ten bits.
    assert!(
        bpl.matches("bv_zero_extend(6, int2bv4(").count() >= 2,
        "{bpl}"
    );
    check(
        source,
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n",
    );
    check(
        &source.replace("n < 10", "n <= 10"),
        ExitValue::VerificationError,
        r"<stdin>(4,0): Error: a postcondition could not be proved on this return path
  |
4 | {}
  | ^

<stdin>(3,34): Related location: this is the postcondition that could not be proved
  |
3 |   ensures ((1 as bv10) << n) >> n == 1
  |                                   ^^


Dafny program verifier finished with 1 verified, 1 error
",
    );
}

#[test]
fn recursive_array_reader_uses_distinct_body_and_assertion_fuel() {
    let bpl = lowered(PACK);
    // A literal index alone cannot fix the contents of a mutable array.
    let definitions = bpl
        .lines()
        .filter(|line| line.starts_with("hideable axiom") && line.contains(".Pack("));
    assert_eq!(definitions.count(), 1);
    assert!(
        bpl.lines()
            .any(|line| line.contains(" := ") && line.contains(".Pack($LS($LZ),"))
    );
    assert!(
        bpl.lines()
            .any(|line| line.trim_start().starts_with("assert ")
                && line.contains("forall ")
                && line.contains(".Pack($LS($LS($LZ)),"))
    );
    check(
        PACK,
        ExitValue::Success,
        "\nDafny program verifier finished with 3 verified, 0 errors\n",
    );
}

#[test]
fn recursive_postcondition_prefers_an_independent_trigger_and_respects_explicit_ones() {
    fn consequence(bpl: &str) -> &str {
        bpl.lines()
            .find(|line| {
                line.starts_with("axiom ")
                    && line.contains(".Pack#canCall(")
                    && line.contains("bvand(")
            })
            .expect("consequence")
    }
    let only_self = lowered(&PACK.replace("(if a[k] then 1 else 0)", "1"));
    assert!(
        consequence(&only_self)
            .matches("{ _module.__default.Pack(")
            .count()
            > 1
    );
    let auto = lowered(PACK);
    let manual = lowered(&PACK.replace("forall k ::", "forall k {:trigger Pack(a,k)} ::"));
    // The outer axiom still needs Pack. Only the inferred inner pattern
    // should rely on the array read instead of requesting another expansion.
    assert_eq!(
        consequence(&auto)
            .matches("{ _module.__default.Pack(")
            .count(),
        1
    );
    assert!(consequence(&auto).contains("{ read("));
    assert!(
        consequence(&manual)
            .matches("{ _module.__default.Pack(")
            .count()
            > 1
    );
    assert!(!consequence(&manual).contains("{ read("));
}

#[test]
fn wrong_bit_position_fails_the_recursive_contract() {
    check(
        &PACK.replace("bit << n", "bit << 0"),
        ExitValue::VerificationError,
        r"<stdin>(10,37): Error: a postcondition could not be proved on this return path
   |
10 |   if n == 0 then bit else (bit << 0) + Pack(a, n - 1)
   |                                      ^

<stdin>(6,10): Related location: this is the postcondition that could not be proved
  |
6 |   ensures forall k :: 0 <= k < n ==>
  |           ^^^^^^


Dafny program verifier finished with 2 verified, 1 error
",
    );
}

#[test]
fn a_recursive_contract_does_not_prove_the_opposite_bit() {
    check(
        &PACK.replace(
            "ensures (Pack(a, k) >> k) & 1 ==",
            "ensures (Pack(a, k) >> k) & 1 !=",
        ),
        ExitValue::VerificationError,
        r"<stdin>(16,0): Error: a postcondition could not be proved on this return path
   |
16 | {
   | ^

<stdin>(15,32): Related location: this is the postcondition that could not be proved
   |
15 |   ensures (Pack(a, k) >> k) & 1 != (if a[k] then 1 else 0)
   |                                 ^^


Dafny program verifier finished with 2 verified, 1 error
",
    );
}

// Retain the local declarations in this reduced solver regression. The
// pinned verifier's instantiations are sensitive to declaration order.
#[test]
fn lifted_postcondition_uses_the_checked_witness() {
    let solo = r"method SumDigits(x: array<bool>, y: array<bool>) returns (bits: seq<bool>)
  requires x.Length == 10 && y.Length == 10
  ensures |bits| == 10
  ensures forall k :: 0 <= k && k < |bits| ==> bits[k] == ((x[k] != y[k]) != (k > 0 && ((x[k-1] || y[k-1]) && !(bits[k-1] && (x[k-1] != y[k-1])))))
{
  var saved := false;
  var carry := false;
  var out := new bool[10];
  var pos := 0;
  while pos < out.Length
    invariant 0 <= pos <= out.Length
    invariant carry == (pos > 0 && ((x[pos-1] || y[pos-1]) && !(out[pos-1] && (x[pos-1] != y[pos-1]))))
    invariant forall j :: 0 <= j < pos ==> out[j] == ((x[j] != y[j]) != (j > 0 && ((x[j-1] || y[j-1]) && !(out[j-1] && (x[j-1] != y[j-1])))))
  {
    out[pos] := (x[pos] != y[pos]) != carry;
    carry := (x[pos] || y[pos]) && !(out[pos] && (x[pos] != y[pos]));
    pos := pos + 1;
  }
  bits := out[..];
}
";
    let shared = solo.replace("\n{\n", "\n  ensures bits == bits\n{\n");
    let unproved = r"<stdin>(6,0): Error: a postcondition could not be proved on this return path
  |
6 | {
  | ^

<stdin>(4,10): Related location: this is the postcondition that could not be proved
  |
4 |   ensures forall k :: 0 <= k && k < |bits| ==> bits[k] == ((x[k] != y[k]) != (k > 0 && ((x[k-1] || y[k-1]) && !(bits[k-1] && (x[k-1] != y[k-1])))))
  |           ^^^^^^


Dafny program verifier finished with 1 verified, 1 error
";

    check(
        solo,
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n",
    );
    // `out` is freshly allocated (`new bool[10]`), so `Seq#FromArray`'s
    // `alloc`-update invariance axiom now closes this previously incomplete proof.
    check(
        &shared,
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n",
    );
    // Changing the low bit claim is wrong even without the second post.
    let wrong = |text: &str| text.replace("bits[k] ==", "bits[k] !=");
    check(
        &wrong(&shared),
        ExitValue::VerificationError,
        &wrong(unproved),
    );
    check(
        &wrong(solo),
        ExitValue::VerificationError,
        &wrong(unproved)
            .replace("(6,0)", "(5,0)")
            .replace("6 | {", "5 | {"),
    );
}

#[test]
fn a_lifted_fact_from_another_branch_cannot_supply_a_premise() {
    let source = r"method Branch(a: array<int>, b: bool)
  requires a.Length == 1
{
  if b && a[0] == 0 {
    assert forall i, j {:trigger a[i], a[j]} :: j == i - 1 ==> 0 <= i < 1 ==> a[i] == 0;
  }
  assert forall i, j {:trigger a[i], a[j]} :: j == i - 1 ==> 0 <= i < 1 ==> a[i] == a[i];
  assert a[0] == 0;
}
";
    check(
        source,
        ExitValue::VerificationError,
        r"<stdin>(8,2): Error: assertion could not be proved
  |
8 |   assert a[0] == 0;
  |   ^^^^^^


Dafny program verifier finished with 1 verified, 1 error
",
    );
    check(
        &source.replace("a.Length == 1", "a.Length == 1 && a[0] == 0"),
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n",
    );
}

#[test]
fn many_independent_alternative_reads_keep_a_complete_cover() {
    // Two reads per index produce 65,536 minimal covers and over a million
    // terms. Both warning analysis and lowering must avoid expanding them.
    let indices: Vec<_> = (0..16).map(|k| format!("i{k}")).collect();
    let range = indices
        .iter()
        .map(|i| format!("0 <= {i} < a.Length"))
        .collect::<Vec<_>>()
        .join(" && ");
    let sum = indices
        .iter()
        .map(|i| format!("a[{i}] + b[{i}]"))
        .collect::<Vec<_>>()
        .join(" + ");
    let source = format!(
        "method Check(a: array<int>, b: array<int>)\n  requires a.Length == b.Length\n  requires forall {} :: {range} ==> {sum} >= 0\n{{}}\n",
        indices.join(", ")
    );
    let bpl = lowered(&source);
    let precondition = bpl
        .lines()
        .find(|line| line.contains("assume (forall ") && line.contains(":: { read("))
        .expect("array precondition");
    assert_eq!(precondition.matches("{ read(").count(), 1, "{precondition}");
    let (vars, rest) = precondition.split_once(" :: { ").expect("binders");
    let (trigger, _) = rest.split_once(" }").expect("trigger");
    let (_, binders) = vars.split_once("forall ").expect("quantified indices");
    assert_eq!(binders.split(", ").count(), indices.len());
    for binder in binders.split(", ") {
        let (name, _) = binder.split_once(':').expect("type");
        assert!(
            trigger.contains(&format!("IndexField({name})")),
            "{trigger}"
        );
    }
}

/// The result captured for the postcondition must also replace the exact
/// recursive call in each pattern. Otherwise the fact that LowerThan may
/// unfold refers to a different term from its use in the asserted body.
#[test]
fn a_quantified_trigger_uses_the_same_recursive_result_as_its_body() {
    let source = "codatatype Stream<T> = Nil | Cons(head: T, tail: Stream)
datatype Tree = Node(children: Stream<Tree>)
greatest predicate LowerThan(s: Stream<Tree>, n: nat)
{
  match s
  case Nil => true
  case Cons(t, tail) =>
    1 <= n && LowerThan(t.children, n-1) && LowerThan(tail, n)
}
ghost function SkinnyFiniteTree(n: nat): Tree
  ensures forall k: nat :: LowerThan(SkinnyFiniteTree(n).children, k) <==> n <= k
{
  if n == 0 then Node(Nil) else Node(Cons(SkinnyFiniteTree(n-1), Nil))
}
";
    let opts = parse_cli_args([
        "verify",
        "--stdin",
        "--no-cache",
        "--allow-axioms",
        "--cores:1",
        "--type-system-refresh:false",
        "--general-newtypes:false",
        "--general-traits:datatype",
        "--show-snippets:false",
    ])
    .expect("tree verification options");
    let verify = |source: String, exit: ExitValue, expected: &str| {
        let mut out = Vec::new();
        let code = run_with_options(&opts, Some(source), &mut out);
        let out = String::from_utf8(out).expect("tree diagnostics");
        assert_eq!(code, exit, "{out}");
        assert_eq!(out, expected);
    };
    verify(
        source.to_owned(),
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n",
    );
    verify(
        source.replace("n <= k", "n < k"),
        ExitValue::VerificationError,
        "<stdin>(13,17): Error: a postcondition could not be proved on this return path
<stdin>(11,10): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 1 verified, 1 error
",
    );
}

#[test]
fn complete_direct_read_cover_precedes_an_inferred_offset() {
    fn patterns(bpl: &str) -> &str {
        bpl.lines()
            .find(|line| {
                line.contains("assert {:msg \"a postcondition")
                    && line.contains("forall ")
                    && line.contains("Seq#Index")
            })
            .and_then(|line| line.split_once(" :: { "))
            .and_then(|(_, group)| group.rsplit_once(" } "))
            .map(|(patterns, _)| patterns)
            .expect("trigger on quantified postcondition")
    }
    let source = "function Tail(s:seq<int>): (r:seq<int>)
  requires 0 < |s|
  ensures |r| == |s|-1
  ensures forall i,j :: 0 <= i < j < |s| && s[i] == 7 ==> s[j] == r[j-1]
{
  s[1..]
}
";
    let auto = lowered(source);
    let inferred = patterns(&auto);
    assert_eq!(inferred.matches("Seq#Index(").count(), 2, "{inferred}");
    assert!(!inferred.contains(" - 1"), "{inferred}");
    let explicit = lowered(&source.replace("i,j ::", "i,j {:trigger s[i], r[j-1]} ::"));
    assert!(patterns(&explicit).contains(" - 1"));
    let shifted = lowered(&source.replace("s[j] == r[j-1]", "r[j-1] == s[j-1+1]"));
    assert!(patterns(&shifted).contains(" - 1"));
}

#[test]
fn deletion_preserves_the_order_after_the_removed_item() {
    let source = "function Delete(xs:seq<int>, key:int): (rest:seq<int>)
  requires multiset(xs)[key] <= 1
  ensures key !in xs ==> rest == xs
  ensures key in xs ==> |rest| == |xs| - 1
  ensures forall i,j :: 0 <= i < j < |xs| <= |rest|+1 && xs[i] == key ==> xs[j] == rest[j-1]
  decreases |xs|
{
  if key !in xs then xs
  else if xs[0] == key then xs[1..]
  else
    assert xs == [xs[0]] + xs[1..];
    [xs[0]] + Delete(xs[1..], key)
}
";
    check(
        source,
        ExitValue::Success,
        "\nDafny program verifier finished with 1 verified, 0 errors\n",
    );
    check(
        &source.replace("then xs[1..]", "then xs[..|xs|-1]"),
        ExitValue::VerificationError,
        "<stdin>(9,30): Error: a postcondition could not be proved on this return path
  |
9 |   else if xs[0] == key then xs[..|xs|-1]
  |                               ^

<stdin>(5,10): Related location: this is the postcondition that could not be proved
  |
5 |   ensures forall i,j :: 0 <= i < j < |xs| <= |rest|+1 && xs[i] == key ==> xs[j] == rest[j-1]
  |           ^^^^^^


Dafny program verifier finished with 0 verified, 1 error
",
    );
}

const ORDERED_COPY_PROOF: &str = r"method OrderedCopy(a: array<int>, b: array<int>, positions: seq<int>)
  requires b.Length == |positions|
  requires forall k :: 0 <= k < |positions| ==> 0 <= positions[k] < a.Length
  requires forall k, l :: 0 <= k < l < |positions| ==> positions[k] < positions[l]
  requires forall k :: 0 <= k < b.Length ==> b[k] == a[positions[k]]
  ensures forall k, l :: 0 <= k < l < b.Length ==>
    exists n, m :: 0 <= n < m < a.Length && b[k] == a[n] && b[l] == a[m]
{
  forall k, l | 0 <= k < l < b.Length
    ensures exists n, m :: 0 <= n < m < a.Length && b[k] == a[n] && b[l] == a[m]
  {
    var n, m := positions[k], positions[l];
    assert 0 <= n < m < a.Length;
    assert b[k] == a[n] && b[l] == a[m];
  }
}
";

#[test]
fn checked_existential_witness_establishes_its_method_postcondition() {
    check(
        ORDERED_COPY_PROOF,
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n",
    );
}

#[test]
fn checked_existential_witness_cannot_establish_a_different_postcondition() {
    check(
        &ORDERED_COPY_PROOF.replacen("b[l] == a[m]", "b[l] != a[m]", 1),
        ExitValue::VerificationError,
        r"<stdin>(8,0): Error: a postcondition could not be proved on this return path
  |
8 | {
  | ^

<stdin>(6,10): Related location: this is the postcondition that could not be proved
  |
6 |   ensures forall k, l :: 0 <= k < l < b.Length ==>
  |           ^^^^^^


Dafny program verifier finished with 1 verified, 1 error
",
    );
}
