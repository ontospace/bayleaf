use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn verify_src(src: &str, extra_flags: &[&str]) -> (ExitValue, String) {
    let mut args = vec!["verify", "--no-cache", "--stdin"];
    args.extend_from_slice(extra_flags);
    let opts = parse_cli_args(args).expect("parse opts");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, Some(src.to_owned()), &mut out);
    (exit, String::from_utf8_lossy(&out).into_owned())
}

#[test]
fn verifies_valid_and_rejects_invalid_arithmetic() {
    let valid = r"
function Abs(x: int): nat {
  if x < 0 then -x else x
}
lemma AbsNonNeg(x: int)
  ensures Abs(x) >= 0
{}
";
    let (exit, out) = verify_src(valid, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");

    let invalid = r"
function BadAbs(x: int): nat {
  x
}
";
    let (bad_exit, bad_out) = verify_src(invalid, &[]);
    assert_eq!(bad_exit, ExitValue::VerificationError, "out={bad_out}");
}

#[test]
fn verifies_recursive_string_trim_and_nat_to_string() {
    let src = r#"
predicate IsJSWhitespace(c: char) {
  c == ' ' || c == '\t' || c == '\n'
}
function StringTrimLeft(s: string): string
  ensures |StringTrimLeft(s)| <= |s|
  decreases |s|
{
  if |s| == 0 then ""
  else if IsJSWhitespace(s[0]) then StringTrimLeft(s[1..])
  else s
}
function NatToString(n: nat): string
  decreases n
{
  var digit := ('0' as int + n % 10) as char;
  if n < 10 then [digit]
  else NatToString(n / 10) + [digit]
}
"#;
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_datatypes_match_loops_calc_and_collections() {
    let src = r#"
datatype Option<T> = None | Some(value: T)

function GetOr(o: Option<int>, d: int): int {
  match o {
    case None => d
    case Some(v) => v
  }
}

method SumTo(n: nat) returns (s: nat)
  ensures s >= n
{
  s := 0;
  var i := 0;
  while i < n
    invariant 0 <= i <= n
    invariant s >= i
    decreases n - i
  {
    s := s + 1;
    i := i + 1;
  }
}

lemma CalcAndSets(a: set<int>, b: set<int>, x: int)
  requires x in a
  ensures x in (a + b)
{
  calc {
    x in a;
    ==> x in (a + b);
  }
}

method ForAndMap() {
  var m := map[1 := "a", 2 := "b"];
  assert 1 in m;
  assert m[1] == "a";
  for i := 0 to 5
    invariant 0 <= i <= 5
  {}
}
"#;
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn detects_broken_loop_invariant_and_oob_seq() {
    let bad_inv = r"
method M(n: nat) {
  var i := 0;
  while i < n
    invariant i < n
    decreases n - i
  {
    i := i + 1;
  }
}
";
    let (exit1, out1) = verify_src(bad_inv, &[]);
    assert_eq!(exit1, ExitValue::VerificationError, "out1={out1}");

    let bad_seq = r"
function Head(s: seq<int>): int {
  s[0]
}
";
    let (exit2, out2) = verify_src(bad_seq, &[]);
    assert_eq!(exit2, ExitValue::VerificationError, "out2={out2}");
}

#[test]
fn selects_source_symbols_like_dafny() {
    let src = r"
module Primary { lemma Preserve(n:int) ensures n+1 > n {} }
module Secondary { lemma Broken(n:int) ensures n+1 == n {} }
module Third { lemma Other(n:int) ensures n*2 == n+n {} }
";
    for (filter, count, exit) in [
        ("Primary", "1 verified, 0 errors", ExitValue::Success),
        ("Primary.", "0 verified, 0 errors", ExitValue::Success),
        ("Preserve.", "1 verified, 0 errors", ExitValue::Success),
        (
            "Primary.Preserve.",
            "1 verified, 0 errors",
            ExitValue::Success,
        ),
        (
            "Secondary",
            "0 verified, 1 error",
            ExitValue::VerificationError,
        ),
        ("Missing", "0 verified, 0 errors", ExitValue::Success),
    ] {
        let (actual, log) = verify_src(src, &["--filter-symbol", filter]);
        assert_eq!(actual, exit, "{filter}: {log}");
        assert!(log.contains(count), "{filter}: {log}");
    }
    for (a, b, expected) in [
        ("Primary", "Secondary", ExitValue::VerificationError),
        ("Secondary", "Primary", ExitValue::Success),
    ] {
        let (actual, log) = verify_src(src, &["--filter-symbol", a, "--filter-symbol", b]);
        assert_eq!(actual, expected, "{log}");
    }
}

#[test]
fn distinguishes_utf16_vs_unicode_scalar_strings() {
    let src = r#"
lemma EmojiLen()
  ensures |"😀"| == 2
{}
"#;
    let (utf16_exit, out1) = verify_src(src, &["--unicode-char:false", "--allow-deprecation"]);
    assert_eq!(utf16_exit, ExitValue::Success, "out1={out1}");

    let (scalar_exit, out2) = verify_src(src, &["--unicode-char:true"]);
    assert_eq!(scalar_exit, ExitValue::VerificationError, "out2={out2}");
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn verifies_literals_lambdas_poly_and_seqs() {
    let src = r"
datatype Option<T> = None | Some(value: T)
datatype Pair = Pair(a: int, b: int)

function {:axiom} OrElse<T>(opt: Option<T>, fallback: T): T

function PickPair(opt: Option<seq<Pair>>): seq<Pair>
{
  OrElse(opt, [])
}

function StringFromCharCode(n: int): string
  requires 0 <= n < 0xD800
  ensures |StringFromCharCode(n)| == 1
  ensures (StringFromCharCode(n)[0] as int) == n
{
  [n as char]
}

lemma ThousandLiteral()
  ensures 1_000 + 24 == 1024
{}

function MakePair(xs: seq<int>, k: int, offset: int): Pair
  requires 0 <= offset < |xs|
{
  Pair(xs[offset], k)
}

method LambdaCaptureSeqAndDt(xs: seq<int>, p: Pair) returns (res: int -> Pair)
  requires |xs| > 0
  ensures res(0).a == xs[0]
{
  var k := p.b;
  return (x: int) => MakePair(xs, k + x, 0);
}

method SeqContainsAppendTakeDrop(xs: seq<int>, v: int)
  requires |xs| >= 2
{
  var a := xs + [v];
  assert v in a;
  var head := xs[..1];
  assert xs[0] in head;
  var tail := xs[1..];
  assert xs[1] in tail;
  assert xs[0..|xs|] == xs;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_arith_triggers_and_loop_break() {
    let src = r"
function JSRem(a: int, b: int): int
  requires b != 0
{
  var r := (if a < 0 then -a else a) % (if b < 0 then -b else b);
  if a < 0 then -r else r
}

lemma JSRemArrowUp(count: int)
  requires count > 0
  ensures JSRem((count - 1) + count + (-1), count) == (if count > 1 then count - 2 else 0)
{}

function NatToString(n: nat): string
  decreases n
{
  var digit := ('0' as int + n % 10) as char;
  if n < 10 then [digit]
  else NatToString(n / 10) + [digit]
}

function PadTwo(n: nat): string {
  var s := NatToString(n);
  if |s| < 2 then ['0'] + s else s
}

lemma PadTwoChecks()
  ensures PadTwo(42) == ['4', '2']
{}

function IsSpace(c: char): bool { c == ' ' }

function LeadingSpaces(s: string): nat
  decreases |s|
{
  if |s| == 0 || !IsSpace(s[0]) then 0 else 1 + LeadingSpaces(s[1..])
}

lemma LeadingSpacesEnsures(s: string)
  ensures 0 <= LeadingSpaces(s) <= |s|
  ensures forall k: int :: 0 <= k < LeadingSpaces(s) ==> IsSpace(s[k])
{}

method OffsetSuffixAndBreak(word: string, suffix: string) returns (cut: int)
  ensures 0 <= cut <= |word|
{
  var ok := |suffix| <= |word|;
  if ok {
    var start := |word| - |suffix|;
    var k := 0;
    while k < |suffix|
      invariant 0 <= k <= |suffix|
      invariant forall j: int :: 0 <= j < k ==> word[start + j] == suffix[j]
    {
      if word[start + k] != suffix[k] {
        break;
      }
      k := k + 1;
    }
    if k == |suffix| {
      assert forall m: int :: 0 <= m < |suffix| ==> word[(|word| - |suffix|) + m] == suffix[m];
    }
  }
  cut := |word|;
  var i := 0;
  while i < |word|
    invariant 0 <= i <= |word|
  {
    if word[i] == ',' {
      cut := i;
      break;
    }
    i := i + 1;
  }
  var slice := word[0..cut];
  assert |slice| == cut;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn rejects_circular_function_postcondition_self_call() {
    let bad = r"
function BadPost(x: int): int
  ensures BadPost(x) > x
{
  x
}
";
    let (exit, out) = verify_src(bad, &[]);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
}

#[test]
fn verifies_stdlib_seq_filter_nonzero_count() {
    let src = r"
datatype Item = Item(id: string, ok: bool)

function KeepOk(items: seq<Item>): seq<Item>
{
  Std.Collections.Seq.Filter((x: Item) => x.ok, items)
}

lemma KeepOkSound(items: seq<Item>)
  ensures forall k: int :: 0 <= k < |KeepOk(items)| ==> KeepOk(items)[k].ok
{}
";
    let (exit, out) = verify_src(src, &["--standard-libraries"]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
    assert!(out.contains("verified, 0 errors"), "out={out}");
    assert!(!out.contains("0 verified, 0 errors"), "out={out}");
}

#[test]
fn verifies_seq_datatype_decreases_via_seq_rank() {
    let src = r"
datatype FlowStep = Story(uid: string) | Group(steps: seq<FlowStep>)

method CollectUids(steps: seq<FlowStep>) returns (res: seq<string>)
  decreases steps
{
  var out: seq<string> := [];
  var i := 0;
  while i < |steps|
    invariant 0 <= i <= |steps|
  {
    var step := steps[i];
    match step {
      case Story(u) => out := out + [u];
      case Group(inner) =>
        var sub := CollectUids(inner);
        out := out + sub;
    }
    i := i + 1;
  }
  return out;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_lemma_induction_selects_explicit_decreases_param() {
    let src = r"
function PrefixEq(a: seq<int>, b: seq<int>, n: int): bool
  requires 0 <= n <= |a| && n <= |b|
  decreases n
{
  n == 0 || (PrefixEq(a, b, n - 1) && a[n - 1] == b[n - 1])
}

lemma PrefixEqSpec(a: seq<int>, b: seq<int>, n: int)
  requires 0 <= n <= |a| && n <= |b|
  ensures PrefixEq(a, b, n) <==> forall k: int :: 0 <= k < n ==> a[k] == b[k]
{}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_unannotated_negative_local_compared_with_seq_len() {
    let src = r"
method FindLast(s: seq<int>, target: int) returns (res: int)
  ensures -1 <= res < |s|
  ensures res >= 0 ==> s[res] == target
{
  var found := -1;
  var i := 0;
  while i < |s|
    invariant 0 <= i <= |s|
    invariant -1 <= found < i
    invariant found >= 0 ==> s[found] == target
  {
    if s[i] == target {
      found := i;
    }
    i := i + 1;
  }
  return found;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn verifies_split_here_focus_and_filter_position() {
    let src = r"
method Focused(x: int) {
  assert false;
  assert {:focus} x == x;
}

method BadOther(x: int) {
  assert x != x;
}

method SplitHere(x: int)
  requires x >= 0
{
  assert {:split_here} x >= 0;
  assert x + 1 >= 1;
}
";
    let (exit, out) = verify_src(
        src,
        &["--filter-position:2-5", "--boogie:/vcsSplitOnEveryAssert"],
    );
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn extracts_counterexample_on_failing_vc() {
    let src = r"
method FailModel(x: int) {
  assert x > 10;
}
";
    let (exit, out) = verify_src(src, &["--extract-counterexample"]);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    assert!(out.contains("Counterexample:"), "out={out}");
}

#[test]
fn verifies_class_ctor_field_old_fresh_unchanged_and_modifies() {
    let src_ok = r"
class Counter {
  var count: int
  constructor (init: int)
    ensures count == init
  {
    count := init;
  }
  method Inc()
    modifies this
    ensures count == old(count) + 1
  {
    count := count + 1;
  }
}

method UseCounter(other: Counter) returns (c: Counter)
  requires other.count == 10
  ensures fresh(c) && c.count == 6
  ensures unchanged(other) && other.count == 10
{
  c := new Counter(5);
  var local := new Counter(20);
  c.Inc();
  assert unchanged(other);
  assert local.count == 20;
}
";
    let (exit_ok, out_ok) = verify_src(src_ok, &[]);
    assert_eq!(exit_ok, ExitValue::Success, "out={out_ok}");

    let src_bad_mod = r"
class Boxed {
  var val: int
}

method BadWrite(b: Boxed) {
  b.val := 42;
}
";
    let (exit_bad, out_bad) = verify_src(src_bad_mod, &[]);
    assert_eq!(exit_bad, ExitValue::VerificationError, "out={out_bad}");
}

#[test]
fn verifies_array_alloc_index_assign_and_slice() {
    let src = r"
method ArrayOps()
{
  var a := new int[3](i => i + 1);
  assert a.Length == 3;
  assert a[0] == 1 && a[2] == 3;
  a[1] := 42;
  assert a[1] == 42;
  var s := a[..2];
  assert |s| == 2 && s[0] == 1 && s[1] == 42;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_tuple_return_type() {
    let src = r"
method Pair() returns (r: (int, int))
  ensures r.0 == 0 && r.1 == 0
{
  return (0, 0);
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_scientific_and_trailing_dot_reals() {
    let src = r"
method RealLiterals()
{
  assert 1.23e2 == 123.0;
  assert 5e-1 == 0.5;
  assert 1_000. == 1000.0;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_set_comprehension_over_class_field() {
    let src = r"
class Holder {
  var elems: set<int>
  constructor() ensures elems == {1, 2} { elems := {1, 2}; }
  function CopyElems(): set<int>
    reads this
  {
    set x | x in this.elems
  }
}
method CheckHolder()
{
  var h := new Holder();
  var s := h.CopyElems();
  assert 1 in s && 2 in s;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn rejects_assume_with_wf_violation() {
    let src = r"
method AssumeDivZero(x: int)
{
  assume 10 / x == 1;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
}

#[test]
fn rejects_newtype_arithmetic_overflow() {
    let src = r"
newtype int32 = x | -2147483648 <= x < 2147483648
method NewtypeOverflow(a: int32, b: int32) returns (c: int32)
{
  c := a + b;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
}

#[test]
fn emits_exact_dafny_related_location_and_resource_diagnostics() {
    let post_src = r"
method M(x: int) returns (y: int)
  ensures y > 0
{
  return x;
}
";
    let (exit, out) = verify_src(post_src, &[]);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    assert!(
        out.contains("Error: a postcondition could not be proved on this return path"),
        "out={out}"
    );
    assert!(
        out.contains("Related location: this is the postcondition that could not be proved"),
        "out={out}"
    );
    assert!(
        out.contains("Dafny program verifier finished with 0 verified, 1 error"),
        "out={out}"
    );

    let pre_src = r"
method A(x: int) requires x > 0 {}
method B(x: int) { A(x); }
";
    let (pre_exit, pre_out) = verify_src(pre_src, &[]);
    assert_eq!(pre_exit, ExitValue::VerificationError, "out={pre_out}");
    assert!(
        pre_out.contains("Error: a precondition for this call could not be proved"),
        "out={pre_out}"
    );
    assert!(
        pre_out.contains("Related location: this is the precondition that could not be proved"),
        "out={pre_out}"
    );

    let rlimit_src = r"
method Heavy(x: int, y: int)
{
  assert x * x * x + y * y * y == 1000000 ==> x > 0;
}
";
    let (rl_exit, rl_out) = verify_src(rlimit_src, &["--resource-limit:10"]);
    assert_eq!(rl_exit, ExitValue::VerificationError, "out={rl_out}");
    assert!(
        rl_out.contains("Error: Verification out of resource (Heavy)"),
        "out={rl_out}"
    );
    assert!(
        rl_out.contains(
            "Dafny program verifier finished with 0 verified, 0 errors, 1 out of resource"
        ),
        "out={rl_out}"
    );
}
