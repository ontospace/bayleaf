use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn resolve_src(src: &str, extra_flags: &[&str]) -> (ExitValue, String) {
    let mut args = vec!["resolve", "--stdin"];
    args.extend_from_slice(extra_flags);
    if !args.iter().any(|a| a.contains("type-system-refresh")) {
        args.push("--type-system-refresh=false");
    }
    if !args.iter().any(|a| a.contains("general-newtypes")) {
        args.push("--general-newtypes=false");
    }
    if !args.iter().any(|a| a.contains("general-traits")) {
        args.push("--general-traits=legacy");
    }
    let opts = parse_cli_args(args).expect("parse opts");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, Some(src.to_owned()), &mut out);
    (exit, String::from_utf8_lossy(&out).into_owned())
}

fn verify_src(extra_args: &[&str], src: &str) -> (ExitValue, String) {
    // These tests are about verdicts. Without the option, a warning gives an exit code too.
    let mut args = vec!["verify", "--no-cache", "--allow-warnings"];
    args.extend_from_slice(extra_args);
    if !args.iter().any(|a| a.contains("type-system-refresh")) {
        args.push("--type-system-refresh=false");
    }
    if !args.iter().any(|a| a.contains("general-newtypes")) {
        args.push("--general-newtypes=false");
    }
    if !args.iter().any(|a| a.contains("general-traits")) {
        args.push("--general-traits=legacy");
    }
    args.push("--stdin");
    let opts = parse_cli_args(args).expect("parse verify args");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, Some(src.to_owned()), &mut out);
    (exit, String::from_utf8_lossy(&out).into_owned())
}

fn assert_verify_ok(extra_args: &[&str], src: &str, label: &str) {
    let (exit, out) = verify_src(extra_args, src);
    assert_eq!(exit, ExitValue::Success, "{label}: out={out}");
}

fn assert_verify_err(extra_args: &[&str], src: &str, label: &str) {
    let (exit, out) = verify_src(extra_args, src);
    assert_eq!(exit, ExitValue::VerificationError, "{label}: out={out}");
}

#[test]
fn resolves_opaque_type_refinement_inherited_consts() {
    let src = r"
abstract module A {
  type Ty {
    const c: nat
    method M(x: nat) returns (r: nat)
      ensures r == x
  }
}
module OpaqueType refines A {
  type Ty ... {
    method M(x: nat) returns (r: nat) { r := c; }
  }
}
module Datatype refines A {
  datatype Ty = Make(w: int) {
    method M(x: nat) returns (r: nat) { r := c; }
  }
}
module Trait refines A {
  trait Ty {
    method M(x: nat) returns (r: nat) { r := c; }
  }
}
";
    let (exit, out) = resolve_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn resolves_sibling_refinements_without_opaque_subst_collision() {
    let src = r"
abstract module Order {
  type T(==)
}
module CharOrder refines Order {
  type T = char
}
module CharSetOrder refines Order {
  type T = set<char>
}
abstract module PrintSet {
  import O : Order
  method Print(s: set<O.T>) {
    var elem: O.T :| elem in s;
    PrintElem(elem);
  }
  method PrintElem(e: O.T)
}
module CharPrinter refines PrintSet {
  import O = CharOrder
  method PrintElem(e: O.T) { print e; }
}
module CharSetPrinter refines PrintSet {
  import O = CharSetOrder
  import P = CharPrinter
  method PrintElem(e: O.T) { P.Print(e); }
}
method Main(S: set<set<char>>) {
  CharSetPrinter.Print(S);
}
";
    let (exit, out) = resolve_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn resolves_generic_collection_newtype_subtraction_and_slicing() {
    let src = r"
newtype BoolSet<X> = s: set<X> | true
newtype IntSeq<X> = s: seq<X> | true

method Test(t: BoolSet<bool>, arr: array<int>)
  requires t != {} && arr.Length >= 2
{
  var b :| b in t;
  var t': BoolSet<bool> := t - {b};
  var s: IntSeq<int> := arr[..2];
}
";
    let (exit, out) = resolve_src(src, &["--type-system-refresh", "--general-newtypes"]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn rejects_naked_recursive_fn_in_assert_requires() {
    let src = r"
ghost function fact(n: int): int
  requires n >= 0
{
  if n == 0 then 1 else (assert fact.requires(n - 1); n * fact(n - 1))
}
";
    let (exit, out) = resolve_src(src, &[]);
    assert_eq!(exit, ExitValue::DafnyError, "out={out}");
    assert!(
        out.contains("cannot use naked function in recursive setting"),
        "out={out}"
    );
}

#[test]
fn resolves_non_ghost_assign_in_opaque_block() {
    let src = r"
method Foo() returns (x: int)
  ensures x > 3
{
  x := 1;
  opaque ensures x > 2 {
    x := x + 2;
  }
  x := x + 1;
}
";
    let (exit, out) = resolve_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn callable_datatype_field_and_seqgen_dedup() {
    let src = r"
type FnAlias<-T> = T -> int
datatype BoxFn<-T> = BoxFn(apply: FnAlias<T>) {
  function Call(x: T): int { apply(x) }
}
datatype Opt<T> = None | Some(val: T)
function FilterSome<T>(xs: seq<Opt<T>>): seq<T> {
  if |xs| == 0 then [] else (if xs[0].Some? then [xs[0].val] else []) + FilterSome(xs[1..])
}
datatype In = In(keep: bool, n: int)
datatype Out = Out(n: int)
function Pick(items: seq<In>): seq<Out> {
  FilterSome(seq(|items|, i requires 0 <= i < |items| => if items[i].keep then Some(Out(items[i].n)) else None))
}
";
    assert_verify_ok(&[], src, "src");
}

#[test]
fn multiset_append_comm_and_monotonic_loop_counter() {
    let src = r"
lemma PermConcat(xs: seq<int>, ys: seq<int>)
  ensures multiset(xs + ys) == multiset(ys + xs)
{}
method CountPos(n: nat) returns (res: int)
  ensures res >= 0
{
  var count := 0;
  var i := 0;
  while i < n
    invariant i <= n
  {
    if i % 2 == 0 {
      count := count + 1;
    }
    i := i + 1;
  }
  return count;
}
";
    assert_verify_ok(&[], src, "src");
}

#[test]
fn ground_cancall_in_let_exists_and_utf16_surrogates() {
    let src_exists = r"
function Indices(n: nat): seq<int>
  ensures |Indices(n)| == n
  ensures forall k :: 0 <= k < n <==> k in Indices(n)
{
  if n == 0 then [] else Indices(n - 1) + [n - 1]
}
function HasOne(): bool {
  var xs := [7, 7];
  exists k :: k in Indices(|xs|) && k == 1
}
lemma CheckHasOne()
  ensures HasOne()
{
  assert 1 in Indices(2);
}
";
    assert_verify_ok(&[], src_exists, "src_exists");

    let src_utf16 = r#"
lemma EmojiUnits()
  ensures |"\uD83D\uDE00"| == 2
  ensures ("\uD83D\uDE00"[0] as int) == 55357
  ensures ('\uDE00' as int) == 56832
{}
"#;
    assert_verify_ok(
        &["--unicode-char:false", "--allow-deprecation"],
        src_utf16,
        "src_utf16",
    );
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn sort_by_multitrigger_over_apply_wrapper() {
    let src = r"
function {:axiom} SortBy<T(==,!new)>(s: seq<T>, cmp: (T, T) -> int): seq<T>
  requires forall a: T, b: T :: cmp(a, b) <= 0 || cmp(b, a) <= 0
  requires forall a: T, b: T, c: T :: cmp(a, b) <= 0 && cmp(b, c) <= 0 ==> cmp(a, c) <= 0
  ensures |SortBy(s, cmp)| == |s|
  ensures forall i: int, j: int :: 0 <= i <= j < |SortBy(s, cmp)| ==> cmp(SortBy(s, cmp)[i], SortBy(s, cmp)[j]) <= 0

datatype Item = Item(k: int)

method SortItems(input: seq<Item>) returns (res: seq<Item>)
  ensures |res| == |input|
  ensures forall i: nat :: i + 1 < |res| ==> res[i].k <= res[i + 1].k
{
  res := SortBy(input, (a: Item, b: Item) => a.k - b.k);
}
";
    assert_verify_ok(&[], src, "src");
}

#[test]
fn export_refinement_and_reads_visibility() {
    let src_ok = r"
abstract module A {
  export Spec provides f, T
  export Body reveals f, T
  type T
  ghost function f(): T
}
module A2 refines A {
  export Spec ... reveals T
  export Body ... extends Spec
  type T = int
  ghost function f(): T { 0 }
}
module Client {
  import X = A2`Spec
  ghost function Use(): int { X.f() + 1 }
}
";
    let opts = parse_cli_args(["resolve", "--no-cache", "--stdin"]).expect("parse");
    let mut out = Vec::new();
    assert_eq!(
        run_with_options(&opts, Some(src_ok.to_owned()), &mut out),
        ExitValue::Success,
        "out={}",
        String::from_utf8_lossy(&out)
    );

    let src_err = r"
module FarAway {
  export provides T reveals U
  type T(==) = object
  type U = T
}
module Client {
  import FarAway
  function F(t: FarAway.U): int
    reads t
}
";
    let mut out_err = Vec::new();
    assert_eq!(
        run_with_options(&opts, Some(src_err.to_owned()), &mut out_err),
        ExitValue::DafnyError,
        "out={}",
        String::from_utf8_lossy(&out_err)
    );
}

#[test]
fn refinement_modifications_and_variance_and_overrides() {
    let opts = parse_cli_args([
        "resolve",
        "--no-cache",
        "--type-system-refresh=false",
        "--general-newtypes=false",
        "--general-traits=legacy",
        "--stdin",
    ])
    .expect("parse");
    let assert_err = |src: &str, label: &str| {
        let mut out = Vec::new();
        assert_eq!(
            run_with_options(&opts, Some(src.to_owned()), &mut out),
            ExitValue::DafnyError,
            "{label}: out={}",
            String::from_utf8_lossy(&out)
        );
    };

    assert_err(
        r"
abstract module R1 {
  class C {
    var f: int
    method M(y: int) returns (r: int) modifies this { var t := y; }
  }
}
module R2 refines R1 {
  class C ... {
    method M ... { ...; t := 1; r := 2; f := 3; }
  }
}
",
        "refinement modification check",
    );

    assert_err(
        r"
trait Trait<Y> { }
datatype Bad<+X> extends Trait<X> = Value
",
        "trait variance extends check",
    );

    assert_err(
        r"
class Cell {}
trait Tr { function F(): Cell }
class Cl extends Tr { function F(): Cell? { null } }
",
        "override return widening",
    );

    assert_err(
        r"
module M { datatype D = D(int) }
abstract module A { import X: M }
abstract module B { import X: M }
abstract module C {
  import A
  import B
  method Test() {
    var a: A.X.D := A.X.D(0);
    var b: B.X.D := a;
  }
}
",
        "isolated abstract imports",
    );

    assert_err(
        r"
method M() {
  assert [] == [[]];
}
",
        "underspecified empty collection equality",
    );

    assert_err(
        r"
datatype D = D(o: object)
class C {}
method M(d: D) {
  match d
  case D(c: C) =>
}
",
        "pattern downcast in legacy resolver",
    );
}

#[test]
fn smt_regressions_calls_and_ordinals() {
    assert_verify_ok(
        &[],
        r"
class C {
  static function S(x: int): int requires x >= 0 { x }
  method M(x: int) returns (y: int) requires x >= 0 ensures y == x { y := S(x); }
}
",
        "static function #canCall",
    );

    assert_verify_ok(
        &[],
        r"
method Select<T>(s: seq<T>) returns (r: seq<T>) ensures r == s { r := s; }
method Test<T>(s1: seq<T>, s2: seq<T>) {
  var r1, r2: seq<T>;
  r1 := Select(s1);
  r2 := Select(s2);
  assert r1 == s1 && r2 == s2;
}
",
        "multi-var method output inference",
    );

    assert_verify_ok(
        &[],
        r"
datatype Opt<T> = None | Some(v: T)
function Return<T>(x: T): Opt<T> { Some(x) }
function Apply<A, B>(x: A, f: A -> B): B { f(x) }
lemma Test(x: int) {
  assert Apply(x, Return) == Some(x);
}
",
        "first-class function value without 0-arg canCall",
    );

    assert_verify_ok(
        &[],
        r"
lemma Test(o: ORDINAL) {
  if o.IsLimit {
    assert o.Offset == 0;
    assert !o.IsNat || o == 0;
  }
}
",
        "ORDINAL IsLimit IsNat Offset",
    );

    assert_verify_ok(
        &[],
        r"
function Sum(n: nat): int {
  if n == 0 then 0 else ((x: int) => x + Sum(n - 1))(1)
}
lemma Test() {
  assert Sum(2) == 2;
}
",
        "recursive function with lambda $ly capture",
    );
}

#[test]
fn smt_regressions_defaults_and_bind() {
    assert_verify_ok(
        &[],
        r"
datatype Cell = Cell(x: int := 3)
abstract module A {
  function Def(): int
  method Foo(x: int := Def()) returns (r: int) ensures r == x { r := x; }
}
module B refines A {
  function Def(): int { 9 }
}
function FnDef(a: int, b: int := a + 1): int { b }
method Main() {
  var c := Cell();
  var r := B.Foo();
  assert c.x == 3 && r == 9 && FnDef(5) == 6;
}
",
        "default parameters and refined module defaults",
    );

    assert_verify_ok(
        &[],
        r"
ghost function F(x: int): int {
  assert true by {
    var y: int;
    if z :| 0 <= z < 2 {
      assert z >= 0;
    }
    if
    case b: bool :| true =>
      assert true || b;
  }
  x
}
lemma G() {
  if z :| 0 <= z < 2 {
    assert z < 2;
  }
}
",
        "StmtExpr uninit var and guard_vars",
    );

    assert_verify_ok(
        &[],
        r#"
datatype Result<T> = Success(value: T) | Failure(err: string)
{
  predicate IsFailure() { Failure? }
  function PropagateFailure<U>(): Result<U> requires Failure? { Failure(err) }
  function Extract(): T requires Success? { value }
}
class Box<T> {
  const s: seq<T>
  constructor(s: seq<T>) { this.s := s; }
  method Read() returns (r: Result<seq<T>>)
    ensures r.Success? ==> |r.value| >= 1
  {
    if |s| >= 1 { return Success(s); }
    return Failure("empty");
  }
}
method Use() returns (r: Result<int>) {
  var b := new Box([10, 20]);
  var nums: seq<int> :- b.Read();
  return Success(nums[0]);
}
"#,
        "bind-or-return with class instance const",
    );
}

#[test]
fn a_negated_postcondition_keeps_the_origin_of_the_checked_proposition() {
    let source = r"function Bad(b: bool): bool
  ensures !!b
{ !!b }
";
    let options = &["--type-system-refresh=true"];
    let (exit, out) = verify_src(options, source);
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    assert_eq!(
        out,
        r"<stdin>(3,2): Error: a postcondition could not be proved on this return path
  |
3 | { !!b }
  |   ^

<stdin>(2,12): Related location: this is the postcondition that could not be proved
  |
2 |   ensures !!b
  |             ^


Dafny program verifier finished with 0 verified, 1 error
"
    );
    let valid = source.replace("ensures !!b", "ensures Bad(b) == !!b");
    assert_verify_ok(options, &valid, "double negation of the same variable");
}

fn check_generic_rank_comparison(source: &str) {
    let typed = source
        .replace("Nil <", "List<T>.Nil <")
        .replace("> Nil", "> List<T>.Nil");
    for (options, left, right) in [
        (&[][..], "", ""),
        (
            &["--type-system-refresh=true"][..],
            " ('List<?0>')",
            " ('List<?2>')",
        ),
    ] {
        let (exit, out) = verify_src(options, source);
        assert_eq!(exit, ExitValue::DafnyError, "{out}");
        assert_eq!(
            out,
            format!(
                r"<stdin>(4,10): Error: the type{left} of this expression is underspecified
  |
4 |   assert (Nil < xs) <==> (xs > Nil);
  |           ^^^

<stdin>(4,31): Error: the type{right} of this expression is underspecified
  |
4 |   assert (Nil < xs) <==> (xs > Nil);
  |                                ^^^

2 resolution/type errors detected in <stdin>
"
            )
        );
        let (exit, out) = verify_src(options, &typed);
        assert_eq!(exit, ExitValue::Success, "{out}");
        assert_eq!(
            out,
            "\nDafny program verifier finished with 1 verified, 0 errors\n"
        );
        let (exit, out) = verify_src(options, &typed.replace("xs >", "xs <"));
        assert_eq!(exit, ExitValue::VerificationError, "{out}");
        assert_eq!(
            out,
            r"<stdin>(4,2): Error: assertion could not be proved
  |
4 |   assert (List<T>.Nil < xs) <==> (xs < List<T>.Nil);
  |   ^^^^^^


Dafny program verifier finished with 0 verified, 1 error
"
        );
    }
}

#[test]
fn smt_regressions_traits_bv_and_rank() {
    assert_verify_ok(
        &[],
        r"
datatype Wrap = Wrap(base: int) {
  function Add(x: int): int { base + x }
}
lemma Test(w: Wrap) {
  var f: int -> int := w.Add;
  assert f(2) == w.base + 2;
}
",
        "datatype member function value",
    );

    assert_verify_ok(
        &["--type-system-refresh:true", "--general-traits=datatype"],
        r"
trait Parent {}
datatype Rec extends Parent = Rec(x: int)
trait Tr<A> {
  function Self(): A
}
class Impl extends Tr<Impl> {
  function Self(): Impl { this }
}
lemma Test(p: Rec, c: Impl) {
  var parent: Parent := p;
  var tr: Tr<Impl> := c;
  assert parent is Rec && (parent as Rec) == p && c.Self() == c && c == tr;
}
",
        "non-ref trait extended by datatype and trait override boxing",
    );

    assert_verify_ok(
        &["--type-system-refresh:true", "--general-newtypes:true"],
        r"
newtype B = x: bv8 | !x != 0 witness 0
lemma Test(a: B) {
  assert !a != 0;
}
",
        "bitvector complement in newtype constraint",
    );

    let rank = r"
datatype List<T> = Nil | Cons(head: T, tail: List<T>)
lemma Test<T>(xs: List<T>) {
  assert (Nil < xs) <==> (xs > Nil);
}
";
    check_generic_rank_comparison(rank);

    assert_verify_ok(
        &[],
        r"
trait Tr {
  const w: int := 7
}
class C extends Tr {}
lemma Test(c: C) {
  assert c.w == 7;
}
",
        "trait non-static const",
    );
}

#[test]
fn alloc_and_soundness_regressions() {
    assert_verify_ok(
        &[],
        r"
class A { predicate Valid() { true } }
datatype B = B(a: A) {
  predicate Valid() reads a { a.Valid() }
}
class C {
  var a: A
  constructor(a: A) { this.a := a; }
  predicate Valid() reads this, this`a { a.Valid() }
  twostate predicate OldOk() reads this, a { old(a.Valid()) && a.Valid() }
}
method MakeB(a: A) returns (b: B)
  requires a.Valid()
  ensures b.Valid()
{
  b := B(a);
}
",
        "datatype alloc + reads this`field + old reads clearing",
    );

    assert_verify_ok(
        &[],
        r"
datatype Status = Failure | Success {
  function IsFailure(): bool { Failure? }
  function PropagateFailure(): Status { this }
}
method Check(ok: bool) returns (r: Status)
  ensures ok ==> !r.Failure?
  ensures !ok ==> r.Failure?
{
  r := if ok then Success else Failure;
}
method GoodAssert() { :- assert Check(true); }
method GoodAssume() { :- assume Check(false); assert false; }
",
        "elephant :- assert/assume valid",
    );

    assert_verify_err(
        &[],
        r"
datatype Status = Failure | Success {
  function IsFailure(): bool { Failure? }
  function PropagateFailure(): Status { this }
}
method Check(ok: bool) returns (r: Status) { r := if ok then Success else Failure; }
method BadAssert() { :- assert Check(false); }
",
        "elephant :- assert rejects failing check",
    );

    assert_verify_err(
        &[],
        r"
function BadSeq(a: seq<int>): seq<int> { seq(|a|, i => a[i]) }
",
        "seq comprehension rejects unguarded lambda index",
    );

    assert_verify_ok(
        &[],
        r"
function GoodSeq(a: seq<int>): seq<int> { seq(|a|, i requires 0 <= i < |a| => a[i]) }
",
        "seq comprehension accepts guarded lambda index",
    );
}

#[test]
fn trait_const_and_type_regressions() {
    assert_verify_err(
        &[],
        r"
class C {
  var x: int
  method M() returns (f: () ~> int) modifies this {
    x := 5;
    f := () => 5 / x;
  }
}
",
        "lambda without reads clause rejects heap read",
    );

    assert_verify_err(
        &[],
        r"
datatype G = G(v: nat)
function q(): G { var v: nat :| true; G(v) }
",
        "compilable let-such-that rejects non-unique witness",
    );

    assert_verify_err(
        &[],
        r"
lemma L(x: int) requires X: x == 1 { assert x == 1; }
",
        "labeled requires stays hidden until revealed",
    );

    assert_verify_ok(
        &[],
        r"
lemma L(x: int) requires X: x == 1 { reveal X; assert x == 1; }
",
        "labeled requires succeeds after reveal",
    );

    assert_verify_err(
        &[],
        r"
method M() {
  var a := new nat[3](_ => 0);
  var b: array<int>;
  b := a;
}
",
        "invariant array element mismatch rejected",
    );

    assert_verify_ok(
        &[],
        r"
ghost predicate P(s: seq<int>)
ghost predicate Q(s: seq<int>) ensures Q(s) ==> P(s)
trait T extends object {
  ghost function F(x: int): int
    requires Q([x])
    reads if P([x]) then {} else {this}
}
class C extends T {
  const Repr: set<object>
  ghost function F(x: int): int
    requires P([x])
    reads if Q([x]) then {} else {this}
  {
    |Repr|
  }
}
abstract module A { newtype Pos = n: nat | n > 0 witness 1 }
module B refines A { newtype Pos ... { method Print() { print this; } } }
type SubSeq = s: seq<int> | |s| >= 0
method SliceAndDisplay(c: C, s: SubSeq) {
  var s2: seq<int> := s[..];
  var xs: seq<C?> := [c, null];
}
",
        "trait override + const field reads + refined newtype witness + slice + null display",
    );
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn trait_heap_and_type_tag_regressions() {
    assert_verify_ok(
        &[],
        r"
class CC { static function GetEmpty<Y>(): seq<Y> { [] } }
type ParamSub<X> = s | s == CC.GetEmpty<X>()
method Q0() returns (b: array<ParamSub<real>>) {
  b := new ParamSub[2];
  var d: array := b;
}
",
        "same_invariant_ty allows on-demand parameterized subset ref assignment",
    );

    assert_verify_err(
        &[],
        r"
class Cell { var x: int }
method Alloc() returns (c: Cell) ensures fresh(c) { c := new Cell; }
method Caller(a: Cell) {
  var c := Alloc();
  assert a == c;
}
",
        "empty-modifies method call advances heap for fresh()",
    );

    assert_verify_ok(
        &["--reads-clauses-on-methods"],
        r"
function {:concurrent} PureAdd(x: int): int reads {} { x + 1 }
method {:concurrent} PureM(x: int) returns (y: int) reads {} modifies {} { y := x + 1; }
",
        "{:concurrent} accepts empty reads and modifies clauses",
    );

    assert_verify_err(
        &[],
        r"
class C { var x: int function {:concurrent} Bad(): int reads this { x } }
",
        "{:concurrent} rejects non-empty reads clause",
    );

    assert_verify_err(
        &[],
        r"
trait T extends object { function F(n: nat): int decreases n }
class C extends T { function F(n: nat): int decreases n + 1 { n } }
",
        "trait override rejects larger decreases measure",
    );

    assert_verify_err(
        &[],
        r"
type Empty = x: int | false witness *
trait Unimpl extends object { const c: Empty }
method Sound(o: object) ensures false {
  if o is Unimpl { var u := o as Unimpl; var x: Empty := u.c; }
}
",
        "unimplemented trait instance const cannot derive false",
    );

    assert_verify_err(
        &[],
        r"
function Pick<T>(): set<T>
lemma Bad<U>() { assert |Pick<int>()| == |Pick<bool>()|; }
",
        "polymorphic type tags distinguish instantiations",
    );

    assert_verify_ok(
        &[],
        r"
ghost function f<T>(s: seq<T>): seq<T>
ghost function g<T>(ss: seq<seq<T>>): seq<T>
lemma {:axiom} L<T>(s: seq<seq<T>>) ensures g(s) == g(f(s))
lemma Test(s: seq<seq<nat>>) { L(s); assert g(s) == g(f(s)); }
",
        "generic lemma call substitutes composite type tags",
    );
}

#[test]
fn determinism_defass_and_elephant_regressions() {
    assert_verify_err(
        &["--enforce-determinism"],
        r"
method BadArr(n: nat) { var a := new int[n]; }
",
        "--enforce-determinism rejects non-empty uninitialized array",
    );

    assert_verify_ok(
        &["--enforce-determinism"],
        r"
class C { var x: int constructor () { x := 1; } }
method GoodArr() { var a := new int[0]; var b := new int[3](_ => 0); }
",
        "--enforce-determinism accepts empty uninitialized array and initialized ctor",
    );

    assert_verify_err(
        &["--enforce-determinism"],
        r"
class C { var x: int var y: int constructor () { x := 1; } }
",
        "--enforce-determinism rejects unassigned field in constructor",
    );

    assert_verify_err(
        &[],
        r"
method UninitRead() returns (x: int) { var y: int; x := y; }
",
        "definite assignment rejects read of uninitialized local",
    );

    assert_verify_ok(
        &[],
        r"
method LoopPreserved(n: nat) returns (r: int) {
  var y: int;
  y := 0;
  var i := 0;
  while i < n { y := y + 1; i := i + 1; }
  r := y;
}
",
        "definite assignment preserves pre-loop initialization across while",
    );

    assert_verify_err(
        &["--relax-definite-assignment"],
        r"
datatype R<T> = Fail | Ok(v: T) {
  predicate IsFailure() { Fail? }
  function PropagateFailure(): R<T> requires Fail? { this }
  function Extract(): T requires !Fail? { v }
}
class Cell { var data: int }
method M(c: Cell) returns (r: R<int>) modifies c ensures c.data == 1 { c.data := 1; r := Ok(5); }
method P() returns (r: R<int>) {
  var a := new int[10];
  var c := new Cell;
  a[c.data] :- M(c);
}
",
        "elephant :- hoists LHS index before call mutates it",
    );

    assert_verify_err(
        &["--relax-definite-assignment"],
        r"
datatype R<T> = Fail | Ok(v: T) {
  predicate IsFailure() { Fail? }
  function PropagateFailure(): R<T> requires Fail? { this }
  function Extract(): T requires !Fail? { v }
}
method M() returns (r: R<int>, x: int, y: int) { r := Ok(1); x := 2; y := 3; }
method Dup() returns (r: R<int>) {
  var k: int; var i: int;
  i, i, k :- M();
}
",
        "elephant :- detects duplicate parallel LHS",
    );
}

#[test]
fn hof_domain_and_collection_regressions() {
    assert_verify_ok(
        &[],
        r"
function Inc(x: int): int { x + 1 }
method HofSeqAndHandle() {
  var s := seq(3, Inc);
  assert s[2] == 3;
  assert Inc == Inc;
}
method QuantDomain(s: set<int>)
  requires forall x <- s :: x > 0
{
  assert 0 !in s;
}
method LoopMapAndAssume(m: map<int, int>) {
  assert |m.Items| == |m|;
  var m2 := map k | k in {1, 2} :: k := k + 1;
  assert m2[1] == 2;
  var items := {1, 2};
  while items != {} {
    var x :| x in items;
    items := items - {x};
  }
  var a: int :| assume a > 10;
  assert a > 10;
}
",
        "HOF handle, <- domain, loop box roundtrip, non-lambda seq, Map#Items card, map comp, :| assume",
    );
}

#[test]
fn fresh_corec_and_allocated_regressions() {
    assert_verify_ok(
        &[],
        r"
class Node {
  ghost var Repr: set<object>
  constructor() ensures Repr == {this} { Repr := {this}; }
  method Expand() modifies this ensures fresh(Repr - old(Repr)) {
    var n := new Node();
    Repr := Repr + {n};
  }
}
function FilterPos(s: set<int>): set<int> { set x | x in s && x > 0 }
lemma InSetCompCheck(s: set<int>, y: int)
  requires y in FilterPos(s)
  ensures y > 0
{ }
codatatype Stream = SCons(head: int, tail: Stream)
function ConstStream(x: int): Stream { SCons(x, ConstStream(x)) }
trait PairConst<X> { const p: (int, X) }
class IntPair extends PairConst<int> { constructor() { p := (1, 2); } }
lemma CheckTraitConst(c: IntPair) ensures c.p == c.p { }
twostate lemma NoRefOk<X(!new), Y>(x: X, new y: Y)
  ensures old(allocated(x)) && allocated(y)
{ }
",
        "fresh set diff, InSetComp, guarded corecursion, generic trait const WF, allocated/(!new)/twostate new",
    );

    assert_verify_err(
        &[],
        r"
class O { constructor() {} }
twostate predicate NeedOld(o: O) ensures old(allocated(o)) { true }
method BadCall() {
  var o := new O();
  assert NeedOld(o);
}
",
        "twostate predicate rejects newly allocated argument for non-new parameter",
    );
}

#[test]
fn forall_and_induction_regressions() {
    assert_verify_ok(
        &[],
        r"
ghost function Fib(n: nat): nat { if n < 2 then n else Fib(n - 2) + Fib(n - 1) }
lemma FibEven(n: nat) ensures Fib(n) % 2 == 0 <==> n % 3 == 0 {
  if n >= 2 { FibEven(n - 2); FibEven(n - 1); }
}
lemma FibAll() ensures forall n :: 0 <= n ==> (Fib(n) % 2 == 0 <==> n % 3 == 0) {
  forall n | 0 <= n { FibEven(n); }
}
lemma CalcForall(n: nat) ensures forall i :: 0 <= i < n ==> i + 0 == i {
  forall i | 0 <= i < n { calc { i + 0; i; } }
}
method ArrForall(n: nat) returns (a: array<int>)
  requires n >= 2
  ensures a.Length == n && forall i :: 0 <= i < n ==> a[i] == i
{
  a := new int[n](_ => 99);
  forall i | 0 <= i < n { a[i] := i; }
}
method Arr2DFrame() {
  var m := new int[3, 3];
  m[0, 0] := 7;
  var s := {0, 2};
  forall k | k in s { m[k, 1] := 0; }
  assert m[0, 1] == 0 && m[0, 0] == 7;
}
datatype List<T> = Nil | Cons(hd: T, tl: List<T>)
function App<T>(xs: List<T>, ys: List<T>): List<T> {
  match xs case Nil => ys case Cons(h, t) => Cons(h, App(t, ys))
}
lemma QuantInd<T>(xs: List<T>)
  ensures App(xs, Nil) == xs
{
  assert forall ws: List<T> {:induction} :: App(ws, Nil) == ws;
}
lemma NegDec(x: int) requires x <= 0 ensures App(Cons(1, Nil), Nil) == Cons(1, Nil) decreases -x {
  var y := x + 1;
}
",
        "proof forall inference, aggregate heap forall, quantifier induction, and decreases -x induction",
    );
}

#[test]
fn multiset_tuple_destructure_and_lit_regressions() {
    assert_verify_ok(
        &[],
        r"
trait T { ghost function f(): nat }
class C extends T {
  constructor() {}
  ghost function f(): nat { 0 }
}
datatype Foo = Bar(x: int)
datatype L = Nil | Cons(h: int, t: L)
ghost function {:opaque} Hidden(): (int, int) { (5, 7) }
lemma TupEta(y: int, z: int) requires y == Hidden().0 && z == Hidden().1 ensures (y, z) == Hidden() {}
function Fact(n: nat): nat { if n == 0 then 1 else n * Fact(n - 1) }
function Fact6(n: nat): nat { Fact(n + 6) }
method CheckAll(xs: L) requires xs.Cons? {
  var c := new C();
  var g: T := c;
  assert c.f() == 0 && g.f() == 0;
  assert (var (Bar(a), b) := (Bar(1), 2); a + b) == 3;
  var Cons(h, t) := xs;
  assert Cons(h, t) == xs;
  var a: int;
  a :| a % 5 == 0 && a % 7 == 0;
  assert Fact6(0) == 720;
}
",
        "trait dtype, nested & multi-ctor destructuring, AssignSuchThat witness, tuple eta, Lit unrolling",
    );

    assert_verify_err(
        &[],
        r"
datatype List = Nil | Cons(head: int, tail: List)
ghost function BadZeroCtor(xs: List): int requires xs.Cons? {
  var Cons(h, Nil) := xs; h
}
",
        "rejects unsafe zero-arg constructor pattern in let destructuring",
    );

    assert_verify_err(
        &[],
        r"
datatype Option<A> = Some(val: A) | None
method BadVarPat() {
  var x: Option<int> := None;
  var Some(m) := x;
}
",
        "rejects unsafe constructor pattern in var destructuring",
    );
}

#[test]
fn coinduction_and_prefix_regressions() {
    assert_verify_ok(
        &[],
        r"
codatatype Stream<T> = Cons(hd: T, tl: Stream<T>)
ghost function Up(n: int): Stream<int> { Cons(n, Up(n + 1)) }
ghost function Inc(s: Stream<int>): Stream<int> { Cons(s.hd + 1, Inc(s.tl)) }
greatest predicate Pos(s: Stream<int>) { s.hd > 0 && Pos(s.tl) }
least predicate Natural(x: int) { x == 0 || Natural(x - 1) }

lemma {:induction false} UpK(k: nat, n: int)
  ensures Inc(Up(n)) ==#[k] Up(n + 1)
{
  if k != 0 { UpK(k - 1, n + 1); }
}

greatest lemma CoUp(n: int)
  ensures Inc(Up(n)) == Up(n + 1)
{
  CoUp(n + 1);
}

greatest lemma UpPos(n: int)
  requires n > 0
  ensures Pos(Up(n))
{}

least lemma NaturalIsNat(x: int)
  requires Natural(x)
  ensures 0 <= x
{}

least predicate OddA(x: int) { x == 1 || OddB(x + 1) }
least predicate OddB(x: int) { x == 2 || OddA(x + 1) }
least lemma MutualLeastA(x: int)
  requires OddA(x)
{
  if OddB(x + 1) {
    MutualLeastB(x + 1);
  }
}
least lemma MutualLeastB(x: int)
  requires OddB(x)
{
  if OddA(x + 1) {
    MutualLeastA(x + 1);
  }
}

greatest predicate CoA(x: int) { CoB(x + 1) }
greatest predicate CoB(x: int) { CoA(x + 1) }
greatest lemma MutualCoA(x: int)
  ensures CoA(x)
{
  MutualCoB(x + 1);
  assert CoB(x + 1);
}
greatest lemma MutualCoB(x: int)
  ensures CoB(x)
{
  MutualCoA(x + 1);
  assert CoA(x + 1);
}

datatype WrapTree = Node(children: Stream<WrapTree>)
ghost function BigTree(): WrapTree { Node(BigTrees()) }
ghost function BigTrees(): Stream<WrapTree>
  decreases 0
{
  Cons(BigTree(), BigTrees())
}
",
        "codatatype prefix equality, SCC focal greatest/least predicates, and guarded co-recursive constructors",
    );

    assert_verify_err(
        &[],
        r"
codatatype Stream<T> = Cons(head: T, tail: Stream<T>)
ghost function VoraciousAdd(a: Stream<int>, b: Stream<int>): Stream<int> {
  Cons(a.head + b.head, VoraciousAdd(a.tail, b.tail))
}
ghost function BadFib(): Stream<int> {
  Cons(0, Cons(1, VoraciousAdd(BadFib(), BadFib())))
}
",
        "rejects unguarded corecursion through non-abstemious function",
    );
}

#[test]
fn lambda_canon_ctor_fresh_and_rank_regressions() {
    assert_verify_ok(
        &["--relax-definite-assignment"],
        r"
datatype M<A> = Wrap(val: A)
function ApplyFn<A, B>(m: M<A>, f: A -> M<B>): M<B> {
  match m case Wrap(v) => f(v)
}
lemma AlphaEqGeneric<A, B>(m: M<A>, g: A -> M<B>)
  ensures ApplyFn(m, x => g(x)) == ApplyFn(m, y => g(y))
{
  assert ApplyFn(m, z => g(z)) == ApplyFn(m, w => g(w));
}

class Node {
  var Repr: set<Node>
  var nxt: Node?
  constructor Init()
    ensures fresh(this) && fresh(Repr) && this in Repr && nxt == null
  {
    nxt := null;
    Repr := {this};
  }
}
method AllocNode() returns (n: Node)
  ensures fresh(n)
{
  var region: set<Node>;
  n := new Node.Init();
  assert n !in region;
}

datatype Expr = Lit(n: int) | Sum(args: seq<Expr>)
function Eval(e: Expr): int
  decreases e
{
  match e
  case Lit(n) => n
  case Sum(xs) => EvalSeq(xs)
}
function EvalSeq(xs: seq<Expr>): int
  decreases xs
{
  if |xs| == 0 then 0 else Eval(xs[0]) + EvalSeq(xs[1..])
}

",
        "alpha-canonical lambda handles, constructor fresh(this)/VarDecl alloc, and Ty::Seq rank",
    );

    assert_verify_ok(
        &["--relax-definite-assignment"],
        r"
newtype PosNat = x | 0 <= x
method AutoInitZero<G(0)>() returns (r: G, fn1: nat -> bool, fn2: PosNat -> PosNat) {
  var g: G;
  var f1: nat -> bool;
  var f2: PosNat -> PosNat;
  r := g;
  fn1 := f1;
  fn2 := f2;
}
",
        "auto-init G(0), arrows, and witness-default newtype arrows under --relax-definite-assignment",
    );

    assert_verify_err(
        &["--relax-definite-assignment"],
        r"
method BadNonAutoInit<G>() returns (r: G) {
  var g: G;
  r := g;
}
",
        "non-auto-init G requires definite assignment even under --relax-definite-assignment",
    );

    assert_verify_err(
        &[],
        r"
trait Tr {}
datatype A = A(t: Tr)
method RejectHavocNonAutoInit() returns (r: A) {
  var a: A := *;
  r := a;
}
",
        "rejects definite-assignment bypass via havoc on non-auto-init datatype",
    );
}

#[test]
fn type_tags_quant_fuel_induction_older_regressions() {
    assert_verify_ok(
        &[],
        r"
datatype BoxVal<A> = BV(v: A)
function IdVal<A>(b: BoxVal<A>): BoxVal<A> { b }
function ApplyGeneric<A, B>(b: BoxVal<A>, f: BoxVal<A> -> BoxVal<B>): BoxVal<B> { f(b) }
lemma GenericHandleReuse<A>(b: BoxVal<A>)
  ensures ApplyGeneric(b, IdVal) == b
{}

ghost predicate RecP(x: int) { x <= 0 || RecP(x - 1) }
lemma QuantFuel(k: nat)
  requires forall i :: 0 <= i < k ==> RecP(i)
  ensures k == 0 || RecP(k - 1)
{}

ghost function SumN(n: nat, f: int -> int): int {
  if n == 0 then 0 else f(n - 1) + SumN(n - 1, f)
}
lemma LambdaCapNatVsInt(n: nat, n': nat, g: (int, int) -> int)
  requires n == n'
  ensures SumN(n, x => SumN(n', y => g(x, y))) == SumN(n, x => SumN(n, y => g(x, y)))
{}

codatatype Str<T> = Cons(hd: T, tl: Str<T>)
ghost function UpS(n: int): Str<int> { Cons(n, UpS(n + 1)) }
ghost function IncS(s: Str<int>): Str<int> { Cons(s.hd + 1, IncS(s.tl)) }
lemma AutoPrefixK(k: nat, n: int, nn: int)
  ensures nn == n + 1 ==> IncS(UpS(n)) ==#[k] UpS(nn)
{}

ghost predicate Bit(k: nat, n: nat) {
  if k == 0 then n % 2 == 1 else Bit(k - 1, n / 2)
}
lemma BitSizeEmpty(i: nat, n: nat)
  requires Bit(i, n)
  ensures i < n
{}

type Elem
ghost function PredE(a: Elem): bool
method Pick(s: seq<Elem>) returns (r: seq<Elem>)
  ensures forall e: Elem :: PredE(e) ==> multiset(s)[e] == multiset(r)[e]
  ensures forall e: Elem :: !PredE(e) ==> 0 == multiset(r)[e]
method CheckMultisetSeqOpaque(s: seq<Elem>) {
  var r1 := Pick(s);
  var r2 := Pick(s);
  assert multiset(r1) == multiset(r2);
}

ghost predicate GoodOlder<X>(older x: X, s: set<X>) { x in s }
",
        "structural type tags, quantifier fuel, nat/int lambda captures, prefix_k/empty multi-param induction, opaque seq multiset extensionality, valid older param",
    );

    assert_verify_err(
        &[],
        r"
ghost predicate BadOlder<X>(older x: X, s: set<X>) { true }
",
        "rejects unguarded older type parameter not proved allocated in older state",
    );
}

#[test]
fn refinement_arrow_canon_pos_assert_regressions() {
    assert_verify_ok(
        &[],
        r"
abstract module RefBase {
  function F(x: int): int
  lemma Prop(x: int)
    ensures F(x) >= 0
}
module RefImpl refines RefBase {
  function F(x: int): int { if x >= 0 then x else -x }
  lemma Prop(x: int) {}
  lemma CheckRefImpl(x: int) ensures F(x) >= 0 { Prop(x); }
}

ghost function SumK(n: nat, f: int -> int): int {
  if n == 0 then 0 else f(n - 1) + SumK(n - 1, f)
}
lemma DistK(n: nat, f: int -> int, g: int -> int)
  ensures SumK(n, x => f(x) + g(x)) == SumK(n, f) + SumK(n, g)
{}
lemma ArrowKindCanon(n: nat, g: (int, int) -> int) {
  var A := w => g(w, n);
  var B := w => SumK(n, y => g(w, y));
  DistK(n, A, B);
  assert SumK(n, x => A(x) + B(x)) == SumK(n, A) + SumK(n, B);
}

predicate IncSeq(s: seq<int>, n: nat)
  requires n <= |s|
{
  n < 2 || (s[n - 2] < s[n - 1] && IncSeq(s, n - 1))
}
method ExtendIncSeq(s: seq<int>, n: nat) returns (n': nat)
  requires n < |s|
  requires forall i :: 0 <= i < n ==> IncSeq(s, i)
  ensures n <= n' <= |s|
  ensures forall j :: 0 <= j < n' ==> IncSeq(s, j)
{
  if 2 <= n && s[n - 2] < s[n - 1] {
    n' := n + 1;
  } else {
    n' := n;
  }
}

datatype BagList = BLNil | BLCons(hd: int, tl: BagList)
ghost function BagCnt(z: int, l: BagList): nat {
  match l
  case BLNil => 0
  case BLCons(h, t) => (if z == h then 1 else 0) + BagCnt(z, t)
}
ghost predicate SameBag(a: BagList, b: BagList) {
  forall z :: BagCnt(z, a) == BagCnt(z, b)
}
lemma SameBagCons(x: int, a: BagList, b: BagList)
  requires SameBag(a, b)
{
  assert SameBag(BLCons(x, a), BLCons(x, b));
}
",
        "refinement specs without ellipsis, arrow-kind canonicalization, positive assertion lowering",
    );
}

#[test]
fn heap_init_multiset_lit_induction_older_regressions() {
    assert_verify_ok(
        &[],
        r"
class Cell {
  var nxt: Cell?
  method Init()
    modifies this
    ensures nxt == null
  {
    nxt := null;
  }
}
ghost function ReadNxt(c: Cell): Cell?
  reads c
{
  c.nxt
}
method CheckNewInitAndFieldAlloc() returns (r: Cell)
  ensures fresh(r) && r.nxt == null
{
  r := new Cell.Init();
  assert ReadNxt(r) == null;
}

lemma MultiSetCardUnion(ms: multiset<int>, x: int)
  ensures |ms + multiset{x}| == |ms| + 1
  ensures |ms - multiset{x}| <= |ms|
{}

ghost function Pow(b: int, n: nat): int {
  if n == 0 then 1 else b * Pow(b, n - 1)
}
lemma CheckNestedPow()
  ensures Pow(Pow(2, 3), 1 + Pow(2, 2)) == 32768
{}

datatype PathG = PEmpty | PExtend(PathG, Cell)
ghost predicate ReachVia(src: Cell, older p: PathG, dst: Cell, S: set<Cell>)
  reads S
  decreases p
{
  match p
  case PEmpty => src == dst
  case PExtend(prefix, n) => n in S && dst == n && ReachVia(src, prefix, n, S)
}
lemma OlderPathAlloc(src: Cell, p: PathG, dst: Cell, S: set<Cell>)
  requires ReachVia(src, p, dst, S)
  ensures match p case PEmpty => true case PExtend(_, n) => allocated(n)
{}
",
        "field read alloc axiom, legacy new C.Init(), MultiSet#Card axioms, nested ground IsLit call, older consequence axiom",
    );
}

#[test]
fn old_triggers_frame_anchor_defass_and_set_extensionality() {
    let source = r"
method FlipPrefix(a: array<int>)
  modifies a
  ensures forall i :: 0 <= i < a.Length ==> a[i] == old(a[a.Length - 1 - i])
{
  var k := 0;
  while k < a.Length / 2
    invariant k <= a.Length / 2
    invariant forall i :: 0 <= i < k ==>
      a[i] == old(a[a.Length - 1 - i]) && old(a[i]) == a[a.Length - 1 - i]
    invariant forall i :: k <= i < a.Length - k ==> a[i] == old(a[i])
  {
    a[k], a[a.Length - 1 - k] := a[a.Length - 1 - k], a[k];
    k := k + 1;
  }
}

class LinkNode {
  var next: LinkNode?
  ghost var Nodes: set<LinkNode>
  ghost predicate Acyclic()
    reads *
    decreases Nodes
  {
    this in Nodes &&
    (next != null ==> next.Nodes <= Nodes && this !in next.Nodes && next.Acyclic())
  }
  constructor Prepend(tail: LinkNode?)
    requires tail == null || tail.Acyclic()
    ensures Acyclic()
  {
    next := tail;
    Nodes := if tail == null then {this} else {this} + tail.Nodes;
  }
}

method ExistentialGuardDefass(lo: int, hi: int) returns (m: int)
  requires lo < hi
{
  if y :| lo < y < hi {
    m := y;
  } else {
    m := lo;
  }
}

method SetNeqSkolem(Q: set<int>, x: int) returns (y: int)
  requires x in Q && Q != {x}
  ensures y in Q && y != x
{
  y :| y in Q - {x};
}
";
    // The inferred membership pattern on the existential prevents a
    // witness based on Q alone. Check the original program and the same
    // proof with the cardinality identity that supplies the missing fact.
    let (exit, output) = verify_src(&["--show-snippets:false"], source);
    assert_eq!(exit, ExitValue::VerificationError, "{output}");
    assert!(output.ends_with(
        "<stdin>(51,4): Error: cannot establish the existence of LHS values that satisfy the such-that predicate\n\nDafny program verifier finished with 6 verified, 1 error\n"
    ), "{output}");
    let proof = source.replace("  y :|", "  assert |Q - {x}| + 1 == |Q|;\n  y :|");
    assert_verify_ok(
        &[],
        &proof,
        "old() triggers, function frame anchor across fresh alloc, existential guard defass, Set#Equal Skolem witness",
    );
}

#[test]
fn generic_dt_consequence_set_diff_and_copy_mono() {
    assert_verify_ok(
        &[],
        r"
datatype List<T> = Nil | Cons(head: T, tail: List<T>)
datatype Instr = Push(int) | Add
function Append<T>(xs: List<T>, ys: List<T>): List<T> {
  match xs
  case Nil => ys
  case Cons(x, rest) => Cons(x, Append(rest, ys))
}
function Exec(ii: List<Instr>, acc: int): int {
  match ii
  case Nil => acc
  case Cons(Push(k), rest) => Exec(rest, acc + k)
  case Cons(Add, rest) => Exec(rest, acc)
}
lemma ExecAppendLemma(xs: List<Instr>, ys: List<Instr>, acc: int)
  ensures Exec(Append(xs, ys), acc) == Exec(ys, Exec(xs, acc))
{}

method SetDiffLeftWitness(Q: set<int>, x: int) returns (y: int)
  requires x in Q && Q != {x}
{
  assert |Q - {x}| + 1 == |Q|;
  y :| y in Q - {x};
}

method MonotonicCopyFromBound(n: int) returns (b: int)
  requires n > 0
  ensures 0 <= b < n
{
  var a := 1;
  b := 0;
  while a < n
    invariant a <= n && b < a
    invariant b == 0 || a > 1
  {
    if a % 2 == 0 {
      a := a + 1;
    } else {
      b := a;
      a := a + 1;
    }
  }
}
",
        "generic dt specialized consequence, Set#Difference left membership, monotonic copy-from loop bound",
    );
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn fdim_such_that_induction_autocontracts_and_refinement() {
    assert_verify_ok(
        &["--allow-axioms"],
        r"
class HeapBox {
  var n: int
  var a: array<int>
  constructor()
    ensures a.Length == 4 && n == 2
  {
    n := 2;
    a := new int[4];
  }
  method WriteAt(v: int)
    requires n == 2 && a.Length == 4
    modifies a
    ensures n == 2 && a[2] == v
  {
    a[n] := v;
  }
}

function Count<T(==)>(a: seq<T>, s: int, t: int, x: T): int
  requires 0 <= s <= t <= |a|
{
  if s == t then 0 else Count(a, s, t - 1, x) + if a[t - 1] == x then 1 else 0
}

lemma LemmaSplit<T>(a: seq<T>, s: int, t: int, u: int, x: T)
  requires 0 <= s <= t <= u <= |a|
  ensures Count(a, s, t, x) + Count(a, t, u, x) == Count(a, s, u, x)
{}

method PickFromExists<T(==, 00)>(a: seq<T>)
{
  ghost var b := exists c :: Count(a, 0, |a|, c) > 0;
  ghost var w :| b ==> Count(a, 0, |a|, w) > 0;
}

class {:autocontracts} AutoBuf {
  var arr: array<int>
  var size: nat
  ghost predicate Valid() {
    size <= arr.Length
  }
  constructor()
    ensures size == 0
  {
    arr := new int[4](_ => 0);
    size := 0;
  }
  method Get(i: nat) returns (v: int)
    requires i < size
    ensures v == arr[i]
  {
    v := arr[i];
  }
  method Set(i: nat, v: int)
    requires i < size
    ensures i < arr.Length && arr[i] == v
  {
    arr[i] := v;
  }
}

module M0 {
  class Cell {
    var x: int
    ghost predicate Core() reads this { x >= 0 }
    ghost predicate Valid'() requires Core() reads this
    ghost predicate Valid() reads this { Core() && Valid'() }
    constructor() ensures Valid() { x := 0; new; assume Valid'(); }
  }
}

module M1 refines M0 {
  class Cell ... {
    var y: int
    ghost predicate Valid'... { y >= 0 }
    method Check() requires Valid() ensures x + y >= 0 {
      assert x >= 0 && y >= 0;
    }
  }
}
",
        "FDim field/array disjointness, AssignSuchThat quantifier fuel, Count Split lemma induction, autocontracts read/mut synthesis, refined class function cloning",
    );
}

#[test]
fn method_call_this_wrapper_fuel_ctor_refinement_and_widening() {
    assert_verify_ok(
        // Dafny warns about `...;`.
        &["--allow-axioms", "--allow-warnings"],
        r"
class Receiver {
  var last: int
  method Accept(x: int)
    modifies this
    ensures last == x
  {
    last := x;
  }
}

class Caller {
  var val: int
  var other: Receiver?
  method Forward()
    requires other != null
    modifies other
    ensures other.last == val
  {
    other.Accept(val);
  }
}

function SumTo(a: seq<int>, hi: int): int
  requires 0 <= hi <= |a|
{
  if hi == 0 then 0 else SumTo(a, hi - 1) + a[hi - 1]
}

ghost predicate PosSum(a: seq<int>, hi: int)
  requires 0 <= hi <= |a|
{
  SumTo(a, hi) >= 0
}

method LoopWrapper(a: seq<int>)
  requires |a| > 0 && a[0] >= 0
{
  var i := 1;
  while i < |a|
    invariant 1 <= i <= |a|
    invariant PosSum(a, 1)
  {
    i := i + 1;
  }
}

module R0 {
  class Box {
    var x: int
    ghost predicate Valid'() reads this
    ghost predicate Valid() reads this { x >= 0 && Valid'() }
    constructor Init()
      ensures Valid()
    {
      x := 1;
      new;
      assume Valid'();
    }
  }
}

module R1 refines R0 {
  class Box ... {
    var flag: bool
    ghost predicate Valid'... { !flag ==> true }
    constructor Init...
    {
      flag := false;
      new;
      assert ...;
    }
  }
}

class Node {
  var next: Node?
  method Walk(limit: nat) {
    var p := this;
    var i := 0;
    while p != null && i < limit
      invariant 0 <= i <= limit
    {
      p := p.next;
      i := i + 1;
    }
  }
}

function AddRec(k: nat, l: nat): nat
  decreases l
{
  if l == 0 then k else 1 + AddRec(k, l - 1)
}

lemma AddRecLemma()
  ensures forall k: nat, l: nat {:induction} :: AddRec(k, l) == k + l
{
  assert forall k: nat, l: nat {:induction} :: AddRec(k, l) == k + l;
}
",
        "MethodCall cur_this order for args, non-recursive recursive-wrapper inlining, two-phase constructor & assert ... refinement, widened local propagation, lexicographic assert forall induction",
    );
}

#[test]
fn lit_unroll_ref_multiset_update_refinement_import_stmtexpr_targs_and_such_that() {
    assert_verify_ok(
        &["--allow-axioms"],
        r"
class ListNode<T> {
  ghost var repr: set<object>
  var val: T
  var next: ListNode?<T>
  ghost predicate Valid()
    reads this, repr
  {
    this in repr &&
    (next != null ==> next in repr && next.repr <= repr && this !in next.repr && next.Valid())
  }
  constructor Init(v: T, n: ListNode?<T>)
    requires n != null ==> n.Valid()
    ensures Valid() && fresh(repr - (if n == null then {} else n.repr))
  {
    val := v;
    next := n;
    if n == null { repr := {this}; } else { repr := {this} + n.repr; }
  }
}
abstract module Ord {
  type T
  predicate Leq(a: T, b: T)
  lemma Totality(a: T, b: T)
    ensures Leq(a, b) || Leq(b, a)
}
abstract module S {
  import O : Ord
  ghost predicate PairSorted(a: array<O.T>)
    requires a.Length == 2
    reads a
  { O.Leq(a[0], a[1]) }
  method SwapInt(a: array<int>)
    requires a.Length == 2
    modifies a
    ensures multiset(a[..]) == old(multiset(a[..]))
  {
    a[0], a[1] := a[1], a[0];
  }
  method Check(a: array<O.T>)
    requires a.Length == 2
    modifies a
    ensures PairSorted(a)
  {
    O.Totality(a[0], a[1]);
    if !O.Leq(a[0], a[1]) { a[0], a[1] := a[1], a[0]; }
  }
}
module ConcreteOrd refines Ord {
  type T = int
  predicate Leq ... { a <= b }
  lemma Totality ... { }
}
module Client {
  module ConcreteS refines S { import O = ConcreteOrd }
  method MainTest() {
    var a := new int[2];
    a[0] := 5;
    a[1] := 2;
    ConcreteS.SwapInt(a);
    ConcreteS.Check(a);
    assert ConcreteS.O.Leq(a[0], a[1]);
  }
}
ghost predicate IsTrue<T>(x: T)
lemma ProveTrue<T>(x: T)
  ensures IsTrue(x)
{ assume false; }
ghost function UseStmt<T>(x: T, n: nat): nat
  decreases n
{
  if n == 0 then (ProveTrue(x); assert IsTrue(x); 0)
  else (ProveTrue(x); assert IsTrue(x); 1 + UseStmt(x, n - 1))
}
ghost function FRec(n: nat): nat { if n == 0 then 0 else FRec(n - 1) }
lemma AssertForallFuel(k: nat)
  requires k > 0
  ensures FRec(k) == FRec(k - 1)
{
  assert forall x: nat :: 0 < x ==> FRec(x) == FRec(x - 1);
}
class DigitField {
  var 0_1_0: int
  method Set()
    modifies this
  {
    this.0_1_0 := 007;
    assert this.0_1_0 == 00_07.0_0 as int;
    var z: nat :| true;
    assert 0 <= z;
  }
}
",
        "Ref literal-unroll loop prevention, MultiSet Seq#Update axiom, refining import module member cloning, StmtExpr type_args & assert forall fuel, numeric field & leading-zero real & trivial nat SuchThat",
    );
}

#[test]
fn calc_implies_opaque_multiset_prefix_targs_nonlit_ctor_and_rlimit() {
    assert_verify_ok(
        &["--allow-axioms"],
        r"
ghost predicate PredA(x: int)
ghost predicate PredB(x: int)
lemma AtoB(x: int) requires PredA(x) ensures PredB(x) { assume PredB(x); }
lemma CheckCalc(x: int) requires PredA(x) ensures PredB(x) {
  calc {
    PredA(x);
  ==> { AtoB(x); }
    PredB(x);
  }
}
abstract module MOrd {
  type T
  predicate Leq(a: T, b: T)
  lemma Totality(a: T, b: T) ensures Leq(a, b) || Leq(b, a)
}
abstract module MSort {
  import O : MOrd
  ghost predicate PairOk(a: array<O.T>) requires a.Length == 2 reads a { O.Leq(a[0], a[1]) }
  method Sort2(a: array<O.T>)
    requires a.Length == 2
    modifies a
    ensures PairOk(a)
    ensures multiset(a[..]) == old(multiset(a[..]))
  {
    O.Totality(a[0], a[1]);
    if !O.Leq(a[0], a[1]) { a[0], a[1] := a[1], a[0]; }
  }
}
module COrd refines MOrd {
  type T = int
  predicate Leq ... { a <= b }
  lemma Totality ... { }
}
module CClient {
  module CS refines MSort { import O = COrd }
  method Main2() {
    var a := new int[2];
    a[0] := 5;
    a[1] := 2;
    assert a[..] == [5, 2];
    CS.Sort2(a);
    assert CS.O.Leq(a[0], a[1]);
    assert a[..] == [2, 5];
  }
}
datatype MyList<T> = MyNil | MyCons(hd: T, tl: MyList)
ghost function mconcat(xs: MyList, ys: MyList): MyList {
  match xs case MyNil => ys case MyCons(h, t) => MyCons(h, mconcat(t, ys))
}
ghost function FPrefix<A, B>(xs: MyList): MyList<A> { xs }
lemma AssocLemma<A>(xs: MyList, ys: MyList) {
  assert forall a: MyList<A>, b, c {:induction} :: mconcat(a, mconcat(b, c)) == mconcat(mconcat(a, b), c);
}
",
        "calc ==> premise in hints, Box_Opaque roundtrip + MultiSet bottom-up trigger, omitted type-arg prefix matching, filtered assert forall induction",
    );
}

#[test]
fn nonlit_ctor_and_seq_display_manual_triggers() {
    assert_verify_ok(
        &["--manual-triggers"],
        r"
datatype ExprTree = Leaf(int) | Node(seq<ExprTree>)
ghost function SubstExpr(e: ExprTree, v: int): ExprTree decreases e {
  match e case Leaf(_) => Leaf(v) case Node(cs) => Node(SubstSeq(e, cs, v))
}
ghost function SubstSeq(p: ExprTree, q: seq<ExprTree>, v: int): seq<ExprTree>
  requires forall a :: a in q ==> a < p
  decreases p, q
{
  if q == [] then [] else SubstSeq(p, q[..|q|-1], v) + [SubstExpr(q[|q|-1], v)]
}
lemma LemmaSeqTree(p: ExprTree, q: seq<ExprTree>, v: int)
  requires forall a :: a in q ==> a < p
  ensures |SubstSeq(p, q, v)| == |q|
  ensures forall k :: 0 <= k < |q| ==> SubstSeq(p, q, v)[k] == SubstExpr(q[k], v)
{
  if q != [] { LemmaSeqTree(p, q[..|q|-1], v); }
}
lemma TheoremTree(e: ExprTree, v: int)
  ensures SubstExpr(SubstExpr(e, v), v) == SubstExpr(e, v)
{
  match e
  case Leaf(_) =>
  case Node(cs) =>
    var s1 := SubstSeq(e, cs, v);
    LemmaSeqTree(e, cs, v);
    var e1 := SubstExpr(e, v);
    var s2 := SubstSeq(e1, s1, v);
    LemmaSeqTree(e1, s1, v);
    var i := 0;
    while i < |cs|
      invariant 0 <= i <= |cs|
      invariant forall k :: 0 <= k < i ==> s2[k] == s1[k]
    {
      TheoremTree(cs[i], v);
      i := i + 1;
    }
    assert s1 == s2;
}
",
        "non-literal DatatypeCtor/SeqDisplay Lit* gating avoids infinite unrolling on SubstExpr/SubstSeq",
    );
}

#[test]
fn alt_loop_nonneg_countdown() {
    assert_verify_ok(
        &[],
        r"
method Countdown(a: nat, b: nat) returns (r: int)
{
  var n := a;
  var m := b;
  while
    invariant 0 <= n && 0 <= m
    decreases n, m
  {
    case 0 < n => n := n - 1;
    case n == 0 && 0 < m => m := m - 1;
  }
  r := n + m;
  assert r == 0;
}
",
        "AltLoop non-negative countdown preserves 0 <= var invariant",
    );
}

#[test]
fn generic_iterator_movenext_copy() {
    assert_verify_ok(
        &[],
        r"
iterator Iter<T(0)>(s: seq<T>) yields (x: T)
  yield ensures |xs| <= |s| && x == s[|xs| - 1] && xs == s[..|xs|]
  ensures xs == s
{
  var i := 0;
  while i < |s|
    invariant 0 <= i <= |s|
    invariant xs == s[..i]
  {
    x := s[i];
    yield;
    assert xs == s[..i + 1];
    i := i + 1;
  }
}
method CopySeq<T(0)>(s: seq<T>) returns (res: seq<T>)
  ensures res == s
{
  var it := new Iter(s);
  res := [];
  while true
    invariant it.Valid()
    invariant fresh(it._new)
    invariant |it.xs| <= |s|
    invariant it.xs == s[..|it.xs|]
    invariant res == it.xs
    decreases |s| - |it.xs|
  {
    var more := it.MoveNext();
    if !more { break; }
    res := res + [it.x];
  }
}
",
        "generic iterator constructor and MoveNext contract preserve immutable params and history",
    );
}

#[test]
fn dijkstra_arith_lift_and_no_split_trigger_rejection() {
    assert_verify_ok(
        &[],
        r"
ghost function f(n: nat): nat
lemma DijkstraStep(a: nat)
  requires forall m: nat :: f(f(m)) < f(m + 1)
  ensures f(a) <= f(f(a)) || f(f(a)) < f(a + 1)
{
}
",
        "matching-loop arith lifting lifts m + 1 so Dijkstra-style quantifier verifies quickly",
    );
    assert_verify_err(
        &[],
        r"
ghost predicate P(x: int)
ghost predicate R(x: int)
ghost function g(x: int): int
lemma NoSplitRejectsLoop(a: int)
  requires P(a)
  requires forall x {:split false} :: P(x) ==> P(g(x)) && R(x)
  ensures exists y :: R(y)
{
}
",
        "{:split false} + matching-loop rejection avoids unsoundly picking looping {P(x)}",
    );
}

#[test]
fn tautology_assert_seed_and_calc_explies_wf() {
    assert_verify_ok(
        &[],
        r"
ghost predicate P(i: int)
ghost predicate Q(i: int)
lemma ExistsSeed()
  requires P(0)
  ensures exists i {:split false} {:matchinglooprewrite false} :: P(i) || (Q(i) ==> P(i + 1))
{
  assert Q(0) || !Q(0);
}
",
        "tautological assert Q(0) || !Q(0) seeds E-graph ground term so {Q(i)} triggers",
    );
    assert_verify_ok(
        &[],
        r"
ghost function f(n: nat): nat
lemma Ping(j: nat, n: nat)
  requires forall m: nat :: f(f(m)) < f(m + 1)
  ensures j <= n ==> j <= f(n)
{
  if 0 < j {
    calc {
      j <= f(n);
    ==
      j - 1 < f(n);
    <==
      j - 1 <= f(f(n - 1)) && 1 <= n;
    <== { Ping(j - 1, f(n - 1)); }
      j - 1 <= f(n - 1) && 1 <= n;
    <== { Ping(j - 1, n - 1); }
      j - 1 <= n - 1 && 1 <= n;
    ==
      j <= n;
    }
  }
}
",
        "calc <== assumes premise WF like upstream Dafny so Dijkstra Ping verifies cleanly",
    );
}

#[test]
fn codatatype_wrapped_dt_and_subset_type_tag() {
    assert_verify_ok(
        &[],
        r"
codatatype Stream<T> = Nil | Cons(head: T, tail: Stream<T>)
datatype Tree = Node(children: Stream<Tree>)
ghost function SkinnyTree(): Tree {
  Node(Cons(SkinnyTree(), Nil))
}
greatest predicate NeverEnds<S>(s: Stream<S>) {
  match s case Nil => false case Cons(_, tail) => NeverEnds(tail)
}
ghost function MakeNatStream(n: nat): Stream<nat> {
  Cons(n, MakeNatStream(n + 1))
}
ghost function NatHeadIntTail(n: nat, tail: Stream<int>): Stream<int> {
  Cons(n, tail)
}
greatest lemma CheckCoHelper(n: nat)
  ensures NeverEnds(MakeNatStream(n))
{
  CheckCoHelper(n + 1);
}
lemma CheckCoAndSubset(n: nat)
  ensures NeverEnds(MakeNatStream(n))
{
  CheckCoHelper(n);
}
lemma CalcEqAssumeWf(s: seq<int>, n: int)
  requires 0 <= n < |s|
{
  calc {
    s[n] == s[n];
    true;
  }
}
",
        "datatype wrapping codatatype ctor allows corecursive SkinnyTree and subset type tags match base type",
    );
}

#[test]
fn induction3_forall_and_lambda_subset_canon() {
    assert_verify_ok(
        &["--induction=3"],
        r"
datatype List<A> = Nil | Cons(head: A, tail: List<A>)
ghost function F32(b: int, a: int): int { 3 * b + 2 * a }
function FoldL<A, B>(f: (B, A) -> B, b: B, xs: List<A>): B {
  match xs case Nil => b case Cons(h, t) => FoldL(f, f(b, h), t)
}
lemma FoldLAssertForall(xs: List<int>) {
  assert forall ys: List<int>, b: int :: b % 2 == 0 ==> FoldL(F32, b, ys) % 2 == 0;
}
lemma FoldLEnsuresForall()
  ensures forall ys: List<int>, b: int :: b % 2 == 0 ==> FoldL(F32, b, ys) % 2 == 0
{
}
lemma FoldLLambdaSubsetCanon(xs: List<int>)
{
  var incInt: (int, int) -> int := (b, _) => b + 1;
  var incNat: (nat, int) -> nat := (b, _) => b + 1;
  assert forall ys: List<int>, b: nat :: FoldL(incInt, b, ys) == FoldL(incNat, b, ys) by {
  }
}
",
        "--induction=3 quantifies non-inductive accumulators in assert/ensures forall and erases subset types in lambda canon",
    );
}

#[test]
fn field_read_trigger_and_set_lex_decreases() {
    assert_verify_ok(
        &[],
        r"
class Node {
  var visited: nat
  var children: seq<Node?>
}
method WalkSet(S: set<Node>, root: Node)
  requires root in S
  requires forall n :: n in S ==> n.visited <= |n.children|
  modifies S
{
  var rem := S;
  while rem != {}
    invariant rem <= S
    invariant forall n :: n in S ==> n.visited <= |n.children|
    decreases rem, 0
  {
    var x :| x in rem;
    rem := rem - {x};
  }
}
",
        "FieldRead triggers instantiate class field quantifiers and set eq_expr works in lex decreases",
    );
}

#[test]
fn multistage_skeleton_refinement() {
    assert_verify_ok(
        // Dafny warns about `...;`.
        &["--allow-axioms", "--allow-warnings"],
        r"
abstract module M0 {
  method CountDown(n: int) returns (r: int)
    requires n >= 0
    ensures r == 0
    decreases *
  {
    var x := n;
    while x > 0
      invariant x >= 0
      decreases *
    {
      if x > 1 {
        x := x - 1;
      } else {
        x := x - 1;
      }
      assume x >= 0;
    }
    assume x == 0;
    r := x;
  }
}

abstract module M1 refines M0 {
  method CountDown...
  {
    ...;
    while ...
    {
      if ... {
      } else {
      }
      assert ...;
    }
    assume ...;
    ...;
  }
}

module M2 refines M1 {
  method CountDown...
    decreases true
  {
    ...;
    while ...
      decreases x
    {
      if ... {
      } else {
      }
      assert ...;
    }
    assert ...;
    ...;
  }
}
",
        "multi-stage skeleton refinement preserves empty if-else branches, assume/assert refinement, and concrete decreases over decreases *",
    );
}

#[test]
fn zero_arg_arrow_function_call() {
    assert_verify_ok(
        &[],
        r"
ghost function ConstZero(): int -> int { n => 0 }

ghost function ApplyFn(f: int -> int, x: int): int { f(x) }

lemma TestConstZero()
  ensures ConstZero()(42) == 0
  ensures ApplyFn(ConstZero(), 5) == 0
{
}
",
        "zero-arg arrow-returning function call emits direct call rather than first-class function handle",
    );
}

#[test]
fn refined_class_field_shared_with_parent_predicate() {
    assert_verify_ok(
        &[],
        r"
abstract module M0 {
  class Node {
    var x: int
  }

  ghost predicate Pos(n: Node)
    reads n
  {
    n.x > 0
  }
}

module M1 refines M0 {
  class Node ... {
    ghost var tag: int
  }

  method Check(n: Node)
    modifies n
  {
    n.x := 1;
    assert Pos(n);
  }
}
",
        "refined class shares inherited field Boogie name with parent module predicate",
    );
}

#[test]
fn member_fn_self_postcondition_soundness() {
    assert_verify_err(
        &[],
        r"
class C {
  ghost predicate Q(x: int)
    ensures Q(x) ==> x < 60
  {
    true
  }
}
",
        "member predicate postcondition referencing implicit `this` must not prove itself circularly",
    );
}

#[test]
fn distinct_subset_type_tags() {
    assert_verify_err(
        &[],
        r"
ghost function f<X(0)>(): X
{
  var x: X :| true;
  x
}
type low_int = t | 0 <= t < 256
type high_int = t | 1000 <= t < 2000 witness 1000
method TestDistinct()
{
  var x: int := f();
  var y: low_int := f<low_int>();
  assert x == y;
}
",
        "distinct subset type arguments keep distinct Boogie type tags",
    );
}

#[test]
fn seq_index_no_matching_loop_field_trigger() {
    assert_verify_ok(
        &["--allow-axioms"],
        r"
class Node {
  var children: seq<Node>
  var childrenVisited: int
}

method CheckStack(s: seq<Node>)
  modifies set n | n in s
  requires forall k :: 0 <= k < |s| ==> 0 <= s[k].childrenVisited < |s[k].children|
  requires forall k {:matchinglooprewrite false} :: 0 < k < |s| ==>
    s[k].children[s[k].childrenVisited] == s[k - 1]
{
  if |s| > 1 {
    assert s[1].children[s[1].childrenVisited] == s[0];
    assume forall k {:matchinglooprewrite false} :: 0 <= k < |s| - 1 ==>
      old(s[k].children)[s[k].childrenVisited] == s[k + 1];
    assert old(s[0].children)[s[0].childrenVisited] == s[1];
  }
}
",
        "quantifier with {:matchinglooprewrite false} avoids Seq#Index matching loop via field trigger",
    );
}

#[test]
fn calc_eq_then_neq_contradiction() {
    assert_verify_ok(
        &[],
        r"
ghost function f(s: seq<int>): seq<int> { [] }
lemma CalcNeq(a: seq<int>)
  requires |a| == 1 && a == f(a)
  ensures a == []
{
  calc {
    a;
  ==
    f(a);
  ==
    [];
  !=
    a;
  }
}
",
        "calc chain with == steps ending in != concludes LHS != RHS",
    );
}

#[test]
fn induction3_comm_add_dual_fuel() {
    assert_verify_ok(
        &["--induction=3"],
        r"
datatype Nat = Zero | Suc(Nat)

function add(x: Nat, y: Nat): Nat {
  match x
  case Zero => y
  case Suc(x') => Suc(add(x', y))
}

function add_alt(x: Nat, y: Nat): Nat {
  match y
  case Zero => x
  case Suc(y') => Suc(add_alt(x, y'))
}

lemma CommAdd()
  ensures forall m, n :: add(m, n) == add(n, m)
{
  assert forall m, n :: add(m, n) == add(n, m);
}
",
        "assert forall induction=3 proves commutativity via dual-fuel lexicographic IH",
    );
}

#[test]
fn nonlinear_mul_mod_congruence() {
    assert_verify_ok(
        &[],
        r"
lemma ModProp(n: int, k: int, base: int)
  requires 2 <= base
  ensures (n + base * k) % base == n % base

lemma CalcNonlinearMod(x: int, a1: int, base: int)
  requires 2 <= base && -base < x < 0
  ensures (x + base * a1) % base == x + base
{
  var a1m := a1 - 1;
  calc {
    (x + base * a1) % base;
  == { assert base * a1 == base + base * a1m; }
    ((x + base) + base * a1m) % base;
  == { ModProp(x + base, a1m, base); }
    (x + base) % base;
  ==
    x + base;
  }
}
",
        "nonlinear mul/mod lowering via Mul/Mod helpers solves modular calc fast",
    );
}

#[test]
fn manual_triggers_synth_lemma_ih() {
    assert_verify_ok(
        &["--manual-triggers"],
        r"
datatype List<T> = Nil | Cons(head: T, tail: List<T>)

ghost function multiset_of<T>(xs: List<T>): multiset<T> {
  match xs
  case Nil => multiset{}
  case Cons(a, ys) => multiset{a} + multiset_of(ys)
}

ghost function append<T>(xs: List<T>, ys: List<T>): List<T> {
  match xs
  case Nil => ys
  case Cons(a, xs') => Cons(a, append(xs', ys))
}

function merge(xs: List<int>, ys: List<int>): List<int> {
  match xs
  case Nil => ys
  case Cons(a, xs') =>
    match ys
    case Nil => xs
    case Cons(b, ys') =>
      if a <= b then Cons(a, merge(xs', ys)) else Cons(b, merge(xs, ys'))
}

ghost predicate sorted(xs: List<int>) {
  match xs
  case Nil => true
  case Cons(a, ys) =>
    (forall y :: y in multiset_of(ys) ==> a <= y) && sorted(ys)
}

ghost function filter(g: int, xs: List<int>): List<int> {
  match xs
  case Nil => Nil
  case Cons(b, ys) => if g == b then Cons(b, filter(g, ys)) else filter(g, ys)
}

lemma append_Nil(xs: List<int>)
  ensures append(xs, Nil) == xs
{
}

lemma sorted_merge(xs: List<int>, ys: List<int>)
  requires sorted(xs) && sorted(ys)
  ensures sorted(merge(xs, ys))
{
}

lemma filter_append_notBelow(g: int, b: int, xs: List<int>, ys: List<int>)
  requires sorted(xs)
  requires xs.Cons? ==> !(xs.head <= b)
  ensures filter(g, Cons(b, append(xs, ys))) == filter(g, append(xs, Cons(b, ys)))
{
}

lemma stable_merge(g: int, xs: List<int>, ys: List<int>)
  requires sorted(xs)
  ensures filter(g, merge(xs, ys)) == filter(g, append(xs, ys))
{
  match xs {
    case Nil =>
    case Cons(a, xs') =>
      match ys {
        case Nil =>
          append_Nil(xs);
        case Cons(b, ys') =>
          if a <= b {
          } else {
            stable_merge(g, xs, ys');
            filter_append_notBelow(g, b, xs, ys');
          }
      }
  }
}
",
        "manual-triggers synthesizes triggers for compiler IHs, MultiSet#Union membership, and empty-if branching lemmas",
    );
}

#[test]
fn explicit_decreases_expr_lemma_induction() {
    assert_verify_ok(
        &["--manual-triggers"],
        r"
datatype List<T> = Nil | Cons(head: T, tail: List<T>)

ghost function length<T>(xs: List<T>): nat {
  match xs
  case Nil => 0
  case Cons(_, ys) => 1 + length(ys)
}

function reduce(xs: List<int>): int {
  match xs
  case Nil => 0
  case Cons(h, t) => h + reduce(t)
}

function step(xs: List<int>): List<int>
  requires xs.Cons? && xs.tail.Cons?
  ensures length(step(xs)) < length(xs)
  ensures step(xs).Cons?
  ensures reduce(step(xs)) == reduce(xs)
{
  Cons(xs.head + xs.tail.head, xs.tail.tail)
}

function fold_steps(xs: List<int>): int
  requires xs.Cons?
  decreases length(xs)
{
  if xs.tail == Nil then xs.head else fold_steps(step(xs))
}

lemma fold_steps_sum(xs: List<int>)
  requires xs.Cons?
  ensures fold_steps(xs) == reduce(xs)
  decreases length(xs)
{
  if xs.tail != Nil {
    assert length(step(xs)) < length(xs);
  }
}
",
        "lemma with explicit decreases expr like decreases length(xs) synthesizes well-founded IH",
    );
}

#[test]
fn ordinal_limit_and_least_predicate_lemma() {
    assert_verify_ok(
        &["--manual-triggers"],
        r"
datatype com = Skip | Seq(com, com)

least predicate reaches(c: com, s: int, t: int) {
  match c
  case Skip => s == t
  case Seq(c0, c1) => exists m :: reaches(c0, s, m) && reaches(c1, m, t)
}

lemma LimitWitness(k: ORDINAL, c: com, s: int, t: int)
  requires k.IsLimit && 0 < k && reaches#[k](c, s, t)
  ensures exists m :: m < k && reaches#[m](c, s, t)
{
}

lemma NotLimitOffsetPos(k: ORDINAL)
  requires !k.IsLimit
  ensures k.Offset > 0
{
}

least lemma ReachesIdentity(c: com, s: int, t: int)
  requires reaches(c, s, t)
  ensures c == Skip ==> s == t
{
}

lemma ReachesDetAux(k: ORDINAL, k': ORDINAL, c: com, s: int, t: int, t': int)
  requires reaches#[k](c, s, t) && reaches#[k'](c, s, t')
  ensures t == t'
{
}
",
        "ORD#IsLimit equivalence, limit-ordinal least predicate witness, least lemma IH, and ORDINAL auto-induction",
    );
}

#[test]
fn existential_map_semi_associativity() {
    assert_verify_ok(
        &["--manual-triggers"],
        r"
datatype com = Skip | Seq(com, com)
type state = map<string, int>

least predicate big_step(c: com, s: state, t: state) {
  match c
  case Skip => s == t
  case Seq(c0, c1) => exists s' :: big_step(c0, s, s') && big_step(c1, s', t)
}

lemma SemiAssociativity(c0: com, c1: com, c2: com, s: state, t: state)
  ensures big_step(Seq(Seq(c0, c1), c2), s, t) == big_step(Seq(c0, Seq(c1, c2)), s, t)
{
}
",
        "$IsMap existential quantifier binder guard enables E-matching for Seq semi-associativity over maps",
    );
}

#[test]
fn map_comprehension_quantifier_guard() {
    assert_verify_ok(
        &[],
        r"
ghost function M1(f: map<int, bool>, i: int): bool

ghost function M2(f: map<int, bool>, i: int): bool
{
  M1(map j | j in f :: f[j], i)
}

lemma L(f: map<int, bool>, i: int)
  requires i in f
  requires M2(f, i)
  requires forall j: int, f: map<int, bool> :: M1(f, j) == (j in f && f[j])
{
  assert f[i];
}
",
        "map comprehension establishes $IsMap closure so quantified map axioms still instantiate",
    );
}

#[test]
fn batched_cold_verify_reports_exact_single_failure() {
    let src = r"
method Ok1(x: int) returns (y: int) ensures y == x + 1 { y := x + 1; }
method Ok2(x: int) returns (y: int) ensures y >= x { y := if x >= 0 then x else x + 1; }
method Ok3(s: seq<int>) returns (n: int) ensures n == |s| { n := |s|; }
method Ok4(a: int, b: int) returns (m: int) ensures m >= a && m >= b { m := if a >= b then a else b; }
method Bad(x: int) {
  assert x > 0;
}
";
    let (exit, out_s) = verify_src(&[], src);
    assert_eq!(exit, ExitValue::VerificationError, "out={out_s}");
    assert!(out_s.contains("4 verified, 1 error"), "out={out_s}");
    assert!(
        out_s.contains("assertion could not be proved"),
        "out={out_s}"
    );
}

#[test]
fn batched_cold_verify_catches_false_postcondition_used_by_caller() {
    let src = r"
function Bad(x: int): int
  ensures false
{
  x
}

lemma Caller(x: int)
  ensures Bad(x) == 0
{}

lemma Helper1(x: int)
  ensures x + 0 == x
{}

lemma Helper2(x: int)
  ensures x * 1 == x
{}
";
    let (exit, out_s) = verify_src(&[], src);
    assert_eq!(exit, ExitValue::VerificationError, "out={out_s}");
    assert!(out_s.contains("1 error"), "out={out_s}");
}

#[test]
fn batched_cold_verify_reveal_consistency() {
    let src = r"
ghost function A(): int
  ensures A() == 5
{
  reveal_B();
  6
}

ghost function {:opaque} B(): int
  ensures B() == 5
{
  A()
}
";
    let (exit, out_s) = verify_src(&[], src);
    assert_eq!(exit, ExitValue::VerificationError, "out={out_s}");
    assert!(out_s.contains("1 verified, 1 error"), "out={out_s}");
}

#[test]
fn datatype_ctor_and_field_same_name_verifies() {
    let src = r"
datatype DecimalResult = ok(value: int) | error(error: int)

lemma CheckCollision()
{
  var r := error(7);
  assert r.error?;
  assert r.error == 7;
  var r2 := r.(error := 9);
  assert r2.error == 9;
}
";
    let (exit, out_s) = verify_src(&[], src);
    assert_eq!(exit, ExitValue::Success, "out={out_s}");
    assert!(out_s.contains("1 verified, 0 errors"), "out={out_s}");
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn non_recursive_ensures_self_ref_does_not_trigger_bogus_induction() {
    let src = r#"
function {:axiom} Lower(s: string): string
  ensures |Lower(s)| == |s|

function Kind(columnType: string): string
{
  var t := Lower(columnType);
  if t in ["int", "integer", "smallint"] then
    "integer"
  else if t == "bool" || t == "boolean" then
    "boolean"
  else if (|t| >= |"geometry("| && t[..|"geometry("|] == "geometry(") then
    "geometry"
  else if (|t| >= |"geometry"| && t[..|"geometry"|] == "geometry") then
    var rest := t[8..];
    var sub := if |rest| >= 1 && rest[..1] == "_" then rest[1..] else rest;
    if sub in ["point", "polygon"] then sub else "string"
  else
    "string"
}

lemma KindEnsures(columnType: string)
  ensures Kind(columnType) in ["integer", "boolean", "geometry", "point", "polygon", "string"]
  ensures (Kind(columnType) == "boolean") <==> (Lower(columnType) == "bool" || Lower(columnType) == "boolean")
{
}
"#;
    let (exit, out_s) = verify_src(&["--verification-time-limit:10"], src);
    assert_eq!(exit, ExitValue::Success, "out={out_s}");
    assert!(out_s.contains("0 errors"), "out={out_s}");
}

#[test]
fn while_invariant_match_option_string_char_cast_verifies() {
    let src = r"
datatype Option<T> = None | Some(value: T)

method IssueTitle(markdown: string) returns (res: Option<string>)
  ensures match res {
    case Some(s) => forall k: int :: 0 <= k ==> k < |s| ==> (s[k] as int) != 96
    case None => true
  }
{
  var found := None;
  var i := 0;
  while i < |markdown|
    invariant 0 <= i <= |markdown|
    invariant match found {
      case Some(s) => forall k: int :: 0 <= k ==> k < |s| ==> (s[k] as int) != 96
      case None => true
    }
  {
    i := i + 1;
  }
  return found;
}
";
    let (exit, out_s) = verify_src(&["--unicode-char:false", "--allow-deprecation"], src);
    assert_eq!(exit, ExitValue::Success, "out={out_s}");
    assert!(out_s.contains("2 verified, 0 errors"), "out={out_s}");
}

/// Pinned Dafny cannot complete these valid implications with its default
/// arithmetic solver. Solver 6 proves both, and the false variants still fail.
fn check_real_postconditions(src: &str, wrong: &str, diagnostic: &str) {
    assert_ne!(src, wrong);
    let selected =
        |n: u32, text: &str| format!("module {{:z3ArithmeticSolver {n}}} Selected {{{text}}}");
    let (exit, out_s) = verify_src(&[], &selected(6, src));
    assert_eq!(exit, ExitValue::Success, "out={out_s}");
    assert_eq!(
        out_s,
        "\nDafny program verifier finished with 3 verified, 0 errors\n"
    );
    for program in [
        src,
        &selected(2, src),
        wrong,
        &selected(2, wrong),
        &selected(6, wrong),
    ] {
        let (exit, out) = verify_src(&["--show-snippets:false"], program);
        assert_eq!(exit, ExitValue::VerificationError, "{program}\n{out}");
        assert_eq!(out, diagnostic, "{program}");
    }

    // Only the new method needs the wide-integer safety setting. Its
    // siblings must still produce Dafny's ordinary arithmetic diagnostic.
    let wide = format!(
        "method Large(x: int) {{ assert x + {} > x; }}",
        "9".repeat(330)
    );
    let combined = format!("{src}{wide}\n");
    for program in [&combined, &selected(2, &combined)] {
        let (exit, out) = verify_src(&["--cores=1", "--show-snippets:false"], program);
        assert_eq!(exit, ExitValue::VerificationError, "{out}");
        assert_eq!(out, diagnostic.replace("2 verified", "3 verified"));
    }
}

#[test]
fn real_division_scale_at_ensures_verifies() {
    let src = r"
function ScaleAt(eye: real, depth: real): real
  requires (eye + depth) != (0 as real)
{
  eye / (eye + depth)
}

lemma ScaleAtEnsures(eye: real, depth: real)
  requires (eye + depth) != (0 as real)
  ensures (ScaleAt(eye, depth) * (eye + depth)) == eye
  ensures (eye > (0 as real)) ==> (depth > (0 as real)) ==> (((0 as real) < ScaleAt(eye, depth)) && (ScaleAt(eye, depth) < (1 as real)))
  ensures (eye > (0 as real)) ==> ((0 as real) < depth) ==> (depth <= eye) ==> (ScaleAt(eye, depth) >= 0.5)
{
}
";
    // eye == depth == 1 gives exactly 0.5.
    check_real_postconditions(
        src,
        &src.replace(">= 0.5", "> 0.5"),
        "\
<stdin>(13,0): Error: a postcondition could not be proved on this return path
<stdin>(12,100): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 2 verified, 1 error
",
    );
}

#[test]
fn real_seq_chroma_ensures_verifies() {
    let src = r"
function Chroma(colour: seq<real>): seq<real>
  requires |colour| == 3
{
  var mean := ((colour[0] + colour[1]) + colour[2]) / (3 as real);
  var scale := if mean == (0 as real) then (1 as real) else mean;
  [colour[0] / scale, colour[1] / scale, colour[2] / scale]
}

lemma ChromaEnsures(colour: seq<real>)
  requires |colour| == 3
  ensures |Chroma(colour)| == 3
  ensures ((colour[0] + colour[1] + colour[2]) != (0 as real)) ==> ((Chroma(colour)[0] + Chroma(colour)[1] + Chroma(colour)[2]) == (3 as real))
  ensures ((colour[0] + colour[1] + colour[2]) == (0 as real)) ==> (Chroma(colour) == colour)
{
}
";
    // The entries of [1.0, 1.0, 1.0] have normalized sum 3.
    check_real_postconditions(
        src,
        &src.replace("== (3 as real)", "== (2 as real)"),
        "\
<stdin>(15,0): Error: a postcondition could not be proved on this return path
<stdin>(13,128): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 2 verified, 1 error
",
    );
}

#[test]
fn pure_function_without_asserts_emits_no_spurious_wf_vc() {
    let src = r"
function MoneyAdd(a: int, b: int): int
  requires a >= 0 && b >= 0
{
  a + b
}

method Check() {
  var x := MoneyAdd(1, 2);
  assert x == 999;
}
";
    let (exit, out_s) = verify_src(&[], src);
    assert_eq!(exit, ExitValue::VerificationError, "out={out_s}");
    assert!(out_s.contains("0 verified, 1 error"), "out={out_s}");
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn assume_checks_definite_assignment_and_axiom_warnings() {
    let warning = "program contains an assume statement (to suppress this warning, annotate the statement with {:axiom})";
    let uninit = r"
method M() {
  var order_id: int;
  assume order_id == 1;
}
";
    let (exit, out_s) = verify_src(&["--allow-warnings"], uninit);
    assert_eq!(exit, ExitValue::VerificationError, "out={out_s}");
    assert!(out_s.contains(warning), "out={out_s}");
    assert!(out_s.contains("order_id"), "out={out_s}");
    assert!(out_s.contains("definite-assignment"), "out={out_s}");

    let bare = "method M() { assume true; }";
    let (exit_def, out_def) = resolve_src(bare, &[]);
    assert_eq!(exit_def, ExitValue::DafnyError, "out={out_def}");
    assert!(out_def.contains(warning), "out={out_def}");

    let (exit_allow_warn, out_allow_warn) = resolve_src(bare, &["--allow-warnings"]);
    assert_eq!(exit_allow_warn, ExitValue::Success, "out={out_allow_warn}");
    assert!(out_allow_warn.contains(warning), "out={out_allow_warn}");

    let (exit_allow_ax, out_allow_ax) = resolve_src(bare, &["--allow-axioms"]);
    assert_eq!(exit_allow_ax, ExitValue::Success, "out={out_allow_ax}");
    assert!(!out_allow_ax.contains(warning), "out={out_allow_ax}");

    let (exit_annot, out_annot) = resolve_src("method M() { assume {:axiom} true; }", &[]);
    assert_eq!(exit_annot, ExitValue::Success, "out={out_annot}");
    assert!(!out_annot.contains("Warning:"), "out={out_annot}");

    let (exit_cap, out_cap) = resolve_src("method M() { assume {:Axiom} true; }", &[]);
    assert_eq!(exit_cap, ExitValue::DafnyError, "out={out_cap}");
    assert!(out_cap.contains(warning), "out={out_cap}");
}

#[test]
fn large_seq_literal_const_verifies_and_checks_elements() {
    use std::fmt::Write as _;
    let mut entries = String::new();
    for i in 0..200 {
        if i > 0 {
            entries.push_str(", ");
        }
        let _ = write!(entries, "Entry(\"k{i}\", {i})");
    }
    let ok_src = format!(
        "datatype Entry = Entry(k: string, v: int)\nconst BIG: seq<Entry> := [{entries}]\n"
    );
    assert_verify_ok(&[], &ok_src, "large seq<Entry> literal");

    let mut nats = String::new();
    for i in 0..199 {
        if i > 0 {
            nats.push_str(", ");
        }
        nats.push_str(&i.to_string());
    }
    let ok_nat = format!("const BIG_NAT: seq<nat> := [{nats}, 199]\n");
    assert_verify_ok(&[], &ok_nat, "large valid seq<nat> literal");

    let bad_nat = format!("const BAD_NAT: seq<nat> := [{nats}, -1]\n");
    assert_verify_err(&[], &bad_nat, "large invalid seq<nat> literal");
}

#[test]
fn rejects_reserved_keywords_and_leading_underscore_declarations() {
    for kw in [
        "assigned",
        "colemma",
        "copredicate",
        "inductive",
        "nameonly",
        "replaces",
    ] {
        let (exit, out) = resolve_src(&format!("method M() {{ var {kw} := 1; }}"), &[]);
        assert_eq!(exit, ExitValue::DafnyError, "kw={kw} out={out}");
    }
    let (exit_assigned, out_assigned) =
        resolve_src("method M(a: array<int>) { assert assigned(a); }", &[]);
    assert_eq!(exit_assigned, ExitValue::Success, "out={out_assigned}");

    for bad in [
        "method M() { var _x := 1; }",
        "method M(_x: int) {}",
        "method M(_: int) {}",
        "datatype _D = A",
        "const _c: int := 1",
        "function _f(): int { 1 }",
        "method _M() {}",
        "module _M {}",
        "datatype D<_T> = A(_T)",
    ] {
        let (exit, out) = resolve_src(bad, &[]);
        assert_eq!(exit, ExitValue::DafnyError, "src={bad} out={out}");
        assert!(
            out.contains("cannot declare identifier beginning with underscore"),
            "src={bad} out={out}"
        );
    }

    for ok in [
        "method M() { var _ := 1; }",
        "datatype D = A(_x: int) method M(d: D) { var y := d._x; }",
        "function F(): int -> int { _ => 1 }",
        "datatype D = A(int) function F(d: D): int { match d { case A(_) => 1 } }",
    ] {
        let (exit, out) = resolve_src(ok, &[]);
        assert_eq!(exit, ExitValue::Success, "src={ok} out={out}");
    }
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn recursive_option_datatype_does_not_loop_with_multi_trigger_disjunctivity() {
    let src = r"
datatype Option<T> = None | Some(value: T)
datatype Node = Node(
  a: Option<Node>, b: Option<Node>, c: Option<Node>, d: Option<Node>,
  e: Option<Node>, f: Option<Node>, g: Option<Node>, h: Option<Node>
)
datatype Cursor = Cursor(words: seq<string>, index: int)
function {:axiom} peek(c: Cursor, offset: int): string
  requires 0 <= c.index && 0 <= offset
  ensures c.index + offset < |c.words| ==> peek(c, offset) == c.words[c.index + offset]
  ensures c.index + offset >= |c.words| ==> peek(c, offset) == []
function next(c: Cursor): Cursor
  requires 0 <= c.index <= |c.words|
  ensures next(c).words == c.words
  ensures c.index < |c.words| ==> next(c).index == c.index + 1
{
  Cursor(c.words, if c.index < |c.words| then c.index + 1 else c.index)
}
method Check(n: Node, c: Cursor) returns (r: Cursor)
  requires 0 <= c.index <= |c.words|
  ensures peek(c, 1) == [] ==> c.index + 2 <= |c.words| ==> r.index == c.index + 1
{
  r := next(c);
}
";
    assert_verify_ok(
        &["--verification-time-limit:10"],
        src,
        "recursive Option<Node> multi-trigger disjunctivity",
    );
}

#[test]
fn rejects_unknown_and_duplicate_datatype_update_members() {
    let (exit, out) = resolve_src(
        "datatype D = D(x: int)\nmethod M(d: D) { var d2 := d.(y := 1); }",
        &[],
    );
    assert_eq!(exit, ExitValue::DafnyError, "out={out}");
    assert!(
        out.contains("member 'y' does not exist in datatype 'D'"),
        "out={out}"
    );

    let (exit, out) = resolve_src(
        "datatype D = D(x: int)\nmethod M(d: D) { var d2 := d.(x := 1, x := 2); }",
        &[],
    );
    assert_eq!(exit, ExitValue::DafnyError, "out={out}");
    assert!(out.contains("duplicate update member 'x'"), "out={out}");

    let (exit, out) = resolve_src("method M(x: int) { var y := x.(a := 1); }", &[]);
    assert_eq!(exit, ExitValue::DafnyError, "out={out}");
    assert!(
        out.contains("datatype update expression requires a root expression of a datatype"),
        "out={out}"
    );
}

#[test]
fn enforces_dafny_411_ordering_operand_rules() {
    for bad in [
        r#"method M() { var b := "a" >= "b"; }"#,
        r#"method M() { var b := "a" > "b"; }"#,
        "method M() { var b := [1] >= [2]; }",
        "method M() { var b := true < false; }",
        "datatype D = A(x: int) method M(a: D, b: D) { var r := a <= b; }",
        "method M(a: (int, int), b: (int, int)) { var r := a <= b; }",
    ] {
        let (exit, out) = resolve_src(bad, &[]);
        assert_eq!(exit, ExitValue::DafnyError, "bad={bad} out={out}");
        assert!(out.contains("arguments to"), "bad={bad} out={out}");
    }

    for ok in [
        r#"method M() { var b := "a" < "b"; }"#,
        r#"method M() { var b := "a" <= "b"; }"#,
        "method M() { var b := [1] < [2]; }",
        "datatype D = A(x: int) method M(a: D, b: D) { var r := a < b; }",
        "method M(a: (int, int), b: (int, int)) { var r := a > b; }",
    ] {
        let (exit, out) = resolve_src(ok, &[]);
        assert_eq!(exit, ExitValue::Success, "ok={ok} out={out}");
    }
}

#[test]
fn rejects_cardinality_on_non_finite_collection_types() {
    for bad in [
        "method M(x: int) { var n := |x|; }",
        "method M(s: iset<int>) { var n := |s|; }",
        "method M(m: imap<int, int>) { var n := |m|; }",
        "method M(b: bool) { var n := |b|; }",
    ] {
        let (exit, out) = resolve_src(bad, &[]);
        assert_eq!(exit, ExitValue::DafnyError, "bad={bad} out={out}");
        assert!(
            out.contains("size operator expects a collection argument"),
            "bad={bad} out={out}"
        );
    }

    for ok in [
        "method M(s: set<int>) { var n := |s|; }",
        "method M(q: seq<int>) { var n := |q|; }",
        r#"method M() { var n := |"hi"|; }"#,
        "method M(ms: multiset<int>) { var n := |ms|; }",
        "method M(m: map<int, int>) { var n := |m|; }",
    ] {
        let (exit, out) = resolve_src(ok, &[]);
        assert_eq!(exit, ExitValue::Success, "ok={ok} out={out}");
    }
}

#[test]
fn inproc_z3_forwards_smt_prefixed_solver_option() {
    let src = r"
lemma PushUpCastIntoLShift(v: bv64, idx: nat)
  requires idx <= 64
  requires v as bv128 << idx < 1 << 64
  ensures (v as bv128 << idx) as bv64 == v as bv64 << idx
{}
";
    assert_verify_ok(
        &[
            "--verification-time-limit:15",
            "--isolate-assertions",
            "--solver-option=O:smt.arith.solver=6",
        ],
        src,
        "smt.arith.solver=6 forwarded to in-process Z3",
    );
}

#[test]
fn least_predicate_prefix_prunes_unrelated_and_fails_fast() {
    struct TempFile(std::path::PathBuf);
    impl Drop for TempFile {
        fn drop(&mut self) {
            let _ = std::fs::remove_file(&self.0);
        }
    }
    let src = r"
datatype Cmd = Inc | Seq(Cmd, Cmd) | Repeat(Cmd)

least predicate BigStep(c: Cmd, s: int, t: int) {
  match c
  case Inc => t == s + 1
  case Seq(a, b) => exists m :: BigStep(a, s, m) && BigStep(b, m, t)
  case Repeat(body) => s == t || exists m :: BigStep(body, s, m) && BigStep(c, m, t)
}

least predicate UnrelatedPred[nat](c: Cmd, s: int) {
  match c
  case Inc => s == 0
  case Seq(a, b) => UnrelatedPred(a, s) && UnrelatedPred(b, s)
  case Repeat(body) => UnrelatedPred(body, s)
}

least lemma {:induction false} MonotonicNoInd(c: Cmd, s: int, t: int)
  requires BigStep(c, s, t)
  ensures s <= t
{}
";
    let log_guard = TempFile(
        std::env::temp_dir().join(format!("bayleaf-least-prune-{}.smt2", std::process::id())),
    );
    let log_path = &log_guard.0;
    let log_arg = format!("--solver-log={}", log_path.display());
    let opts = parse_cli_args([
        "verify",
        "--no-cache",
        "--verification-time-limit:10",
        &log_arg,
        "--stdin",
    ])
    .expect("parse verify args");
    let mut out_buf = Vec::new();
    let start = std::time::Instant::now();
    let exit = run_with_options(&opts, Some(src.to_owned()), &mut out_buf);
    let elapsed = start.elapsed();
    let out = String::from_utf8_lossy(&out_buf).into_owned();
    let smt2 = std::fs::read_to_string(log_path).unwrap_or_default();
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    assert!(
        elapsed.as_secs() < 5,
        "failing least lemma took {elapsed:?}: {out}"
    );
    let mono_vc = smt2
        .split("; --- ")
        .find(|sec| {
            sec.lines()
                .next()
                .is_some_and(|hdr| hdr.contains("MonotonicNoInd"))
        })
        .expect("missing MonotonicNoInd VC in solver log");
    assert!(
        !mono_vc.contains("UnrelatedPred"),
        "BigStep VC leaked UnrelatedPred via ORD:\n{mono_vc}"
    );
}

#[test]
fn mixed_bv64_bv128_shift_verifies_fast_without_isolate() {
    let src = r"
lemma PushUpCastIntoLShift(v: bv64, idx: nat)
  requires idx <= 64
  requires v as bv128 << idx < 1 << 64
  ensures (v as bv128 << idx) as bv64 == v as bv64 << idx
{}
";
    let start = std::time::Instant::now();
    assert_verify_ok(
        &["--no-cache", "--verification-time-limit:10"],
        src,
        "mixed bv64/bv128 shift verifies cleanly without --isolate-assertions",
    );
    assert!(
        start.elapsed().as_secs() < 5,
        "mixed bv shift took {:?}",
        start.elapsed()
    );
}

#[test]
fn single_ghost_tuple_and_exported_synonym_verify_without_smt_errors() {
    let src = r"
module A {
  export Spec provides T, f
  type T = T2
  datatype T2 = C(x: T2) | N
  ghost function f(x: T, y: int): T { if y <= 0 then x else f(x, y - 1) }
}
module B {
  import A`Spec
  ghost function h(x: A.T): A.T { A.f(x, 1) }
}
method GhostTuple() {
  var (y) := (ghost 123);
  assert y == 123;
}
";
    assert_verify_ok(
        &["--no-cache"],
        src,
        "1-tuple ghost projection and abstractly exported synonym",
    );
}

#[test]
fn expression_bind_destructures_tuple_result() {
    let src = r"
datatype Result<T> = Success(value: T) | Failure {
  predicate IsFailure() { Failure? }
  function PropagateFailure<U>(): Result<U> requires Failure? { Failure }
  function Extract(): T requires Success? { value }
}
function Pair(n: int): Result<(int, int)> { Success((n, n + 1)) }
function UsePair(n: int): Result<int> {
  var (a, b) :- Pair(n);
  Success(a + b)
}
lemma Check() ensures UsePair(2) == Success(5) {}
";
    assert_verify_ok(
        &["--no-cache"],
        src,
        "expression-level :- tuple destructuring",
    );
}

#[test]
fn proof_obligations_conversions_ordinals_rotates_and_for_bounds() {
    for (name, src) in [
        ("ord_to_int", "function F(o: ORDINAL): int { o as int }"),
        ("int_to_ord", "function F(i: int): ORDINAL { i as ORDINAL }"),
        ("real_to_int", "function F(r: real): int { r as int }"),
        ("rotate_neg", "function F(b: bv2): bv2 { b.RotateLeft(-1) }"),
        ("rotate_hi", "function F(b: bv2): bv2 { b.RotateLeft(3) }"),
        ("for_bounds", "method M() { for _ := 1 to 0 {} }"),
        ("arr_empty", "method M<T>() { var a := new T[1]; }"),
        ("arr_init_len", "method M() { var a := new int[1] []; }"),
        (
            "dt_update",
            "datatype D = D0(n: nat) | D1 method M(d: D) { var _ := d.(n := 0); }",
        ),
        (
            "forall_uniq",
            "method M(a: array<int>) modifies a { forall i | 0 <= i < a.Length { a[0] := i; } }",
        ),
        (
            "expect_msg",
            "datatype O = None | Some(get: int) method M(x: O) { expect x.Some?, x.get; }",
        ),
        (
            "lambda_eq",
            "lemma L() { var f: nat -> int := (x: nat) => x; var g: int -> int := (x: int) => x; assert f == g; }",
        ),
    ] {
        let opts = parse_cli_args(["verify", "--no-cache", "--stdin"]).expect("opts");
        let mut buf = Vec::new();
        let exit = run_with_options(&opts, Some(src.to_owned()), &mut buf);
        assert_eq!(
            exit,
            ExitValue::VerificationError,
            "{name} should fail verification; out={}",
            String::from_utf8_lossy(&buf)
        );
    }
}

#[test]
fn hide_reveal_constants_and_call_by_and_auto_reveal_depth() {
    let hide_const = r"
const someConst: nat := 10
method Constant() {
  hide *;
  assert someConst >= 0;
  assert someConst > 8;
  reveal someConst;
  assert someConst > 9;
}
";
    let opts = parse_cli_args(["verify", "--no-cache", "--stdin"]).expect("opts");
    let mut buf = Vec::new();
    let exit = run_with_options(&opts, Some(hide_const.to_owned()), &mut buf);
    // Matches Dafny nightly's RevealedAnalysis: `reveal someConst` makes it visible in the VC part.
    assert_eq!(
        exit,
        ExitValue::Success,
        "hide * const with later reveal matches Dafny; out={}",
        String::from_utf8_lossy(&buf)
    );

    let call_by = r"
predicate P() { true }
method NeedsP() requires P() {}
method M() ensures P() {
  hide P;
  NeedsP() by { reveal P(); }
  assert P();
}
";
    buf.clear();
    let exit = run_with_options(&opts, Some(call_by.to_owned()), &mut buf);
    // Matches Dafny nightly's RevealedAnalysis: `reveal P()` makes it visible in the VC part.
    assert_eq!(
        exit,
        ExitValue::Success,
        "call by reveal matches Dafny; out={}",
        String::from_utf8_lossy(&buf)
    );

    let depth_fail = r"
function f(): bool { true }
function g(): bool { f() }
function h(): bool { g() }
function i(): bool { h() }
function {:autoRevealDependencies 3} p(): (r: bool) ensures r { i() }
";
    let auto_opts = parse_cli_args([
        "verify",
        "--no-cache",
        "--default-function-opacity",
        "autoRevealDependencies",
        "--stdin",
    ])
    .expect("auto opts");
    buf.clear();
    let exit = run_with_options(&auto_opts, Some(depth_fail.to_owned()), &mut buf);
    assert_eq!(
        exit,
        ExitValue::VerificationError,
        "autoRevealDependencies depth 3 must fail on depth-4 chain; out={}",
        String::from_utf8_lossy(&buf)
    );
}

#[test]
fn flow_sensitive_hide_reveal_scoping() {
    let cases = [
        (
            "mafter",
            "function P(x: int): bool { true }\nmethod F(x: int) {\n  hide *;\n  if x == 0 { reveal P; } else { }\n  assert P(0);\n}\n",
            ExitValue::VerificationError,
        ),
        (
            "mloop",
            "function P(x: int): bool { true }\nmethod F(x: int) {\n  hide *;\n  var i := 0;\n  while i < x { reveal P; i := i + 1; }\n  assert P(0);\n}\n",
            ExitValue::VerificationError,
        ),
        (
            "only",
            "function P(x: int): bool { true }\nfunction F(x: int): int {\n  hide *;\n  var y := match x { case 0 => 1 case _ => assert P(0); 2 };\n  y\n}\n",
            ExitValue::VerificationError,
        ),
        (
            "plain",
            "function P(x: int): bool { true }\nfunction F(x: int): int {\n  hide *;\n  assert P(0); 2\n}\n",
            ExitValue::VerificationError,
        ),
        (
            "mhide",
            "function P(x: int): bool { true }\nmethod F(x: int) {\n  if x == 0 { hide *; } else { }\n  assert P(0);\n}\n",
            ExitValue::Success,
        ),
    ];
    let opts = parse_cli_args(["verify", "--no-cache", "--stdin"]).expect("opts");
    let mut buf = Vec::new();
    for (name, src, expected) in cases {
        buf.clear();
        let exit = run_with_options(&opts, Some(src.to_owned()), &mut buf);
        assert_eq!(
            exit,
            expected,
            "{name}: out={}",
            String::from_utf8_lossy(&buf)
        );
    }
}

#[test]
fn unannotated_lambda_param_widens_nat_to_int() {
    let src = r"
datatype List<T> = Nil | Cons(head: T, tail: List<T>)

function length<T>(xs: List<T>): nat {
  match xs
  case Nil => 0
  case Cons(_, tail) => 1 + length(tail)
}

function foldl<A, B>(f: (B, A) -> B, b: B, xs: List<A>): B {
  match xs
  case Nil => b
  case Cons(head, tail) => foldl(f, f(b, head), tail)
}

lemma FoldL_Property_inv_f<A, B>(inv: (B, List<A>) -> bool, f: (B, A) -> B, b: B, xs: List<A>)
  requires forall x, ys, acc :: inv(acc, Cons(x, ys)) ==> inv(f(acc, x), ys)
  requires inv(b, xs)
  ensures inv(foldl(f, b, xs), Nil)
{
}

lemma FoldingIncL(xs: List<int>)
  ensures foldl((b, _) => b + 1, 0, xs) == length(xs)
{
  var inv := (b, ys) => b + length(ys) == length(xs);
  var inc := (b, _) => b + 1;
  var _ := foldl(inc, 0, xs);
  FoldL_Property_inv_f(inv, inc, 0, xs);
}
";
    assert_verify_ok(
        &["--no-cache", "--induction", "3"],
        src,
        "unannotated lambda binder b in b + length(ys) widens to int",
    );
}

#[test]
fn multiset_difference_intersection_disjoint_and_cardinality() {
    let src = r"
method CheckMultiSets(a: multiset<int>, b: multiset<int>) {
  var ms := multiset{1, 1, 1};
  var ms2 := multiset{3};
  assert ((ms - multiset{1}) - multiset{1}) != multiset{};
  assert ((ms - multiset{1}) - multiset{1}) - multiset{1} == multiset{};
  assert ms2 - ms == ms2;
  assert ms - multiset{1} == multiset{1, 1};
  assert !(multiset{1} !! multiset{1});
  assert ms !! ms2;
  assert (ms * multiset{1, 3}) == multiset{1};
  assert |ms - multiset{1}| == 2;
  assert |a - b| + |b - a| + 2 * |a * b| == |a + b|;
}
";
    assert_verify_ok(
        &["--no-cache"],
        src,
        "multiset difference, intersection, disjoint, and cardinality",
    );
}

#[test]
fn finite_multiset_observations_keep_duplicates_copies_and_saturation() {
    let src = r"method Observe() {
  var x := multiset{0, -2, -2};
  var saved := x;
  x := x + multiset{0, 9};
  assert saved[-2] == 2 && saved[0] == 1;
  assert multiset{0, 0} <= x;
  assert x - multiset{0, -2, -2, -2} == multiset{9, 0};
  assert saved * x == multiset{-2, 0, -2};
  assert (x - saved) !! multiset{-2};
}";
    assert_verify_ok(&[], src, "project multiplicities on both finite supports");
    let bad = src.replace("multiset{9, 0}", "multiset{9, 0, 7}");
    let (exit, out) = verify_src(&[], &bad);
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    assert!(
        out.contains("<stdin>(7,2): Error: assertion could not be proved"),
        "{out}"
    );
    assert!(out.contains("0 verified, 1 error"), "{out}");
}

#[test]
fn finite_multiset_observations_do_not_replace_symbolic_values() {
    for (src, line) in [
        (
            r"method Replace(change: bool, i: int) {
  var bag := multiset{3};
  if change { bag := multiset{i}; }
  assert bag == multiset{3};
}",
            4,
        ),
        (
            r"method Counts(a: multiset<int>, b: multiset<int>)
  requires a == multiset{7} && b == multiset{7}
{
  var ms := multiset{1, 1, 1};
  assert ms - multiset{1} == multiset{1, 1};
  assert |a - b| + |b - a| + 3 * |a * b| == |a + b|;
}",
            6,
        ),
    ] {
        let (exit, out) = verify_src(&[], src);
        assert_eq!(exit, ExitValue::VerificationError, "{out}");
        assert!(
            out.contains(&format!(
                "<stdin>({line},2): Error: assertion could not be proved"
            )),
            "{out}"
        );
        assert!(out.contains("0 verified, 1 error"), "{out}");
    }
}

#[test]
fn runtime_ref_type_tags_and_opaque_param_soundness() {
    let ok_src = r"
class Node {}
class Stack {}
class CP<T, U> {}
class Holder {
  var n: set<Node?>
  method M(v: Stack) {
    var n': set<object?> := n;
    assert v !in n';
  }
  method A0(a: CP?<int, Holder>, b: CP?<int, object>) {
    var x: object? := a;
    var y: object? := b;
    assert x == y ==> x == null;
  }
  method A1(a: CP?<int, Holder>) {
    var x: object? := a;
    assert forall b: CP?<int, Stack> {:nowarn} :: x == b ==> b == null;
  }
}
method Aliasing(a: array<(int, int)>, b: array<(int, int, ghost int)>, c: array<(int, ghost int)>) {
  assert a as object != b;
  assert a as object != c;
}
";
    assert_verify_ok(
        &["--no-cache"],
        ok_src,
        "concrete array and class runtime ref type tags",
    );

    let opaque_src = r"
abstract module OpaqueTypes {
  type P<A>
  method DifferentTypes(a: array<P<int>>, b: array<P<bool>>)
    ensures a != b as object
  {}
}
";
    assert_verify_err(
        &["--no-cache"],
        opaque_src,
        "unrefined opaque type parameter must not be assumed distinct",
    );
}

#[test]
fn induction_refutation_let_such_that_and_wide_bv_char_fail_fast() {
    let ind_src = r"
datatype Tree<T> = Leaf(T) | Branch(Tree<T>, Tree<T>)
ghost function LeafCount<G>(tree: Tree<G>): int {
  match tree
  case Leaf(_) => 1
  case Branch(l, r) => LeafCount(l) + LeafCount(r)
}
method NotATheorem0<T>(tree: Tree<T>) {
  assert forall t: Tree<T> {:induction} :: LeafCount(t) % 2 == 1;
}
";
    let opts = parse_cli_args([
        "verify",
        "--no-cache",
        "--verification-time-limit:20",
        "--stdin",
    ])
    .expect("opts");
    let mut buf = Vec::new();
    let exit = run_with_options(&opts, Some(ind_src.to_owned()), &mut buf);
    let out = String::from_utf8_lossy(&buf);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    assert!(out.contains("assertion could not be proved"), "out={out}");
    assert!(!out.contains("timed out"), "out={out}");

    let lst_src = r"
function fSetToSeq<T>(t: set<T>): seq<T> {
  if |t| == 0 then []
  else
    var e :| e in t;
    [e] + fSetToSeq(t - {e})
}
";
    let lst_opts = parse_cli_args([
        "verify",
        "--no-cache",
        "--isolate-assertions",
        "--verification-time-limit:20",
        "--stdin",
    ])
    .expect("lst opts");
    buf.clear();
    let exit = run_with_options(&lst_opts, Some(lst_src.to_owned()), &mut buf);
    let out = String::from_utf8_lossy(&buf);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    assert!(
        out.contains("value of a let-such-that expression must be uniquely determined"),
        "out={out}"
    );
    assert!(!out.contains("timed out"), "out={out}");

    let bv_src = r"
type NotSpace = ch: char | ch != ' '
method CharBigBv(big: bv1024) returns (nr: NotSpace) {
  nr := big as NotSpace;
}
";
    buf.clear();
    let exit = run_with_options(&opts, Some(bv_src.to_owned()), &mut buf);
    let out = String::from_utf8_lossy(&buf);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    assert!(
        out.contains("bit-vector value to be converted could not be proved to fit in NotSpace"),
        "out={out}"
    );
    assert!(!out.contains("timed out"), "out={out}");
}

#[test]
fn auto_init_out_param_and_multi_binder_reads_comprehension() {
    let src = r"
datatype Term = S | K | Apply(car: Term, cdr: Term)
lemma PartialOut(t: Term) returns (r: Term, u: Term)
  ensures r == t
{
  if t == S { u := K; }
  r := t;
}
function Max(x: int, y: int): int { if x > y then x else y }
function MaxF<T(!new)>(f: T ~> int, ts: seq<T>, default: int): int
  reads set x, y | x in ts && y in f.reads(x) :: y
  requires forall t: T | t in ts :: f.requires(t)
{
  if ts == [] then default
  else Max(f(ts[0]), MaxF(f, ts[1..], default))
}
";
    assert_verify_ok(
        &["--no-cache", "--relax-definite-assignment"],
        src,
        "auto-init out-param on partial path and multi-binder set comprehension reads",
    );
}

#[test]
fn plain_datatype_skips_redundant_type_asserts_but_refinements_still_checked() {
    let ok_src = r"
datatype Rec = Rec(a: int, b: string)
datatype World = World(items: map<int, Rec>)
method Update(w: World, k: int, r: Rec) returns (w2: World)
  ensures k in w2.items
{
  var r2 := r;
  var m := w.items[k := r2];
  w2 := World(m);
}
";
    assert_verify_ok(
        &["--no-cache"],
        ok_src,
        "plain datatype assignment/call without redundant $Is_* checks",
    );

    let bad_nat_src = r"
datatype WithNat = WithNat(n: nat)
method Bad(x: int) returns (w: WithNat) {
  w := WithNat(x);
}
";
    let opts = parse_cli_args([
        "verify",
        "--no-cache",
        "--verification-time-limit:10",
        "--stdin",
    ])
    .expect("opts");
    let mut buf = Vec::new();
    let exit = run_with_options(&opts, Some(bad_nat_src.to_owned()), &mut buf);
    let out = String::from_utf8_lossy(&buf);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    assert!(
        out.contains("value does not satisfy the subset constraints of 'nat'"),
        "out={out}"
    );

    let bad_sub_src = r"
type Pos = x: int | x > 0 witness 1
datatype Boxed = Boxed(p: Pos)
method Bad(x: int) returns (b: Boxed) {
  b := Boxed(x);
}
";
    buf.clear();
    let exit = run_with_options(&opts, Some(bad_sub_src.to_owned()), &mut buf);
    let out = String::from_utf8_lossy(&buf);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    assert!(
        out.contains("value does not satisfy the subset constraints of 'Pos'"),
        "out={out}"
    );
}

#[test]
fn reveal_has_an_effect_through_an_object() {
    let class = "class C {
  opaque const k: int := 3
  opaque function F(x: int): int { x }
  method N() { reveal this.F(); assert this.F(3) == 3; }
}
";
    for (revealed, asserted) in [("c.F()", "c.F(3)"), ("c.F", "c.F(3)"), ("c.k", "c.k")] {
        let method =
            |reveal: &str| format!("{class}method M(c: C) {{ {reveal} assert {asserted} == 3; }}");
        assert_verify_ok(&[], &method(&format!("reveal {revealed};")), revealed);
        assert_verify_err(&[], &method(""), asserted);
    }
}

/// The lines with a verification error.
fn error_lines(extra_args: &[&str], src: &str) -> Vec<usize> {
    let (_, out) = verify_src(extra_args, src);
    let mut lines: Vec<usize> = (out.lines())
        .filter(|line| line.contains("): Error"))
        .filter_map(|line| line.split_once('(')?.1.split(',').next()?.parse().ok())
        .collect();
    lines.dedup();
    lines
}

#[test]
fn inferred_number_types_follow_the_old_type_system() {
    let src = r"
method A1(n: nat) { var x := n; x := x - 1; } // error
method A2(n: nat) { var x := n; x := -1; } // error
method A3(n: nat) { var x := n; x := *; assert x >= 0; }
method A4(n: nat, i: int) { var x := n; x := i; }
method A5(n: nat) { var x := n; x := 2 * x; x := *; assert x >= 0; }
method A6(n: nat, m: nat) { var x := n; x := n - m; }
method A7(n: nat) { var x := n + 1; x := *; assert x >= 0; } // error
method A8(s: seq<int>) { var i := |s|; i := i - 1; }
method A9(n: nat) { var i := 1; i := n; i := *; assert i >= 0; }
";
    assert_eq!(error_lines(&[], src), [2, 3, 8]);
}

#[test]
fn inferred_number_types_follow_the_new_type_system() {
    let src = r"
method A1(n: nat) { var x := n; x := x - 1; }
method A2(n: nat) { var x := n; x := -1; }
method A3(n: nat) { var x := n; x := *; assert x >= 0; }
method A4(n: nat, i: int) { var x := n; x := i; }
method A5(n: nat) { var x := n; x := 2 * x; x := *; assert x >= 0; } // error
method A6(n: nat) { var x := n; x := 3; x := *; assert x >= 0; } // error
";
    assert_eq!(error_lines(&["--type-system-refresh"], src), [6, 7]);
}

#[test]
fn joined_types_keep_their_constraints() {
    let src = r"
type N10 = x: nat | 10 <= x < 20 witness *
type N20 = x: nat | 20 <= x < 30 witness *
method B1(a: N10, b: N20) { var x := a; x := b; x := *; assert x >= 0; }
method B2(a: N10, b: N20) { var x := a; x := b; x := *; assert x >= 10; } // error
method B3(n: nat, i: int) { var y := [n]; y := [i]; assert |y| == 1; }
method B4(f: int -> nat, h: int -> int) { var g := f; g := h; } // error
method B5(n: nat, i: int) { var x := (n, i); x := (i, n); } // error
";
    assert_eq!(error_lines(&[], src), [5, 7, 8]);
}

#[test]
fn joined_reference_types_prove_nothing_new() {
    let src = r"
trait T extends object { }
class A extends T { constructor() {} }
class B extends T { constructor() {} }
method Id<X>(x: X, y: X) returns (z: X) ensures z == x || z == y { z := x; }
method C1(a: A, b: B) { var y := [a]; y := [b]; assert y[0] == b; }
method C2(a: A, b: B) { var y := [a]; y := [b]; assert false; } // error
method C3(a: A, b: B) { var c := Id(a, b); assert c == a || c == b; }
method C4(a: A, b: B) { var c := Id(a, b); assert c == a; } // error
method C5(a: A) { var z := (a, 1); z := (null, 1); } // error
";
    assert_eq!(error_lines(&[], src), [7, 9, 10]);
}

/// With the heap as an array of Z3, the solver did not end for this method and ignored its limits.
#[test]
fn many_new_objects_in_one_method_verify() {
    let news = ["int", "bool", "char", "seq<int>"].repeat(6);
    let news: Vec<_> = (0..)
        .zip(news)
        .map(|(i, ty)| format!("  var c{i} := new C<{ty}>();"))
        .collect();
    let news = news.join("\n");
    let src = format!(
        r"class C<T(0)> {{
  var t: T
  constructor () {{ }}
}}
method Test() {{
{news}
  assert c0 != c4;
}}
"
    );
    assert_verify_ok(&["--verification-time-limit:15"], &src, "24 new objects");
}

/// Dafny checks the whole statement after the proof. After the statement it assumes only that the
/// values are well-formed.
#[test]
fn a_proof_of_an_assignment_or_a_call_is_for_its_checks_only() {
    let src = r"
class C { var f: int
  method W() modifies this requires f > 0 { f := 3; } }
method N(k: int) returns (r: int) requires k > 0 ensures r == k { r := k; }
method Z(n: nat) { }
method Divide(x: int) { var y := 3 / x by { assume {:axiom} x > 0; } assert x != 0; }
method Subset(x: int) { var y: nat := x by { assume {:axiom} x > 0; } assert x >= 0; }
method Argument(x: int) { Z(9 / x) by { assume {:axiom} x == 3; } assert x != 0; }
method Array(a: array<int>, x: int) requires a.Length > 1 modifies a
{ a[0] := 3 / x by { assume {:axiom} x > 1; } }
method Frame(c: C, d: C) requires d.f > 0 modifies c { d.W() by { assume {:axiom} d == c; } }
method Decreases(n: int, k: int) decreases n
{ if k > 0 { Decreases(n - k, k) by { assume {:axiom} n > 9 && n > k; } } }
method Match(x: int) requires x == 7
{ var y := N(x) by { match x { case 7 => assert x > 5; case _ => } } assert y == 7; }
";
    assert_verify_ok(&["--allow-warnings"], src, "proofs");
    let src = r"
type Pos = x: int | x > 0 witness 1
datatype R = F | S(v: int) {
  predicate IsFailure() { F? }
  function PropagateFailure(): R requires F? { F }
  function Extract(): int requires S? { v }
}
class C { var f: int }
opaque predicate P(y: R) { y.S? }
method Mk(x: int) returns (r: R) requires x > 3 { r := S(x); }
method Num(x: int) returns (r: int) requires x > 3 { r := x; }
method Bind(x: int) returns (r: R) { r := F; var t: Pos :- Mk(x) by { assume {:axiom} false; } assert t > 0; }
method Results(x: int) { var t: Pos := Num(x) by { assume {:axiom} false; } assert t > 0; }
method Expected(x: int) { var t: Pos :- expect Mk(x) by { assume {:axiom} false; } }
method Asserted(y: R) requires P(y) { var t: int :- assert y by { reveal P(); } assert y.S?; }
method Field(x: int, c: C, d: C) requires x > 3 modifies d
{ c.f := Num(x) by { assume {:axiom} c == d; } assert c == d; }
method Element(a: array<int>, b: array<int>) requires a.Length > 1 modifies b
{ a[0] := 3 by { assume {:axiom} a == b; } assert a == b; }
";
    assert_verify_ok(&["--allow-warnings"], src, "results and frames");
    let src = r"
class C { method W() modifies this { } }
method M(c: C, d: C) modifies d { c.W() by { assume {:axiom} c == d; } assert c == d; }
";
    assert_verify_err(&["--allow-warnings"], src, "frame of a call");
    for (label, body) in [
        (
            "precondition",
            "{ var y := N(x) by { assume x > 0; } assert x > 0; }",
        ),
        (
            "value",
            "{ var y := 3 / x by { assume x > 0; } assert x > 0; }",
        ),
        ("no proof", "{ var y := 3 / x by { } }"),
        ("wrong proof", "{ var y := 3 / x by { assert x != 1; } }"),
    ] {
        let src = format!(
            "method N(k: int) returns (r: int) requires k > 0 {{ r := k; }}\nmethod M(x: int) {body}"
        );
        assert_verify_err(&["--allow-warnings"], &src, label);
    }
}

#[test]
fn a_labelled_assertion_with_a_proof_is_hidden_until_it_is_revealed() {
    let program = |rest: &str| {
        format!(
            "opaque predicate P() {{ true }}\nmethod M() {{ assert p: P() by {{ reveal P(); }} {rest} assert P(); }}"
        )
    };
    assert_verify_ok(&[], &program("reveal p;"), "revealed");
    assert_verify_err(&[], &program(""), "hidden");
    let src = r"
opaque predicate P() { true }
method M() { assert 1: P() by { reveal P(); } assert P() by { reveal 1; } }
";
    assert_verify_ok(&[], src, "a number as the label");
}

/// Dafny 4.11.0 reports an error on each line with a false proof.
#[test]
fn a_false_proof_of_an_assignment_is_an_error_in_every_context() {
    let src = r"datatype D = A | B(v: int)
class C {
  var f: int
  constructor () {
    var a := 1 by { assert false; }
    f := 2 by { assert false; }
    new;
    f := 3 by { assert false; }
  }
}
iterator It(n: int) yields (r: int) yield ensures true {
  var y := 1 by { assert false; }
  yield 1;
}
function Twice(x: int): int { x + x } by method {
  var y := 1 by { assert false; }
  return x + x;
}
lemma Le() ensures 1 == 1 { var y := 1 by { assert false; } }
method While() { var i := 0; while i < 3 { i := i + 1; var y := 1 by { assert false; } } }
method For() { for k := 0 to 3 { var y := 1 by { assert false; } } }
method WhileInvariant() { var i := 0; while i < 5 invariant i <= 5 { i := i + 1 by { assert false; } } }
method MatchCase(d: D) { match d { case A => var y := 1 by { assert false; } case B(v) => var y := v by { assert false; } } }
method If(b: bool) { if b { var y := 1 by { assert false; } } else { var y := 1 by { assert false; } } }
method IfCase(b: bool) { if { case b => var y := 1 by { assert false; } case true => } }
method Forall() { forall q: int ensures q == q { var y := 1 by { assert false; } } }
method Calc() { calc { 1; { var y := 1 by { assert false; } } 1; } }
method Label() { label L: { var y := 1 by { assert false; } } }
method InAssertProof() { assert true by { var y := 1 by { assert false; } } }
method InProof() { var z := 1 by { var y := 1 by { assert false; } } }
method Block() { { var y := 1 by { assert false; } } }
method SuchThat() { var w :| w > 3 by { assert false; } }
method AssignSuchThat() { var u: int; u :| u > 3 by { assert false; } }
method Many() { var m, n := 1, 2 by { assert false; } }
method New() { var arr := new int[3] by { assert false; } }
method Element() { var arr := new int[3]; arr[0] := 1 by { assert false; } }
method Expression() { var e := assert true by { var y := 1 by { assert false; } } 3; }
method Opaque() { opaque { var y := 1 by { assert false; } } }
method Call() { While() by { var y := 1 by { assert false; } } }
function InFunction(): int { assert true by { var y := 1 by { assert false; } } 3 }
lemma Impossible() requires false
function CallInFunction(): int { assert true by { Impossible() by { assert false; } } 3 }
function InCalc(): int { calc { 1; { var y := 1 by { assert false; } } 1; } 3 }
";
    let (exit, out) = verify_src(&["--allow-warnings", "--show-snippets:false"], src);
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    let numbered = src.lines().enumerate();
    let silent: Vec<&str> = numbered
        .filter(|(i, line)| {
            let is_error = |l: &str| {
                l.contains(&format!("({},", i + 1))
                    && l.contains("Error: assertion could not be proved")
            };
            line.contains("assert false") && !out.lines().any(is_error)
        })
        .map(|(_, line)| line)
        .collect();
    assert_eq!(silent, Vec::<&str>::new(), "{out}");
}

/// Dafny checks the statements of a proof with the same rules as other statements.
#[test]
fn the_type_cast_bounds_and_ghost_rules_apply_in_a_proof() {
    let rules = [
        (
            "type",
            "var z: int := 1.5;",
            "RHS (of type real) not assignable to LHS (of type int)",
        ),
        (
            "cast",
            "var z := 3 as string;",
            "type conversions are not supported",
        ),
        (
            "type arguments",
            "var z: set<int, int> := {};",
            "only one type argument",
        ),
        ("bounds", "var z := set x: int | x > 0;", "must be finite"),
        (
            "ghost",
            "k :| k > 3;",
            "cannot assign to non-ghost variable",
        ),
        ("ghost", "k := 3;", "assignment to non-ghost variable"),
    ];
    for (rule, stmt, message) in rules {
        for proved in [
            "assert true",
            "var y := 1",
            "k := 2",
            "Callee()",
            "y0 :- expect Mk()",
        ] {
            let src = format!(
                r"
class C {{ }}
datatype R = F | S {{ predicate IsFailure() {{ F? }} function PropagateFailure(): R {{ F }}
  function Extract(): int {{ 1 }} }}
method Callee() {{ }}
method Mk() returns (r: R) {{ r := S; }}
method M(o: int) {{ var k := 3; var y0 := 0; {proved} by {{ {stmt} }} }}
"
            );
            let (exit, out) = verify_src(&["--show-snippets:false"], &src);
            assert_eq!(exit, ExitValue::DafnyError, "{rule}, {proved}: {out}");
            assert!(out.contains(message), "{rule}, {proved}: {out}");
        }
    }
}

#[test]
fn the_number_of_targets_of_a_failure_assignment_is_checked() {
    let program = |stmt: &str| {
        format!(
            r"
datatype R = F | S {{ predicate IsFailure() {{ F? }} function PropagateFailure(): R {{ F }}
  function Extract(): int {{ 1 }} }}
datatype U = UF | US {{ predicate IsFailure() {{ UF? }} function PropagateFailure(): U {{ UF }} }}
datatype E = EF {{ predicate IsFailure() {{ false }} function Extract(): () {{ () }} }}
method Mk() returns (r: R) ensures r.S? {{ r := S; }}
method Two() returns (r: R, k: int) ensures r.S? {{ r := S; k := 1; }}
method Void() returns (r: U) ensures r.US? {{ r := US; }}
method M(y: R) requires y.S? {{ {stmt} }}
"
        )
    };
    for stmt in [
        "var z :- expect Mk();",
        "var z, w :- expect Two();",
        ":- expect Void();",
        "var z, w :- assert y, 3;",
        "var z :- expect EF;",
    ] {
        assert_verify_ok(&[], &program(stmt), stmt);
    }
    let call = "wrong number of method result arguments";
    let value = "number of lhs";
    for (stmt, message) in [
        (":- expect Mk();", format!("{call} (got 0, expected 1)")),
        (":- expect Two();", format!("{call} (got 0, expected 2)")),
        (
            "var z :- expect Two();",
            format!("{call} (got 1, expected 2)"),
        ),
        (
            ":- expect y;",
            format!("{value} (0) must match number of rhs (1)"),
        ),
        (
            ":- assert y;",
            format!("{value} (0) must match number of rhs (1)"),
        ),
        (
            "var z :- assert y, 3;",
            format!("{value} (1) must match number of rhs (2)"),
        ),
    ] {
        let (exit, out) = verify_src(&["--show-snippets:false"], &program(stmt));
        assert_eq!(exit, ExitValue::DafnyError, "{stmt}: {out}");
        let message = format!("{message} for a rhs type (R) with member Extract");
        assert!(out.contains(&message), "{stmt}: {out}");
    }
    let (exit, out) = verify_src(&["--show-snippets:false"], &program("var z :- expect US;"));
    assert_eq!(exit, ExitValue::DafnyError, "{out}");
    let message = "number of lhs (1) must be one less than number of rhs (1) for a rhs type (U) without member Extract";
    assert!(out.contains(message), "{out}");
}

/// The errors of `resolve`, each as "line,column: message".
fn resolve_errors(src: &str) -> Vec<String> {
    let (_, out) = resolve_src(src, &["--show-snippets:false"]);
    out.lines()
        .filter_map(|line| {
            let (position, message) = line.split_once("): Error: ")?;
            let (_, position) = position.rsplit_once('(')?;
            Some(format!("{position}: {message}"))
        })
        .collect()
}

const PROOF_DECLS: &str = "class C { var f: int ghost var g: int constructor () { } }
method Q() { }
lemma L() returns (r: int) { r := 1; }
";

/// Each statement with the errors of Dafny 4.11.0: the column in the statement, and the message
/// with `%` for the name of the proof.
const PROOF_STMTS: &[(&str, &[(usize, &str)])] = &[
    ("h := 4;", &[(0, UPDATE)]),
    ("h :| h > 3;", &[(0, UPDATE)]),
    ("h := *;", &[(0, UPDATE)]),
    ("h := L();", &[(0, UPDATE)]),
    ("if * { h := 4; }", &[(7, UPDATE)]),
    ("o := 4;", &[(0, UPDATE), (2, NON_GHOST_VARIABLE)]),
    (
        "o, h := 2, a[0];",
        &[(0, UPDATE), (3, UPDATE), (8, NON_GHOST_VARIABLE)],
    ),
    ("c.g := 4;", &[(2, HEAP)]),
    ("c . g := 4;", &[(4, HEAP)]),
    ("c.f := 4;", &[(4, NON_GHOST_FIELD)]),
    ("a[0] := 4;", &[(5, ARRAY_ELEMENT)]),
    ("forall i | 0 <= i < 3 { a[i] := 4; }", &[(0, AGGREGATE)]),
    ("var n := new C();", &[(9, NEW), (9, CALL)]),
    ("var n := new C[2];", &[(9, NEW)]),
    ("Q ();", &[(2, CALL)]),
    (
        "modify c;",
        &[(0, "a modify statement is not allowed in %")],
    ),
    ("print 3;", &[(0, PRINT)]),
    ("expect true;", &[(0, EXPECT)]),
    ("var z := 3; z := 4;", &[]),
    ("var h := 3; h := 4;", &[]),
    ("var z := L(); z := L();", &[]),
    ("var z :| z > 3; z := 4;", &[]),
    ("for i := 0 to 3 { var z := i; z := 4; }", &[]),
    ("assert true by { var z := 3; z := 4; }", &[]),
];
const UPDATE: &str = "% is not allowed to update a variable it doesn't declare";
const HEAP: &str = "% is not allowed to make heap updates";
const AGGREGATE: &str = "% is not allowed to perform an aggregate heap update";
const NEW: &str = "% is not allowed to use 'new'";
const CALL: &str = "in %, calls are allowed only to lemmas";
const NON_GHOST_VARIABLE: &str = "assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context; e.g., it may be guarded by a specification-only expression";
const NON_GHOST_FIELD: &str = "assignment to non-ghost field is not allowed in this context, because the statement is in a ghost context; e.g., it may be guarded by a specification-only expression";
const ARRAY_ELEMENT: &str = "assignment to array element is not allowed in this context, because the statement is in a ghost context; e.g., it may be guarded by a specification-only expression";
const PRINT: &str = "print statement is not allowed in this context (because this is a ghost method or because the statement is guarded by a specification-only expression)";
const EXPECT: &str = "expect statement is not allowed in this context (because this is a ghost method or because the statement is guarded by a specification-only expression)";

#[test]
fn a_proof_updates_only_the_variables_that_it_declares() {
    let proofs = [
        ("a by block", "assert true by { ", " }"),
        ("a by block", "var y := 1 by { ", " }"),
        ("a by block", "Q() by { ", " }"),
        ("a hint", "calc { 1; { ", " } 1; }"),
        ("a forall statement", "forall x: int ensures true { ", " }"),
    ];
    let callables = [
        "method M(c: C, a: array<int>) modifies c, a {",
        "iterator I(c: C, a: array<int>) modifies c, a {",
    ];
    for callable in callables {
        for (name, before, after) in proofs {
            for (stmt, errors) in PROOF_STMTS {
                let src = format!(
                    "{PROOF_DECLS}{callable} ghost var h := 1; var o := 1;\n{before}{stmt}{after}\n}}\n"
                );
                let mut expected: Vec<String> = errors
                    .iter()
                    .map(|(column, message)| {
                        let column = before.len() + column;
                        format!("5,{column}: {}", message.replace('%', name))
                    })
                    .collect();
                let mut found = resolve_errors(&src);
                expected.sort();
                found.sort();
                assert_eq!(found, expected, "{src}");
            }
        }
    }
}

/// Only the proof of a recursive call may name the parameters of the call.
#[test]
fn a_call_proof_names_the_parameters_of_the_call() {
    let src = "class T { }
method P(i: T, ghost m: (object, field)) returns (r: int) decreases * { r := 1;
var a := P(i, P`i) by { assert P`i != locals`i; }
r := P(i, P`i) by { assert P`i != locals`i; }
}
method N(i: T, ghost m: (object, field)) decreases * {
N(i, N`i) by { assert N`i != locals`i; }
var z := 3 by { assert N`i != locals`i; }
assert true by { assert N`i != locals`i; }
}
";
    let flags = [
        "--referrers",
        "--type-system-refresh",
        "--show-snippets:false",
    ];
    let (_, out) = resolve_src(src, &flags);
    assert_eq!(out.matches("Error: ").count(), 2, "{out}");
    assert!(out.contains("(8,23): Error: "), "{out}");
    assert!(out.contains("(9,24): Error: "), "{out}");
}

/// Dafny checks the ghost code of a module before the fields of its classes.
#[test]
fn a_ghost_error_hides_the_error_for_a_class_without_a_constructor() {
    let class = "class E { constructor () { } }\nclass Cell { var x: E }\nmethod Q() { }\n";
    let members = [
        (
            "method M(ghost g: int) { print g; }",
            "4,31: ghost variables",
        ),
        ("ghost method M() { Q(); }", "4,20: only ghost methods"),
        ("lemma M() { Q(); }", "4,13: in a lemma, calls"),
        (
            "method M() { ghost var o := 1; assert true by { o := 2; } }",
            "4,48: a by block",
        ),
        (
            "method M() { assert true by { print 3; } }",
            "4,30: print statement",
        ),
        ("method M() { yield; }", "4,13: yield statement"),
    ];
    for (member, start) in members {
        let errors = resolve_errors(&format!("{class}{member}\n"));
        assert_eq!(errors.len(), 1, "{member}: {errors:?}");
        assert!(errors[0].starts_with(start), "{member}: {errors:?}");
    }
    let errors = resolve_errors(class);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].starts_with("2,6: class 'Cell'"), "{errors:?}");
}

#[test]
fn a_lemma_may_not_change_the_heap() {
    let src = format!(
        "{PROOF_DECLS}lemma M(c: C) returns (r: int) {{
r := 3; r := L();
c.g := 3;
Q();
var n := new C();
}}
"
    );
    let expected = [
        "6,2: a lemma is not allowed to make heap updates",
        "7,1: in a lemma, calls are allowed only to lemmas",
        "8,9: a lemma is not allowed to use 'new'",
        "8,9: in a lemma, calls are allowed only to lemmas",
    ];
    assert_eq!(resolve_errors(&src), expected);
}

#[test]
fn the_statements_of_an_iterator_get_the_ghost_checks() {
    let src = "iterator I(ghost g: int, x: int) yields (y: int, ghost z: int)
{
y := x; z := g; yield;
if g > 3 { z := 4; }
assert true by { yield; }
assert true by { y := 3; }
assert true by { z := 3; }
while x > 3 && y > 3 { z := g; y := 3; yield; }
}
";
    let expected = [
        "5,17: yield statement is not allowed in this context (because it is guarded by a specification-only expression)".to_owned(),
        format!("6,19: {NON_GHOST_FIELD}"),
        "7,17: a by block is not allowed to make heap updates".to_owned(),
    ];
    assert_eq!(resolve_errors(src), expected);

    let src = "iterator I() { return; }\nmethod M() { yield; }\n";
    let expected = [
        "1,15: return statement is allowed only in method",
        "2,13: yield statement is allowed only in iterators",
    ];
    assert_eq!(resolve_errors(src), expected);
}

/// Dafny 4.11.0 gives these errors, and permits the first value of a field of a ghost object.
#[test]
fn a_ghost_method_changes_only_ghost_state() {
    let src =
        "class C { var f: int constructor () { } ghost constructor G() { f := 3; new; f := 4; } }
method Q() returns (r: int) { }
ghost method A() { var x := Q(); var c := new C(); var d := new C.G(); }
method B() { ghost var x := Q(); ghost var c := new C(); ghost var d := new C.G(); }
lemma L(c: C) { c.f := 3; }
";
    let reason =
        "assignment to non-ghost field is not allowed in this context, because this is a ghost";
    let expected = [
        format!("1,79: {reason} constructor"),
        "3,29: only ghost methods can be called from this context".to_owned(),
        "3,42: only ghost methods can be called from this context".to_owned(),
        "4,48: only ghost methods can be called from this context".to_owned(),
        format!("5,20: {reason} lemma"),
    ];
    let mut found = resolve_errors(src);
    found.sort();
    assert_eq!(found, expected);
}

/// Dafny 4.11.0 reports an error on each line of this program.
#[test]
fn a_false_assertion_with_a_proof_is_an_error_in_every_context() {
    let src = r"function F1(x: int): int { assert x > 5 by { } x }
function F2(x: int): int { assert p: x > 5 by { } x }
method L1() { var f := (x: int) => assert x > 5 by { } x; }
method L2() { var f := (x: int) => assert p: x > 5 by { } x; }
lemma C1(x: int) { calc { x; == { assert x > 5 by { } } x; } }
lemma C2(x: int) { calc { x; == { assert p: x > 5 by { } } x; } }
lemma A1() { forall x: int ensures true { assert x > 5 by { } } }
lemma A2() { forall x: int ensures true { assert p: x > 5 by { } } }
method W1(x: int) { var i := 0; while i < 3 { assert x > 5 by { } i := i + 1; } }
method W2(x: int) { var i := 0; while i < 3 { assert p: x > 5 by { } i := i + 1; } }
method M1(x: int, b: bool) { match b { case true => assert x > 5 by { } case false => } }
method M2(x: int, b: bool) { match b { case true => assert p: x > 5 by { } case false => } }
method P1(x: int) { N(x) by { assert x > 5 by { } } }
method P2(x: int) { N(x) by { assert p: x > 5 by { } } }
method Q1(x: int) { var y := x by { assert x > 5 by { } } }
method Q2(x: int) { var y := x by { assert p: x > 5 by { } } }
method R1(x: int) { assert true by { assert x > 5 by { } } }
method R2(x: int) { assert true by { assert p: x > 5 by { } } }
method S1(x: int) { var y := (assert x > 5 by { } x); }
method S2(x: int) { var y := (assert p: x > 5 by { } x); }
method T1(x: int) requires assert x > 5 by { } true { }
method T2(x: int) requires assert p: x > 5 by { } true { }
ghost predicate U1(x: int) { forall y: int :: assert y > 5 by { } y == y }
ghost predicate U2(x: int) { forall y: int :: assert p: y > 5 by { } y == y }
const V1: int := assert 1 > 5 by { } 3
method X1(x: int) { if x > 2 { assert x > 5 by { } } else { assert p: x > 5 by { } } }
function Y1(x: int): int { match x case 0 => assert x > 5 by { } 1 case _ => assert p: x > 5 by { } 2 }
function Z1(x: int): (r: int) ensures assert x > 5 by { } true { x }
method K1(x: int) { while x > 9 invariant assert x > 5 by { } true decreases 0 { break; } }
method N(k: int) { }
";
    let (exit, out) = verify_src(&["--allow-warnings", "--show-snippets:false"], src);
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    let silent: Vec<usize> = (1..=29)
        .filter(|line| {
            let is_error = |l: &str| {
                l.contains(&format!("({line},"))
                    && l.contains("Error: assertion could not be proved")
            };
            !out.lines().any(is_error)
        })
        .collect();
    assert_eq!(silent, Vec::<usize>::new(), "{out}");
}

/// The induction hypothesis has the triggers of its quantifier, here `delete(x, xs)`.
#[test]
fn induction_hypotheses_use_the_triggers_of_the_quantifier() {
    assert_verify_ok(
        &["--induction", "3"],
        r"
datatype Bool = False | True
datatype Nat = Zero | Suc(Nat)
datatype List = Nil | Cons(Nat, List)
ghost function not(b: Bool): Bool
{
  match b
  case False => True
  case True => False
}
ghost function mem(x: Nat, xs: List): Bool
{
  match xs
  case Nil => False
  case Cons(y, ys) => if x == y then True else mem(x, ys)
}
ghost function delete(n: Nat, xs: List): List
{
  match xs
  case Nil => Nil
  case Cons(y, ys) =>
    if y == n then delete(n, ys) else Cons(y, delete(n, ys))
}
lemma P37()
  ensures forall x, xs :: not(mem(x, delete(x, xs))) == True;
{
}
",
        "induction over nested calls",
    );
}

#[test]
fn nightly_general_newtypes_requires_type_system_refresh() {
    let (exit, out) = resolve_src(
        "method M() {}",
        &["--general-newtypes=true", "--type-system-refresh=false"],
    );
    assert_eq!(exit, ExitValue::DafnyError, "{out}");
    assert!(
        out.contains("(0,-1): Error: use of --general-newtypes requires --type-system-refresh"),
        "{out}"
    );
}

#[test]
fn fp_literals_verify_and_reject_div_by_negative_zero() {
    let (exit, out) = resolve_src("method M() { var x: fp32 := 0.1; }", &[]);
    assert_eq!(exit, ExitValue::DafnyError, "{out}");
    assert!(out.contains("not exactly representable"), "{out}");

    let (exit, out) = verify_src(
        &[],
        "method M() {\n  var x: fp64 := ~0.1;\n  var y: fp64 := 0.5;\n  assert y + y == 1.0;\n  assert fp64.Round(2.5) == 2.0;\n  assert !fp64.NaN.IsPositive && !fp64.NaN.IsNegative;\n}\n",
    );
    assert_eq!(exit, ExitValue::Success, "{out}");

    let (exit, out) = verify_src(
        &[],
        "method M() {\n  var z: fp64 := -0.0;\n  var q: fp64 := 1.0 / z;\n}\n",
    );
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    assert!(out.contains("possible division by zero"), "{out}");
}

#[test]
fn arrow_reads_deferred_requires_reads_and_array_init_reads() {
    // Function and method with `reads f.reads` calling total arrow `f`.
    let (exit, out) = verify_src(
        &["--reads-clauses-on-methods"],
        r"
function CallFn(f: int -> int, x: int): int
  reads f.reads
{
  f(x)
}
method CallM(f: int -> int, x: int) returns (r: int)
  reads f.reads
{
  r := f(x);
}
",
    );
    assert_eq!(exit, ExitValue::Success, "{out}");

    // Deferred reads WF check in requires clause (matches Dafny oracle).
    let (exit, out) = verify_src(
        &[],
        r"
class C { var x: int }
function Bad(c: C): bool reads c { c.x == 0 }
function Ok(c: C): int requires Bad(c) && false reads {} { 0 }
",
    );
    assert_eq!(exit, ExitValue::Success, "{out}");

    // `reads **` caller check rejects call from non-`reads **` function.
    let (exit, out) = verify_src(
        &[],
        r"
function AnyReads(): int reads ** { 0 }
function NoReads(): int reads {} { AnyReads() }
",
    );
    assert_eq!(exit, ExitValue::VerificationError, "{out}");

    // Array initializer reads check quantifies over all indices, not just index 0.
    let (exit, out) = verify_src(
        &["--reads-clauses-on-methods"],
        r"
class C { var x: int }
method BadInit(a: C, b: C) returns (arr: array<int>)
  reads {a}
{
  arr := new int[2](i requires 0 <= i < 2 reads if i == 0 then {a} else {b} => if i == 0 then a.x else b.x);
}
",
    );
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    assert!(
        out.contains("insufficient reads clause to invoke the initialization function"),
        "{out}"
    );
}

#[test]
fn fp_codegen_emits_valid_math_and_bit_helpers_across_targets() {
    struct TempDir(std::path::PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
    use bayleaf_core::parse_cli_args;
    let src = "method M(a: fp64, r: real, n: int) returns (b: fp64, c: real, k: int) {\n  var x: fp64 := a + 1.5;\n  var y: fp64 := fp64.Round(x);\n  b := r as fp64;\n  c := y as real;\n  k := fp64.ToInt(y);\n}\n";
    for target in ["rs", "js", "py", "go", "cs", "java"] {
        let mut out_dir = std::env::temp_dir();
        out_dir.push(format!("bayleaf_fp_cg_{target}_{}", std::process::id()));
        let guard = TempDir(out_dir.clone());
        let _ = std::fs::remove_dir_all(&guard.0);
        let _ = std::fs::create_dir_all(&guard.0);
        let out_file = guard.0.join(format!("out.{target}"));
        let opts = parse_cli_args([
            "translate",
            target,
            "--no-verify",
            "--stdin",
            "--output",
            &out_file.to_string_lossy(),
        ])
        .expect("parse translate opts");
        let mut out = Vec::new();
        let exit = run_with_options(&opts, Some(src.to_owned()), &mut out);
        let text = String::from_utf8_lossy(&out).into_owned();
        if target == "rs" {
            // Rust backend matches Dafny's refusal of BigRational <-> f64 conversions.
            assert_eq!(exit, ExitValue::CompileError, "rs: {text}");
            assert!(
                text.contains("No conversion available from ::dafny_runtime::BigRational to f64"),
                "rs: {text}"
            );
            continue;
        }
        assert_eq!(exit, ExitValue::Success, "{target}: {text}");
        let mut generated = String::new();
        let mut stack = vec![guard.0.clone()];
        while let Some(dir) = stack.pop() {
            if let Ok(entries) = std::fs::read_dir(&dir) {
                for e in entries.flatten() {
                    let path = e.path();
                    if path.is_dir() {
                        stack.push(path);
                    } else if let Ok(s) = std::fs::read_to_string(&path) {
                        generated.push_str(&s);
                    }
                }
            }
        }
        if target == "go" {
            assert!(generated.contains("\"math\""), "go missing math import");
        }
        if target == "js" {
            assert!(generated.contains("fpRoundRne"), "js missing fpRoundRne");
            assert!(generated.contains("realFromF64"), "js missing realFromF64");
        }
    }
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn isolate_assertions_attribute_splits_only_without_arguments() {
    let iso_src = r"
method {:isolate_assertions} M(x: int) {
  assert x == 0;
  assert true;
}
";
    let (exit, out) = verify_src(&["--no-cache"], iso_src);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    assert!(out.contains("1 verified, 1 error"), "out={out}");

    let vcs_src = r"
method {:vcs_split_on_every_assert} M(x: int) {
  assert x == 0;
  assert true;
}
";
    let (exit, out) = verify_src(&["--no-cache"], vcs_src);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    assert!(out.contains("1 verified, 1 error"), "out={out}");

    let arg_src = r"
method {:isolate_assertions false} M(x: int) {
  assert x == 0;
  assert true;
}
";
    let (exit, out) = verify_src(&["--no-cache"], arg_src);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    assert!(out.contains("0 verified, 1 error"), "out={out}");
}

#[test]
fn multiset_good_multiplicity_and_soundness() {
    let b1 = "lemma b1(ns: multiset<int>, i: int) requires forall x :: x in ns ==> 0 <= x < i ensures ns[i] == 0 { }";
    assert_verify_ok(&["--no-cache"], b1, "multiset b1");

    let b2 = "lemma b2(ns: multiset<int>, i: int) requires forall x :: x in ns ==> 0 <= x <= i ensures ns[i] == 0 { }";
    assert_verify_err(&["--no-cache"], b2, "multiset b2");

    let b3 = "lemma b3(ms: multiset<int>, ns: multiset<int>, i: int) requires i in ms && ns <= ms && forall x :: x in ns ==> x < i ensures ns + multiset{i} <= ms { }";
    assert_verify_ok(&["--no-cache"], b3, "multiset b3");

    let unsound = "lemma UnsoundMultiSet(m: multiset<int>) ensures false { }";
    assert_verify_err(&["--no-cache"], unsound, "multiset soundness");
}

#[test]
fn auto_induction_on_sets_bools_and_explicit_multi_vars() {
    let auto_src = r"
type Tag
ghost function Pick(s: set<int>): int
  requires s != {}
  ensures Pick(s) in s
{
  var x :| x in s; x
}
ghost function SumSet(s: set<int>, doubled: bool): int
  decreases s, doubled
{
  if s == {} then 0
  else if doubled then 2 * SumSet(s, false)
  else var x := Pick(s); (if x >= 0 then x else 0) + SumSet(s - {x}, false)
}
lemma SumSetTagged(t: Tag, s: set<int>, doubled: bool)
  ensures SumSet(s, doubled) >= 0
{
}
";
    assert_verify_ok(&["--no-cache"], auto_src, "set+bool auto induction");

    let explicit_src = r"
ghost function Pick(s: set<int>): int
  requires s != {}
  ensures Pick(s) in s
{
  var x :| x in s; x
}
ghost function SumSet(s: set<int>, doubled: bool): int
  decreases s, doubled
{
  if s == {} then 0
  else if doubled then 2 * SumSet(s, false)
  else var x := Pick(s); (if x >= 0 then x else 0) + SumSet(s - {x}, false)
}
lemma {:induction s, doubled} SumSetExplicit(s: set<int>, doubled: bool)
  ensures SumSet(s, doubled) >= 0
{
}
";
    assert_verify_ok(&["--no-cache"], explicit_src, "explicit {:induction s, b}");

    let unsound_src = r"
ghost function Pick(s: set<int>): int
  requires s != {}
  ensures Pick(s) in s
{
  var x :| x in s; x
}
ghost function SumSet(s: set<int>, doubled: bool): int
  decreases s, doubled
{
  if s == {} then 0
  else if doubled then 2 * SumSet(s, false)
  else var x := Pick(s); (if x >= 0 then x else 0) + SumSet(s - {x}, false)
}
lemma {:induction s, doubled} BadLemma(s: set<int>, doubled: bool)
  ensures SumSet(s, doubled) < 0 && false
{
}
";
    assert_verify_err(&["--no-cache"], unsound_src, "set+bool induction soundness");
}

#[test]
fn param_dt_predicates_nested_and_empty_soundness() {
    let safe_src = r"
datatype List<T> = Nil | Cons(head: T, tail: List<T>)
datatype Pair<A, B> = Pair(first: A, second: B)
datatype PairList<A, B> = PNil | PCons(item: Pair<A, B>, rest: PairList<A, B>)
type Empty = v: int | false witness *

function foldl<A, B>(f: (B, A) -> B, b: B, xs: List<A>): B {
  match xs
  case Nil => b
  case Cons(head, tail) => foldl(f, f(b, head), tail)
}

lemma UseNestedSeq<A>(xs: List<seq<A>>)
  requires xs.Cons? && |xs.head| > 0
  ensures exists x: A :: x in xs.head
{
  assert xs.head[0] in xs.head;
}

lemma UsePairInt<A>(xs: PairList<A, int>)
  requires xs.PCons? && xs.item.second >= 0
  ensures xs.item.second + 1 > 0
{
}

lemma EmptyListOnlyNil(xs: List<Empty>)
  ensures xs == Nil
{
}
";
    assert_verify_ok(
        &["--no-cache"],
        safe_src,
        "param dt predicates handle nested seq/pair and Empty",
    );

    let bad_empty_generic = r"
datatype List<T> = Nil | Cons(head: T, tail: List<T>)
lemma BadListExists<T>(xs: List<T>)
  ensures exists x: T :: true
{
}
";
    assert_verify_err(
        &["--no-cache"],
        bad_empty_generic,
        "generic List<T> does not conjure a T witness",
    );

    let bad_empty_cons = r"
datatype List<T> = Nil | Cons(head: T, tail: List<T>)
type Empty = v: int | false witness *
lemma BadEmptyListCons(xs: List<Empty>)
  ensures xs.Cons?
{
}
";
    assert_verify_err(
        &["--no-cache"],
        bad_empty_cons,
        "List<Empty> cannot satisfy Cons?",
    );

    let bad_fold = r"
datatype List<T> = Nil | Cons(head: T, tail: List<T>)
function foldl<A, B>(f: (B, A) -> B, b: B, xs: List<A>): B {
  match xs
  case Nil => b
  case Cons(head, tail) => foldl(f, f(b, head), tail)
}
lemma BadFoldL_Property_inv_f<A, B>(inv: (B, List<A>) -> bool, f: (B, A) -> B, b: B, xs: List<A>)
  requires forall x, ys, acc :: inv(acc, Cons(x, ys)) ==> inv(f(acc, x), ys)
  requires inv(b, xs)
  ensures !inv(foldl(f, b, xs), Nil)
{
}
";
    assert_verify_err(
        &["--no-cache", "--induction", "3"],
        bad_fold,
        "broken FoldL invariant postcondition fails",
    );
}
