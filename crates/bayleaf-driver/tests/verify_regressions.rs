use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn resolve_src(src: &str, extra_flags: &[&str]) -> (ExitValue, String) {
    let mut args = vec!["resolve", "--stdin"];
    args.extend_from_slice(extra_flags);
    let opts = parse_cli_args(args).expect("parse opts");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, Some(src.to_owned()), &mut out);
    (exit, String::from_utf8_lossy(&out).into_owned())
}

fn assert_verify_ok(extra_args: &[&str], src: &str, label: &str) {
    let mut args = vec!["verify", "--no-cache"];
    args.extend_from_slice(extra_args);
    args.push("--stdin");
    let opts = parse_cli_args(args).expect("parse verify args");
    let mut out = Vec::new();
    assert_eq!(
        run_with_options(&opts, Some(src.to_owned()), &mut out),
        ExitValue::Success,
        "{label}: out={}",
        String::from_utf8_lossy(&out)
    );
}

fn assert_verify_err(extra_args: &[&str], src: &str, label: &str) {
    let mut args = vec!["verify", "--no-cache"];
    args.extend_from_slice(extra_args);
    args.push("--stdin");
    let opts = parse_cli_args(args).expect("parse verify args");
    let mut out = Vec::new();
    assert_eq!(
        run_with_options(&opts, Some(src.to_owned()), &mut out),
        ExitValue::VerificationError,
        "{label}: out={}",
        String::from_utf8_lossy(&out)
    );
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
    let (exit, out) = resolve_src(src, &["--general-newtypes"]);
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
fn track1_callable_datatype_field_and_seqgen_dedup() {
    let src = r"
type FnAlias<T> = T -> int
datatype BoxFn<T> = BoxFn(apply: FnAlias<T>) {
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
    let opts = parse_cli_args(["verify", "--no-cache", "--stdin"]).expect("parse");
    let mut out = Vec::new();
    assert_eq!(
        run_with_options(&opts, Some(src.to_owned()), &mut out),
        ExitValue::Success,
        "out={}",
        String::from_utf8_lossy(&out)
    );
}

#[test]
fn track1_multiset_append_comm_and_monotonic_loop_counter() {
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
    let opts = parse_cli_args(["verify", "--no-cache", "--stdin"]).expect("parse");
    let mut out = Vec::new();
    assert_eq!(
        run_with_options(&opts, Some(src.to_owned()), &mut out),
        ExitValue::Success,
        "out={}",
        String::from_utf8_lossy(&out)
    );
}

#[test]
fn track1_ground_cancall_in_let_exists_and_utf16_surrogates() {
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
    let opts = parse_cli_args(["verify", "--no-cache", "--stdin"]).expect("parse");
    let mut out = Vec::new();
    assert_eq!(
        run_with_options(&opts, Some(src_exists.to_owned()), &mut out),
        ExitValue::Success,
        "out={}",
        String::from_utf8_lossy(&out)
    );

    let src_utf16 = r#"
lemma EmojiUnits()
  ensures |"\uD83D\uDE00"| == 2
  ensures ("\uD83D\uDE00"[0] as int) == 55357
  ensures ('\uDE00' as int) == 56832
{}
"#;
    let opts_u16 = parse_cli_args([
        "verify",
        "--no-cache",
        "--unicode-char:false",
        "--allow-deprecation",
        "--stdin",
    ])
    .expect("parse utf16");
    let mut out_u16 = Vec::new();
    assert_eq!(
        run_with_options(&opts_u16, Some(src_utf16.to_owned()), &mut out_u16),
        ExitValue::Success,
        "out={}",
        String::from_utf8_lossy(&out_u16)
    );
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn track1_sort_by_multitrigger_over_apply_wrapper() {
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
    let opts = parse_cli_args(["verify", "--no-cache", "--stdin"]).expect("parse");
    let mut out = Vec::new();
    assert_eq!(
        run_with_options(&opts, Some(src.to_owned()), &mut out),
        ExitValue::Success,
        "out={}",
        String::from_utf8_lossy(&out)
    );
}

#[test]
fn track2_export_refinement_and_reads_visibility() {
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
fn track2_refinement_modifications_and_variance_and_overrides() {
    let opts = parse_cli_args(["resolve", "--no-cache", "--stdin"]).expect("parse");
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
fn wave1_smt_regressions_calls_and_ordinals() {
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
fn wave1_smt_regressions_defaults_and_bind() {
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
fn wave1_smt_regressions_traits_bv_and_rank() {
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
        &[],
        r"
newtype B = x: bv8 | !x != 0 witness 0
lemma Test(a: B) {
  assert !a != 0;
}
",
        "bitvector complement in newtype constraint",
    );

    assert_verify_ok(
        &[],
        r"
datatype List<T> = Nil | Cons(head: T, tail: List<T>)
lemma Test<T>(xs: List<T>) {
  assert (Nil < xs) <==> (xs > Nil);
}
",
        "generic datatype rank ordering",
    );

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
fn wave2a_alloc_and_soundness_regressions() {
    assert_verify_ok(
        &[],
        r"
class A { predicate Valid() { true } }
datatype B = B(a: A) {
  predicate Valid() reads a { a.Valid() }
}
class C {
  var a: A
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
fn wave2a_trait_const_and_type_regressions() {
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
fn wave2b_trait_heap_and_type_tag_regressions() {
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
fn wave2b_determinism_defass_and_elephant_regressions() {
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
fn wave2c_hof_domain_and_collection_regressions() {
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
fn wave2c_fresh_corec_and_allocated_regressions() {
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
twostate predicate NoRefOk<X(!new), Y>(x: X, new y: Y)
  ensures old(allocated(x)) && allocated(y)
{ true }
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
fn wave2d_forall_and_induction_regressions() {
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
fn wave2d_multiset_tuple_destructure_and_lit_regressions() {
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
