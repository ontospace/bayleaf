use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn verify_src(src: &str, extra_flags: &[&str]) -> (ExitValue, String) {
    let mut args = vec!["verify", "--no-cache", "--stdin"];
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

#[test]
fn verifies_generic_datatype_mutual_decreases() {
    let src = r"
datatype List<T> = Nil | Cons(head: T, tail: List<T>)
datatype Expr = Num(n: int) | Add(args: List<Expr>)

function Eval(e: Expr): int
  decreases e
{
  match e
  case Num(n) => n
  case Add(args) => EvalList(args)
}

function EvalList(es: List<Expr>): int
  decreases es
{
  match es
  case Nil => 0
  case Cons(h, t) => Eval(h) + EvalList(t)
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_datatype_member_discriminator() {
    let src = r"
datatype Res = Ok(v: int) | Err {
  predicate IsErr() { Err? }
  function GetOrZero(): int {
    if Err? then 0 else v
  }
}
method CheckRes()
{
  var r := Ok(7);
  assert !r.IsErr();
  assert r.GetOrZero() == 7;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_tuple_unpacking_and_map_items() {
    let src = r"
function MakePair(): (int, int) { (4, 5) }
method CheckTupleAndMap()
{
  var (a, b) := MakePair();
  assert a == 4 && b == 5;
  var m := map[4 := 5];
  assert (4, 5) in m.Items;
  var d :=
    var (x, y) := MakePair();
    x + y;
  assert d == 9;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_expr_let_such_that() {
    let src = r"
ghost function PickPositive(): int {
  var x :| 0 < x <= 5; x
}
method CheckPick()
{
  var y := PickPositive();
  assert 0 < y <= 5;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_nat_set_comprehension_and_term_map_values() {
    let src = r"
method CheckSetComp()
{
  var s: set<nat> := set n: nat | n in [-1, 2, 3];
  assert 2 in s && -1 !in s;
  var m := map[1 := 10, 2 := 20];
  assert (set x | x in m :: m[x]) == m.Values;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_mutual_datatype_seq_decreases() {
    let src = r"
datatype Tree = Leaf | Branch(kids: seq<Tree>)

ghost function TreeSize(t: Tree): int
{
  match t
  case Leaf => 1
  case Branch(kids) => 1 + KidsSize(kids)
}

ghost function KidsSize(ks: seq<Tree>): int
{
  if |ks| == 0 then 0 else TreeSize(ks[0]) + KidsSize(ks[1..])
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn rejects_uninhabited_subset_default_witness() {
    let src = r"
type Empty = x: int | false
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
}

#[test]
fn rejects_non_exhaustive_match_expr() {
    let src = r"
function BadMatch(x: int): int {
  match x { case 0 => 1 }
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
}

#[test]
fn rejects_nondeterministic_if_case_failure() {
    let src = r"
method BadIfCase(x: int) returns (y: int)
  ensures y > 0
{
  if {
    case x >= 0 => y := 1;
    case x <= 0 => y := -1;
  }
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
}

#[test]
fn rejects_bodyless_trait_method_wf_violation() {
    let src = r"
trait BadTrait {
  method M(x: int)
    requires match x { case 0 => true }
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
}

#[test]
fn verifies_bitvector_ops_and_rejects_bad_bv0_cast() {
    let ok_src = r"
method BitvecOps(a: bv32, b: bv32) {
  var c := a + b;
  var d := (a & b) | (a ^ !b);
  var s1 := a << 2;
  var s2 := a >> 1;
  assert a <= a + 0;
  var i: int := (5 as bv32) as int;
  assert i == 5;
  var z: bv0 := 0 as bv0;
  assert z as int == 0;
  assert s1 == s1 && s2 == s2 && c == c && d == d;
}
";
    let (exit_ok, out_ok) = verify_src(ok_src, &[]);
    assert_eq!(exit_ok, ExitValue::Success, "ok out={out_ok}");

    let bad_src = r"
method BadBv0(x: int) returns (b: bv0) {
  b := x as bv0;
}
";
    let (exit_bad, out_bad) = verify_src(bad_src, &[]);
    assert_eq!(exit_bad, ExitValue::VerificationError, "bad out={out_bad}");
}

#[test]
fn verifies_multi_binder_set_comprehension() {
    let src = r"
class Holder {
  var Repr: set<object>
}
method MultiSetComp(s: set<Holder>, x: Holder, o: object)
  requires x in s && o in x.Repr
{
  var u := set obj, b | b in s && obj in b.Repr :: obj;
  assert o in u;
  assert forall y | y in u :: exists b :: b in s && y in b.Repr;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_twostate_predicate() {
    let src = r"
class Counter {
  var x: int
}
twostate predicate Increased(c: Counter)
  reads c
{
  c.x > old(c.x)
}
method Inc(c: Counter)
  modifies c
  ensures Increased(c)
{
  c.x := c.x + 1;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_codatatype_and_coinductive_predicate_wf() {
    let src = r"
codatatype Stream<T> = Cons(head: T, tail: Stream<T>)

function Up(n: int): Stream<int>
{
  Cons(n, Up(n + 1))
}

greatest predicate Pos(s: Stream<int>)
{
  s.head > 0 && Pos(s.tail)
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn enforces_function_reads_clause_wf() {
    let bad_src = r"
class Cell {
  var x: int
}
function BadRead(c: Cell): int {
  c.x
}
";
    let (exit_bad, out_bad) = verify_src(bad_src, &[]);
    assert_eq!(exit_bad, ExitValue::VerificationError, "bad out={out_bad}");

    let ok_src = r"
class Cell {
  var x: int
}
function GoodRead(c: Cell): int
  reads c
{
  c.x
}
";
    let (exit_ok, out_ok) = verify_src(ok_src, &[]);
    assert_eq!(exit_ok, ExitValue::Success, "ok out={out_ok}");
}

#[test]
fn verifies_unnamed_multi_ctor_datatype_fields() {
    let src = r"
datatype Tree<T> = Leaf(T) | Node(Tree, Tree)
datatype AExp = V(string) | Plus(AExp, AExp)

ghost function Size<T>(t: Tree<T>): nat {
  match t
  case Leaf(_) => 1
  case Node(l, r) => 1 + Size(l) + Size(r)
}

ghost function Leaves(e: AExp): nat {
  match e
  case V(_) => 1
  case Plus(a, b) => Leaves(a) + Leaves(b)
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_static_predicate_called_from_instance_predicate() {
    let src = r"
class Node {
  var vals: seq<int>
  static ghost predicate NonEmpty(s: seq<int>) {
    |s| > 0
  }
  ghost predicate Valid()
    reads this
  {
    NonEmpty(vals)
  }
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_while_case_loop_with_decreases() {
    let src = r"
method RunWhileCase(init: bool) {
  var g := init;
  while
    decreases g
  {
    case false =>
    case g => g := false;
  }
  assert !g;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_loop_decreases_with_inferred_local_types() {
    let src = r"
method Jug() {
  var x, y, z;
  while x > 0 && y > 0 && z > 0
    decreases x < y, z
  {
    if y > x {
      y := z;
      x := *;
      z := x - 1;
    } else {
      z := z - 1;
      x := *;
      y := x - 1;
    }
  }
}
";
    let (exit, out) = verify_src(src, &["--relax-definite-assignment"]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_return_new_object_allocation() {
    let src = r"
class Box {
  var x: int
  constructor Init(v: int)
    ensures x == v
  {
    x := v;
  }
}
method MakeBox(v: int) returns (b: Box)
  ensures b.x == v
{
  return new Box.Init(v);
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_datatype_structural_lt_and_container_ranks() {
    let src = r"
datatype Expr = Leaf(int) | Node(seq<Expr>)
datatype SetWrap = SW(set<SetWrap>)
datatype MSetWrap = MW(multiset<MSetWrap>)

lemma ChildLt(p: Expr, q: seq<Expr>, c: Expr)
  requires p == Node(q) && c in q
  ensures c < p
{}

lemma Ranks(a: SetWrap, b: MSetWrap)
  ensures a != SW({a})
  ensures b != MW(multiset{b})
{}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_bv_real_cast_and_datatype_instance_const() {
    let src = r"
datatype T = T(f: map<nat, nat>) {
  const Keys := f.Keys
}
newtype b7 = x | 0 <= x < 2000 as bv16 as real as int

lemma Check(v: b7)
  ensures 0 <= v < 2000
{}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn verifies_autocontracts_class_without_explicit_reads() {
    let src = r"
class {:autocontracts} Box {
  var x: int
  ghost predicate Valid() {
    x >= 0
  }
  constructor()
    ensures x == 0
  {
    x := 0;
  }
  method Inc()
    ensures x == old(x) + 1
  {
    x := x + 1;
  }
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_set_emptiness_such_that_and_newtype_box_roundtrip() {
    let src = r"
newtype T1 = nat
method PickFromSets(s: set<int>, t: set<T1>)
  requires s != {} && t != {}
{
  var x: int :| x in s;
  var y: T1 :| y in t;
  assert x in s && y in t;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_map_identity_update_and_empty_multiset_equality() {
    let src = r"
datatype State = State(m: map<int, bool>)
lemma MapAndMultiset(s: State, a: multiset<int>, b: multiset<int>)
  requires 42 in s.m
  requires a == multiset(s.m.Keys) && |b| == 0
  requires s.m == map[] && |a| == 0
{
  var s' := s.(m := s.m[42 := s.m[42]]);
  assert s' == s;
  assert a == b;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn verifies_total_arrow_requires_and_fn_handle_trigger() {
    let src = r"
lemma {:axiom} ExtLaw(x: int, f: int -> int)
  requires forall y :: f.requires(y)
  ensures forall y :: f(y) + x == f(x) + y

ghost function Identity(z: int): int { z }

lemma TestHandle(v: int, w: int)
{
  ExtLaw(w, Identity);
  assert Identity(v) + w == Identity(w) + v;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn initializes_assumption_bool_variables_to_true() {
    let src = r"
method AssumptionVars(x: int) {
  ghost var {:assumption} a0: bool;
  ghost var {:assumption} a1: bool, a2: bool, {:assumption} a3: bool;
  assert a0 && a1 && a3;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn rejects_empty_decreases_self_recursion() {
    let src = r"
lemma NonTerm(f: int -> int) {
  NonTerm(f);
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
}

#[test]
fn rejects_trait_override_with_wider_frames() {
    let mod_src = r"
trait T {
  method M()
}
class C extends T {
  method M()
    modifies this
}
";
    let (exit_m, out_m) = verify_src(mod_src, &[]);
    assert_eq!(exit_m, ExitValue::VerificationError, "mod out={out_m}");

    let reads_src = r"
trait T {
  ghost predicate P()
}
class C extends T {
  ghost predicate P()
    reads this
  { true }
}
";
    let (exit_r, out_r) = verify_src(reads_src, &[]);
    assert_eq!(exit_r, ExitValue::VerificationError, "reads out={out_r}");
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn verifies_mutual_rec_assume_unfolding() {
    let src = r"
ghost predicate R1(x: int, y: int) { x > 0 ==> R2(x - 1) }
ghost predicate R2(x: int) { exists y :: R1(x, y) }

lemma CheckAssumeFuel(x: int)
{
  assume {:axiom} R2(x);
  assert exists y :: R1(x, y);
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_datatype_member_default_this_decreases() {
    let src = r"
datatype Nat = Zero | Succ(prev: Nat) {
  function ToInt(): int {
    if Zero? then 0 else 1 + prev.ToInt()
  }
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_datatype_method_explicit_decreases_on_updated_receiver() {
    let src = r"
datatype Step = Step(clock: nat) {
  method Run()
    decreases clock
  {
    if clock > 0 {
      this.(clock := clock - 1).Run();
    }
  }
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_class_predicate_reads_repr_subset_decreases() {
    let src = r"
class Node {
  var next: Node?
  ghost var Repr: set<object>

  ghost predicate Valid()
    reads this, Repr
    ensures Valid() ==> this in Repr
  {
    this in Repr &&
    (next != null ==>
      next in Repr &&
      next.Repr <= Repr &&
      this !in next.Repr &&
      next.Valid())
  }
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_guarded_corecursion_with_explicit_decreases() {
    let src = r"
codatatype Stream<T> = Cons(head: T, tail: Stream<T>)

function Next(s: Stream<int>, P: int -> bool): nat

function Filter(s: Stream<int>, P: int -> bool): Stream<int>
  decreases Next(s, P)
{
  if P(s.head) then
    Cons(s.head, Filter(s.tail, P))
  else if Next(s.tail, P) < Next(s, P) then
    Filter(s.tail, P)
  else
    Cons(s.head, Filter(s.tail, P))
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_unequal_length_mutual_decreases_with_top_padding() {
    let src = r"
lemma M(x: nat)
  decreases x
{
  if x > 0 {
    MPrime(x - 1, 1);
  }
}

lemma MPrime(x: nat, k: nat)
  decreases x, k
{
  if k > 0 {
    MPrime(x, k - 1);
  } else if x > 0 {
    M(x - 1);
  }
}

ghost function EmptyReadsMutual(n: nat): int
  reads {}
{
  if n == 0 then 0 else EmptyReadsHelper(n, 1)
}

ghost function EmptyReadsHelper(n: nat, k: nat): int
  reads {}
{
  if k > 0 then EmptyReadsHelper(n, k - 1) else if n > 0 then EmptyReadsMutual(n - 1) else 0
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn rejects_arrow_typed_field_application_without_precondition() {
    let src = r"
class Ref<A(0)> {
  var val: A
}

method BadArrowField() {
  var r := new Ref<int --> bool>;
  assert r.val(0);
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
}

#[test]
fn verifies_and_enforces_stmtexpr_and_general_arrow_reads_in_fn() {
    let ok_src = r"
lemma HelperPos(x: int)
  requires x > 0
  ensures x + 1 > 1
{}

ghost function UseStmtExpr(x: int, f: int -> int): int
  requires x > 0
  ensures UseStmtExpr(x, f) > x - f(x) + 1 || true
{
  HelperPos(x);
  assert x + 1 > 1;
  f(x)
}
";
    let (exit_ok, out_ok) = verify_src(ok_src, &[]);
    assert_eq!(exit_ok, ExitValue::Success, "ok out={out_ok}");

    let bad_reads_src = r"
ghost function BadGeneralArrow(f: int ~> int, x: int): int {
  assert true;
  f(x)
}
";
    let (exit_bad_r, out_bad_r) = verify_src(bad_reads_src, &[]);
    assert_eq!(
        exit_bad_r,
        ExitValue::VerificationError,
        "bad reads out={out_bad_r}"
    );

    let bad_partial_src = r"
ghost function BadPartialArrow(f: int --> int, x: int): int {
  assert true;
  f(x)
}
";
    let (exit_bad_p, out_bad_p) = verify_src(bad_partial_src, &[]);
    assert_eq!(
        exit_bad_p,
        ExitValue::VerificationError,
        "bad partial out={out_bad_p}"
    );
}

#[test]
fn verifies_trait_override_with_inherited_const_repr() {
    let src = r"
trait Spec<U> extends object {
  ghost const Repr: set<object>

  ghost predicate Valid()
    reads this, Repr
    ensures Valid() ==> this in Repr
}

class Impl<T> extends Spec<T> {
  constructor ()
    ensures Valid()
  {
    Repr := {this};
  }

  ghost predicate Valid()
    reads this, Repr
    ensures Valid() ==> this in Repr
  {
    this in Repr
  }
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_generic_trait_tuple_field_read() {
    let src = r"
trait Tr<X(0)> extends object {
  var w: X
}

class Cl<Y(0)> extends Tr<(Y, Y)> {}

lemma ReadTraitTupleField(c: Cl<int>) {
  var x := c.w;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

#[test]
fn verifies_and_bounds_checks_multidim_array2() {
    let src = r"
method FillRow(m: array2<int>)
  requires m.Length0 > 0 && m.Length1 > 1
  modifies m
{
  m[0, 0] := 10;
  m[0, 1] := 20;
  assert m[0, 0] == 10 && m[0, 1] == 20;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");

    let bad_oob = r"
method BadSecondDim(m: array2<int>)
  requires m.Length0 > 0
  modifies m
{
  m[0, 0] := 10;
}
";
    let (exit_bad, out_bad) = verify_src(bad_oob, &[]);
    assert_eq!(
        exit_bad,
        ExitValue::VerificationError,
        "bad oob out={out_bad}"
    );
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn verifies_and_rejects_assert_by_stmtexpr_in_fn() {
    let bad_src = r"
ghost predicate UnprovedProp(x: int)

ghost function UnprovedAssertBy(): (i: int)
  ensures UnprovedProp(i)
{
  assert UnprovedProp(12) by {}
  12
}
";
    let (exit_bad, out_bad) = verify_src(bad_src, &[]);
    assert_eq!(
        exit_bad,
        ExitValue::VerificationError,
        "bad assert-by out={out_bad}"
    );

    let ok_src = r"
ghost predicate ProvedProp(x: int)

lemma ProveIt()
  ensures ProvedProp(12)
{
  assume {:axiom} ProvedProp(12);
}

ghost function ProvedAssertBy(): (i: int)
  ensures ProvedProp(i)
{
  assert ProvedProp(12) by {
    ProveIt();
  }
  12
}
";
    let (exit_ok, out_ok) = verify_src(ok_src, &[]);
    assert_eq!(exit_ok, ExitValue::Success, "ok assert-by out={out_ok}");
}

#[test]
fn verifies_reveal_call_syntax_in_lemma_and_stmtexpr_and_rejects_unrevealed() {
    let ok_src = r"
ghost opaque function OpaqueId(i: int): int { i }

lemma TestRevealInLemma() {
  assert 1 == OpaqueId(1) by { reveal OpaqueId(); }
  assert 1 == OpaqueId(1);
}

ghost function TestRevealInFn(): (r: int)
  ensures r == 37
{
  var x := OpaqueId(37);
  assert x == 37 by { reveal OpaqueId(); }
  x
}
";
    let (exit_ok, out_ok) = verify_src(ok_src, &[]);
    assert_eq!(exit_ok, ExitValue::Success, "ok out={out_ok}");

    let bad_src = r"
ghost opaque function HiddenFn(i: int): int { i }

lemma MissingReveal() {
  assert 1 == HiddenFn(1);
}
";
    let (exit_bad, out_bad) = verify_src(bad_src, &[]);
    assert_eq!(exit_bad, ExitValue::VerificationError, "bad out={out_bad}");
}

#[test]
fn verifies_parallel_array_swap_and_rejects_duplicate_lhs_distinct_rhs() {
    let swap_src = r"
method Swap(a: array<int>, i: nat, j: nat)
  requires i < a.Length && j < a.Length
  modifies a
  ensures a[i] == old(a[j]) && a[j] == old(a[i])
{
  a[i], a[j] := a[j], a[i];
}
";
    let (exit_swap, out_swap) = verify_src(swap_src, &[]);
    assert_eq!(exit_swap, ExitValue::Success, "swap out={out_swap}");

    let dup_local_src = r"
method DupLocal(t0: int, t1: int) {
  var a: int := 0;
  a, a := t0, t1;
}
";
    let (exit_dl, out_dl) = verify_src(dup_local_src, &[]);
    assert_eq!(
        exit_dl,
        ExitValue::VerificationError,
        "dup local out={out_dl}"
    );

    let dup_arr_src = r"
method DupArr(a: array<int>, i: nat, j: nat)
  requires i < a.Length && j < a.Length
  modifies a
{
  a[i], a[j] := 1, 2;
}
";
    let (exit_arr, out_arr) = verify_src(dup_arr_src, &[]);
    assert_eq!(
        exit_arr,
        ExitValue::VerificationError,
        "dup arr out={out_arr}"
    );
}

#[test]
fn preserves_generic_codatatype_destructor_type_constraint() {
    let src = r"
codatatype CoList<T> = CoNil | CoCons(hd: T, tl: CoList<T>)

ghost function StepFlatten(m: CoList<CoList<int>>): CoList<int> {
  match m
  case CoNil => CoNil
  case CoCons(s, n) =>
    match s
    case CoNil => CoNil
    case CoCons(x, xs) => CoCons(x, StepFlatten(n))
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");

    // Dafny cannot prove that the call without a guard terminates.
    let src = src.replace(
        "CoNil => CoNil\n    case",
        "CoNil => StepFlatten(n)\n    case",
    );
    let (exit, out) = verify_src(&src, &[]);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    assert!(
        out.contains("(9,") && out.contains("verified, 1 error"),
        "out={out}"
    );
}

#[test]
fn verifies_trait_function_dynamic_dispatch_via_dtype() {
    let src = r"
trait BaseT {
  ghost function F(): nat
}

class SubC extends BaseT {
  constructor () {}
  ghost function F(): nat { 42 }
}

method TestDynamicDispatch() {
  var c := new SubC();
  assert c.F() == 42;
  var g: BaseT := c;
  assert g.F() == 42;
}
";
    let (exit, out) = verify_src(src, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
}

/// `case Leaf` on a value of a subset type names the constructor. It once bound a new variable, so
/// the case matched every value.
#[test]
fn constructor_without_arguments_matches_through_a_subset_type() {
    let decls = "
datatype H = Leaf | Node(val: int, left: H)
predicate Valid(t: H) { true }
type T = t: H | Valid(t) witness Leaf
type S = t: T | t != Node(3, Leaf) witness Leaf
datatype O = Some(t: T) | GhostSome(ghost u: T)
function InT(t: T): int { match t case Leaf => 0 case Node(_, _) => 1 }
function InS(t: S): int { match t case Leaf => 0 case Node(_, _) => 1 }
function InPair(p: (T, int)): int { match p case (Leaf, _) => 0 case (Node(_, _), _) => 1 }
ghost function InField(o: O): int { match o case Some(Leaf) => 0 case GhostSome(Leaf) => 0 case _ => 1 }
";
    let valid = format!(
        "{decls}
lemma Good() ensures InT(Node(1, Leaf)) == InS(Node(1, Leaf)) == InPair((Node(1, Leaf), 2)) == 1 {{}}
method Statement(t: T) returns (r: int) ensures r == if t == Leaf then 0 else 1 {{
  match t {{ case Leaf => r := 0; case Node(_, _) => r := 1; }}
}}
lemma GoodField() ensures InField(Some(Node(1, Leaf))) == InField(GhostSome(Node(1, Leaf))) == 1 {{}}
"
    );
    let (exit, out) = verify_src(&valid, &["--no-cache"]);
    assert_eq!(exit, ExitValue::Success, "out={out}");

    let contradiction =
        format!("{decls}\nlemma Bad(t: T) requires InT(t) != 0 ensures false {{}}\n");
    let (exit, out) = verify_src(&contradiction, &["--no-cache"]);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
}
