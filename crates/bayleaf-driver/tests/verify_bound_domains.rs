//! Regression oracles for implicit subset binders, type instantiation and arithmetic
//! witnesses. Each case checks the diagnostic lines and summary from the pinned nightly.
use bayleaf_core::parse_cli_args;
use bayleaf_driver::run_with_options;

fn check(src: &str, lines: &[usize], verified: usize) {
    let opts = parse_cli_args(["verify", "--allow-warnings", "--no-cache", "--stdin"])
        .expect("parse verify args");
    let mut out = Vec::new();
    run_with_options(&opts, Some(src.to_owned()), &mut out);
    let out = String::from_utf8_lossy(&out);
    let mut errors: Vec<usize> = out
        .lines()
        .filter_map(|line| {
            let (place, _) = line.split_once("): Error")?;
            place.rsplit_once('(')?.1.split_once(',')?.0.parse().ok()
        })
        .collect();
    errors.sort_unstable();
    assert_eq!(errors, lines, "{out}");
    let n = lines.len();
    let plural = if n == 1 { "" } else { "s" };
    assert!(
        out.contains(&format!(
            "finished with {verified} verified, {n} error{plural}"
        )),
        "{out}"
    );
}

#[test]
fn implicit_binders_keep_the_base_type() {
    check(
        r"function H(v:nat):bool {v>=0}
function Good(i:int):bool {true}
type Pos = i:int | i>0 witness 1
function J(v:Pos):bool {true}
type Elt = i:nat | i<7
function K(v:Elt):bool {true}
ghost predicate Unbounded(){ forall x :: H(x) }
ghost predicate Explicit(){ forall x:nat :: H(x) }
ghost predicate Range(){ forall x | x>=0 :: H(x) }
ghost predicate Lookup(s:set<nat>){forall x :: x in s ==> H(x)}
ghost predicate Lookup2(s:set<nat>){forall x | x in s :: H(x)}
ghost predicate Existential(){exists x :: H(x)}
ghost predicate PosDomain(){forall x :: J(x)}
ghost predicate NestedDomain(){forall x :: K(x)}
ghost predicate PosExplicit(){forall x:Pos :: J(x)}
ghost predicate Both(){forall x :: Good(x) ==> H(x)}
ghost predicate Under(s:set<nat>){forall x :: x in s ==> x >= 0}
ghost predicate Guard(x:int){x<0 || H(x)}
ghost predicate SelfGuard(){forall x :: x<0 || H(x)}
lemma Spec() ensures forall x :: H(x) {}
lemma Body() {assert forall x :: H(x);}
lemma Body2() {assert forall x:nat :: H(x);}
",
        &[7, 12, 13, 14, 16, 20, 20, 21, 21],
        8,
    );
}

#[test]
fn arrow_preconditions_on_the_reachable_domain() {
    check(
        r"predicate A(p: nat -> bool, q: nat --> int)
  requires forall x :: p(x) ==> q.requires(x)
{ true }
predicate B(p: nat -> bool, q: nat --> int)
  requires forall x: int :: p(x) ==> q.requires(x)
{ true }
predicate C(p: nat -> bool, q: nat --> int)
  requires forall x: nat :: p(x) ==> q.requires(x)
{ true }
predicate D(p: nat -> bool, q: nat --> int, x: int)
  requires p(x) ==> q.requires(x)
{ true }
predicate E(p: nat -> bool, q: nat --> int, x: int)
  requires x >= 0 && p(x) ==> q.requires(x)
{ true }
predicate F(q: nat --> int,x: int)
  requires q.requires(x)
{ true }
predicate G(p: nat -> bool, x:int)
{p(x)}
function H(v:nat):bool {true}
predicate I()
  requires forall x :: H(x)
{true}",
        &[2, 5, 11, 17, 20, 23],
        2,
    );
}

#[test]
fn explicit_and_inferred_lambda_domains() {
    check(
        r"predicate Needs(p:nat->bool,q:nat-->nat)
 requires forall n :: p(n) ==> q.requires(n)
{true}
lemma Caller() ensures Needs(x=>true,x=>x) {}
lemma CallerExplicit() ensures Needs((x:nat)=>true,(x:nat)=>x) {}
lemma CallerInt() ensures Needs((x:int)=>true,(x:int)=>x) {}
lemma CallerBad() ensures Needs(x=>true, (x:nat) requires x>2 =>x) {}
lemma CallerGuard() ensures Needs(x=>x>2, (x:nat) requires x>2 =>x) {}",
        &[2, 5, 7],
        8,
    );
}

#[test]
fn generic_quantifiers_use_the_instantiated_domain() {
    check(
        r"datatype Entry = Entry(row: nat, col: nat)
function RequiresInjective<T(!new)>(f: T->T): bool
  requires forall x: T,y: T :: x != y ==> f(x) != f(y)
{true}
function Moves(d:nat):bool{
  var shift := (p:Entry) => Entry(p.row+d,p.col);
  RequiresInjective(shift)
}
function Fixed():bool{
  var f := (p:Entry) => Entry(p.row+1,p.col);
  RequiresInjective(f)
}
function Id():bool{
  RequiresInjective((p:Entry)=>p)
}
function Drops(d:nat):bool{
  var shift := (p:Entry) => Entry(p.row+d,0);
  RequiresInjective(shift)
}
function Ints(d:int):bool{
  RequiresInjective((p:int) => p+d)
}
function Constant(d:int):bool{
  RequiresInjective((p:int) => d)
}
lemma Symbolic(d:nat){
  var shift := (p:Entry) => Entry(p.row+d,p.col);
  assert forall a:Entry,b:Entry :: a!=b ==> shift(a)!=shift(b);
}
lemma Direct(d:nat){
  assert forall a:Entry,b:Entry :: a!=b ==> Entry(a.row+d,a.col)!=Entry(b.row+d,b.col);
}",
        &[18, 24],
        6,
    );
}

#[test]
fn a_named_predicate_keeps_the_callers_quantifier_domain() {
    // The CLI cannot read consumed stdin a second time for a snippet.
    let opts = parse_cli_args([
        "verify",
        "--allow-warnings",
        "--no-cache",
        "--show-snippets:false",
        "--stdin",
    ])
    .expect("parse verify args");
    for (lambda, valid) in [
        ("(p:Pair) => Mk(p.b,p.a)", true),
        ("(p:Pair) => Mk(p.b,p.b)", false),
        ("(k:int) => k+5", true),
        ("(k:int) => k-k", false),
    ] {
        let source = format!(
            r"datatype Pair = Mk(a:int,b:int)
ghost predicate Distinct<T(!new)>(f:T->T) {{
  forall i:T,j:T :: i != j ==> f(i) != f(j)
}}
function Require<U(!new)>(f:U->U):bool
  requires Distinct(f)
{{ true }}
function Use(): bool {{ Require({lambda}) }}
"
        );
        let mut output = Vec::new();
        let exit = run_with_options(&opts, Some(source), &mut output);
        let (expected, text) = if valid {
            (
                bayleaf_core::ExitValue::Success,
                "\nDafny program verifier finished with 1 verified, 0 errors\n",
            )
        } else {
            (
                bayleaf_core::ExitValue::VerificationError,
                "<stdin>(8,30): Error: function precondition could not be proved\n\
                 <stdin>(6,19): Related location: this proposition could not be proved\n\
                 <stdin>(3,2): Related location: this proposition could not be proved\n\
                 \nDafny program verifier finished with 0 verified, 1 error\n",
            )
        };
        assert_eq!(exit, expected, "{lambda}");
        assert_eq!(String::from_utf8(output).expect("UTF-8"), text, "{lambda}");
    }
}

#[test]
fn a_partial_callback_must_cover_the_entire_instantiated_domain() {
    let source = r"ghost predicate Total<V(!new)>(f:V --> V) {
  forall x:V :: f.requires(x)
}
function Consume<U(!new)>(f:U --> U):bool
  requires Total(f)
{ true }
function Use():bool { Consume((x:nat) requires x >= 0 => x) }
";
    check(source, &[], 2);
    check(&source.replace("x >= 0", "x > 0"), &[7], 1);
    check(&source.replace("x:nat", "x:int"), &[7], 1);
}

#[test]
fn permuting_all_fields_is_injective() {
    check(
        r"datatype Pair = P(a:int,b:int)
function Accept<T(!new)>(f:T->T):bool
 requires forall u:T,v:T :: u != v ==> f(u) != f(v)
{true}
function Concrete(f:Pair->Pair):bool
 requires forall u:Pair,v:Pair :: u != v ==> f(u) != f(v)
{true}
function Generic(): bool {
  Accept((p:Pair)=>P(p.b,p.a))
}
function Defined(): bool {
  Concrete((p:Pair)=>P(p.b,p.a))
}
lemma Shift(){assert forall u:Pair,v:Pair :: u != v ==> P(u.b,u.a) != P(v.b,v.a);}",
        &[],
        3,
    );
}

#[test]
fn ground_arithmetic_is_a_witness_for_a_symbolic_divisor() {
    check(
        r"lemma Tiles() {
  assert 12 % 3 == 0;
  assert exists k | 1 < k < 12 :: 12 % k == 0;
}
lemma Groups() {
  assert 30 / 5 == 6;
  assert exists k | 3 < k < 8 :: 30 / k == 6;
}
lemma Allocation() {
  assert 9 * 7 == 63;
  assert exists k | 1 < k < 10 :: 9 * k == 63;
}
lemma Hole() {
  assert 12 % 3 == 0;
  assert exists k | 3 < k < 5 :: 12 % k == 1;
}
lemma TilesDynamic(n:int,k:int) requires k>0 && n % k == 0 {
  assert exists x | 0 < x :: n % x == 0;
}",
        &[15],
        5,
    );
}

#[test]
fn generic_function_parameters_are_upper_bounds() {
    check(
        r"datatype List<T> = Empty | Node(head: T, tail: List<T>)
function Sample<A,B>(f: A -> B, xs: List<A>): B
  requires xs.Node?
{ f(xs.head) }
function Backwards<A,B>(xs: List<A>, f: A -> B): B
  requires xs.Node?
{ f(xs.head) }
method Use(ns:List<nat>) requires ns.Node? {
  var r := Sample(x => x + 1, ns);
  assert r > 0;
  var s := Backwards(ns, x => x + 1);
  assert r == s;
  var t := Sample((x:int) => x + 1, ns);
  assert t == r;
}
method Unsound(xs:List<int>) requires xs.Node? {
  var r := Sample((x:nat) => x + 1, xs);
  assert r > 0;
}",
        &[17, 18],
        3,
    );
}

#[test]
fn implicit_reference_domains_are_nullable_except_in_invariant_arguments() {
    check(
        r"class Link { }
class Box<T> { }
datatype Data<T> = Make(x: T)
datatype Covariant<+T> = Pack(x: T)
predicate Node(p: Link) { true }
predicate SeqNode(p: seq<Link>) { true }
predicate ArrayNode(p: array<Link>) { true }
predicate BoxNode(p: Box<Link>) { true }
predicate DataNode(p: Data<Link>) { true }
predicate CovariantNode(p: Covariant<Link>) { true }

lemma Domains() {
  assert forall x :: Node(x);
  assert forall x :: SeqNode(x);
  assert forall x :: ArrayNode(x);
  assert forall x :: BoxNode(x);
  assert forall x :: DataNode(x);
  assert forall x :: CovariantNode(x);
}
lemma MemberDomain(s: set<Link>) {
  assert forall x | x in s :: Node(x);
  assert forall x <- s :: Node(x);
}
lemma TakesNodes(s: seq<Link>) ensures |s| >= 0 {}
lemma Call() { forall s { TakesNodes(s); } }
lemma TypedCall() { forall s: seq<Link> { TakesNodes(s); } }
lemma CheckConclusion() {
  forall t ensures Node(t) { assume {:axiom} false; }
}
lemma GuardConclusion() {
  forall t | t != null ensures Node(t) {}
}
",
        &[13, 14, 15, 16, 18, 25, 28],
        4,
    );
}

#[test]
fn invariant_constructor_arguments_use_the_inferred_refinement() {
    check(
        r"codatatype Stream<T> = Nil | Cons(head: T, tail: Stream<T>)
datatype List<T> = Empty | Pair(head: T, tail: List<T>)
datatype Shell<T> = Shell(head: T, other: T)
ghost function First(n: nat, rest: Stream<int>): Stream<int> { Cons(n, rest) }
ghost function Reverse(n: nat, rest: Stream<int>): Stream<int> { Cons(tail := rest, head := n) }
ghost function Wide(n: int, rest: Stream<int>): Stream<int> { Cons(n, rest) }
ghost function Narrow(n: nat, rest: Stream<nat>): Stream<int> { Cons(n, rest) }
ghost function Explicit(n: nat, rest: Stream<int>): Stream<int> { Stream<int>.Cons(n, rest) }
ghost function Cast(n: nat, rest: Stream<int>): Stream<int> { Cons(n as int, rest) }
ghost function NilTail(n: nat): Stream<int> { Cons(n, Nil) }
ghost function PairBad(n: nat, rest: List<int>): List<int> { Pair(n, rest) }
ghost function ShellOK(n: nat, x:int): Shell<int> { Shell(n, x) }
ghost function CatGood(n: nat, rest: Stream<int>): Stream<int> { Cons(n, Cons(n, Nil)) }
",
        &[4, 5, 7, 11],
        2,
    );
}
