//! Regression tests for work package WP-01 of the bug audit. Each test names its finding.
//! Expected results come from Dafny 4.11.0.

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

/// `dafny1/SeparationLogicList.dfy` from the Dafny test suite, without comments.
///
/// The postcondition of `List.Cons` is the point of this program. Z3 is incomplete on the native
/// form of that VC and on each assertion alone, and it proves the SMT-LIB2 form of the whole VC.
const SEPARATION_LOGIC_LIST: &str = r"
class Node<T(0)> {
  var data: T
  var next: Node?<T>
  static ghost predicate ListSegment(q: seq<T>, from: Node?<T>, to: Node?<T>, S: set<Node<T>>)
    reads S
  {
    if q == []
    then from == to
    else from != null && from in S && from.data == q[0] && ListSegment(q[1..], from.next, to, S - {from})
  }
  static method Create(x: T) returns (l: Node<T>, ghost S: set<Node<T>>)
    ensures ListSegment([x], l, null, S) && fresh(S);
  {
    if (*) {
      l := new Node<T>;
      l.data := x;
      l.next := null;
      S := {l};
    } else {
      l, S := Cons(x, null, [], {});
    }
  }
  static method Cons(x: T, tail: Node?<T>, ghost q: seq<T>, ghost S: set<Node<T>>) returns (l: Node<T>, ghost U: set<Node<T>>)
    requires ListSegment(q, tail, null, S);
    ensures ListSegment([x] + q, l, null, U) && fresh(U - S);
  {
    l := new Node<T>;
    l.data := x;
    l.next := tail;
    U := S + {l};
  }
}
class ListNode<T(0)> {
  ghost var Contents: seq<T>
  ghost var Repr: set<ListNode<T>>
  var data: T
  var next: ListNode?<T>
  static ghost predicate IsList(l: ListNode?<T>)
    reads l, if l != null then l.Repr else {}
  {
    if l == null then
      true
    else if l.next == null then
      l in l.Repr && l.Contents == [l.data]
    else
      {l, l.next} <= l.Repr && l.Contents == [l.data] + l.next.Contents && l.next.Repr <= l.Repr - {l} && IsList(l.next)
  }
  static method Create(x: T) returns (l: ListNode<T>)
    ensures IsList(l) && l.Contents == [x] && fresh({l} + l.Repr);
  {
    if (*) {
      l := new ListNode<T>;
      l.data := x;
      l.next := null;
      l.Repr := {l};
      l.Contents := [x];
    } else {
      l := Cons(x, null);
    }
  }
  static method Cons(x: T, tail: ListNode?<T>) returns (l: ListNode<T>)
    requires IsList(tail)
    ensures IsList(l)
    ensures tail == null ==> l.Contents == [x] && fresh({l} + l.Repr)
    ensures tail != null ==> l.Contents == [x] + tail.Contents && fresh({l} + l.Repr - tail.Repr)
  {
    l := new ListNode<T>;
    l.data := x;
    l.next := tail;
    if tail != null {
      l.Repr := tail.Repr + {l};
      l.Contents := [x] + tail.Contents;
    } else {
      l.Repr := {l};
      l.Contents := [x];
    }
  }
}
class List<T(0)>
{
  ghost var Contents: seq<T>
  ghost var Repr: set<object>
  var head: LLNode<T>
  ghost predicate IsList()
    reads this, Repr
  {
    this in Repr && head in Repr &&
    head.Repr <= Repr && this !in head.Repr && head.IsWellFormed() &&
    Contents == head.TailContents
  }
  constructor Init()
    ensures IsList() && Contents == [] && fresh(Repr)
  {
    var h: LLNode<T> := new LLNode<T>;
    h.next := null;
    h.TailContents := [];
    h.Repr := {h};
    head := h;
    Contents := [];
    Repr := {this} + h.Repr;
  }
  method Cons(x: T)
    requires IsList()
    modifies Repr
    ensures IsList() && Contents == [x] + old(Contents) && fresh(Repr - old(Repr))
  {
    head.data := x;
    assert head.IsWellFormed();
    var h: LLNode<T> := new LLNode<T>;
    h.next := head;
    h.TailContents := [x] + head.TailContents;
    h.Repr := {h} + head.Repr;
    head := h;
    Contents := [x] + Contents;
    Repr := Repr + {h};
  }
}
class LLNode<T(0)>
{
  var data: T
  var next: LLNode?<T>
  ghost var TailContents: seq<T>
  ghost var Repr: set<object>
  ghost predicate IsWellFormed()
    reads this, Repr
  {
    this in Repr &&
    (next == null ==> TailContents == []) &&
    (next != null ==>
      next in Repr &&
      next.Repr <= Repr && this !in next.Repr && next.IsWellFormed() &&
      TailContents == [next.data] + next.TailContents)
  }
}
";

/// EXT-16: the verdict depended on whether a wall-clock cap stopped the first attempt.
#[test]
fn ext_16_whole_vc_decides_when_single_assertions_are_incomplete() {
    let (exit, out) = verify_src(SEPARATION_LOGIC_LIST, &[]);
    assert_eq!(exit, ExitValue::Success, "out={out}");
    assert!(out.contains(" verified, 0 errors"), "out={out}");
}

/// EXT-16 control: the same program with a wrong ghost update still has its one error.
#[test]
fn ext_16_control_broken_postcondition_is_an_error() {
    let broken = SEPARATION_LOGIC_LIST.replace(
        "    head := h;\n    Contents := [x] + Contents;",
        "    head := h;\n    Contents := Contents;",
    );
    assert_ne!(broken, SEPARATION_LOGIC_LIST);
    let (exit, out) = verify_src(&broken, &[]);
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    assert_eq!(
        out.matches("Error: a postcondition could not be proved on this return path")
            .count(),
        1,
        "out={out}"
    );
    assert!(out.contains(" verified, 1 error"), "out={out}");
}

/// EXT-16 control: false goals keep their errors and positions, with and without a time limit.
#[test]
fn ext_16_control_false_goals_keep_their_positions() {
    let src = r"function F(x: int): int
method M(a: array<int>, k: int)
  requires forall i :: 0 <= i < a.Length ==> F(a[i]) > 0
{
  assert k == k;
  assert forall i :: 0 <= i < a.Length ==> F(a[i]) > 0;
  assert exists i :: F(i) > 3;
  assert forall i :: F(i) == F(i + 1);
}
method One(s: seq<int>)
  requires |s| > 0
{
  assert exists i :: 0 <= i < |s| && F(s[i]) == 7;
}
method P(r: real)
  requires r > 1.0
{
  assert r * r > r;
  assert r * r > 2.0;
}
";
    for flags in [&[][..], &["--verification-time-limit:300"][..]] {
        let (exit, out) = verify_src(src, flags);
        assert_eq!(exit, ExitValue::VerificationError, "out={out}");
        let positions: Vec<&str> = out
            .lines()
            .filter_map(|line| line.strip_suffix(": Error: assertion might not hold"))
            .filter_map(|line| line.rsplit_once('(').map(|(_, position)| position))
            .collect();
        assert_eq!(positions, ["7,2)", "8,2)", "13,2)", "19,2)"], "out={out}");
        assert!(out.contains(" verified, 4 errors"), "out={out}");
    }
}
