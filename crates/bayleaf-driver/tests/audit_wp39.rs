//! Output parity of compiled programs with Dafny 4.11.0: Python and C# (WP-39).

mod audit_support;

use audit_support::{MANAGED, check};

/// BUG-C-051: a datatype update with field names that the runtime uses.
#[test]
fn bug_c_051_update_of_field_named_v() {
    check(
        MANAGED,
        r#"datatype D = D(v: int)
method Main() {
  print D(1).(v := 9), "\n";
}
"#,
        "9\n",
    );
}

/// BUG-C-051: updates of fields named `v`, `self` and `kwargs`.
#[test]
fn bug_c_051_update_names() {
    check(
        MANAGED,
        r#"datatype D = D(v: int, self: int, kwargs: bool) | E(v: int)
datatype One = One(v: int)
codatatype S = Cons(h: int, t: S)
function From(n: int): S { Cons(n, From(n + 1)) }
method Main() {
  print D(1, 2, true).(v := 9), " ", D(1, 2, true).(self := 9, kwargs := false), " ", E(3).(v := 4), " ", One(1).(v := 2), "\n";
  print From(3).(h := 100).t.h, " ", From(3).(t := From(9)).t.h, "\n";
}
"#,
        "D.D(9, 2, true) D.D(1, 9, false) D.E(4) 2\n4 9\n",
    );
}

/// BUG-C-052: a closure keeps the `this` of its own call.
#[test]
fn bug_c_052_closure_in_tail_recursion() {
    check(
        MANAGED,
        r#"datatype L = One(h: int) | Cons(h: int, t: L) {
  function Fs(acc: seq<() -> int>): seq<() -> int>
    decreases this
  {
    match this
    case One(_) => acc
    case Cons(_, t) => t.Fs(acc + [() => this.h])
  }
}
method Main() {
  var fs := Cons(1, Cons(2, One(3))).Fs([]);
  if |fs| == 2 { print fs[0](), fs[1](), "\n"; }
}
"#,
        "12\n",
    );
}

/// BUG-C-052, BUG-C-053: closures over `this` and parameters in tail recursion.
#[test]
fn bug_c_052_053_closures_in_loops_of_tail_calls() {
    check(
        &["js", "py", "go", "cs"],
        r#"datatype L = Nil | Cons(h: int, t: L) {
  function Fs(acc: seq<() -> int>, k: int): seq<() -> int> decreases this {
    match this case Nil => acc case Cons(_, t) => t.Fs(acc + [() => this.h * k], k + 1)
  }
  function Vs(acc: seq<int -> int>): seq<int -> int> decreases this {
    match this case Nil => acc case Cons(_, t) => t.Vs(acc + [this.Add])
  }
  function Add(n: int): int { if Cons? then h + n else n }
  method Ms(acc: seq<() -> int>) returns (r: seq<() -> int>) decreases this {
    if this.Nil? { return acc; }
    r := t.Ms(acc + [() => this.Add(100)]);
  }
}
class Node {
  var v: int
  const next: Node?
  constructor (v: int, n: Node?) { this.v := v; next := n; }
  method Fs(n: nat, acc: seq<() ~> int>) returns (r: seq<() ~> int>) {
    if n == 0 || next == null { return acc + [() reads this => this.v]; }
    r := next.Fs(n - 1, acc + [() reads this => this.v]);
  }
}
function Loop(n: nat, acc: seq<() -> int>): seq<() -> int> { if n == 0 then acc else Loop(n - 1, acc + [() => n]) }
method Main() {
  var l := Cons(1, Cons(2, Cons(3, Nil)));
  var fs := l.Fs([], 1); print seq(|fs|, i requires 0 <= i < |fs| => fs[i]()), "\n";
  var vs := l.Vs([]); print seq(|vs|, i requires 0 <= i < |vs| => vs[i](10)), "\n";
  var ms := l.Ms([]); print seq(|ms|, i requires 0 <= i < |ms| => ms[i]()), "\n";
  var n := new Node(1, null); var m := new Node(2, n); var ns := m.Fs(5, []);
  if |ns| == 2 { print ns[0](), ns[1](), "\n"; }
  var ls := Loop(4, []); print seq(|ls|, i requires 0 <= i < |ls| => ls[i]()), "\n";
}
"#,
        "[1, 4, 9]\n[11, 12, 13]\n[101, 102, 103]\n21\n[4, 3, 2, 1]\n",
    );
}

/// BUG-C-053: a method value keeps the `this` of its own call.
#[test]
fn bug_c_053_method_value_in_tail_recursion() {
    check(
        MANAGED,
        r#"datatype L = Nil | Cons(h: int, t: L) {
  function Fs(acc: seq<() -> int>): seq<() -> int>
    decreases this
  {
    match this
    case Nil => acc
    case Cons(_, t) => t.Fs(acc + [() => this.h])
  }
}
method Main() {
  var fs := Cons(1, Cons(2, Nil)).Fs([]);
  if |fs| == 2 { print fs[0](), fs[1](), "\n"; }
}
"#,
        "12\n",
    );
}

/// BUG-C-055: an iterator with an empty body in C#.
#[test]
fn bug_c_055_empty_iterator() {
    check(
        &["py", "cs"],
        r#"iterator Gen() yields (x: int)
{
}
method Main()
  decreases *
{
  var it := new Gen();
  var more := it.MoveNext();
  print more, "\n";
}
"#,
        "false\n",
    );
}

/// BUG-C-056: an iterator without `yield` in Python.
#[test]
fn bug_c_056_iterator_without_yield() {
    check(
        &["py", "cs"],
        r#"iterator Gen() yields (x: int) { }
method Main() decreases * { var it := new Gen(); var more := it.MoveNext(); print more, "\n"; }
"#,
        "false\n",
    );
}

/// BUG-C-024: collections print in the order of their hash codes in C#.
#[test]
fn bug_c_024_print_order() {
    check(
        &["cs"],
        r#"datatype D = D(x: int)
method Main() {
  print {D(2), D(1), D(3)}, "\n";
  print map[D(2) := 1, D(1) := 2], " ", multiset{D(2), D(1)}, "\n";
}
"#,
        "{1, 2, 3}\nmap[1 := 2, 2 := 1] multiset{1, 2}\n",
    );
}

/// BUG-C-024: the print order for all types of elements.
#[test]
fn bug_c_024_print_order_of_all_types() {
    check(
        &["cs"],
        r#"datatype D = D(x: int)
datatype E = A(x: int, y: string) | B | C(d: E) | F(s: seq<int>, r: real)
datatype P<T> = P(t: T, u: T)
method Main() {
  print {D(2), D(1), D(3)}, " ", map[D(2) := 1, D(1) := 2], " ", multiset{D(2), D(1), D(2)}, "\n";
  print {C(B), B, A(2, "b"), A(1, "zz"), A(2, "a"), C(A(1, "")), F([1, 2], 0.5), F([], 1.0)}, "\n";
  print map[C(B) := 1, B := 2, A(1, "x") := 3, A(0, "x") := 4], " ", multiset{C(B), B, C(B), A(1, "x")}, "\n";
  print {(3, 1), (1, 3), (2, 2), (1, 2)}, " ", {(true, 'c'), (false, 'c'), (false, 'a')}, "\n";
  print {{3, 1}, {2}, {}, {1}}, " ", {[3, 1], [1, 3], [], [2]}, " ", {map[1 := 2], map[2 := 1], map[]}, " ", {multiset{1}, multiset{2, 2}, multiset{}}, "\n";
  print {0.5, 1.0, 0.25, -3.0}, " ", {-1, -5, 3, 0}, " ", {"b", "ab", "", "a"}, " ", {'b', 'a'}, " ", {true, false}, "\n";
  print {P(1, 2), P(2, 1), P(0, 0)}, " ", map[(2, 1) := 'a', (1, 2) := 'b'], " ", map["b" := 1, "a" := 2], " ", map[3 := 1, 1 := 2], " ", multiset{3, 1, 3}, "\n";
}
"#,
        "{1, 2, 3} map[1 := 2, 2 := 1] multiset{1, 2, 2}\n{E.B, E.C(E.B), E.A(2, \"a\"), E.A(2, \"b\"), E.A(1, \"zz\"), E.F([], 1.0), E.F([1, 2], 0.5), E.C(E.A(1, \"\"))}\nmap[E.B := 2, E.C(E.B) := 1, E.A(0, \"x\") := 4, E.A(1, \"x\") := 3] multiset{E.B, E.C(E.B), E.C(E.B), E.A(1, \"x\")}\n{(1, 2), (1, 3), (2, 2), (3, 1)} {(false, 'a'), (false, 'c'), (true, 'c')}\n{{}, {1}, {2}, {1, 3}} {[], [2], [1, 3], [3, 1]} {map[], map[1 := 2], map[2 := 1]} {multiset{}, multiset{1}, multiset{2, 2}}\n{-3.0, 1.0, 0.5, 0.25} {-5, -1, 0, 3} {[], ['a'], ['b'], ['a', 'b']} {'a', 'b'} {false, true}\n{P.P(0, 0), P.P(1, 2), P.P(2, 1)} map[(1, 2) := 'b', (2, 1) := 'a'] map[['a'] := 2, ['b'] := 1] map[1 := 2, 3 := 1] multiset{1, 3, 3}\n",
    );
}

/// BUG-C-024: `:|` takes the first element in the order of Dafny.
#[test]
fn bug_c_024_choice_from_a_collection() {
    let src = r#"datatype D = D(x: int, y: int)
method Main() {
  var s := {5, 3, 9};
  var x :| x in s; print x, "\n";
  var d :| d in {D(9, 1), D(1, 9), D(3, 3)}; print d, "\n";
  var t := s; while t != {} decreases |t| { var e :| e in t; print e, " "; t := t - {e}; } print "\n";
  var k :| k in map[8 := 1, 2 := 2]; print k, "\n";
  var m :| m in multiset{8, 2, 2}; print m, "\n";
  var q := seq(3, i => i); var i :| 0 <= i < 3 && q[i] > 0; print i, "\n";
}
"#;
    check(&["js", "go"], src, "5\nD.D(9, 1)\n5 3 9 \n8\n8\n1\n");
    check(&["py"], src, "9\nD.D(3, 3)\n9 3 5 \n8\n8\n1\n");
    check(&["java"], src, "3\nD.D(9, 1)\n3 5 9 \n2\n2\n1\n");
    check(&["cs"], src, "3\nD.D(1, 9)\n3 5 9 \n2\n2\n1\n");
}

/// BUG-C-024: the print order after each collection operation.
#[test]
fn bug_c_024_print_order_in_all_targets() {
    let src = r#"datatype P<T> = P(t: T, u: T)
datatype E = A(x: int) | B | C(d: E, y: int)
method Main() {
  print {5, 3, 9, 3, 1}, " ", {30, 1, 17, 200, 33, 65, 2}, " ", {-1, -5, 3, 0, 1000000000000000000000000}, " ", {30, 1} + {17, 200, 33} - {1}, " ", {30, 1, 17} * {17, 1}, "\n";
  print {(3, 1), (1, 3), (2, 2), (1, 2)}, " ", {(true, 7), (false, 7), (false, 8)}, " ", {[3, 1], [1, 3], [], [2]}, "\n";
  print {{3, 1}, {2}, {}, {1}}, " ", {0.5, 1.0, 0.25, -3.0}, " ", {true, false}, " ", {map[1 := 2], map[2 := 1], map[]}, " ", {multiset{1}, multiset{2, 2}, multiset{}}, "\n";
  print {P(1, 2), P(2, 1), P(0, 0)}, " ", {A(3), B, C(B, 2), A(1), C(A(1), 0)}, "\n";
  print map[(2, 1) := 1, (1, 2) := 2], " ", map[3 := 1, 1 := 2, 40 := 7, 17 := 9], " ", multiset{3, 1, 3, 40, 17}, " ", map[3 := 1, 1 := 2].Items, " ", map[30 := 1, 1 := 2].Keys, " ", map[3 := 10, 1 := 2].Values, "\n";
  print set x | 0 <= x < 40 :: x * 7 % 31, " ", set x | x in [40, 1, 33, 8, 65], "\n";
  print map x | x in {30, 1, 17, 200} :: x + 1, " ", map[1 := 2, 9 := 3] + map[40 := 1, 1 := 5, 17 := 2], " ", map[1 := 2, 9 := 3, 33 := 1] - {9}, "\n";
}
"#;
    check(
        &["js", "go"],
        src,
        "{5, 3, 9, 1} {30, 1, 17, 200, 33, 65, 2} {-1, -5, 3, 0, 1000000000000000000000000} {30, 17, 200, 33} {1, 17}\n{(3, 1), (1, 3), (2, 2), (1, 2)} {(true, 7), (false, 7), (false, 8)} {[3, 1], [1, 3], [], [2]}\n{{3, 1}, {2}, {}, {1}} {0.5, 1.0, 0.25, -3.0} {true, false} {map[1 := 2], map[2 := 1], map[]} {multiset{1}, multiset{2, 2}, multiset{}}\n{P.P(1, 2), P.P(2, 1), P.P(0, 0)} {E.A(3), E.B, E.C(E.B, 2), E.A(1), E.C(E.A(1), 0)}\nmap[(2, 1) := 1, (1, 2) := 2] map[3 := 1, 1 := 2, 40 := 7, 17 := 9] multiset{3, 3, 1, 40, 17} {(3, 1), (1, 2)} {30, 1} {10, 2}\n{0, 7, 14, 21, 28, 4, 11, 18, 25, 1, 8, 15, 22, 29, 5, 12, 19, 26, 2, 9, 16, 23, 30, 6, 13, 20, 27, 3, 10, 17, 24} {40, 1, 33, 8, 65}\nmap[30 := 31, 1 := 2, 17 := 18, 200 := 201] map[40 := 1, 1 := 5, 17 := 2, 9 := 3] map[1 := 2, 33 := 1]\n",
    );
    check(
        &["py"],
        src,
        "{9, 3, 5, 1} {1, 33, 65, 2, 17, 200, 30} {0, 1000000000000000000000000, 3, -5, -1} {200, 17, 30, 33} {17, 1}\n{(3, 1), (1, 2), (1, 3), (2, 2)} {(false, 7), (true, 7), (false, 8)} {[3, 1], [], [1, 3], [2]}\n{{}, {2}, {1}, {1, 3}} {0.5, 1.0, -3.0, 0.25} {false, true} {map[], map[2 := 1], map[1 := 2]} {multiset{}, multiset{2, 2}, multiset{1}}\n{P.P(1, 2), P.P(2, 1), P.P(0, 0)} {E.A(1), E.C(E.B, 2), E.B, E.A(3), E.C(E.A(1), 0)}\nmap[(1, 2) := 2, (2, 1) := 1] map[3 := 1, 17 := 9, 1 := 2, 40 := 7] multiset{3, 3, 1, 40, 17} {(3, 1), (1, 2)} {1, 30} {10, 2}\n{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30} {1, 33, 65, 40, 8}\nmap[200 := 201, 30 := 31, 1 := 2, 17 := 18] map[17 := 2, 40 := 1, 9 := 3, 1 := 5] map[33 := 1, 1 := 2]\n",
    );
    check(
        &["java"],
        src,
        "{1, 3, 5, 9} {1, 17, 33, 65, 2, 200, 30} {-1, 0, 1000000000000000000000000, 3, -5} {17, 33, 200, 30} {1, 17}\n{(1, 2), (3, 1), (1, 3), (2, 2)} {(false, 8), (false, 7), (true, 7)} {[], [2], [1, 3], [3, 1]}\n{{}, {1}, {2}, {1, 3}} {0.5, -3.0, 0.25, 1.0} {false, true} {map[], map[1 := 2], map[2 := 1]} {multiset{1}, multiset{2, 2}, multiset{}}\n{P.P(0, 0), P.P(1, 2), P.P(2, 1)} {E.C(E.A(1), 0), E.A(3), E.B, E.C(E.B, 2), E.A(1)}\nmap[(2, 1) := 1, (1, 2) := 2] map[1 := 2, 17 := 9, 3 := 1, 40 := 7] multiset{1, 17, 3, 3, 40} {(1, 2), (3, 1)} {1, 30} {2, 10}\n{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30} {1, 33, 65, 40, 8}\nmap[1 := 2, 17 := 18, 200 := 201, 30 := 31] map[1 := 5, 17 := 2, 40 := 1, 9 := 3] map[1 := 2, 33 := 1]\n",
    );
    check(
        &["cs"],
        src,
        "{1, 3, 5, 9} {1, 2, 17, 30, 33, 65, 200} {1000000000000000000000000, -5, -1, 0, 3} {17, 30, 33, 200} {1, 17}\n{(1, 2), (1, 3), (2, 2), (3, 1)} {(false, 7), (false, 8), (true, 7)} {[], [2], [1, 3], [3, 1]}\n{{}, {1}, {2}, {1, 3}} {-3.0, 1.0, 0.5, 0.25} {false, true} {map[], map[1 := 2], map[2 := 1]} {multiset{}, multiset{1}, multiset{2, 2}}\n{P.P(0, 0), P.P(1, 2), P.P(2, 1)} {E.B, E.A(1), E.A(3), E.C(E.B, 2), E.C(E.A(1), 0)}\nmap[(1, 2) := 2, (2, 1) := 1] map[1 := 2, 3 := 1, 17 := 9, 40 := 7] multiset{1, 3, 3, 17, 40} {(1, 2), (3, 1)} {1, 30} {2, 10}\n{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30} {1, 8, 33, 40, 65}\nmap[1 := 2, 17 := 18, 30 := 31, 200 := 201] map[1 := 5, 9 := 3, 17 := 2, 40 := 1] map[1 := 2, 33 := 1]\n",
    );
}
