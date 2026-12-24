//! Output parity of compiled programs with Dafny 4.11.0: strings, multisets and print order in
//! JavaScript (WP-37).

mod audit_support;

use audit_support::check;

/// BUG-C-019: an element of a string is a character, not a UTF-16 unit.
#[test]
fn bug_c_019_strings_outside_the_bmp() {
    check(
        &["js"],
        r#"method Main() {
  var s := "a\U{1F600}bc";
  expect |s| == 4;
  var t := s[2 := 'X'];
  print t, " ", |t|, "\n";
}
"#,
        "a😀Xc 4\n",
    );
}

/// BUG-C-019, BUG-C-020: strings and sequences of characters are the same values.
#[test]
fn bug_c_019_020_strings_and_sequences_of_characters() {
    check(
        &["js"],
        r#"datatype D<T> = D(s: T) | E
function Wrap<T>(x: T): seq<T> { [x] }
function Fill<T>(n: nat, x: T): seq<T> { seq(n, i => x) }
function Upd<T>(s: seq<T>, i: nat, x: T): seq<T> requires i < |s| { s[i := x] }
function Sub<T>(s: seq<T>): seq<T> requires |s| > 0 { s[1..] }
method Main() {
  var e := "a\U{1F600}b\U{1F601}c";
  print |e|, " ", e[3], " ", e[1..4], " ", e[..2], " ", e[3..], " ", e[1 := 'x'], " ", e[4 := '\U{1F602}'], "\n";
  print Upd(e, 2, 'q'), " ", Upd(Upd(e, 1, 'q'), 0, '\U{1F600}') == "\U{1F600}qb\U{1F601}c", "\n";
  print Wrap('\U{1F600}') == "\U{1F600}", " ", "\U{1F600}" == Wrap('\U{1F600}'), " ", Fill(0, 'c') == "", " ", "" == Fill(0, 'c'), " ", Wrap('a') != "b", "\n";
  print Wrap('a') <= "ab", " ", "a" < Fill(2, 'a'), " ", Fill(2, 'a') < "a\U{1F600}", " ", Fill(2, 'a') <= "aa", " ", Fill(2, 'a') < "aa", "\n";
  print D(Wrap('a')) == D("a"), " ", Wrap("a") == [Wrap('a')], " ", Wrap('a') in ["b", "a"], " ", map["a" := 1][Wrap('a')], " ", multiset{"a", Wrap('a')}["a"], "\n";
  print Wrap('a') + "\U{1F600}b", " ", |Wrap('a') + "\U{1F600}b"|, " ", |set c | c in e|, " ", |multiset(e)|, " ", '\U{1F601}' in e, " ", 'z' in e, "\n";
  print Sub(e), " ", [e, "x"], " ", D(e), " ", D(Wrap(e)), "\n";
  var a := new char[|e|](i requires 0 <= i < |e| => e[i]); a[1] := 'z'; print a[..], " ", a[2..4], "\n";
  match Wrap('a') { case s => print s == "a", "\n"; }
}
"#,
        "5 '😁' 😀b😁 a😀 😁c axb😁c a😀b😁😂\na😀q😁c true\ntrue true true true true\ntrue true false true false\ntrue true true 1 2\na😀b 3 5 5 true false\n😀b😁c [['a', '😀', 'b', '😁', 'c'], ['x']] D.D(['a', '😀', 'b', '😁', 'c']) D.D([['a', '😀', 'b', '😁', 'c']])\nazb😁c b😁\ntrue\n",
    );
}

/// BUG-C-020: a string is equal to the sequence with the same characters.
#[test]
fn bug_c_020_string_equals_sequence() {
    check(
        &["js"],
        r#"function Wrap<T>(x: T): seq<T> { [x] }
function Fill<T>(n: nat, x: T): seq<T> { seq(n, i => x) }
method Main() {
  print Wrap('a') == "a", "\n";
  var s: string := Fill(3, 'q');
  print s == "qqq", " ", "qqq" in {s}, "\n";
  if s == "qqq" { print "yes\n"; } else { print "no\n"; }
}
"#,
        "true\ntrue true\nyes\n",
    );
}

/// BUG-C-021: collections print in the order of insertion.
#[test]
fn bug_c_021_print_order() {
    check(
        &["js"],
        r#"method Main() {
  print {3,1,2}, "\n";
  print map[3 := 1, 1 := 2], "\n";
  print multiset{3,1,3}, "\n";
}
"#,
        "{3, 1, 2}\nmap[3 := 1, 1 := 2]\nmultiset{3, 3, 1}\n",
    );
}

/// BUG-C-021: the print order after each collection operation.
#[test]
fn bug_c_021_print_order_of_all_operations() {
    let src = r#"datatype C = R | G | B(n: int)
method Main() {
  print {5, 3, 9, 3, 1}, " ", {3, 1} + {2, 1, 0}, " ", {9, 8, 7, 6} - {8}, " ", {9, 8, 7, 6} * {6, 9}, "\n";
  print map[5 := 1, 3 := 2, 5 := 3], " ", map[5 := 1, 3 := 2][4 := 0][5 := 9], " ", map[5 := 1, 3 := 2] + map[1 := 1, 5 := 0], " ", map[5 := 1, 3 := 2, 0 := 0] - {3}, "\n";
  print map[5 := 1, 3 := 2].Keys, " ", map[5 := 1, 3 := 2].Values, " ", map[5 := 1, 3 := 2].Items, "\n";
  print multiset{5, 3, 5, 1}, " ", multiset{5, 3} + multiset{1, 5}, " ", multiset{5, 3, 3} - multiset{3}, " ", multiset{5, 3, 3} * multiset{3, 3, 5}, "\n";
  var m := multiset{5, 3, 1}; m := m[5 := 0]; m := m[7 := 2]; m := m[5 := 1]; print m, " ", |m|, " ", 5 in m, " ", m == multiset{1, 3, 5, 7, 7}, " ", m[9 := 0], "\n";
  var z := multiset{5, 3}[5 := 0]; print z, " ", |z|, " ", z == multiset{3}, " ", 5 in z, " ", z <= multiset{3}, " ", z !! multiset{5}, " ", |(set x | x in z)|, " ", z + multiset{5}, "\n";
  print {B(2), R, B(1), G}, " ", set x | x in [3, 1, 2] :: 10 - x, " ", map x | x in [3, 1, 2] :: x * x, "\n";
  print {{2, 1}, {1}}, " ", {[2], [1, 2]}, " ", {(2, 1), (1, 2)}, " ", {true, false}, " ", {'b', 'a'}, " ", {"b", "a"}, "\n";
}
"#;
    check(
        &["js"],
        src,
        "{5, 3, 9, 1} {3, 1, 2, 0} {9, 7, 6} {9, 6}\nmap[5 := 3, 3 := 2] map[5 := 9, 3 := 2, 4 := 0] map[1 := 1, 5 := 0, 3 := 2] map[5 := 1, 0 := 0]\n{5, 3} {1, 2} {(5, 1), (3, 2)}\nmultiset{5, 5, 3, 1} multiset{5, 5, 3, 1} multiset{5, 3} multiset{5, 3, 3}\nmultiset{5, 3, 1, 7, 7} 5 true true multiset{5, 3, 1, 7, 7}\nmultiset{3} 1 true false true true 1 multiset{5, 3}\n{C.B(2), C.R, C.B(1), C.G} {7, 9, 8} map[3 := 9, 1 := 1, 2 := 4]\n{{2, 1}, {1}} {[2], [1, 2]} {(2, 1), (1, 2)} {true, false} {'b', 'a'} {['b'], ['a']}\n",
    );
    check(
        &["go"],
        src,
        "{5, 3, 9, 1} {3, 1, 2, 0} {9, 7, 6} {9, 6}\nmap[5 := 3, 3 := 2] map[5 := 9, 3 := 2, 4 := 0] map[1 := 1, 5 := 0, 3 := 2] map[5 := 1, 0 := 0]\n{5, 3} {1, 2} {(5, 1), (3, 2)}\nmultiset{5, 5, 3, 1} multiset{5, 5, 3, 1} multiset{5, 3} multiset{5, 3, 3}\nmultiset{5, 3, 1, 7, 7} 5 true true multiset{5, 3, 1, 7, 7}\nmultiset{3} 1 true false true true 1 multiset{3, 5}\n{C.B(2), C.R, C.B(1), C.G} {7, 9, 8} map[3 := 9, 1 := 1, 2 := 4]\n{{2, 1}, {1}} {[2], [1, 2]} {(2, 1), (1, 2)} {true, false} {'b', 'a'} {['b'], ['a']}\n",
    );
    check(
        &["java"],
        src,
        "{1, 3, 5, 9} {0, 1, 2, 3} {6, 7, 9} {6, 9}\nmap[3 := 2, 5 := 3] map[3 := 2, 4 := 0, 5 := 9] map[1 := 1, 3 := 2, 5 := 0] map[0 := 0, 5 := 1]\n{3, 5} {1, 2} {(3, 2), (5, 1)}\nmultiset{1, 3, 5, 5} multiset{1, 3, 5, 5} multiset{3, 5} multiset{3, 3, 5}\nmultiset{1, 3, 5, 7, 7} 5 true true multiset{1, 3, 5, 7, 7}\nmultiset{3} 1 true false true true 1 multiset{3, 5}\n{C.B(2), C.B(1), C.G, C.R} {7, 8, 9} map[1 := 1, 2 := 4, 3 := 9]\n{{1}, {1, 2}} {[2], [1, 2]} {(2, 1), (1, 2)} {false, true} {'a', 'b'} {['a'], ['b']}\n",
    );
    check(
        &["cs"],
        src,
        "{1, 3, 5, 9} {0, 1, 2, 3} {6, 7, 9} {6, 9}\nmap[3 := 2, 5 := 3] map[3 := 2, 4 := 0, 5 := 9] map[1 := 1, 3 := 2, 5 := 0] map[0 := 0, 5 := 1]\n{3, 5} {1, 2} {(3, 2), (5, 1)}\nmultiset{1, 3, 5, 5} multiset{1, 3, 5, 5} multiset{3, 5} multiset{3, 3, 5}\nmultiset{1, 3, 5, 7, 7} 5 true true multiset{1, 3, 5, 7, 7}\nmultiset{3} 1 true false true true 1 multiset{3, 5}\n{C.R, C.G, C.B(1), C.B(2)} {7, 8, 9} map[1 := 1, 2 := 4, 3 := 9]\n{{1}, {1, 2}} {[2], [1, 2]} {(1, 2), (2, 1)} {false, true} {'a', 'b'} {['a'], ['b']}\n",
    );
}

/// BUG-C-022: a datatype update evaluates its receiver one time.
#[test]
fn bug_c_022_update_evaluates_receiver_once() {
    check(
        &["js"],
        r#"codatatype S = Cons(h: int, t: S)
function From(n: int): S { Cons(n, From(n+1)) }
method Main() {
  var s := From(3);
  var u := s.(h := 100);
  print u.h, " ", u.t.h, "\n";
}
"#,
        "100 4\n",
    );
}

/// BUG-C-022: a datatype update of a codatatype value.
#[test]
fn bug_c_022_update_of_lazy_value() {
    check(
        &["js"],
        r#"codatatype S = Cons(h: int, t: S)
function From(n: int): S { Cons(n, From(n+1)) }
method Main() {
  var s := From(3);
  print s.h, "\n";
  var u := s.(h := 100);
  print u.h, " ", u.t.h, "\n";
}
"#,
        "3\n100 4\n",
    );
}
