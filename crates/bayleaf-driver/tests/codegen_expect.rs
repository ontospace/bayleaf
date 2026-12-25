//! Messages of `expect` and `:- expect`, compared with Dafny 4.11.0.

mod audit_support;

use audit_support::{MANAGED, check, check_files};
use bayleaf_core::ExitValue;

fn check_halt(src: &str, expected: &str) {
    check_files(
        "run",
        MANAGED,
        &["--no-verify"],
        &[("t.dfy", src)],
        &[],
        expected,
        ExitValue::CompileError,
    );
}

/// Only the static type decides whether a sequence prints as text.
#[test]
fn expect_message_uses_the_static_type() {
    check_halt(
        r"method Main() { var s := [72, 105]; expect |s| == 3, s; }
",
        "[Program halted] t.dfy(1,36): [72, 105]\n",
    );
    check_halt(
        r#"type Str = string
type Short = s: string | |s| < 9
method Main() { var s: Short := "ab"; expect |s| == 3, s; }
"#,
        "[Program halted] t.dfy(3,38): ab\n",
    );
    check_halt(
        r#"method P<T>(t: T, b: bool) { expect b, t; }
method Main() { P("ab", false); }
"#,
        "[Program halted] t.dfy(1,29): ['a', 'b']\n",
    );
    check_halt(
        r#"method P<T>(t: seq<T>, b: bool) { expect b, t; }
method Main() { P("ab", false); }
"#,
        "[Program halted] t.dfy(1,34): ['a', 'b']\n",
    );
    check_halt(
        r#"method Main() { var c := 'a'; expect false, (c, "q"); }
"#,
        "[Program halted] t.dfy(1,30): ('a', ['q'])\n",
    );
}

/// The message is the failure value, and the position is the word `expect`.
#[test]
fn or_expect_prints_the_failure() {
    check_halt(
        r#"datatype R<T> = Ok(v: T) | Fail(e: string) {
  predicate IsFailure() { Fail? } function PropagateFailure(): R<T> { this } function Extract(): T requires Ok? { v }
}
method G(b: bool) returns (r: R<int>) { r := if b then Ok(3) else Fail("why"); }
method Main() { var x :- expect G(true); print x, "\n"; var y :- expect G(false); print y; }
"#,
        "3\n[Program halted] t.dfy(5,65): R.Fail(\"why\")\n",
    );
    check_halt(
        r#"datatype O = Ok | Fail(e: string) { predicate IsFailure() { Fail? } function PropagateFailure(): O { this } }
function F(): O { Fail("why") }
method Main() { :- expect F(); }
"#,
        "[Program halted] t.dfy(3,19): O.Fail(\"why\")\n",
    );
}

/// `print` decides from the static type too, and it looks through erased wrapper datatypes.
#[test]
fn print_uses_the_static_type() {
    check(
        MANAGED,
        r#"datatype D = D(s: string)
method P<T>(t: T, s: seq<T>) { print t, " ", s, "\n"; }
method Main() { P("ab", ["cd"]); P('x', "yz"); print D("x"), "\n"; }
"#,
        "['a', 'b'] [['c', 'd']]\n'x' ['y', 'z']\nx\n",
    );
    check(
        &["rs"],
        r#"datatype D = D(s: string)
method P<T>(t: T, s: seq<T>) { print t, " ", s, "\n"; }
method Main() { P("ab", ["cd"]); P('x', "yz"); print D("x"), "\n"; }
"#,
        "ab [cd]\n'x' yz\nD.D(x)\n",
    );
}

/// A halt looks through an erased wrapper only in Python and Java.
#[test]
fn halt_with_an_erased_wrapper() {
    let src = r#"datatype D = D(s: string)
method Main() { expect false, D("x"); }
"#;
    for (targets, message) in [(&["py", "java"][..], "x"), (&["js", "go", "cs"], "['x']")] {
        let expected = format!("[Program halted] t.dfy(2,16): {message}\n");
        check_files(
            "run",
            targets,
            &["--no-verify"],
            &[("t.dfy", src)],
            &[],
            &expected,
            ExitValue::CompileError,
        );
    }
}

/// Dafny's Rust code keeps wrapper datatypes, but not tuples with one compiled element.
#[test]
fn rust_prints_wrapper_datatypes() {
    check(
        &["rs"],
        r#"datatype D = D(s: string)
datatype I = I(n: int)
datatype G<T> = G(t: T)
datatype GG = GG(d: D)
datatype P2 = P2(i: I, d: D)
method Main() { print D("x"), " ", I(3), " ", [D("y")], " ", (I(1), 2), " ", P2(I(1), D("z")), " ", G(5), " ", G("s"), " ", GG(D("w")), "\n"; var m := map[I(1) := D("q")]; print m, " ", {I(2)}, "\n"; }
"#,
        "D.D(x) I.I(3) [D.D(y)] (I.I(1), 2) P2.P2(I.I(1), D.D(z)) G.G(5) G.G(s) GG.GG(D.D(w))\nmap[I.I(1) := D.D(q)] {I.I(2)}\n",
    );
    check(
        &["rs"],
        r#"method Main() { var t: (int, ghost int) := (5, ghost 3); print t, " ", [t], "\n"; }
"#,
        "5 [5]\n",
    );
}

/// Without Unicode characters, strings and characters print without quotes at each depth.
#[test]
fn print_without_unicode_characters() {
    let expected = "[cd, e] a {x} (u, v) map[k := w] D.D(s, c) multiset{m} q [q] [[n], [p, r]] []
1 [1, 1]
[1, 2] [[1, 2], [1, 2]]
[a, b] [[a, b], [a, b]]
[[1], [2, 3]]
[t, t] t [t] [v, v] [b]
";
    let src = r#"datatype D = D(s: string, c: char) | E
datatype W = W(s: string)
class C { constructor() {} }
method P<T>(t: T) { print t, " ", [t, t], "\n"; }
method Main() {
  print ["cd", "e"], " ", ['a'], " ", {"x"}, " ", ("u", 'v'), " ", map["k" := 'w'], " ", D("s", 'c'), " ", multiset{"m"}, " ", W("q"), " ", [W("q")], " ", [["n"], ["p", "r"]], " ", [""], "\n";
  P(1); P([1, 2]); P(["a"] + ["b"]); print [[1], [2, 3]], "\n";
  var a := new string[2](i => "t"); print a[..], " ", a[0], " ", [a[1]], " ", seq(2, i => "v"), " ", ["a", "b"][1..], "\n";
}
"#;
    let flags = ["--no-verify", "--unicode-char=false", "--allow-warnings"];
    check_files(
        "run",
        MANAGED,
        &flags,
        &[("t.dfy", src)],
        &[],
        expected,
        ExitValue::Success,
    );
}

/// Dafny's JavaScript code prints a sequence of a type parameter as one string if the first element
/// is a string or a character. It keeps characters from an array or a type parameter in an array.
#[test]
fn sequences_without_unicode_characters_in_js() {
    let flags = ["--no-verify", "--unicode-char=false", "--allow-warnings"];
    for (src, expected) in [
        (GENERIC_SEQUENCES, GENERIC_SEQUENCES_OUTPUT),
        (CHARACTER_ARRAYS, CHARACTER_ARRAYS_OUTPUT),
    ] {
        let files = [("t.dfy", src)];
        check_files(
            "run",
            &["js"],
            &flags,
            &files,
            &[],
            expected,
            ExitValue::Success,
        );
    }
    let src = "method Main() { var a := new char[2](_ => 'x'); expect false, a[..]; }";
    let files = [("t.dfy", src)];
    let expected = "[Program halted] t.dfy(1,48): [x, x]\n";
    check_files(
        "run",
        &["js"],
        &flags,
        &files,
        &[],
        expected,
        ExitValue::CompileError,
    );
}

const GENERIC_SEQUENCES: &str = r#"method P<T>(t: T) { print t, " ", [t, t], "\n"; }
method Q<T(==)>(t: T, u: T) { var s := [t, u]; print |s|, " ", s[0], " ", s[1], " ", s == [t, u], " ", s + s, " ", s[..1], " ", t in s, " ", s[0 := u], " ", multiset(s), " ", {s}, "\n"; R(s); var a := new T[2](i requires 0 <= i < 2 => s[i]); print a[..], "\n"; print (s, 1), [s], "\n"; }
method R<T>(s: seq<T>) { print |s|, " ", s, " ", [s, s], "\n"; if |s| > 2 { print s[2], "\n"; } for i := 0 to |s| { print s[i], ","; } print "\n"; }
function F<T>(t: T): seq<T> { [t] }
method Main() { P('z'); P("yy"); P(["o"]); P(1); P(""); P(["a"] + ["b"]); Q('a', 'b'); Q("ab", "c"); Q("", ""); Q("", "x"); print F("ab"), " ", |F("ab")|, " ", F("ab") == ["ab"], " ", F('c') == "c", "\n"; var x := F("ab"); print x + ["cd"], " ", x[0], "\n"; print ["cd", "e"], [""], ["a", "b"][0], "\n"; var z: seq<seq<char>> := [['a'], "b"]; print z, [['a', 'b']], "\n"; }
"#;
const GENERIC_SEQUENCES_OUTPUT: &str = "z zz
yy yyyy
[o] [[o], [o]]
1 [1, 1]
 
[a, b] [[a, b], [a, b]]
2 a b true abab a true bb multiset{a, b} {[a, b]}
2 ab [[a, b], [a, b]]
a,b,
ab
([a, b], 1)[[a, b]]
2 ab c true abcabc ab true cc multiset{ab, c} {[ab, c]}
2 abc [[ab, c], [ab, c]]
ab,c,
abc
([ab, c], 1)[[ab, c]]
2   true   true  multiset{, } {[, ]}
2  [[, ], [, ]]
,,

([, ], 1)[[, ]]
2  x true xx  true xx multiset{, x} {[, x]}
2 x [[, x], [, x]]
,x,
x
([, x], 1)[[, x]]
[ab] 1 true true
[ab, cd] ab
[cd, e][]a
[a, b][ab]
";
const CHARACTER_ARRAYS: &str = r#"datatype D<T> = D(s: string, t: seq<T>)
method P<T>(t: T) { print t, " ", (t, 1), "\n"; }
method S<T>(t: seq<T>) { print t, " ", (t, 1), " ", t + t, " ", t[..], " ", [t], "\n"; }
method U<T>(t: set<T>, m: map<T, T>, u: multiset<T>, a: array<T>) { print t, m, u, a[..], (a[..], 1), "\n"; }
method E<T>(t: seq<T>) { print t[..0], t[0..0], "|\n"; }
type Str = string
method Main() {
  var c := seq(2, i => 'c'); print c, " ", [c], " ", (c, 1), " ", {c}, "\n"; P(c); S(c); S("ab"); S(["ab", "cd"]); S(["ab"]); S(['a', 'b']); S([c]); S([""]); S([1, 2]); E("ab"); E(["ab"]);
  var a := new char[2](_ => 'x'); print a[..], " ", [a[..]], " ", (a[..], 1), "\n"; P(a[..]); S(a[..]); U({'a'}, map['a' := 'b'], multiset{'q'}, a);
  var b := new string[2](_ => "xy"); print b[..], " ", [b[..]], "\n"; P(b[..]); S(b[..]); U({"ab"}, map["ab" := "cd"], multiset{"qq"}, b);
  print D("ab", ['a', 'b']), D("ab", ["ab", "cd"]), D(c, c), "\n"; var x: Str := c; print x, " ", c + "ab", " ", [c + "ab"], " ", ["ab" + c], " ", c[..1], [c[..1]], " ", [c[0 := 'd']], "\n"; print ["ab"[0 := 'd']], ["ab"[..1]], c == "cc", " ", {c, "cc"}, "\n"; var y := []; y := y + "ab"; print [y], "\n"; var z: seq<char> := []; z := z + ['a']; print [z], y, z, "\n"; }
"#;
const CHARACTER_ARRAYS_OUTPUT: &str = "cc [cc] (cc, 1) {cc}
cc (cc, 1)
cc (cc, 1) cccc cc [cc]
ab (ab, 1) abab ab [ab]
abcd ([ab, cd], 1) abcdabcd abcd [[ab, cd]]
ab ([ab], 1) abab ab [[ab]]
ab (ab, 1) abab ab [ab]
cc ([cc], 1) cccc cc [[cc]]
 ([], 1)   [[]]
[1, 2] ([1, 2], 1) [1, 2, 1, 2] [1, 2] [[1, 2]]
|
[][]|
xx [[x, x]] ([x, x], 1)
[x, x] ([x, x], 1)
xx ([x, x], 1) xxxx xx [[x, x]]
{a}map[a := b]multiset{q}xx([x, x], 1)
[xy, xy] [[xy, xy]]
[xy, xy] ([xy, xy], 1)
xyxy ([xy, xy], 1) xyxyxyxy xyxy [[xy, xy]]
{ab}map[ab := cd]multiset{qq}xyxy([xy, xy], 1)
D.D(ab, ab)D.D(ab, [ab, cd])D.D(cc, cc)
cc ccab [ccab] [abcc] c[c] [dc]
[db][a]true {cc}
[ab]
[a]aba
";
