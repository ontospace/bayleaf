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
        r#"method Main() { var s := [72, 105]; expect |s| == 3, s; }
"#,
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
