//! Before `new;` the receiver can occur in its own initial field values,
//! but no callee can observe it. Afterwards, calls may modify those fields.
mod audit_support;

use audit_support::cli;
use bayleaf_core::ExitValue;

fn check(source: &str, exit: ExitValue, output: &str) {
    let (actual, out) = cli(
        &[
            "verify",
            "--stdin",
            "--no-cache",
            "--show-snippets:false",
            "--cores:1",
        ],
        Some(source),
    );
    assert_eq!(actual, exit, "{source}\n{out}");
    assert_eq!(out, output, "{source}");
}

const PAIR: &str = "class Cell { constructor() {} }
class Pair {
  var a: Cell
  var b: Cell
  ghost var owned: set<object>
  constructor (x: Cell)
    ensures fresh(owned - {this})
  {
    a := new Cell();
    b := new Cell();
    owned := {this,a,b};
  }
}
";

#[test]
fn pending_fields_survive_other_allocations_and_method_calls() {
    let successful = "\nDafny program verifier finished with 1 verified, 0 errors\n";
    check(PAIR, ExitValue::Success, successful);
    let touched = format!(
        "method Touch() {{}}\n{}",
        PAIR.replace("b := new Cell();", "Touch(); b := a;")
    );
    check(&touched, ExitValue::Success, successful);
    for (source, body, spec) in [(PAIR, 8, 7), (touched.as_str(), 9, 8)] {
        check(
            &source.replace("a := new Cell();", "a := x;"),
            ExitValue::VerificationError,
            &format!(
                "<stdin>({body},2): Error: a postcondition could not be proved on this return path
<stdin>({spec},12): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 0 verified, 1 error
"
            ),
        );
    }
}

const COUNTER: &str = "class Counter {
  var key: int
  method Change() modifies this ensures key == 2 { key := 2; }
  constructor()
    ensures key == 2
  {
    key := 1;
    new;
    Change();
  }
}
";

#[test]
fn a_published_receiver_can_change() {
    check(
        COUNTER,
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n",
    );
    check(
        &COUNTER.replace("    ensures key == 2", "    ensures key == 1"),
        ExitValue::VerificationError,
        "<stdin>(6,2): Error: a postcondition could not be proved on this return path
<stdin>(5,16): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 1 verified, 1 error
",
    );
}

const ESCAPE: &str = "in the first division of the constructor body (before 'new;'), 'this' can only be used to assign to its fields";

#[test]
fn calls_and_aliases_cannot_expose_a_pending_receiver() {
    for (statement, col) in [
        ("Change();", 4),
        ("this.Change();", 4),
        ("var c := this; c.Change();", 13),
        ("key := key + 1;", 11),
    ] {
        let pending = COUNTER
            .replace("    new;", "")
            .replace("    Change();", &format!("    {statement}"));
        check(
            &pending,
            ExitValue::DafnyError,
            &format!(
                "<stdin>(9,{col}): Error: {ESCAPE}\n1 resolution/type errors detected in <stdin>\n"
            ),
        );
    }
}

#[test]
fn field_values_can_store_the_receiver_but_cannot_call_it() {
    let source = "class Link {
  var next: Link
  ghost var owned: set<object>
  const k: int := 1
  function Get(): int reads this { k }
  method Read() returns (y: Link) { y := this; }
  constructor(other: Link) {
    var c := k + this.k;
    next := if c == 2 then this else other;
    owned := {this} + {next};
  }
}
";
    check(
        source,
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n",
    );
    check(
        &source
            .replace("k + this.k", "Get()")
            .replace("if c == 2 then this else other", "this.Read()"),
        ExitValue::DafnyError,
        &format!(
            "<stdin>(8,13): Error: {ESCAPE}
<stdin>(9,4): Error: {ESCAPE}
<stdin>(9,12): Error: {ESCAPE}
3 resolution/type errors detected in <stdin>
"
        ),
    );
}

#[test]
fn static_lookup_does_not_publish_an_implicit_receiver() {
    let source = r"class C {
  var x: int
  constructor(n: int)
    ensures x == n
  {
    x := 1;
    x := F(n);
  }
  static function F(n:int):int {n}
  function Local(n:int):int {n}
  static function G(c:C):int {0}
  static method M(n:int) returns(r:int) ensures r==n {r:=n;}
}
";
    for stmt in [
        "x := F(n);",
        "x := C.F(n);",
        "var f := F; x := f(n);",
        "var v := F(n); x := v;",
    ] {
        check(
            &source.replace("x := F(n);", stmt),
            ExitValue::Success,
            "\nDafny program verifier finished with 2 verified, 0 errors\n",
        );
    }
    for (rhs, col) in [
        ("this.F(n)", 9),
        ("Local(n)", 9),
        ("G(this)", 11),
        ("F(x)", 11),
    ] {
        check(
            &source.replace("F(n);", &format!("{rhs};")),
            ExitValue::DafnyError,
            &format!(
                "<stdin>(7,{col}): Error: {ESCAPE}\n1 resolution/type errors detected in <stdin>\n"
            ),
        );
    }
    check(
        &source.replace("F(n);", "this.M(n);"),
        ExitValue::DafnyError,
        &format!(
            "<stdin>(7,4): Error: {ESCAPE}\n<stdin>(7,9): Error: {ESCAPE}\n2 resolution/type errors detected in <stdin>\n"
        ),
    );
    check(
        &source.replace("F(n);", "F(n + 1);"),
        ExitValue::VerificationError,
        "<stdin>(5,2): Error: a postcondition could not be proved on this return path\n<stdin>(4,14): Related location: this is the postcondition that could not be proved\n\nDafny program verifier finished with 1 verified, 1 error\n",
    );
}
