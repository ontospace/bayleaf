//! Higher-order projections of a function's precondition and reads clause.

mod audit_support;

use audit_support::cli;
use bayleaf_core::ExitValue;

const PRE: &str = "function precondition could not be proved";
const ASSERT: &str = "assertion could not be proved";

fn check(source: &str, proved: usize, errors: &[(&str, &str)]) {
    use std::fmt::Write as _;
    let (status, out) = cli(
        &[
            "verify",
            "--stdin",
            "--no-cache",
            "--cores:1",
            "--show-snippets:false",
        ],
        Some(source),
    );
    let count = errors.len();
    let mut expected = String::new();
    for (at, message) in errors {
        writeln!(expected, "<stdin>({at}): Error: {message}").expect("diagnostic");
    }
    let plural = if count == 1 { "" } else { "s" };
    writeln!(
        expected,
        "\nDafny program verifier finished with {proved} verified, {count} error{plural}"
    )
    .expect("summary");
    let wanted = if count == 0 {
        ExitValue::Success
    } else {
        ExitValue::VerificationError
    };
    assert_eq!(status, wanted, "{source}\n{out}");
    assert_eq!(out, expected, "{source}");
}

const VIEW: &str = "class Link {
  var next: Link
  constructor() { next := this; }
}
function View(obj: Link): int
  requires false
  reads obj.next
{ 0 }
method Test() {
  var root := new Link();
  var child := new Link();
  root.next := child;
";

#[test]
fn an_out_of_domain_reads_clause_cannot_contradict_a_heap_update() {
    // View's precondition guards the meaning of obj.next. The update can
    // change that value even though it only writes a field of root.
    for (body, location, message) in [
        ("var footprint := View.reads(root);", "13,29", PRE),
        (
            "var get := View.reads;\n  var footprint := get(root);",
            "14,19",
            PRE,
        ),
        (
            "var footprint := View.requires(root);\n  assert false;",
            "14,2",
            ASSERT,
        ),
        (
            "var pre := View.requires;\n  assert !pre(root);\n  assert false;",
            "15,2",
            ASSERT,
        ),
        (
            "var fn := View;\n  assert !fn.requires(root);\n  assert false;",
            "15,2",
            ASSERT,
        ),
        (
            "var pre := View.requires;\n  var rp := pre.requires;\n  assert rp.reads(root) == pre.reads(root);\n  assert false;",
            "16,2",
            ASSERT,
        ),
    ] {
        check(&format!("{VIEW}  {body}\n}}\n"), 2, &[(location, message)]);
    }
    let lambda = "  var fn := (x: Link) requires false reads x.next => 0;
  var footprint := fn.reads(root);
  assert false;
}
";
    check(
        &format!("{VIEW}{lambda}"),
        2,
        &[
            (
                "13,45",
                "insufficient reads clause to read field; Consider adding 'reads x' in the enclosing lambda specification for resolution",
            ),
            ("14,27", PRE),
            ("15,2", ASSERT),
        ],
    );
}

#[test]
fn a_valid_projection_reads_the_declared_objects() {
    let valid = VIEW
        .replace("requires false", "requires true")
        .replace("reads obj.next", "reads obj, obj.next");
    for (body, at) in [
        ("var get := View.reads;\n  var frame := get(root);", "15,2"),
        (
            "var test := View.requires;\n  assert test(root);\n  var frame := test.reads(root);",
            "16,2",
        ),
    ] {
        let good = format!("{valid}  {body}\n  assert child in frame;\n}}\n");
        check(&good, 3, &[]);
        check(&good.replace(" in ", " !in "), 2, &[(at, ASSERT)]);
    }
}

#[test]
fn a_projection_tracks_its_receiver_in_the_call_heap() {
    let good = "class Device {
  var ready: bool
  function Read(i:int):int requires i > 0 && ready reads this { i }
}
method Test(dev: Device) modifies dev {
  var valid := dev.Read.requires;
  var region := dev.Read.reads;
  dev.ready := false;
  assert !valid(1);
  dev.ready := true;
  assert valid(1);
  assert region(1) == {dev};
}
";
    check(good, 2, &[]);
    check(
        &good.replace(":= true;", ":= false;"),
        1,
        &[("11,2", ASSERT)],
    );
}

#[test]
fn the_reads_projection_retains_the_domain_at_each_arity() {
    for (source, old, changed, at) in [
        (
            "function None(): int requires false { 3 }
method Test() {
  var good := None.requires;
  var see := None.reads;
  assert !good();
  assert !see.requires();
}
",
            "!see.requires()",
            "see() == {}",
            "6,9",
        ),
        (
            "method Test(f: int ~> int, x:int) {
  var test := f.requires;
  var get := f.reads;
  assert test(x) == f.requires(x);
  assert get.requires(x) == test(x);
  if test(x) {
    assert get(x) == f.reads(x);
    assert test.reads(x) == f.reads(x);
  }
}
",
            "if test(x)",
            "if !test(x)",
            "7,11",
        ),
        (
            "function Sum(x:int,y:int):int requires x > y { x+y }
method Main() {
  var valid := Sum.requires;
  var read := Sum.reads;
  assert valid(1,0);
  assert read(1,0) == {};
  assert !read.requires(-1,0);
}
",
            "!read.requires(-1,0)",
            "read(-1,0) == {}",
            "7,9",
        ),
    ] {
        check(source, 1, &[]);
        check(&source.replace(old, changed), 0, &[(at, PRE)]);
    }
}

#[test]
fn a_parenthesized_function_reports_the_callee() {
    let source = "function Inc(x: int): int requires x > 0 { x + 1 }
method Bare() { var a := (Inc)(0); }
method First() { var a := ((Inc.reads))(0); }
method Second() { var a := ( Inc.reads )(0); }
method Last() { var a := (Inc.reads) (0); }
";
    check(
        source,
        0,
        &[("2,25", PRE), ("3,26", PRE), ("4,27", PRE), ("5,25", PRE)],
    );
}
