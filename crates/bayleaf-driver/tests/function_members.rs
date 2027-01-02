//! Higher-order projections of a function's precondition and reads clause.

mod audit_support;

use audit_support::cli;
use bayleaf_core::ExitValue;

const PRE: &str = "function precondition could not be proved";
const ASSERT: &str = "assertion could not be proved";

fn check(source: &str, proved: usize, errors: &[(&str, &str)]) {
    check_with(source, &[], proved, errors);
}

fn check_with(source: &str, flags: &[&str], proved: usize, errors: &[(&str, &str)]) {
    use std::fmt::Write as _;
    let mut args = vec![
        "verify",
        "--stdin",
        "--no-cache",
        "--cores:1",
        "--show-snippets:false",
    ];
    args.extend_from_slice(flags);
    let (status, out) = cli(&args, Some(source));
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
fn a_guarded_read_cannot_establish_its_own_domain() {
    // Main reaches the false branch. Defining F.reads at b == false would
    // make its stability across the write to r.x inconsistent. See KNOWN_BUGS.
    let source = include_str!("fixtures/read_frame_domain.dfy");
    check(source, 3, &[("12,10", ASSERT)]);
    check_with(source, &["--isolate-assertions"], 9, &[("12,10", ASSERT)]);
    check(&source.replace("assert false", "assert q != r"), 4, &[]);
    check(
        &source.replace("assert false", "assert q == r"),
        3,
        &[("12,10", ASSERT)],
    );
    let renamed = source
        .replace("Test", "Probe")
        .replace("F(", "View(")
        .replace(":= F;", ":= View;");
    check(
        &renamed.replace("if !b { assert false; }", "assert b;"),
        3,
        &[("12,2", ASSERT)],
    );
}

#[test]
fn inferred_read_measures_check_the_receiver_without_a_second_membership_test() {
    let source = "class R {
  var x: R
  constructor() { x := this; }
}
function F(r: R): int reads r, r.x { 0 }
function G(r: R): int reads r, r.x decreases 0 { 0 }
function H(r: R): int reads r, r.x`x { 0 }
function S(r: R): int reads r, [r.x] { 0 }
greatest predicate P(r: R) reads r, r.x { true }
function Bad(r: R): int reads r.x { 0 }
";
    let flags = ["--isolate-assertions"];
    check_with(
        source,
        &flags,
        17,
        &[(
            "10,32",
            "insufficient reads clause to read field; Consider adding 'reads r' or 'reads r`x' in the enclosing function specification for resolution",
        )],
    );
    let good = source.replace("reads r.x { 0 }", "reads r, r.x { 0 }");
    check_with(&good, &flags, 18, &[]);
    check_with(
        &good.replace("Bad(r: R)", "Bad(r: R?)"),
        &flags,
        17,
        &[("10,36", "target object could not be proved to be non-null")],
    );
}

#[test]
fn field_and_array_advice_retains_the_scope_and_the_receiver() {
    let source = "class R {
  var x: R
  constructor() { x := this; }
}
predicate Index(a: array<R>, i: int) requires 0 <= i < a.Length reads a { a[i].x == a[i] }
function First(a: array<R>): R requires 0 < a.Length { a[0] }
function Empty(a: array<R>): seq<R> { a[..0] }
function All(a: array<R>): seq<R> { a[..] }
";
    check(
        source,
        2,
        &[
            (
                "5,79",
                "insufficient reads clause to read field; Consider adding 'reads a[i]' or 'reads a[i]`x' in the enclosing predicate specification for resolution",
            ),
            (
                "6,56",
                "insufficient reads clause to read array element; Consider adding 'reads a' in the enclosing function specification for resolution",
            ),
            (
                "8,37",
                "insufficient reads clause to read the indicated range of array elements; Consider adding 'reads a' in the enclosing function specification for resolution",
            ),
        ],
    );
    let good = source
        .replace("reads a { a[i]", "reads a, a[i] { a[i]")
        .replace("a.Length { a[0]", "a.Length reads a { a[0]")
        .replace("seq<R> { a[..]", "seq<R> reads a { a[..]");
    check(&good, 5, &[]);
}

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
