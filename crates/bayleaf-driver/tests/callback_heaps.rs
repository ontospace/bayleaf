//! Function values close over ordinary variables and old heaps. Their
//! current heap is the one at each application, including clause checks.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn check(source: &str, expected: ExitValue, diagnostics: &str) {
    let opts = parse_cli_args(["verify", "--stdin", "--no-cache", "--show-snippets:false"])
        .expect("verification options");
    let mut out = Vec::new();
    let code = run_with_options(&opts, Some(source.to_owned()), &mut out);
    let output = String::from_utf8(out).expect("diagnostics");
    assert_eq!(code, expected, "{output}");
    assert_eq!(output, diagnostics, "{source}");
}

fn proved(source: &str, verified: usize) {
    let expected =
        format!("\nDafny program verifier finished with {verified} verified, 0 errors\n");
    check(source, ExitValue::Success, &expected);
}

const SLOT: &str = "class Slot {
  var value: int
  var other: int
}

";

#[test]
fn a_lambda_observes_aliased_writes() {
    let source = r"class Cell {
  var n: int
}

method Capture(x: Cell, y: Cell)
  requires x != y
  modifies x
{
  var read := (c: Cell) reads c => c.n;
  var saved := read(y);
  x.n := x.n + 1;
  assert read(y) == saved;
}
";
    proved(source, 1);
    check(
        &source.replace("  requires x != y\n", ""),
        ExitValue::VerificationError,
        r"<stdin>(11,2): Error: assertion could not be proved

Dafny program verifier finished with 0 verified, 1 error
",
    );
}

#[test]
fn only_the_written_field_changes() {
    let source = SLOT.to_owned()
        + r"method Write(x: Slot)
  modifies x
{
  var lookup := (item: Slot) reads item => item.value;
  var saved := lookup(x);
  x.other := x.value + 1;
  assert lookup(x) == saved;
}
";
    proved(&source, 1);
    let changed = source.replace("x.other :=", "x.value :=");
    proved(&changed.replace("== saved;", "== saved + 1;"), 1);
    check(
        &changed,
        ExitValue::VerificationError,
        r"<stdin>(12,2): Error: assertion could not be proved

Dafny program verifier finished with 0 verified, 1 error
",
    );
}

#[test]
fn a_named_callback_reads_the_new_heap() {
    let source = SLOT.to_owned()
        + r"function Inspect(s: Slot): int
  reads s
{
  s.value
}
method Check(s: Slot)
  modifies s
{
  var callback := Inspect;
  var oldValue := callback(s);
  s.value := s.value + 2;
  assert callback(s) == oldValue + 2;
}
";
    proved(&source, 2);
    check(
        &source.replace("== oldValue + 2", "== oldValue"),
        ExitValue::VerificationError,
        r"<stdin>(17,2): Error: assertion could not be proved

Dafny program verifier finished with 1 verified, 1 error
",
    );
}

#[test]
fn the_precondition_is_checked_again_after_a_write() {
    let source = SLOT.to_owned()
        + r"method Check(s: Slot)
  modifies s
{
  s.value := 3;
  var read := (x: Slot) requires x.value != 0 reads x => 3 / x.value;
  assert read(s) == 1;
  s.value := 1;
  assert read(s) == 3;
}
";
    proved(&source, 1);
    check(
        &source.replace("s.value := 1;", "s.value := 0;"),
        ExitValue::VerificationError,
        r"<stdin>(13,2): Error: assertion could not be proved
<stdin>(13,9): Error: function precondition could not be proved

Dafny program verifier finished with 0 verified, 2 errors
",
    );
}

#[test]
fn the_reads_set_can_change_with_the_heap() {
    let source = r"class Holder {
  var child: Holder?
}
method Check(x: Holder, y: Holder)
  modifies x
{
  var cb := (k: Holder) reads k, k.child => k.child;
  x.child := null;
  var saved := cb.reads(x);
  x.child := y;
  assert y in cb.reads(x);
}
";
    proved(source, 1);
    check(
        &source.replace("y in cb.reads(x)", "cb.reads(x) == saved"),
        ExitValue::VerificationError,
        r"<stdin>(11,2): Error: assertion could not be proved

Dafny program verifier finished with 0 verified, 1 error
",
    );
}

#[test]
fn a_callback_body_must_be_defined_in_future_heaps() {
    let source = SLOT.to_owned()
        + r"method Build(s: Slot)
  requires s.value != 0
{
  var f := (c: Slot) requires c.value != 0 reads c => 3 / c.value;
}
";
    proved(&source, 2);
    check(
        &source.replace(
            "requires c.value != 0 reads c => 3 / c.value",
            "reads s => 3 / s.value",
        ),
        ExitValue::VerificationError,
        r"<stdin>(9,34): Error: possible division by zero

Dafny program verifier finished with 1 verified, 1 error
",
    );
}

#[test]
fn a_function_field_is_stable_outside_its_reads_set() {
    let source = SLOT.to_owned()
        + r"class Store {
  var callback: Slot ~> int
}
method Watch(root: Store, s: Slot, other: Slot)
  requires root.callback.requires(s)
  requires other !in root.callback.reads(s)
  modifies other
{
  var first := root.callback(s);
  other.value := 11;
  assert first == root.callback(s);
}
";
    proved(&source, 2);
    check(
        &source.replace("  requires other !in root.callback.reads(s)\n", ""),
        ExitValue::VerificationError,
        r"<stdin>(15,2): Error: assertion could not be proved
<stdin>(15,23): Error: function precondition could not be proved

Dafny program verifier finished with 1 verified, 2 errors
",
    );
}

#[test]
fn a_frame_fact_cannot_prove_the_precondition() {
    let source = SLOT.to_owned()
        + r"method Call(f: Slot ~> int, s: Slot, other: Slot)
  requires f.requires(s)
  requires f.requires(s) ==> other !in f.reads(s)
  modifies other
{
  other.value := 3;
  var value := f(s);
}
";
    proved(&source, 2);
    check(
        &source.replace("  requires f.requires(s)\n", ""),
        ExitValue::VerificationError,
        r"<stdin>(11,15): Error: function precondition could not be proved

Dafny program verifier finished with 1 verified, 1 error
",
    );
}

#[test]
fn a_total_function_must_be_defined_on_both_branches() {
    let source = r"method Choose(b: bool) {
  var add: int -> int := if b then a => a + 1 else (a: int) requires true => a * a;
}
";
    proved(source, 1);
    check(
        &source.replace("requires true", "requires a >= 0"),
        ExitValue::VerificationError,
        r"<stdin>(2,51): Error: value does not satisfy the subset constraints of 'int -> int' (possible cause: it may be partial or have read effects)

Dafny program verifier finished with 0 verified, 1 error
",
    );
}

#[test]
fn a_two_state_predicate_uses_its_label_as_the_old_heap() {
    let source = r"class Cell {
  var n: int
}

twostate predicate Changed(x: Cell)
  reads x
{
  old(x.n) != x.n
}
method Replay(x: Cell)
  requires x.n == 0
  modifies x
{
  x.n := 2;
  label Snap:
  x.n := 0;
  assert Changed@Snap(x);
}
";
    proved(source, 3);
    check(
        &source.replace("Changed@Snap(x)", "Changed(x)"),
        ExitValue::VerificationError,
        r"<stdin>(17,16): Error: assertion could not be proved
<stdin>(8,11): Related location: this proposition could not be proved

Dafny program verifier finished with 2 verified, 1 error
",
    );
}

#[test]
fn an_initializer_checks_every_index_in_the_heap_at_construction() {
    for (constructor, kind) in [("seq(3, cb)", "sequence"), ("new int[3](cb)", "array")] {
        let source = SLOT.to_owned()
            + r"method Make(s: Slot)
  modifies s
{
  var cb := (i: int) requires i < s.value reads s => s.value + i;
  s.value := 3;
  var data := "
            + constructor
            + ";\n}\n";
        proved(&source, 1);
        check(
            &source.replace("s.value := 3", "s.value := 2"),
            ExitValue::VerificationError,
            &format!(
                r"<stdin>(11,14): Error: all {kind} indices must be in the domain of the initialization function

Dafny program verifier finished with 0 verified, 1 error
"
            ),
        );
    }
}

#[test]
fn an_initializer_with_a_subset_argument_must_accept_zero() {
    let source = r"type Pos = i: int | i > 0 witness 1
method Make() {
  var data := seq(3, (i: int) => i);
}
";
    proved(source, 2);
    check(
        &source.replace("(i: int)", "(i: Pos)"),
        ExitValue::VerificationError,
        r"<stdin>(3,14): Error: all sequence indices must be in the domain of the initialization function

Dafny program verifier finished with 1 verified, 1 error
",
    );
}

#[test]
fn a_sequence_initializer_must_read_within_the_callers_frame() {
    let source = SLOT.to_owned()
        + r"function Build(s: Slot): seq<int>
  reads s
{
  seq(3, (i: int) reads s => s.value + i)
}
";
    proved(&source, 1);
    check(
        &source.replace("  reads s\n", ""),
        ExitValue::VerificationError,
        r"<stdin>(8,2): Error: insufficient reads clause to invoke the function passed as an argument to the sequence constructor

Dafny program verifier finished with 0 verified, 1 error
",
    );
}

#[test]
fn all_dimensions_constrain_the_array_initializer() {
    let source = r"method Make() {
  var data := new int[2,3]((i: int, j: int) requires j < 3 => i + j);
}
";
    proved(source, 1);
    check(
        &source.replace("j < 3", "j < 2"),
        ExitValue::VerificationError,
        r"<stdin>(2,14): Error: all array indices must be in the domain of the initialization function

Dafny program verifier finished with 0 verified, 1 error
",
    );
}
