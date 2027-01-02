//! The positions of the errors of `dafny verify` 4.11.0, in the order of its output.
//!
//! Each `fixtures/positions/*.expect` has the answer of Dafny for the program next to it, without
//! the warnings and the texts of the messages.

use std::fs;
use std::path::PathBuf;

use bayleaf_core::parse_cli_args;
use bayleaf_driver::run_with_options;

fn verify(program: &str, options: &[&str]) -> String {
    let args = ["verify", "--no-cache", "--stdin"].iter().chain(options);
    let opts = parse_cli_args(args.copied()).expect("options");
    let mut out = Vec::new();
    let _ = run_with_options(&opts, Some(program.to_owned()), &mut out);
    String::from_utf8_lossy(&out).into_owned()
}

/// `(line,column): Error` or `(line,column): Related location` for each message.
fn positions(output: &str) -> Vec<String> {
    let lines = output.lines().filter_map(|line| {
        let (_, message) = line.split_once(".dfy(").or_else(|| {
            let (_, rest) = line.split_once("<stdin>(")?;
            Some(("", rest))
        })?;
        let (position, text) = message.split_once("): ")?;
        let (kind, _) = text.split_once(':')?;
        matches!(kind, "Error" | "Related location").then(|| format!("({position}): {kind}"))
    });
    lines.collect()
}

fn same_as_dafny(name: &str) {
    let folder = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/positions");
    let read = |extension| {
        let path = folder.join(name).with_extension(extension);
        fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
    };
    let output = verify(&read("dfy"), &["--show-snippets:false"]);
    let expected = read("expect");
    let expected: Vec<&str> = expected.lines().collect();
    assert_eq!(positions(&output), expected, "{name}: {output}");
}

#[test]
fn errors_of_the_verifier() {
    same_as_dafny("verifier");
}

#[test]
fn errors_in_refinements_specifications_and_statements() {
    same_as_dafny("members");
}

#[test]
fn failed_postconditions_at_one_exit_follow_their_clauses() {
    // Only the order of the clauses changes. Expanding a predicate into
    // two failed obligations must not move it past the direct failure.
    let source = "predicate P(x:int) { x>0 && x<5 }
method A(x:int) ensures P(x) ensures x != 3 {}
method B(x:int) ensures x != 3 ensures P(x) {}
";
    let expected = [
        "(2,44): Error",
        "(2,25): Related location",
        "(1,22): Related location",
        "(2,44): Error",
        "(2,25): Related location",
        "(1,29): Related location",
        "(2,44): Error",
        "(2,39): Related location",
        "(3,44): Error",
        "(3,26): Related location",
        "(3,44): Error",
        "(3,40): Related location",
        "(1,22): Related location",
        "(3,44): Error",
        "(3,40): Related location",
        "(1,29): Related location",
    ];
    for flags in [&[][..], &["--isolate-assertions"][..]] {
        let output = verify(source, flags);
        assert_eq!(positions(&output), expected, "{output}");
        assert!(output.ends_with("0 verified, 6 errors\n"), "{output}");
    }
}

#[test]
fn errors_of_loops_and_calls() {
    same_as_dafny("loops");
}

#[test]
fn errors_of_propositions_in_parentheses() {
    same_as_dafny("parentheses");
}

#[test]
fn synthesized_checks_identify_the_source_operation() {
    let source = "method C(n: int) { calc { 0; <= n; <= n + 1; } }
method F(n: int) { forall i: int {:nowarn} | i > 0 ensures i > n { } }
method Make(n: int) { var a := seq(n, i => 0); }";
    assert_eq!(
        verify(source, &["--show-snippets:false"]),
        "<stdin>(1,32): Error: the calculation step between the previous line and this line could not be proved
<stdin>(2,61): Error: possible violation of postcondition of forall statement
<stdin>(3,35): Error: sequence size could not be proved to be non-negative

Dafny program verifier finished with 0 verified, 3 errors
"
    );
}

#[test]
fn errors_of_constructor_values_and_parts_of_propositions() {
    same_as_dafny("constructors");
}

#[test]
fn errors_of_traits_iterators_and_function_bodies() {
    same_as_dafny("declarations");
}

#[test]
fn errors_of_the_resolver() {
    for name in [
        "resolver_arrows",
        "resolver_attributes",
        "resolver_calls",
        "resolver_duplicates",
        "resolver_equality",
        "resolver_exports",
        "resolver_frames",
        "resolver_late",
        "resolver_modules",
        "resolver_names",
        "resolver_older",
        "resolver_reads",
        "resolver_static",
        "resolver_types",
    ] {
        same_as_dafny(name);
    }
}

/// The snippet has its caret below the operator.
#[test]
fn snippets_show_the_token() {
    let output = verify("method M(x: int) { var y := 1 / x; }", &[]);
    let caret = output.lines().find(|line| line.ends_with('^'));
    assert_eq!(
        caret,
        Some("  |                               ^"),
        "{output}"
    );
}

/// Dafny also counts a method that has only checks of literals.
#[test]
fn a_method_with_only_literal_checks_is_counted() {
    let program = "method A() { var b := true; assert b; }
method B() { var b := true; var c := true; assert b && c; }
method C() { }
method D() { var b := true; if b { assert b; } }";
    let output = verify(program, &[]);
    assert!(output.contains("with 3 verified, 0 errors"), "{output}");
}

/// Each `return {:isolate}` has its own error, also if another path fails too.
#[test]
fn an_isolated_return_has_its_own_error() {
    let program = "method M(y: int) returns (r: int)
  ensures r > 1
{
  r := 0;
  if y > 0 {
    return {:isolate \"paths\"};
  }
  return 1;
}";
    let output = verify(program, &["--show-snippets:false"]);
    let errors = output.matches("on this return path").count();
    assert_eq!(errors, 2, "{output}");
}

/// The parts have the same triggers, and each has a variable that replaces `i + 1` or `i + 2`.
#[test]
fn quantifier_parts_keep_their_own_variables() {
    let program = "function F(x: int): int { 10 - x * x }
method M() {
  assert exists i :: 0 <= i < 10 && (F(i) == F(i+1) || F(i) == F(i+2)) by {
    assert F(0) == 10 && F(1) == 9 && F(2) == 6;
    assume {:axiom} F(3) == F(4);
  }
}";
    let output = verify(program, &["--allow-warnings"]);
    assert!(output.contains("with 1 verified, 0 errors"), "{output}");
}

/// The solver gets one question for the whole condition. The log has the checks of Dafny.
#[test]
fn the_log_has_each_part_of_a_proved_condition() {
    let program = "method M(x: int)
  requires x > 5
{
  assert x > 0 && x > 1 && x > 2;
}";
    let output = verify(program, &["--log-format", "text"]);
    assert_eq!(output.matches("(4,").count(), 3, "{output}");
}

/// A predicate on all ints can take a nat. Its argument does not widen
/// the sequence. An int-valued callback result can still be negative.
#[test]
fn callback_variance_and_numeric_display_types() {
    let out = verify(
        r"function Pick<T>(items: seq<T>, test: T -> bool): seq<T>
{ if items == [] || !test(items[0]) then [] else [items[0]] }
function Transform<T>(items: seq<T>, f: int -> T): seq<T> { [f(0)] }
method Good(s:seq<nat>) { var a:seq<nat> := Pick(s, x => x > 0); }
method GoodInt(s:seq<nat>, p:int -> bool) { var a:seq<nat> := Pick(s, p); }
method FilterInt(s:seq<int>) { var a:seq<nat> := Pick(s, x => x > 0); }
method BadResult(s:seq<nat>, f:int -> int) { var a:seq<nat> := Transform(s, f); }
method Accepted() { var a:map<nat,nat> := map[0:=1, 1:=0]; }
method Rejected(i:int) { var a:map<nat,nat> := map[0:=i]; }
",
        &[],
    );
    assert_eq!(positions(&out), ["(7,72): Error", "(9,47): Error"], "{out}");
    assert!(out.contains("of type 'seq<int>'"), "{out}");
    assert!(out.contains("of type 'map<int, int>'"), "{out}");
    assert!(
        out.lines()
            .any(|line| line.trim() == "|                                                ^^^"),
        "{out}"
    );
}

/// The assertion or calculation must itself hold. Its conclusion is a
/// premise only when splitting the goal, never a fact about a stored value.
#[test]
fn split_statement_expressions_preserve_obligations_and_actual_arguments() {
    let source = include_str!("fixtures/statement_conclusions.dfy");
    assert_eq!(
        verify(source, &["--show-snippets:false"]),
        "<stdin>(3,45): Error: a postcondition could not be proved on this return path
<stdin>(3,39): Related location: this is the postcondition that could not be proved
<stdin>(3,42): Related location: this proposition could not be proved
<stdin>(4,38): Error: the calculation step between the previous line and this line could not be proved
<stdin>(7,49): Error: assertion could not be proved
<stdin>(8,31): Error: assertion could not be proved

Dafny program verifier finished with 2 verified, 4 errors
"
    );
}

#[test]
fn quantified_operands_retain_their_source_range_until_parenthesized() {
    let source = "predicate P(s:set<int>,n:int)
  requires s == set x | 0 <= x < n
  requires s == (set x | 0 <= x < n)
  requires true == forall i :: i > n ==> i >= n
  requires true ==> forall i :: i > n ==> i >= n
{ true }
";
    let output = verify(source, &["--allow-warnings"]);
    let markers: Vec<_> = output
        .lines()
        .filter(|line| line.ends_with('^'))
        .map(|line| line.chars().filter(|ch| *ch == '^').count())
        .collect();
    assert_eq!(markers, [18, 3, 28, 6], "{output}");
}

#[test]
fn lowering_diagnostics_match_both_resolvers() {
    let source = r"trait Rule {
  method M(a: int) returns (r: int) requires a > 0 ensures r > a
  predicate P(a: int) requires a > 0 ensures P(a)
}
class Broken extends Rule {
  method M(a: int) returns (r:int) requires a > 1 ensures r >= a { r := a; }
  predicate P(a:int) requires a > 1 { true }
}
datatype Value = First(x: int) | Second(y: int) | Third(x: int, z: int)
method NeedsX(v: Value) { var v2 := v.(x := 42); }
method Write(a: array2<int>, i: int, j: int) modifies a { a[i,j] := 0; }
method Breaks(a: int) { while a > 0 invariant a > 0 decreases 1 { break; } }
method Stops(a: int) { while a > 0 invariant a > 0 decreases 1 { return; } }
method Never(a: int) { while false invariant a > 0 {} }
method Runs(a: int) { var i := a; while i > 0 invariant i > 0 { i := i - 1; } }
method Branches(a: bool, b: bool, c: bool)
  { while a && b ==> c invariant a && b ==> c decreases 1 { break; } }
class Sink {
  constructor (x: int) requires 0 < x && x < 5 {}
  static method Fail(x: int) { var s := new Sink(x); }
  static method Succeeds() { var s := new Sink(3); }
}
type BadBranch = n: int | n < 3 witness if 2 == 1 then 2 else 3
type GoodBranch = n: int | n < 3 witness if 2 == 1 then 3 else 2
class ReadProbe {
  var next: ReadProbe?
  function Let(): bool reads {} { (var my := this; my).next == null }
  function Conditional(c: bool): bool reads {} { (if c then this else this).next == null }
}
";
    let expected = r"<stdin>(6,9): Error: the method must provide an equal or more detailed postcondition than in its parent trait
<stdin>(6,9): Error: the method must provide an equal or more permissive precondition than in its parent trait
<stdin>(7,12): Error: the function must provide an equal or more permissive precondition than in its parent trait
<stdin>(10,38): Error: source of datatype update must be constructed by 'Third' or 'First'
<stdin>(11,60): Error: index 0 out of range
<stdin>(11,62): Error: index 1 out of range
<stdin>(12,48): Error: loop invariant violation
<stdin>(13,47): Error: loop invariant violation
<stdin>(14,47): Error: loop invariant violation
<stdin>(15,58): Error: this loop invariant could not be proved on entry
 Related message: loop invariant violation
<stdin>(15,58): Error: this invariant could not be proved to be maintained by the loop
 Related message: loop invariant violation
<stdin>(17,44): Error: loop invariant violation
<stdin>(20,40): Error: a precondition for this call could not be proved
<stdin>(19,34): Related location: this is the precondition that could not be proved
<stdin>(20,40): Error: a precondition for this call could not be proved
<stdin>(19,43): Related location: this is the precondition that could not be proved
<stdin>(23,62): Error: the given witness expression could not be proved to satisfy constraint
<stdin>(27,55): Error: insufficient reads clause to read field; Consider adding 'reads var my: ReadProbe := this; my' or 'reads var my: ReadProbe := this; my`next' in the enclosing function specification for resolution
<stdin>(28,76): Error: insufficient reads clause to read field; Consider adding 'reads if c then this else this' or 'reads if c then this else this`next' in the enclosing function specification for resolution

Dafny program verifier finished with 4 verified, 17 errors
";
    let modern = verify(source, &["--show-snippets:false"]);
    let legacy = verify(
        source,
        &[
            "--show-snippets:false",
            "--type-system-refresh=false",
            "--general-newtypes=false",
            "--general-traits=legacy",
        ],
    );
    assert_eq!(modern, expected);
    assert_eq!(legacy, expected);
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)] // Exact Dafny diagnostic contains a trigger attribute.
fn connective_well_formedness_scopes_match_both_resolvers() {
    let source = r"ghost predicate Choice(a: int) { (var x :| x > a; x / a > 0) && 1 / a > 0 }
ghost predicate ChoiceSafe(a: int) requires a > 0 { (var x :| x > a; x / a > 0) && 1 / a > 0 }
ghost predicate DependentChoice(a: int) { (var x :| x != a; 1 / (x - a) > 0) && 1 / a > 0 }
ghost predicate Separate(s: seq<int>) { (assert s[0] > 0; s[0] > 0) }
ghost predicate SeparateSafe(s: seq<int>) requires |s| > 0 && s[0] > 0 { (assert s[0] > 0; s[0] > 0) }
";
    let expected = r"<stdin>(1,52): Error: possible division by zero
<stdin>(3,43): Error: cannot establish the existence of LHS values that satisfy the such-that predicate. Note, no trigger was found for the such-that predicate, which may be the reason the proof failed. To give a trigger explicitly, use the {:trigger} attribute. For more information, see the section on quantifier instantiation rules in the reference manual.
<stdin>(3,82): Error: possible division by zero
<stdin>(4,41): Error: assertion could not be proved
<stdin>(4,49): Error: index out of range
<stdin>(4,59): Error: index out of range

Dafny program verifier finished with 2 verified, 6 errors
";
    let modern = verify(source, &["--show-snippets:false", "--error-limit", "0"]);
    let legacy = verify(
        source,
        &[
            "--show-snippets:false",
            "--error-limit",
            "0",
            "--type-system-refresh=false",
            "--general-newtypes=false",
            "--general-traits=legacy",
        ],
    );
    assert_eq!(modern, expected);
    assert_eq!(legacy, expected);
}
