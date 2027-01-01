//! Check both the assertions that need proof and the diagnostics of the pinned Dafny CLI.

#![expect(
    clippy::literal_string_with_formatting_args,
    reason = "The braces in {:vcs_split_on_every_assert} are Dafny attributes"
)]

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn check(source: &str, extra: &[&str], verified: usize, errors: &[&str]) {
    let args = ["verify", "--stdin", "--no-cache", "--show-snippets:false"];
    let opts = parse_cli_args(args.iter().chain(extra).copied()).expect("parse options");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, Some(source.to_owned()), &mut out);
    let want_exit = if errors.is_empty() {
        ExitValue::Success
    } else {
        ExitValue::VerificationError
    };
    let count = errors.len();
    let plural = if count == 1 { "" } else { "s" };
    let mut diagnostics = String::new();
    for error in errors {
        diagnostics.push_str(error);
        diagnostics.push('\n');
    }
    let expected = format!(
        "{diagnostics}\nDafny program verifier finished with {verified} verified, {count} error{plural}\n"
    );
    assert_eq!(String::from_utf8_lossy(&out), expected);
    assert_eq!(exit, want_exit);
}

#[test]
fn declared_variance_applies_inside_collections_and_to_arrow_arguments() {
    let types = "datatype Consumer<-T> = Consume(act: T -> int)\ntype Output<+T>\n";
    let safe = format!(
        "{types}method Wider(x: Consumer<int>) {{ var y: Consumer<nat> := x; }}\n\
         method Action(x: Consumer<int ~> int>) {{ var y: Consumer<int -> int> := x; }}\n\
         method Seq(x: seq<Output<nat>>) {{ var y: seq<Output<int>> := x; }}\n"
    );
    check(&safe, &[], 0, &[]);
    let unsafe_conversions = format!(
        "{types}method Narrow(x: Consumer<nat>) {{ var y: Consumer<int> := x; }}\n\
         datatype Cell<T> = Cell(x:T)\n\
         method Inv(x: Cell<Output<nat>>) {{ var y: Cell<Output<int>> := x; }}\n"
    );
    check(
        &unsafe_conversions,
        &[],
        0,
        &[
            "<stdin>(3,58): Error: value of expression (of type 'Consumer<nat>') is not known to be an instance of type 'Consumer<int>'",
            "<stdin>(5,63): Error: value of expression (of type 'Cell<Output<nat>>') is not known to be an instance of type 'Cell<Output<int>>'",
        ],
    );
}

#[test]
fn a_field_assignment_checks_the_possible_function_results() {
    let source = "class Holder { var op: int -> int constructor () { op := (x: int) => x; } }";
    check(source, &[], 0, &[]);
    check(
        &source.replace(" =>", " requires x > 0 =>"),
        &[],
        0,
        &[
            "<stdin>(1,57): Error: value does not satisfy the subset constraints of 'int -> int' (possible cause: it may be partial or have read effects)",
        ],
    );
    check(
        "class Holder { var op: int -> int constructor (b: bool) { op := if b then ((x: int) => 3) else ((x: int) requires x > 0 => x); } }",
        &[],
        0,
        &[
            "<stdin>(1,96): Error: value does not satisfy the subset constraints of 'int -> int' (possible cause: it may be partial or have read effects)",
        ],
    );
}

#[test]
fn the_shared_guard_has_one_check_for_each_use_in_the_source() {
    let source = r"method {:vcs_split_on_every_assert} Example() returns (s: seq<int>) {
  s := [1];
  while |s| < 4
    invariant forall i :: 0 <= i < |s| ==> s[i] >= 1 && s[i] < 4 && s[i] != 0
  {
    assert forall i :: 0 <= i < |s| ==> s[i] >= 1 && s[i] < 4 && s[i] != 0;
    s := s + [1];
  }
}";
    check(source, &[], 23, &[]);
    check(
        &source.replace("s + [1]", "s + [0]"),
        &[],
        22,
        &[
            "<stdin>(4,14): Error: this invariant could not be proved to be maintained by the loop\n Related message: loop invariant violation",
        ],
    );
}

#[test]
fn a_shared_guard_keeps_its_own_obligation() {
    let source = r"method {:vcs_split_on_every_assert} Divisor(a:seq<int>, x:int) {
 assert forall i :: 0 <= i < |a| && 123 / x > 1 ==> a[i] == a[i] && a[i] >= a[i] && a[i] <= a[i];
}";
    check(
        source,
        &[],
        7,
        &["<stdin>(2,40): Error: possible division by zero"],
    );
}

#[test]
fn error_limit_chooses_counterexamples_before_sorting_by_position() {
    let source = r"method Values(a:int, b:int, c:int, d:int) {
 assert a > 0;
 assert b > 0;
 assert c > 0;
 assert d > 0;
}";
    let limit = ["--error-limit", "1"];
    check(
        source,
        &limit,
        0,
        &["<stdin>(3,1): Error: assertion could not be proved"],
    );
    check(
        &source.replace("assert a > 0;", "assert a == a;"),
        &limit,
        0,
        &["<stdin>(4,1): Error: assertion could not be proved"],
    );
    let safe = source.replace(") {", ") requires a > 0 && b > 0 && c > 0 && d > 0 {");
    check(&safe, &limit, 1, &[]);
    check(
        &safe.replace("&& c > 0", "&& c == 0"),
        &limit,
        0,
        &["<stdin>(4,1): Error: assertion could not be proved"],
    );
}

#[test]
fn unlimited_errors_include_more_than_five_independent_models() {
    let source = r"method Flags(a:bool,b:bool,c:bool,d:bool,e:bool,f:bool) {
 assert a;
 assert b;
 assert c;
 assert d;
 assert e;
 assert f;
}";
    let errors = [
        "<stdin>(2,1): Error: assertion could not be proved",
        "<stdin>(3,1): Error: assertion could not be proved",
        "<stdin>(4,1): Error: assertion could not be proved",
        "<stdin>(5,1): Error: assertion could not be proved",
        "<stdin>(6,1): Error: assertion could not be proved",
        "<stdin>(7,1): Error: assertion could not be proved",
    ];
    check(source, &["--error-limit", "0"], 0, &errors);
    check(source, &["--error-limit", "2"], 0, &errors[1..3]);
}

#[test]
fn isolated_assertions_have_individual_error_limits_and_source_order() {
    let source = r"method {:vcs_split_on_every_assert} M(s:seq<int>, x:int) {
 assert s[x] > 0;
 assert 5 / x == 0;
}";
    check(
        source,
        &["--error-limit", "1"],
        0,
        &[
            "<stdin>(2,1): Error: assertion could not be proved",
            "<stdin>(2,9): Error: index out of range",
            "<stdin>(3,1): Error: assertion could not be proved",
            "<stdin>(3,10): Error: possible division by zero",
        ],
    );
}

#[test]
fn an_inferred_domain_uses_the_actual_type_arguments_of_a_synonym() {
    let source = r"type Key = nat
type Values = seq<Key>
type Box<T> = seq<T>
method {:vcs_split_on_every_assert} Run(v:Values) {
  assert forall n :: n !in v ==> n >= 0;
}";
    let error = ["<stdin>(5,2): Error: assertion could not be proved"];
    check(source, &[], 0, &error);
    check(&source.replace("v:Values", "v:Box<Key>"), &[], 2, &[]);
    let direct = source.replace("v:Values", "v:seq<Key>");
    check(&direct, &[], 2, &[]);
    check(&direct.replace("n ::", "n:int ::"), &[], 0, &error);
    let signed = direct.replace("n >= 0", "n > -1");
    let operation = [
        "<stdin>(5,37): Error: result of operation could not be proved to satisfy subset type constraint for 'nat'",
    ];
    check(&signed, &[], 1, &operation);
    check(&signed.replace("-1", "-(1)"), &[], 3, &operation);
}

#[test]
fn inferred_rows_can_contain_negative_values() {
    let source = r"type Id = nat
type Row = seq<Id>
type Grid = seq<Row>
method {:vcs_split_on_every_assert} Run(grid:Grid) {
  assert forall row :: row !in grid && |row| > 0 ==> row[0] >= 0;
}";
    let error = ["<stdin>(5,2): Error: assertion could not be proved"];
    check(source, &[], 1, &error);
    let column = |ty| source.replace("grid:Grid", ty);
    check(&column("grid:seq<seq<nat>>"), &[], 1, &error);
    check(&column("grid:seq<seq<Id>>"), &[], 3, &[]);
    check(&column("grid:seq<Row>"), &[], 2, &[]);
}

#[test]
fn a_row_length_can_instantiate_the_non_empty_contract() {
    let source = r"method {:vcs_split_on_every_assert} Run(grid:seq<seq<int>>)
  requires forall row :: row in grid ==> |row| > 0
{
  assert forall i :: 0<=i<|grid| ==> grid[i][0] == grid[i][0];
}";
    check(source, &[], 5, &[]);
    check(
        &source.replace("|row| > 0", "|row| >= 0"),
        &[],
        3,
        &[
            "<stdin>(4,44): Error: index out of range",
            "<stdin>(4,58): Error: index out of range",
        ],
    );
}

#[test]
fn lifted_arithmetic_keeps_its_guard_and_result_type() {
    let source = r"type Key = nat
predicate B(x: Key) { x >= 0 }
method {:vcs_split_on_every_assert} Run() {
  assert forall x :: B(x) && x > 0 ==> B(x - 1);
}";
    check(source, &[], 5, &[]);
    check(
        &source.replace("x > 0 ==>", "x >= 0 ==>"),
        &[],
        4,
        &[
            "<stdin>(4,44): Error: result of operation could not be proved to satisfy subset type constraint for 'nat'",
        ],
    );
    let pair = source.replace("B(x - 1);", "B(x - 1) && B(x - 2);");
    check(&pair.replace("x > 0 ==>", "x > 1 ==>"), &[], 8, &[]);
    check(
        &pair,
        &[],
        7,
        &[
            "<stdin>(4,55): Error: result of operation could not be proved to satisfy subset type constraint for 'nat'",
        ],
    );
}

#[test]
fn quantified_assignment_checks_share_only_their_guarded_facts() {
    let source = r"method {:vcs_split_on_every_assert} Read() returns (v: seq<int>) {
  assert forall i :: 0 <= i < |v| ==> v[i] >= 1 && v[i] < 4 && v[i] != 0;
}";
    let missing = "<stdin>(3,0): Error: out-parameter 'v', which is subject to definite-assignment rules, could not be proved to be initialized at this return point";
    check(
        source,
        &[],
        6,
        &[
            "<stdin>(2,2): Error: assertion could not be proved",
            "<stdin>(2,31): Error: variable 'v', which is subject to definite-assignment rules, could not be proved to be initialized here",
            missing,
        ],
    );
    check(&source.replace("0 <=", "false && 0 <="), &[], 8, &[missing]);
    let initialized = source.replace("  assert", "  v := [1,2,3];\n  assert");
    check(&initialized, &[], 4, &[]);
    check(
        &initialized.replace("[1,2,3]", "[0]"),
        &[],
        3,
        &["<stdin>(3,2): Error: assertion could not be proved"],
    );
}

#[test]
fn a_known_map_key_gives_a_value_but_keys_can_share_values() {
    let source = r"method Values(m:map<int,real>, k:int)
  requires k in m
{
  assert |m.Values| > 0;
}";
    let failure = ["<stdin>(4,2): Error: assertion could not be proved"];
    check(source, &[], 1, &[]);
    check(&source.replace("k in m", "k !in m"), &[], 0, &failure);
    check(&source.replace("> 0", "== |m|"), &[], 0, &failure);
    check(
        &source
            .replace("k in m", "m == map[]")
            .replace("> 0", "== 0"),
        &[],
        1,
        &[],
    );
    check(
        "method Check(store:map<char,bool>, key:char) requires key in store.Keys { assert |store.Values| != 0; }",
        &[],
        1,
        &[],
    );
}

#[test]
fn a_quantifier_can_observe_the_values_of_a_typed_map() {
    let source = r"method Existence(m:map<int,nat>, k:int)
  requires k in m
{
  assert exists x :: x in m.Values;
}";
    let failure = ["<stdin>(4,2): Error: assertion could not be proved"];
    check(source, &[], 1, &[]);
    check(&source.replace("nat", "bool"), &[], 1, &[]);
    check(&source.replace("k in m", "k !in m"), &[], 0, &failure);
    check(
        &source
            .replace("nat", "int")
            .replace("Values;", "Values && x >= 0;"),
        &[],
        0,
        &failure,
    );
}
