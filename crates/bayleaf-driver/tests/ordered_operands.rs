//! Ordering compares the types of both operands before lowering the relation.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn check(source: &str, legacy: bool, code: ExitValue, expected: &str) {
    let mut args = vec!["verify", "--stdin", "--no-cache", "--show-snippets:false"];
    if legacy {
        args.extend([
            "--type-system-refresh:false",
            "--general-newtypes:false",
            "--general-traits=legacy",
        ]);
    }
    let opts = parse_cli_args(args).expect("verification options");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, Some(source.to_owned()), &mut out);
    let actual = String::from_utf8(out).expect("diagnostics");
    assert_eq!(exit, code, "{actual}");
    assert_eq!(actual, expected);
}

#[test]
fn subset_operands_show_their_base_only_in_refreshed_inference() {
    let source = r"type Small = x:nat | x < 20
lemma C(a:Small, y:real, b:nat) {
  assert a >= y;
  assert y <= a;
  assert y < b;
  assert b > y;
}
";
    for (legacy, small, nat) in [(false, "int", "int"), (true, "Small", "nat")] {
        check(
            source,
            legacy,
            ExitValue::DafnyError,
            &format!(
                r"<stdin>(3,11): Error: arguments to >= must have a common supertype (got {small} and real)
<stdin>(4,11): Error: arguments to <= must have a common supertype (got real and {small})
<stdin>(5,11): Error: arguments to < must have a common supertype (got real and {nat})
<stdin>(6,11): Error: arguments to > must have a common supertype (got {nat} and real)
4 resolution/type errors detected in <stdin>
"
            ),
        );
    }
}

#[test]
fn refreshed_rank_guards_and_confirmations_finish_in_their_own_member() {
    let source = r"lemma First(x:nat, y:real, flag:bool) {
  assert x < y;
  assert y > flag;
  assert y <= x;
  assert x >= flag;
}
lemma Last(u:int, v:real, ready:bool) {
  assert u > v;
  assert ready < v;
  assert v >= u;
  assert ready <= u;
}
";
    let orderable = "a numeric type, bitvector type, ORDINAL, char, a sequence type, or a set-like type (instead got bool)";
    check(
        source,
        false,
        ExitValue::DafnyError,
        &format!(
            r"<stdin>(4,11): Error: arguments to <= must have a common supertype (got real and int)
<stdin>(5,11): Error: arguments to >= must have a common supertype (got int and bool)
<stdin>(2,11): Error: arguments to < must have a common supertype (got int and real)
<stdin>(3,11): Error: arguments to > must have a common supertype (got real and bool)
<stdin>(10,11): Error: arguments to >= must have a common supertype (got real and int)
<stdin>(11,15): Error: arguments to <= must have a common supertype (got bool and int)
<stdin>(8,11): Error: arguments to > must have a common supertype (got int and real)
<stdin>(9,15): Error: arguments to < must have a common supertype (got bool and real)
<stdin>(11,15): Error: arguments to <= must be of {orderable}
<stdin>(9,15): Error: arguments to < must be of {orderable}
10 resolution/type errors detected in <stdin>
"
        ),
    );
}

#[test]
fn a_real_literal_can_acquire_a_newtype_but_an_explicit_real_cannot() {
    let source = r"newtype Weight = x:real | x >= 0.0
lemma C(w:Weight, y:real)
  requires y <= 0.0
  ensures y <= w
{}
";
    for legacy in [false, true] {
        check(
            source,
            legacy,
            ExitValue::DafnyError,
            "<stdin>(4,12): Error: arguments to <= must have a common supertype (got real and Weight)\n1 resolution/type errors detected in <stdin>\n",
        );
    }
    check(
        &source.replace("y <= w", "y <= (w as real)"),
        false,
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n",
    );
    check(
        &source.replace("y <= w", "y >= (w as real)"),
        false,
        ExitValue::VerificationError,
        r"<stdin>(5,0): Error: a postcondition could not be proved on this return path
<stdin>(4,12): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 1 verified, 1 error
",
    );
}

#[test]
fn real_conversion_precedes_the_ordering_of_mixed_numbers() {
    let source = r"lemma Compare(x: nat, y: real)
  requires y == ((x as real) + 0.25)
  ensures y >= (x as real)
  ensures x >= 0
{}
";
    check(
        source,
        false,
        ExitValue::Success,
        "\nDafny program verifier finished with 1 verified, 0 errors\n",
    );
    check(
        &source.replace("y >= (x as real)", "(x as real) >= y"),
        false,
        ExitValue::VerificationError,
        r"<stdin>(5,0): Error: a postcondition could not be proved on this return path
<stdin>(3,22): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 0 verified, 1 error
",
    );
}

#[test]
fn mixed_number_literals_use_the_same_constraint_on_either_side() {
    let source = r"method Context(r: real, x: int) {
  assert (1 + 2 as real) == 3.0;
  assert (r * 3) == r;
  assert (2.5 - x) == 1;
  assert r == 4;
  assert 1 < r;
  assert (1 + r) == 5;
}
";
    check(
        source,
        false,
        ExitValue::DafnyError,
        r"<stdin>(2,10): Error: integer literal used as if it had type real
<stdin>(3,14): Error: integer literal used as if it had type real
<stdin>(4,10): Error: decimal literal used as if it had type int
<stdin>(5,14): Error: integer literal used as if it had type real
<stdin>(6,9): Error: integer literal used as if it had type real
<stdin>(7,10): Error: integer literal used as if it had type real
<stdin>(7,20): Error: integer literal used as if it had type real
7 resolution/type errors detected in <stdin>
",
    );
    check(
        source,
        true,
        ExitValue::DafnyError,
        r"<stdin>(2,12): Error: type of left argument to + (int) must agree with the result type (real)
<stdin>(4,14): Error: type of left argument to - (real) must agree with the result type (int)
<stdin>(6,11): Error: arguments to < must have a common supertype (got int and real)
<stdin>(7,12): Error: type of left argument to + (int) must agree with the result type (real)
<stdin>(3,12): Error: type of right argument to * (int) must agree with the result type (real)
<stdin>(5,11): Error: arguments must have comparable types (got real and int)
<stdin>(7,17): Error: arguments must have comparable types (got real and int)
7 resolution/type errors detected in <stdin>
",
    );
}

#[test]
fn numeric_comparisons_observe_subtype_constraints_before_defaulting() {
    let source = r"method Choice(r: real, i: int) {
  assert i == r;
  assert i + r == r;
  assert 1 - r == i;
  assert 1.0 * i == r;
  assert 1 < r;
  assert i < r;
}
";
    check(
        source,
        false,
        ExitValue::DafnyError,
        r"<stdin>(3,11): Error: type of right argument to + (real) must agree with the result type (int)
<stdin>(7,11): Error: arguments to < must have a common supertype (got int and real)
<stdin>(4,11): Error: type of left argument to - (real) must agree with the result type (int)
<stdin>(2,11): Error: arguments must have comparable types (got int and real)
<stdin>(3,15): Error: arguments must have comparable types (got int and real)
<stdin>(4,9): Error: integer literal used as if it had type real
<stdin>(5,9): Error: decimal literal used as if it had type int
<stdin>(5,17): Error: arguments must have comparable types (got int and real)
<stdin>(6,9): Error: integer literal used as if it had type real
9 resolution/type errors detected in <stdin>
",
    );
    check(
        source,
        true,
        ExitValue::DafnyError,
        r"<stdin>(3,11): Error: type of right argument to + (real) must agree with the result type (int)
<stdin>(2,11): Error: arguments must have comparable types (got int and real)
<stdin>(3,15): Error: arguments must have comparable types (got int and real)
<stdin>(4,11): Error: type of left argument to - (int) must agree with the result type (real)
<stdin>(5,13): Error: type of left argument to * (real) must agree with the result type (int)
<stdin>(4,15): Error: arguments must have comparable types (got real and int)
<stdin>(5,17): Error: arguments must have comparable types (got int and real)
<stdin>(6,11): Error: arguments to < must have a common supertype (got int and real)
<stdin>(7,11): Error: arguments to < must have a common supertype (got int and real)
9 resolution/type errors detected in <stdin>
",
    );
}

#[test]
fn a_cast_on_the_sum_preserves_the_integer_contribution() {
    let source = r"method Shift(value: int) {
  assert ((1 + 2) as real) == 3.0;
  assert (0.5 * 2.0) == 1.0;
  assert ((1 + value) as real) == (value as real) + 1.0;
}
";
    for legacy in [false, true] {
        check(
            source,
            legacy,
            ExitValue::Success,
            "\nDafny program verifier finished with 1 verified, 0 errors\n",
        );
        let wrong = source.replace("(value as real) + 1.0", "(value as real) + 2.0");
        check(
            &wrong,
            legacy,
            ExitValue::VerificationError,
            r"<stdin>(4,2): Error: assertion could not be proved

Dafny program verifier finished with 0 verified, 1 error
",
        );
    }
}
