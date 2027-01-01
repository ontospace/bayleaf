//! Explicit induction varies the named parameters subject to the lemma's decreases clause.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn check(source: &str, expected: ExitValue, diagnostics: &str) {
    let opts = parse_cli_args(["verify", "--stdin", "--no-cache", "--show-snippets:false"])
        .expect("verification options");
    let mut out = Vec::new();
    let code = run_with_options(&opts, Some(source.to_owned()), &mut out);
    let output = String::from_utf8(out).expect("diagnostics");
    assert_eq!(code, expected, "{output}");
    assert_eq!(output, diagnostics);
}

const WALK: &str = r"function Walk(pos: nat, initial: int): int {
  if pos == 0 then initial else Walk(pos - 1, initial)
}
lemma {:induction pos} Preserved(pos: nat, initial: int)
  ensures Walk(pos, initial) == initial
  decreases pos
{}
";

const WALK_FAILURE: &str = r"<stdin>(7,0): Error: a postcondition could not be proved on this return path
<stdin>(5,29): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 1 verified, 1 error
";

#[test]
fn the_selected_argument_can_decrease() {
    check(
        WALK,
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n",
    );
}

#[test]
fn the_selected_argument_cannot_change_a_fixed_measure() {
    for source in [
        WALK.replace("induction pos", "induction initial"),
        WALK.replace("decreases pos", "decreases 0"),
    ] {
        check(&source, ExitValue::VerificationError, WALK_FAILURE);
    }
}

#[test]
fn the_induction_hypothesis_does_not_prove_a_false_base_case() {
    check(
        &WALK.replace("== initial\n", "== initial + 1\n"),
        ExitValue::VerificationError,
        WALK_FAILURE,
    );
}

// The release differential harness verifies the same source against pinned Dafny.
const PRODUCT: &str = include_str!("fixtures/named_induction.dfy");
const INFERRED_PRODUCT: &str = include_str!("fixtures/named_induction_inferred.dfy");

#[test]
fn matching_loop_rewrite_cannot_add_a_variable_to_induction() {
    for source in [PRODUCT, INFERRED_PRODUCT] {
        check_product_hypothesis(source);
    }
}

fn check_product_hypothesis(source: &str) {
    use bayleaf_boogie::{BBinOp, BoogieCmd, BoogieExpr, BoogieSort, translate_to_boogie};
    use bayleaf_core::{DafnyOptions, SourceMap};
    use bayleaf_resolve::resolve_units;
    use bayleaf_rewrite::rewrite_program;
    use bayleaf_syntax::load_program_with_includes;

    let opts = DafnyOptions::default();
    let mut sm = SourceMap::new();
    let parsed = load_program_with_includes(&mut sm, &[], Some(source.to_owned()), &opts);
    let resolved = resolve_units(&parsed.units, &opts).expect("resolve");
    assert_eq!(resolved.warnings.len(), 1);
    assert!(
        resolved.warnings[0]
            .message
            .starts_with("Could not find a trigger for the induction hypothesis.")
    );
    let program = translate_to_boogie(&rewrite_program(&resolved, &opts), &opts);
    let hypotheses: Vec<_> = program
        .procs
        .iter()
        .flat_map(|p| &p.body)
        .filter_map(|cmd| {
            if let BoogieCmd::Assume(BoogieExpr::Quant {
                is_forall: true,
                vars,
                triggers,
                body,
                ..
            }) = cmd
            {
                Some((vars, triggers, body))
            } else {
                None
            }
        })
        .collect();
    // No separate quantifier with an automatically selected canCall trigger.
    let [(vars, triggers, body)] = hypotheses.as_slice() else {
        panic!("expected one induction hypothesis, got {hypotheses:?}");
    };
    assert_eq!(vars.len(), 1);
    assert_eq!(vars[0].1, BoogieSort::Int);
    assert_eq!(triggers.as_slice(), [] as [Vec<BoogieExpr>; 0]);
    let BoogieExpr::Binary(BBinOp::Implies, guard, fact) = body.as_ref() else {
        panic!("missing recursive call guard: {body:?}");
    };
    let BoogieExpr::Binary(BBinOp::And, domain, decrease) = guard.as_ref() else {
        panic!("missing type or measure guard: {guard:?}");
    };
    let bound = BoogieExpr::var(&vars[0].0);
    let zero = BoogieExpr::app("LitInt", vec![BoogieExpr::int(0)]);
    assert_eq!(**domain, BoogieExpr::bin(BBinOp::Le, zero.clone(), bound));
    assert!(program.procs.iter().any(|p| p.body.iter().any(|cmd| {
        matches!(cmd, BoogieCmd::Assume(BoogieExpr::Binary(BBinOp::Le, lhs, _))
            if **lhs == zero)
    })));
    assert!(matches!(**decrease, BoogieExpr::Binary(BBinOp::Or, ..)));
    let BoogieExpr::Binary(BBinOp::Implies, pre, fact) = fact.as_ref() else {
        panic!("missing call range: {fact:?}");
    };
    assert_eq!(
        **pre,
        BoogieExpr::app("LitBool", vec![BoogieExpr::BoolLit(true)])
    );
    let BoogieExpr::Binary(BBinOp::And, calls, goal) = fact.as_ref() else {
        panic!("missing permissions: {fact:?}");
    };
    let BoogieExpr::Binary(BBinOp::And, _, sum_call) = calls.as_ref() else {
        panic!("expected call permissions for all three terms: {calls:?}");
    };
    assert!(matches!(sum_call.as_ref(), BoogieExpr::App(name, _) if name.ends_with("#canCall")));
    assert!(matches!(**goal, BoogieExpr::Binary(BBinOp::Eq, ..)));
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn a_negative_integer_is_not_a_predecessor() {
    check(
        r"lemma {:induction k} Signed(k: int)
  ensures k >= 0
  decreases k
{}
",
        ExitValue::VerificationError,
        r"<stdin>(1,21): Warning: Could not find a trigger for the induction hypothesis. Without a trigger, this may cause brittle verification. Change or remove the {:induction} attribute to generate a different induction hypothesis, or add {:nowarn} to silence this warning. For more information, see the section on quantifier instantiation rules in the reference manual.
<stdin>(4,0): Error: a postcondition could not be proved on this return path
<stdin>(2,12): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 0 verified, 1 error
",
    );
}

#[test]
fn an_explicit_trigger_can_establish_the_product_identity() {
    check(
        &PRODUCT.replace(
            "} Extend",
            "} {:inductionTrigger Product(factor, copies)} Extend",
        ),
        ExitValue::Success,
        "\nDafny program verifier finished with 3 verified, 0 errors\n",
    );
    check(
        &INFERRED_PRODUCT.replace("} Combine", "} {:inductionTrigger Raise(base, k)} Combine"),
        ExitValue::Success,
        "\nDafny program verifier finished with 3 verified, 0 errors\n",
    );
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn an_inferred_measure_still_requires_the_real_base_case() {
    let source = r"function Product(factor: real, count: nat): real
{
  if count == 0 then 1.0 else factor * Product(factor, count - 1)
}

lemma {:induction copies} {:inductionTrigger Product(factor, copies)} Base(factor: real, copies: nat)
  ensures copies == 0 ==> Product(factor, copies) == 1.0
{}
";
    check(
        source,
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n",
    );
    check(
        &source.replace("== 1.0", "== 2.0"),
        ExitValue::VerificationError,
        r"<stdin>(8,0): Error: a postcondition could not be proved on this return path
<stdin>(7,50): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 1 verified, 1 error
",
    );
}
