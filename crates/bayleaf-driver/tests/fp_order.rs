//! IEEE comparison proofs and counterexamples through the public driver.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn verify(source: &str, extra: &[&str]) -> (ExitValue, String) {
    let mut args = vec!["verify", "--stdin", "--no-cache", "--show-snippets:false"];
    args.extend_from_slice(extra);
    let opts = parse_cli_args(args).expect("verify options");
    let mut out = Vec::new();
    let status = run_with_options(&opts, Some(source.to_owned()), &mut out);
    (status, String::from_utf8(out).expect("diagnostics"))
}

fn succeeds(source: &str, count: usize) {
    assert_eq!(
        verify(source, &[]),
        (
            ExitValue::Success,
            format!("\nDafny program verifier finished with {count} verified, 0 errors\n")
        )
    );
}

fn rejects(source: &str, position: &str) {
    assert_eq!(
        verify(source, &[]),
        (
            ExitValue::VerificationError,
            format!(
                "<stdin>({position}): Error: assertion could not be proved\n\nDafny program verifier finished with 0 verified, 1 error\n"
            )
        )
    );
}

#[test]
fn lower_bound_is_proved_for_either_precision_and_both_wrong_bounds_fail() {
    let lower = "method Lower(a:fp64,b:fp64) returns (v:fp64)
  ensures !a.IsNaN && !b.IsNaN ==> fp64.LessOrEqual(v,a) && fp64.LessOrEqual(v,b)
{ v := if a.IsNaN || fp64.Less(a,b) || (fp64.Equal(a,b) && a.IsNegative) then a else b; }
";
    succeeds(lower, 1);
    succeeds(
        &lower
            .replace("fp64", "fp32")
            .replace("Less(a,b)", "Greater(b,a)"),
        1,
    );
    let upper = lower.replace("then a else b", "then b else a");
    let (status, out) = verify(&upper, &[]);
    assert_eq!(status, ExitValue::VerificationError, "{out}");
    assert_eq!(
        out,
        "<stdin>(3,0): Error: a postcondition could not be proved on this return path
<stdin>(2,51): Related location: this is the postcondition that could not be proved
<stdin>(3,0): Error: a postcondition could not be proved on this return path
<stdin>(2,76): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 0 verified, 2 errors
"
    );
}

#[test]
fn ordered_branch_guards_an_array_access() {
    let source = "method Read(a:array<int>, lo:fp64, hi:fp64) returns (v:int)
  requires a.Length == 1
  requires fp64.Less(lo,hi)
{ v := a[if fp64.GreaterOrEqual(lo,hi) then 1 else 0]; }
";
    succeeds(source, 2);
    let wrong = source.replace("GreaterOrEqual(lo,hi)", "GreaterOrEqual(hi,lo)");
    assert_eq!(
        verify(&wrong, &[]),
        (ExitValue::VerificationError, "<stdin>(4,8): Error: index out of range\n\nDafny program verifier finished with 1 verified, 1 error\n".to_owned())
    );
}

#[test]
fn nan_signed_zeros_and_infinities_preserve_ieee_semantics() {
    let edges = "method Boundaries() {
  var n:fp64 := fp64.NaN;
  var z:fp64 := -0.0;
  var p:fp64 := 0.0;
  assert !fp64.Less(n,p) && !fp64.GreaterOrEqual(n,p) && !fp64.Equal(n,n);
  assert fp64.Equal(z,p) && z.IsNegative && !p.IsNegative;
  assert fp64.Less(fp64.NegativeInfinity,z) && fp64.Less(p,fp64.PositiveInfinity);
}
";
    succeeds(edges, 1);
    rejects(
        &edges.replace("!fp64.Equal(n,n)", "fp64.Equal(n,n)"),
        "5,67",
    );
    rejects(&edges.replace("!p.IsNegative", "p.IsNegative"), "6,46");
    rejects(&edges.replace("Less(p,", "Greater(p,"), "7,59");
}

#[test]
fn a_negated_strict_comparison_needs_ordered_operands() {
    let comparison = "  assert !fp64.Less(x,y) ==> fp64.GreaterOrEqual(x,y);";
    succeeds(
        &format!(
            "method Ordered(x:fp64,y:fp64) requires !x.IsNaN && !y.IsNaN {{\n{comparison}\n}}"
        ),
        1,
    );
    rejects(
        &format!("method Unordered(x:fp64,y:fp64) {{\n{comparison}\n}}"),
        "2,48",
    );
}

#[test]
fn real_literal_casts_still_check_exact_representability() {
    let flags = [
        "--solver-option=O:smt.arith.solver=6",
        "--verification-time-limit=9",
    ];
    for target in ["fp32", "fp64"] {
        let cast = |operand| {
            format!("method Cast() returns (r: {target}) {{\n  r := ({operand} as {target});\n}}\n")
        };
        for operand in ["1", "1.0", "-0.5", "(0.25 + 0.25)"] {
            assert_eq!(
                verify(&cast(operand), &flags),
                (
                    ExitValue::Success,
                    "\nDafny program verifier finished with 1 verified, 0 errors\n".to_owned()
                ),
                "{operand} as {target}"
            );
        }
        for (operand, column) in [("0.1", 12), ("16777217.0", 19)] {
            if target == "fp64" && operand == "16777217.0" {
                succeeds(&cast(operand), 1);
                continue;
            }
            assert_eq!(
                verify(&cast(operand), &flags),
                (
                    ExitValue::VerificationError,
                    format!(
                        "<stdin>(2,{column}): Error: the real value must be exactly representable as {target} (if you want rounding, use the approximation operator ~)\n\nDafny program verifier finished with 0 verified, 1 error\n"
                    )
                ),
                "{operand} as {target}"
            );
        }
    }
}

#[test]
fn real_literal_casts_leave_contextual_negative_zero_unchanged() {
    // The exactness check uses a mathematical real. A literal typed directly
    // as an IEEE value must retain its sign bit.
    for target in ["fp32", "fp64"] {
        let source = format!(
            "method Zero() returns (r: {target}) {{
  r := ((-0.0) as {target});
  var contextual:{target} := -0.0;
  assert contextual.IsNegative;
}}
"
        );
        succeeds(&source, 1);
        rejects(
            &source.replace("assert contextual", "assert !contextual"),
            "4,2",
        );
    }
}

#[test]
fn real_zero_spellings_normalize_before_the_ieee_conversion_only() {
    for (target, zero) in [
        ("fp32", "0.00"),
        ("fp64", "00.000e0"),
        ("fp32", "0_0.00_0"),
        ("fp64", "0.00e-5100"),
    ] {
        let source = |guard| {
            format!(
                "method Example() {{
  var p := ((-{zero}) as {target});
  var n:{target} := -{zero};
  assert {guard};
}}
"
            )
        };
        succeeds(&source("n.IsNegative"), 1);
        rejects(&source("!n.IsNegative"), "4,2");
        // The pinned solver cannot prove the sign of the converted real.
        rejects(&source("!p.IsNegative"), "4,2");
    }
}

#[test]
fn incomplete_casts_do_not_emit_partial_assignments_as_witnesses() {
    // The cast is applied to a mathematical zero. A negative zero
    // reported by a partial model violates that assignment. Both signs
    // are unresolved by the pinned solver, even with model extraction.
    for test in ["!p.IsNegative", "p.IsNegative"] {
        let source =
            format!("method Zero() {{\n  var p := ((-0.0) as fp32);\n  assert {test};\n}}\n");
        assert_eq!(
            verify(&source, &["--extract-counterexample"]),
            (
                ExitValue::VerificationError,
                "<stdin>(3,2): Error: assertion could not be proved\n\nDafny program verifier finished with 0 verified, 1 error\n".to_owned()
            )
        );
    }
}

#[test]
fn labelled_casts_keep_the_false_sign_and_individual_conjuncts() {
    let path = std::env::temp_dir().join(format!("bayleaf-cast-{}.smt2", std::process::id()));
    let log = format!("--solver-log={}", path.display());
    let source = "method Mixed() {
  var half := (0.5 as fp32);
  var p := ((-0.0) as fp32);
  var n := -(0.0 as fp32);
  assert fp32.Equal(half, 0.5);
  assert fp32.Equal(p, n) && p.IsNegative && n.IsNegative;
}
";
    let expected = (
        ExitValue::VerificationError,
        "<stdin>(5,2): Error: assertion could not be proved
<stdin>(6,31): Error: assertion could not be proved
<stdin>(6,47): Error: assertion could not be proved

Dafny program verifier finished with 0 verified, 3 errors
"
        .to_owned(),
    );
    // The unlogged path can eliminate one duplicate well-formedness
    // obligation. It must retain the same assertion numbering.
    assert_eq!(verify(source, &[]), expected);
    assert_eq!(
        verify(source, &["--solver-option=O:smt.arith.solver=2", &log]),
        expected
    );
    let script = std::fs::read_to_string(&path).expect("solver log");
    std::fs::remove_file(path).expect("clean solver log");
    let (labelled, complete) = script.split_once("(reset)").expect("both queries");
    assert!(labelled.contains("(push 1)"));
    assert!(labelled.contains("(declare-fun ControlFlow (Int Int) Int)"));
    assert!(labelled.contains("(set-option :smt.arith.solver 2)"));
    assert!(complete.contains("(set-option :smt.arith.solver 6)"));
    for query in [labelled, complete] {
        assert!(query.contains("fp.isNegative"));
        assert!(query.contains("LitReal"));
    }
}

#[test]
fn native_solver_six_keeps_direct_ieee_casts() {
    let path =
        std::env::temp_dir().join(format!("bayleaf-native-cast-{}.smt2", std::process::id()));
    let mut opts = parse_cli_args(["verify", "--stdin", "--no-cache", "--show-snippets:false"])
        .expect("verify options");
    opts.solver_log = Some(path.clone());
    opts.solver_options.push("smt.arith.solver=6".into());
    for (guard, expected) in [
        ("z.IsNegative", ExitValue::Success),
        ("!z.IsNegative", ExitValue::VerificationError),
    ] {
        let source = format!(
            "method Convert() returns (r:fp64) {{\n  r := (0.5 as fp64);\n  var z:fp64 := -0.0;\n  assert {guard};\n}}\n"
        );
        let mut out = Vec::new();
        assert_eq!(run_with_options(&opts, Some(source), &mut out), expected);
        let script = std::fs::read_to_string(&path).expect("solver log");
        std::fs::remove_file(&path).expect("clean solver log");
        assert!(!script.contains("(declare-fun ControlFlow"));
        assert!(script.contains("(set-option :smt.arith.solver 6)"));
        assert!(script.contains("fp.to_real"));
    }
}

#[test]
fn exact_arithmetic_decides_rounding_after_an_inconclusive_order_check() {
    let source = "method Rounded() {
  var one:fp64 := 1.0;
  var big:fp64 := 9007199254740992.0;
  assert fp64.Less(one,big);
  assert fp64.Equal(fp64.Add(big,one),big);
}
";
    succeeds(source, 1);
    rejects(&source.replace("fp64.Equal", "fp64.Greater"), "5,2");
}

#[test]
fn literal_propagation_preserves_parallel_assignments_and_control_flow() {
    let source = "method Move(flip:bool) {
  var x:fp64 := -0.0;
  var y:fp64 := 1.0;
  x, y := y, x;
  assert !x.IsNegative && y.IsNegative;
  if flip { y := 0.0; }
  assert y.IsNegative == !flip;
}
";
    succeeds(source, 1);
    rejects(&source.replace("== !flip", "== flip"), "7,2");
}

#[test]
fn solver_log_keeps_the_complete_ieee_query_for_replay() {
    let path = std::env::temp_dir().join(format!("bayleaf-fp-order-{}.smt2", std::process::id()));
    let source = "method Lex(a:fp32,b:fp32,x:fp64,y:fp64) {
  assert fp32.Greater(a,b) ==> !fp32.LessOrEqual(a,b);
  assert fp64.Greater(x,y) ==> !fp64.LessOrEqual(x,y);
}
";
    let (status, out) = verify(source, &["--solver-log", &path.to_string_lossy()]);
    assert_eq!(status, ExitValue::Success, "{out}");
    let script = std::fs::read_to_string(&path).expect("solver log");
    std::fs::remove_file(path).expect("clean solver log");
    let (order, native) = script.split_once("(reset)").expect("both queries");
    assert!(order.contains("(push 1)"));
    for prefix in ["fp32", "fp64"] {
        assert!(order.contains(&format!("|{prefix} numeric rank|")));
        assert!(order.contains(&format!("(not (|{prefix} unordered| x))")));
        assert!(order.contains(&format!("(not (|{prefix} unordered| y))")));
    }
    assert!(native.contains("(fp.gt x y)"));
    assert!(native.contains("(not (fp.gt x y))"));
    assert!(!native.contains("numeric rank"));
}

#[test]
fn explicit_solver_six_keeps_the_order_proof_and_native_counterexamples() {
    let source = "function SpFpMaximum(x:fp64, y:fp64):fp64
  ensures !x.IsNaN && !y.IsNaN ==> fp64.GreaterOrEqual(SpFpMaximum(x,y),x) && fp64.GreaterOrEqual(SpFpMaximum(x,y),y)
{
  if x.IsNaN || fp64.Greater(x,y) || (fp64.Equal(x,y) && !x.IsNegative) then x else y }
";
    let flags = [
        "--unicode-char:false",
        "--allow-deprecation",
        "--solver-option=O:smt.arith.solver=6",
    ];
    let success = (
        ExitValue::Success,
        "\nDafny program verifier finished with 1 verified, 0 errors\n".to_owned(),
    );
    assert_eq!(verify(source, &flags), success);

    let path = std::env::temp_dir().join(format!("bayleaf-solver-six-{}.smt2", std::process::id()));
    let mut logged = flags.to_vec();
    let name = path.to_string_lossy();
    logged.extend(["--solver-log", name.as_ref()]);
    assert_eq!(verify(source, &logged), success);
    let script = std::fs::read_to_string(&path).expect("solver log");
    std::fs::remove_file(path).expect("clean solver log");
    let (order, ieee) = script.split_once("(reset)").expect("both queries");
    for query in [order, ieee] {
        assert!(query.contains("(set-option :smt.arith.solver 6)"));
        assert!(!query.contains("(set-option :smt.arith.solver 2)"));
    }
    assert!(order.contains("|fp64 numeric rank|"));
    assert!(ieee.contains("(fp.gt "));

    let reversed = source.replace("Greater(x,y)", "Less(x,y)");
    assert_eq!(
        verify(&reversed, &flags),
        (
            ExitValue::VerificationError,
            "<stdin>(4,74): Error: a postcondition could not be proved on this return path
<stdin>(2,97): Related location: this is the postcondition that could not be proved
<stdin>(4,81): Error: a postcondition could not be proved on this return path
<stdin>(2,54): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 0 verified, 2 errors
"
            .to_owned()
        )
    );
}

#[test]
fn independent_rounding_helpers_report_both_errors_with_solver_six() {
    let helpers = "function Scale(n: nat): (step: nat)
ensures step >= 1
decreases n
{ if n < 9007199254740992 then 1 else 2 * Scale(n / 2) }
function Nearest(n: nat, step: nat): nat
requires step > 0
{ var lower := n / step;
  var twice := 2 * (n % step);
  if twice > step || (twice == step && lower % 2 == 1)
  then (lower + 1) * step else lower * step }
";
    let flags = [
        "--unicode-char:false",
        "--allow-deprecation",
        "--solver-option=O:smt.arith.solver=6",
    ];
    assert_eq!(
        verify(helpers, &flags),
        (
            ExitValue::Success,
            "\nDafny program verifier finished with 2 verified, 0 errors\n".to_owned()
        )
    );
    let wrong = helpers
        .replace("then 1 else", "then 0 else")
        .replace("else lower * step", "else -1");
    assert_eq!(
        verify(&wrong, &flags),
        (
            ExitValue::VerificationError,
            "<stdin>(4,31): Error: a postcondition could not be proved on this return path
<stdin>(2,13): Related location: this is the postcondition that could not be proved
<stdin>(10,31): Error: value does not satisfy the subset constraints of 'nat'

Dafny program verifier finished with 0 verified, 2 errors
"
            .to_owned()
        )
    );
}

#[test]
fn a_selected_missing_solver_cannot_be_bypassed_by_an_order_proof() {
    let path = std::env::temp_dir().join(format!("bayleaf-missing-z3-{}", std::process::id()));
    let source = "method Steps(x:fp64,y:fp64,z:fp64) {
  assert fp64.Less(x,y) && fp64.LessOrEqual(y,z) ==> fp64.Less(x,z);
}
";
    let (status, out) = verify(source, &["--solver-path", &path.to_string_lossy()]);
    assert_eq!(status, ExitValue::VerificationError, "{out}");
    assert!(out.contains("Z3 executable not found"), "{out}");
    assert!(out.ends_with("0 verified, 1 error\n"), "{out}");
}

#[test]
fn mixed_float_postconditions_keep_both_proofs_and_diagnostics() {
    let source =
        "method Carry(m: map<fp64,bool>, x: fp64, y: fp64) returns (out: map<fp64,bool>, z: fp64)
  requires forall k: fp64 :: k in m ==> m[k]
  ensures forall k: fp64 :: k in out ==> out[k]
  ensures !x.IsNaN ==> fp64.GreaterOrEqual(z,x)
{
  out := m;
  z := x;
}
";
    let flags = [
        "--unicode-char:false",
        "--allow-deprecation",
        "--solver-option=O:smt.arith.solver=6",
    ];
    let ok = (
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n".to_owned(),
    );
    let path = std::env::temp_dir().join(format!("bayleaf-fp-mixed-{}.smt2", std::process::id()));
    let log = format!("--solver-log={}", path.display());
    let mut logged = flags.to_vec();
    logged.push(&log);
    assert_eq!(verify(source, &logged), ok);
    let smt = std::fs::read_to_string(&path).expect("solver log");
    std::fs::remove_file(path).expect("remove solver log");
    assert_eq!(
        smt.matches("; --- Impl$$_module.__default.Carry").count(),
        2
    );
    let other = source
        .replace("fp64", "fp32")
        .replace("Carry", "Transfer")
        .replace("k in out ==> out[k]", "!(k in out) || out[k]");
    assert_eq!(verify(&other, &flags), ok);
    for (mutation, related) in [
        (source.replace("out := m;", "out := m[y := false];"), "3,10"),
        (source.replace("z := x;", "z := y;"), "4,42"),
    ] {
        assert_eq!(
            verify(&mutation, &flags),
            (
                ExitValue::VerificationError,
                format!(
                    "<stdin>(5,0): Error: a postcondition could not be proved on this return path
<stdin>({related}): Related location: this is the postcondition that could not be proved

Dafny program verifier finished with 1 verified, 1 error
"
                )
            )
        );
    }
}
