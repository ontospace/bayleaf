//! Boogie options are interpreted at the first selected verification task.
use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn verify(source: &str, flags: &[&str]) -> (ExitValue, String) {
    let mut args = vec!["verify", "--stdin", "--no-cache", "--show-snippets:false"];
    args.extend_from_slice(flags);
    let options = parse_cli_args(args).expect("options");
    let mut output = Vec::new();
    let code = run_with_options(&options, Some(source.to_owned()), &mut output);
    (code, String::from_utf8(output).expect("output"))
}

const METHOD: &str = "method Ready(x: int) { assert x + 1 > x; }";

fn arithmetic_query(
    source: &str,
    flags: &[&str],
    direct: bool,
) -> (ExitValue, String, Vec<String>) {
    static ID: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let mut args = vec!["verify", "--stdin", "--no-cache", "--show-snippets:false"];
    args.extend_from_slice(flags);
    let mut options = parse_cli_args(args).expect("options");
    if direct {
        // N-API and WebAssembly set this parameter on the options object.
        options.solver_options.push("smt.arith.solver=6".into());
    }
    let id = ID.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let path = std::env::temp_dir().join(format!(
        "bayleaf-arithmetic-{}-{id}.smt2",
        std::process::id()
    ));
    options.solver_log = Some(path.clone());
    let mut output = Vec::new();
    let code = run_with_options(&options, Some(source.to_owned()), &mut output);
    let script = std::fs::read_to_string(&path).expect("solver log");
    std::fs::remove_file(path).expect("clean solver log");
    let settings = script
        .lines()
        .filter_map(|line| line.strip_prefix("(set-option :smt.arith.solver "))
        .map(|value| value.trim_end_matches(')').to_owned())
        .collect();
    (code, String::from_utf8(output).expect("output"), settings)
}

#[test]
fn implementation_defaults_follow_prover_options_and_precede_native_overrides() {
    for (flags, direct, expected) in [
        (
            vec!["--solver-option=O:smt.arith.solver=6"],
            false,
            ["6", "2"],
        ),
        (
            vec!["--boogie=/proverOpt:O:smt.arith.solver=6"],
            false,
            ["6", "2"],
        ),
        (vec![], true, ["2", "6"]),
    ] {
        let (code, out, settings) = arithmetic_query(METHOD, &flags, direct);
        assert_eq!(code, ExitValue::Success, "{out}");
        assert_eq!(
            out,
            "\nDafny program verifier finished with 1 verified, 0 errors\n"
        );
        assert_eq!(settings, expected);
        let bad = METHOD.replace("> x", "== x");
        let (code, out, settings) = arithmetic_query(&bad, &flags, direct);
        assert_eq!(code, ExitValue::VerificationError, "{out}");
        assert_eq!(
            out,
            "<stdin>(1,23): Error: assertion could not be proved\n\nDafny program verifier finished with 0 verified, 1 error\n"
        );
        assert_eq!(settings, expected);
    }

    // Solver 2 is unsound on very wide integers. The safety selection must
    // replace both the prover setting and the implementation default.
    let wide = format!(
        "method Size(x: int) {{ assert x * {} != 0; }}",
        "9".repeat(330)
    );
    for flags in [
        vec![],
        vec!["--solver-option=O:smt.arith.solver=2"],
        vec!["--solver-option=O:smt.arith.solver=6"],
    ] {
        let (code, out, settings) = arithmetic_query(&wide, &flags, false);
        assert_eq!(code, ExitValue::VerificationError, "{out}");
        assert!(out.ends_with("0 verified, 1 error\n"), "{out}");
        assert_eq!(settings, vec!["6"; flags.len() + 1]);
    }
}

#[test]
fn modules_choose_solvers_after_global_options_and_before_embedding_overrides() {
    let source = r"module {:z3ArithmeticSolver 6} A {
  method Check(x: int) { assert x + 1 > x; }
  module Inner { method Check(x: int) { assert x + 4 > x; } }
}
module {:z3ArithmeticSolver 2} B { method Check(x: int) { assert x + 2 > x; } }
module C { method Check(x: int) { assert x + 3 > x; } }
method Top(x: int) { assert x + 5 > x; }";
    for (flags, direct, expected) in [
        (vec![], false, vec!["2", "6", "2", "2", "2", "2", "2"]),
        (
            vec!["--solver-option=O:smt.arith.solver=6"],
            false,
            vec!["6", "6", "6", "2", "6", "2", "6", "2", "6", "2"],
        ),
        (
            vec![],
            true,
            vec!["2", "6", "6", "2", "6", "2", "2", "6", "2", "6", "2", "6"],
        ),
    ] {
        let (code, out, settings) = arithmetic_query(source, &flags, direct);
        assert_eq!(code, ExitValue::Success, "{out}");
        assert_eq!(
            out,
            "\nDafny program verifier finished with 5 verified, 0 errors\n"
        );
        assert_eq!(settings, expected);
        let bad = source.replace("> x", "== x");
        let (code, out, settings) = arithmetic_query(&bad, &flags, direct);
        assert_eq!(code, ExitValue::VerificationError, "{out}");
        assert_eq!(settings, expected);
        assert_eq!(
            out,
            "\
<stdin>(7,21): Error: assertion could not be proved\n\
<stdin>(2,25): Error: assertion could not be proved\n\
<stdin>(3,40): Error: assertion could not be proved\n\
<stdin>(5,58): Error: assertion could not be proved\n\
<stdin>(6,34): Error: assertion could not be proved\n\n\
Dafny program verifier finished with 0 verified, 5 errors\n"
        );
    }
}

#[test]
fn solver_attribute_uses_the_last_literal_in_the_signed_integer_range() {
    for (arguments, expected) in [
        (&["2", "0x6"][..], "6"),
        (&["(6)"], "6"),
        (&["((0x6 as int))"], "6"),
        (&["6 as real"], "6"),
        (&["true"], "0"),
        (&["-1"], "0"),
        (&["2_147_483_648"], "2"),
        (&[""], "2"),
    ] {
        let attributes = arguments
            .iter()
            .map(|arg| format!("{{:z3ArithmeticSolver {arg}}}"))
            .collect::<Vec<_>>()
            .join(" ");
        let source = format!("module {attributes} M {{ {METHOD} }}");
        let (code, out, settings) = arithmetic_query(&source, &[], false);
        assert_eq!(code, ExitValue::Success, "{out}");
        assert_eq!(settings.last().expect("arithmetic solver"), expected);
    }
}

#[test]
fn module_solver_applies_to_contracts_witnesses_and_iterator_bodies() {
    let source = r"module {:z3ArithmeticSolver 6} Math {
  const Positive: nat := 1
  type NonNeg = i: int | 0 <= i witness 1
  newtype Count = i: int | 0 <= i witness 2
  function Add(n: nat): nat { n + 1 }
  lemma Next(n: nat) ensures Add(n) == n + 1 { }
  method Ratio(x: real) returns (r:real)
    requires x > 0.0
    ensures r == 1.0 / x
  { r := 1.0 / x; }
  iterator Values(n: int) yields (x: int) yield ensures x == n { yield n; }
}";
    for (program, expected) in [
        (source.to_owned(), ExitValue::Success),
        (
            source.replace("yield n;", "yield n+1;"),
            ExitValue::VerificationError,
        ),
    ] {
        let (code, out, settings) = arithmetic_query(&program, &[], false);
        assert_eq!(code, expected, "{out}");
        assert!(settings.len() >= 16);
        assert!(
            settings.chunks(2).all(|pair| pair == ["2", "6"]),
            "{settings:?}"
        );
    }
}

#[test]
fn module_solver_cannot_reenable_unsafe_wide_arithmetic() {
    let wide = format!(
        "module {{:z3ArithmeticSolver 2}} M {{ method Size(x: int) {{ assert x * {} != 0; }} }}",
        "9".repeat(330)
    );
    let (code, out, settings) = arithmetic_query(&wide, &[], false);
    assert_eq!(code, ExitValue::VerificationError, "{out}");
    assert!(out.ends_with("0 verified, 1 error\n"), "{out}");
    assert_eq!(settings, ["6", "6"]);
}

#[test]
fn smt_module_names_require_a_prover_option_prefix() {
    let flags = ["--solver-option=smt.arith.solver=6"];
    for option in ["arith.solver=6", "smt.arith.solver=6"] {
        let arg = format!("--solver-option={option}");
        assert_eq!(
            verify(METHOD, &[&arg]),
            (
                ExitValue::VerificationError,
                format!(
                    "<stdin>(1,7): Error: Unrecognised prover option: {option}\n\nDafny program verifier finished with 0 verified, 0 errors\n"
                )
            )
        );
    }
    assert_eq!(
        verify("method Empty() {}", &flags),
        (
            ExitValue::Success,
            "\nDafny program verifier finished with 0 verified, 0 errors\n".to_owned()
        )
    );
    let valid = ["--solver-option=O:smt.arith.solver=6"];
    assert_eq!(
        verify(METHOD, &valid),
        (
            ExitValue::Success,
            "\nDafny program verifier finished with 1 verified, 0 errors\n".to_owned()
        )
    );
    assert_eq!(verify(&METHOD.replace("> x", "== x"), &valid), (ExitValue::VerificationError, "<stdin>(1,23): Error: assertion could not be proved\n\nDafny program verifier finished with 0 verified, 1 error\n".to_owned()));
}

#[test]
fn prover_namespace_keeps_settings_separate_from_solver_parameters() {
    for key in [
        "SOLVER=z3",
        "USE_WEIGHTS=true",
        "TIME_LIMIT=30",
        "VERBOSITY=0",
        "LOGIC=ALL",
        "C:-smt2",
        "BATCH_MODE=false",
        "MEMORY_LIMIT=0",
        "FORCE_LOG_STATUS=false",
        "APPEND_LOG_FILE=false",
    ] {
        let flag = format!("--solver-option={key}");
        assert_eq!(
            verify(METHOD, &[&flag]),
            (
                ExitValue::Success,
                "\nDafny program verifier finished with 1 verified, 0 errors\n".to_owned()
            ),
            "{key}"
        );
    }
    assert_eq!(verify(METHOD, &["--solver-option=SOLVER=no"]), (ExitValue::VerificationError, "<stdin>(1,7): Error: Invalid SOLVER value; must be 'Z3' or 'CVC5' or 'Yices2' or 'noop'\n\nDafny program verifier finished with 0 verified, 0 errors\n".to_owned()));
}

#[test]
fn smt_module_alias_cannot_bypass_the_native_parser_or_a_sibling_setting() {
    let alias = "--solver-option=O:arith.solver=6";
    let canonical = "--solver-option=O:smt.arith.solver=6";
    let expected = |startup, task| {
        (
            ExitValue::VerificationError,
            format!(
                "Prover error: line {startup} column 26: invalid parameter, unknown module 'arith'

Prover error: line {task} column 26: invalid parameter, unknown module 'arith'

<stdin>(1,7): Error: Prover died with no further output, perhaps it ran out of memory or was killed.

Dafny program verifier finished with 0 verified, 0 errors
"
            ),
        )
    };
    assert_eq!(verify(METHOD, &[alias]), expected(9, 105));
    assert_eq!(
        verify("method Long(xs:seq<int>) { assert |xs| > 1; }", &[alias]),
        expected(9, 164)
    );
    let (exit, message) = expected(9, 124);
    assert_eq!(
        verify("function Id(x:int):(r:int) ensures r == x { x }", &[alias]),
        (exit, message.replace("(1,7)", "(1,9)"))
    );
    assert_eq!(verify(METHOD, &[canonical, alias]), expected(10, 107));
    assert_eq!(verify(METHOD, &[alias, canonical]), expected(9, 106));
    assert_eq!(
        verify("method Diff(x:int,y:int) { assert x != y; }", &[alias]),
        expected(9, 106)
    );
    assert_eq!(
        verify("method None() { assert false; }", &[alias]),
        expected(9, 111)
    );
    assert_eq!(
        verify("method Empty() {}", &[alias]),
        (
            ExitValue::Success,
            "\nDafny program verifier finished with 0 verified, 0 errors\n".to_owned()
        )
    );
}
