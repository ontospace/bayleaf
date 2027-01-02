//! Closed recursive arithmetic through the real, uncached driver.

use std::sync::atomic::{AtomicUsize, Ordering};

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn verify(source: &str, flags: &[&str]) -> (ExitValue, String, String) {
    static RUN: AtomicUsize = AtomicUsize::new(0);
    let mut args = vec![
        "verify",
        "--stdin",
        "--no-cache",
        "--show-snippets:false",
        "--allow-warnings",
    ];
    args.extend_from_slice(flags);
    let mut opts = parse_cli_args(args).expect("verify options");
    let path = std::env::temp_dir().join(format!(
        "bayleaf-unfold-{}-{}.bpl",
        std::process::id(),
        RUN.fetch_add(1, Ordering::Relaxed)
    ));
    opts.bprint = Some(path.clone());
    let mut output = Vec::new();
    let status = run_with_options(&opts, Some(source.to_owned()), &mut output);
    let program = std::fs::read_to_string(&path).expect("lowered program");
    std::fs::remove_file(path).expect("clean Boogie output");
    (
        status,
        String::from_utf8(output).expect("diagnostics"),
        program,
    )
}

const LEVELS: &str = "function Levels(n: nat): nat
  decreases n
{ if n < 2 then 1 else 1 + Levels(n / 2) }
function Ratio(x: int, d: int): int
  requires d != 0
{ var q := x / d;
  var r := x % d;
  var step := Levels(if q < 0 then -q else q);
  (if q < 0 then -step else step) + r }
";

#[test]
fn signed_division_retains_the_operator_and_domain_checks() {
    let n = format!("1{}", "0".repeat(127));
    let below = "9".repeat(127);
    // Both quotient magnitudes have 421 binary digits. Euclidean remainders
    // are 2 for -n / 3 and 1 for n / -3. Reverse a sign, then change one unit.
    let source = format!(
        "{LEVELS}method BelowZero() {{ assert Ratio(-{n}, 3) == -419; }}
method NegativeDivisor() {{ assert Ratio({n}, -3) == -420; }}
method WrongSign() {{ assert Ratio(-{n}, 3) == 419; }}
method WrongAnswer() {{ assert Ratio({n}, -3) == -421; }}
method BelowGuard() {{ assert Ratio({below}, -3) == 421; }}
method Domain() {{ var z := Ratio({n}, 0); }}
"
    );
    let (code, out, bpl) = verify(&source, &[]);
    assert_eq!(code, ExitValue::VerificationError, "{out}");
    assert_eq!(
        out,
        "<stdin>(12,21): Error: assertion could not be proved
<stdin>(13,23): Error: assertion could not be proved
<stdin>(14,22): Error: assertion could not be proved
<stdin>(15,32): Error: function precondition could not be proved
<stdin>(5,13): Related location: this proposition could not be proved

Dafny program verifier finished with 4 verified, 4 errors
"
    );
    assert!(bpl.contains(".Ratio#pre(LitInt("));
    assert!(bpl.contains(&format!(".Ratio(LitInt({below}), LitInt(-(3)))")));
    assert!(bpl.contains("(-(419) == LitInt(419))"));
    let renamed = source
        .replace("Levels", "Width")
        .replace("Ratio", "Check")
        .replace(
            "if q < 0 then -step else step",
            "if q >= 0 then step else -step",
        );
    let (_, renamed_out, _) = verify(&renamed, &[]);
    assert_eq!(renamed_out, out);
}

#[test]
fn domain_visibility_fuel_and_termination_limit_the_reduction() {
    let n = format!("1{}", "0".repeat(127));
    let wrong = format!("{LEVELS}method WrongAnswer() {{ assert Ratio({n}, -3) == -421; }}\n");
    let hidden = wrong.replace("function Levels", "opaque function Levels");
    let heap = wrong
        .replace("  decreases n", "  reads *\n  decreases n")
        .replace("  requires d", "  reads *\n  requires d");
    for (source, flags, summary) in [
        (hidden, &[][..], "2 verified, 1 error"),
        (heap, &[], "2 verified, 1 error"),
        (
            wrong.replace("function Levels", "function {:fuel 0,0} Levels"),
            &[],
            "2 verified, 1 error",
        ),
        (
            wrong.replace(
                "method WrongAnswer",
                "method {:fuel Levels,0,0} WrongAnswer",
            ),
            &[],
            "2 verified, 1 error",
        ),
        (
            wrong.replace("assert Ratio", "assert {:fuel Levels,0,0} Ratio"),
            &[],
            "2 verified, 1 error",
        ),
        (
            wrong.replace("{ assert", "{ hide Levels; assert"),
            &[],
            "2 verified, 1 error",
        ),
        (wrong.replace("n / 2", "n - 1"), &[], "2 verified, 1 error"),
        (
            wrong.replace("  decreases n", "  requires n != 2\n  decreases n"),
            &[],
            "0 verified, 3 errors",
        ),
        (
            wrong.replace("decreases n", "decreases 0"),
            &[],
            "1 verified, 2 errors",
        ),
        (
            wrong,
            &["--disable-nonlinear-arithmetic"],
            "2 verified, 1 error",
        ),
    ] {
        let (code, out, bpl) = verify(&source, flags);
        assert_eq!(code, ExitValue::VerificationError, "{source}\n{out}");
        assert!(out.ends_with(&format!("{summary}\n")), "{source}\n{out}");
        assert!(out.contains("assertion could not be proved"), "{out}");
        assert!(
            bpl.lines()
                .any(|line| line.contains("assertion could not be proved")
                    && line.contains(".Ratio(")
                    && line.contains(&format!("LitInt({n})"))),
            "{source}"
        );
    }
}

// Independent test oracle. The fixture represents k * 2^-1074 by k, ±∞ by
// ±2^2098, NaN by 2^2098+1, and both zeros by 0. Use native binary64 for
// the operations. Convert its bits to the fixture's decimal integers.
fn units(x: f64) -> String {
    let bits = x.to_bits();
    let e = (bits >> 52) & 2047;
    let m = bits & ((1 << 52) - 1);
    let (significand, shift) = match e {
        0 => (m, 0),
        2047 => (1, 2098),
        _ => (m + (1 << 52), e - 1),
    };
    let mut digits: Vec<_> = significand
        .to_string()
        .bytes()
        .rev()
        .map(|b| b - b'0')
        .collect();
    for _ in 0..shift {
        let mut carry = 0;
        for digit in &mut digits {
            let twice = 2 * *digit + carry;
            *digit = twice % 10;
            carry = twice / 10;
        }
        if carry != 0 {
            digits.push(carry);
        }
    }
    if x.is_nan() {
        // 2^2098 is even.
        digits[0] += 1;
    }
    let mut s = String::new();
    if x < 0.0 {
        s.push('-');
    }
    s.extend(digits.into_iter().rev().map(|d| char::from(d + b'0')));
    s
}

#[test]
fn binary64_integer_model_proves_all_correct_values_and_rejects_all_mutants() {
    use std::fmt::Write;
    let fixture = include_str!("fixtures/wide_arithmetic.dfy");
    let (definitions, _) = fixture
        .split_once("method Check0")
        .expect("helper definitions");
    let mut correct = definitions.to_owned();
    let subnormal = f64::from_bits(1);
    let half_ulp = f64::EPSILON / 2.0;
    let pairs = [
        (0.0, 0.0),
        (1.0, 2.0),
        (-3.5, 2.0),
        (subnormal, subnormal),
        (subnormal, 2.0),
        (1.0, half_ulp),
        (1.0, 3.0 * half_ulp),
        (9_007_199_254_740_991.0, 2.0),
        (f64::INFINITY, 0.0),
        (f64::INFINITY, f64::NEG_INFINITY),
        (f64::NAN, 4.0),
        (f64::MAX, f64::MAX),
        (f64::MAX, 2.0),
        (0.1, 0.2),
    ];
    let mut rows = fixture.lines().skip(definitions.lines().count());
    for (i, (x, y)) in pairs.into_iter().enumerate() {
        let a = units(x);
        let b = units(y);
        for (op, value) in [
            ("Add", x + y),
            ("Multiply", x * y),
            ("Remainder", x % y),
            ("Divide", x / y),
        ] {
            if op == "Divide" && y == 0.0 {
                continue;
            }
            let start = format!("method Check{i}{op}(){{ assert SpNumber{op}({a}, {b})== ");
            let mutant = rows
                .next()
                .expect("mutated assertion")
                .strip_prefix(&start)
                .expect("same call");
            let expected = units(value);
            assert_ne!(mutant, format!("{expected}; }}"));
            writeln!(&mut correct, "{start}{expected}; }}").expect("generated positive");
        }
    }
    assert_eq!(rows.collect::<Vec<_>>(), ["}"]);
    correct.push_str("}\n");
    let (status, out, _) = verify(&correct, &[]);
    assert_eq!(status, ExitValue::Success, "{out}");
    assert_eq!(
        out,
        "\nDafny program verifier finished with 66 verified, 0 errors\n"
    );

    let (status, out, _) = verify(fixture, &[]);
    assert_eq!(status, ExitValue::VerificationError, "{out}");
    assert!(out.ends_with("12 verified, 54 errors\n"), "{out}");
    for line in 72..=125 {
        assert!(out.contains(&format!("<stdin>({line},")), "{line}: {out}");
    }
    assert_eq!(out.matches("assertion could not be proved").count(), 54);
}
