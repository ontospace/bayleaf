//! Calls of two-state functions and lemmas: the previous state and its label.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn verify(src: &str) -> (ExitValue, String) {
    let opts = parse_cli_args(["verify", "--no-cache", "--stdin"]).expect("parse verify args");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, Some(src.to_owned()), &mut out);
    (exit, String::from_utf8_lossy(&out).into_owned())
}

/// The source lines of the errors in `out`, in order.
fn error_lines(out: &str) -> Vec<usize> {
    let mut lines: Vec<usize> = out
        .lines()
        .filter(|l| l.contains(": Error"))
        .filter_map(|l| l.split_once('(')?.1.split_once(',')?.0.parse().ok())
        .collect();
    lines.sort_unstable();
    lines
}

/// Verifies `src` and compares the lines with errors with the lines marked `// error`.
fn check(src: &str) {
    let expected: Vec<usize> = src
        .lines()
        .enumerate()
        .filter(|(_, l)| l.contains("// error"))
        .map(|(i, _)| i + 1)
        .collect();
    let (exit, out) = verify(src);
    assert_eq!(error_lines(&out), expected, "out={out}");
    let want = if expected.is_empty() {
        ExitValue::Success
    } else {
        ExitValue::VerificationError
    };
    assert_eq!(exit, want, "out={out}");
}

#[test]
fn label_needs_a_two_state_callee() {
    let (exit, out) = verify(
        r"class Cell {
  function One(x: int): int { x }
  lemma Plain() {}
}
method M(c: Cell) {
  label L:
  assert c.One@L(11) == 11;
  c.Plain@L();
}
",
    );
    assert_eq!(exit, ExitValue::DafnyError, "out={out}");
    assert!(
        out.contains("(7,15): Error: an @-label can only be applied to a two-state function"),
        "out={out}"
    );
    assert!(
        out.contains("(8,10): Error: an @-label can only be applied to a two-state lemma"),
        "out={out}"
    );
}

#[test]
fn hidden_constant_without_a_value() {
    check(
        r"trait Obj extends object {
  const universe: set<int>
  ghost predicate P() reads this { universe == {} }
}
lemma L() ensures true { hide *; }
",
    );
}
