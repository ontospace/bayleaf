//! End-to-end regression tests for member-level `@VerifyOnly` / `{:only}` filtering, matching
//! pinned upstream Dafny nightly behavior.

#![allow(clippy::literal_string_with_formatting_args)]

use std::fs;
use std::path::PathBuf;

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn run(args: &[&str], stdin: Option<&str>) -> (ExitValue, String) {
    let opts = parse_cli_args(args).expect("parse args");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, stdin.map(str::to_owned), &mut out);
    (exit, String::from_utf8_lossy(&out).into_owned())
}

fn fixture(rel: &str) -> String {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(rel)
        .to_string_lossy()
        .into_owned()
}

#[test]
fn warn_loops_fixture_matches_oracle() {
    let path = fixture("options/warn/loops.dfy");
    let (exit, out) = run(&["verify", "--allow-warnings", "--no-cache", &path], None);
    assert_eq!(exit, ExitValue::Success, "out={out}");
    assert!(
        out.contains("Dafny program verifier finished with 0 verified, 0 errors"),
        "out={out}"
    );
}

#[test]
fn auditor_members_fixture_matches_oracle() {
    let path = fixture("options/auditor/members.dfy");
    let (exit, out) = run(&["verify", "--allow-warnings", "--no-cache", &path], None);
    assert_eq!(exit, ExitValue::Success, "out={out}");
    assert!(
        out.contains("Dafny program verifier finished with 4 verified, 0 errors"),
        "out={out}"
    );
}

#[test]
fn audit_still_reports_verify_only_attributes() {
    let path = fixture("options/auditor/members.dfy");
    let (exit, out) = run(&["audit", &path], None);
    assert_eq!(exit, ExitValue::Success, "out={out}");
    assert!(out.contains("AtOnly"), "out={out}");
    assert!(out.contains("@VerifyOnly"), "out={out}");
    assert!(out.contains("V5"), "out={out}");
}

#[test]
fn verify_only_is_scoped_per_file_with_include() {
    let dir = std::env::temp_dir().join(format!("bayleaf_verify_only_drv_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("mkdir");
    let b_path = dir.join("b.dfy");
    let a_path = dir.join("a.dfy");
    fs::write(&b_path, "method InB() { assert false; }\n").expect("write b");
    fs::write(
        &a_path,
        "include \"b.dfy\"\nmethod {:only} OnlyA() { assert true; }\nmethod OtherA() { assert false; }\n",
    )
    .expect("write a");
    let a_str = a_path.to_string_lossy().into_owned();

    let (exit, out) = run(
        &[
            "verify",
            "--allow-warnings",
            "--verify-included-files",
            "--no-cache",
            &a_str,
        ],
        None,
    );
    let _ = fs::remove_dir_all(&dir);

    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    assert!(
        out.contains("Dafny program verifier finished with 1 verified, 1 error"),
        "out={out}"
    );
    assert!(out.contains("b.dfy"), "out={out}");
}

#[test]
fn verify_only_interactions_with_verify_false_axiom_and_invalid_args() {
    let (exit, out) = run(
        &["verify", "--allow-warnings", "--no-cache", "--stdin"],
        Some(
            "method {:only} {:verify false} A() { assert false; }\nmethod B() { assert false; }\n",
        ),
    );
    assert_eq!(exit, ExitValue::Success, "out={out}");
    assert!(
        out.contains("Dafny program verifier finished with 0 verified, 0 errors"),
        "out={out}"
    );

    let (exit, out) = run(
        &["verify", "--allow-warnings", "--no-cache", "--stdin"],
        Some("method {:only \"x\"} A() { assert true; }\nmethod B() { assert false; }\n"),
    );
    assert_eq!(exit, ExitValue::Success, "out={out}");
    assert!(
        out.contains("Dafny program verifier finished with 1 verified, 0 errors"),
        "out={out}"
    );

    let (exit, out) = run(
        &["verify", "--allow-warnings", "--no-cache", "--stdin"],
        Some(concat!(
            "method {:only} OnlyM() { }\n",
            "function {:axiom} AxF(): int ensures false\n",
            "function {:verify false} VfF(): int ensures false { 1 }\n",
        )),
    );
    assert_eq!(exit, ExitValue::Success, "out={out}");
    assert!(
        out.contains("Dafny program verifier finished with 1 verified, 0 errors"),
        "out={out}"
    );

    let (exit, out) = run(
        &["verify", "--allow-warnings", "--no-cache", "--stdin"],
        Some(concat!(
            "method {:only} OnlyM() { }\n",
            "function PlainF(): int ensures false { 1 }\n",
        )),
    );
    assert_eq!(exit, ExitValue::VerificationError, "out={out}");
    assert!(
        out.contains("Dafny program verifier finished with 0 verified, 1 error"),
        "out={out}"
    );
}
