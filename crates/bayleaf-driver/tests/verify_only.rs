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
fn member_warnings_follow_the_selected_type_system_and_proof() {
    for (legacy, count) in [(false, 1), (true, 2)] {
        let mut flags = vec!["verify", "--stdin", "--allow-warnings", "--no-cache"];
        if legacy {
            flags.extend([
                "--type-system-refresh:false",
                "--general-newtypes:false",
                "--general-traits=legacy",
            ]);
        }
        let source =
            "method {:only \"x\"} Chosen() { assert false; }\nmethod Other() { assert false; }";
        let (exit, out) = run(&flags, Some(source));
        assert_eq!(exit, ExitValue::VerificationError, "{out}");
        assert_eq!(
            out.matches("Warning: Members with @VerifyOnly").count(),
            count,
            "{out}"
        );
        assert_eq!(
            out.matches("Warning: @VerifyOnly on members").count(),
            count,
            "{out}"
        );
        assert!(out.ends_with("0 verified, 1 error\n"), "{out}");
        let fixed = source.replacen("assert false", "assert true", 1);
        let (exit, out) = run(&flags, Some(&fixed));
        assert_eq!(exit, ExitValue::Success, "{out}");
        assert!(out.ends_with("1 verified, 0 errors\n"), "{out}");
    }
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

fn verify_assert_only(src: &str) -> (ExitValue, String) {
    run(
        &[
            "verify",
            "--allow-warnings",
            "--no-cache",
            "--show-snippets:false",
            "--stdin",
        ],
        Some(src),
    )
}

#[test]
fn assertion_only_in_prefix_lemma_checks_the_selected_statement() {
    let src =
        include_str!("fixtures/options/warn/prefix-1.dfy").replace("old(1) == 1", "old(1) != 1");
    let (exit, out) = verify_assert_only(&src);
    assert_eq!(exit, ExitValue::Success, "{out}");
    assert!(
        out.ends_with("Dafny program verifier finished with 2 verified, 0 errors\n"),
        "{out}"
    );

    let selected = src.replace("assert {:only} true;", "assert {:only} false;");
    let (exit, out) = verify_assert_only(&selected);
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    assert!(
        out.contains("(11,22): Error: assertion could not be proved"),
        "{out}"
    );
    assert!(
        out.ends_with("Dafny program verifier finished with 1 verified, 1 error\n"),
        "{out}"
    );
}

#[test]
fn assertion_only_assumes_unselected_checks_and_preserves_siblings() {
    let (exit, out) = verify_assert_only(concat!(
        "method Focus(x: int) requires 2 / x == 1 ensures false {\n",
        "  assert x > 10;\n",
        "  assert {:only} x > 5;\n",
        "  var y := 1 / 0;\n",
        "}\n",
        "method Other(x: int) { assert x > 5; }\n",
    ));
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    assert!(
        out.contains("(6,23): Error: assertion could not be proved"),
        "{out}"
    );
    assert!(
        out.ends_with("Dafny program verifier finished with 1 verified, 1 error\n"),
        "{out}"
    );
}

#[test]
fn assertion_only_ranges_respect_nested_proofs_and_boundaries() {
    let (exit, out) = verify_assert_only(
        r#"method Ranges(x: int) ensures false {
  assert x >= 1;
  assert {:only "after"} x >= 2;
  assert x >= 3;
  assert {:only "before"} x >= 4;
  assert x >= 5;
}
method Nested(x: int) ensures false {
  assert {:only} x >= 5 by {
    assert x >= 1;
    assert {:only "after"} x >= 2;
    assert x >= 3;
  }
  assert x >= 6;
}
"#,
    );
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    for at in ["(3,2)", "(4,2)", "(5,2)", "(11,4)", "(12,4)"] {
        assert!(
            out.contains(&format!("{at}: Error: assertion could not be proved")),
            "{out}"
        );
    }
    assert!(
        out.ends_with("Dafny program verifier finished with 0 verified, 5 errors\n"),
        "{out}"
    );
}

#[test]
fn assertion_only_preserves_function_postconditions() {
    let (exit, out) = verify_assert_only(concat!(
        "function F(): int ensures false { assert {:only} true; 1 }\n",
        "function G(): int { assert {:only} true; assert false; 1 }\n",
        "const K: int := assert {:only} true; assert false; 1\n",
        "function H(): int { 2 } by method { assert {:only} true; return 1; }\n",
    ));
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    assert!(
        out.contains("(1,55): Error: a postcondition could not be proved on this return path"),
        "{out}"
    );
    assert!(
        out.ends_with("Dafny program verifier finished with 3 verified, 1 error\n"),
        "{out}"
    );
}

#[test]
fn assertion_only_uses_the_last_attribute_for_selection_and_warnings() {
    let (exit, out) = verify_assert_only(
        r#"method Duplicate(i: int) {
  assert i >= 1;
  assert {:only "before"} {:only "after"} i >= 2;
  assert i >= 3;
}
"#,
    );
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    assert_eq!(
        out,
        concat!(
            "<stdin>(3,28): Warning: Assertion with {:only} temporarily transforms other assertions into assumptions\n",
            "<stdin>(3,2): Error: assertion could not be proved\n",
            "<stdin>(4,2): Error: assertion could not be proved\n",
            "\nDafny program verifier finished with 0 verified, 2 errors\n",
        )
    );
}
