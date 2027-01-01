//! Compare the public verifier with the pinned Dafny transcript. Inspect
//! the actual Z3 queries as well, including checks on both sides of a loop.

use std::fs;
use std::path::Path;
use std::process::Command;

fn verify(name: &str, code: i32) -> String {
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/quantified-loops")
        .join(format!("{name}.dfy"));
    let log = std::env::temp_dir().join(format!(
        "bayleaf-quantified-{name}-{}.smt2",
        std::process::id()
    ));
    let run = Command::new(env!("CARGO_BIN_EXE_bayleaf"))
        .args([
            "verify",
            "--no-cache",
            "--allow-warnings",
            "--use-basename-for-filename",
        ])
        .arg(format!("--solver-log={}", log.display()))
        .arg(&source)
        .output()
        .expect("verify input");
    let smt = fs::read_to_string(&log).expect("solver input");
    fs::remove_file(log).expect("remove trace");
    let expected = fs::read(source.with_extension("expect")).expect("pinned verification log");
    assert_eq!(run.status.code(), Some(code), "{name}");
    assert_eq!(String::from_utf8_lossy(&run.stderr), "", "{name}");
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&expected),
        "{name}"
    );
    smt
}

#[test]
fn optional_entries_must_be_checked_on_the_path_to_the_destructor() {
    for (name, code) in [("hole", 4), ("changed", 4), ("skip", 0)] {
        let smt = verify(name, code);
        assert!(smt.contains("#split"));
        assert!(smt.contains("is#_module.Row.Entry"));
        assert!(smt.contains("Seq#Index"));
    }
}

#[test]
fn quantified_loop_checks_survive_exit_and_back_edge_splitting() {
    for (name, code) in [("append-ok", 0), ("append-bad", 4), ("qweak", 4)] {
        let smt = verify(name, code);
        assert!(smt.contains("#split"));
        assert!(smt.contains("Seq#Length"));
    }
}

#[test]
fn different_failure_indices_and_branch_guards_preserve_all_diagnostics() {
    // The left branch fails at index 0 and the right one at index 1.
    for (name, code) in [
        ("witness-safe", 0),
        ("witness-right", 4),
        ("witness-both", 4),
    ] {
        let smt = verify(name, code);
        assert!(smt.contains("(exists ((bayleaf_goal_index Int))"));
        assert!(smt.matches("(and bayleaf_fail_").count() >= 2);
        assert!(smt.matches("(not (forall ").count() >= 2);
    }
}
