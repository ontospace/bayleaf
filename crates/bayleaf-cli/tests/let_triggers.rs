//! The solver expands let-bound names in a trigger. Keep legal siblings
//! and check both the solver input and the resulting verifier diagnostics.

use std::fs;
use std::path::Path;
use std::process::Command;

fn verify(name: &str, code: i32, conditional: bool) {
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/let-triggers")
        .join(format!("{name}.dfy"));
    let log = std::env::temp_dir().join(format!("bayleaf-{name}-{}.smt2", std::process::id()));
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
    assert!(smt.contains("(let (("));
    assert_eq!(smt.contains("(ite "), conditional);
    assert!(smt.contains("(|_module.__default.P| "));
    assert!(smt.contains(":pattern ((|_module.__default.Q| "));
    assert_eq!(
        smt.contains(":pattern ((|_module.__default.P| "),
        !conditional
    );
}

#[test]
fn conditional_behind_nested_lets_is_excluded_only_from_the_trigger() {
    verify("let-trigger", 0, true);
    verify("let-fail", 4, true);
    verify("let-control", 0, false);
}
