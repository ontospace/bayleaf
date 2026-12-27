//! WP-40: the logs of `--log-format` and the report of `measure-complexity`.
//!
//! All expected results come from Dafny 4.11.0. Times, resource counts and identifiers differ from
//! one run to the next, so the tests do not compare them.

mod audit_support;

use std::path::PathBuf;

use audit_support::cli;
use bayleaf_core::ExitValue;

const PROGRAM: &str = r"module A.B { class K { method f() { assert true; } constructor () { assert 1 < 2; } method h(a: int) { assert a == a; assert a == 1; } } }
method z() { assert 1 == 1; }
";

struct TempDir(PathBuf);

impl std::ops::Deref for TempDir {
    type Target = std::path::Path;

    fn deref(&self) -> &std::path::Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

struct TempFile(PathBuf);

impl std::ops::Deref for TempFile {
    type Target = std::path::Path;

    fn deref(&self) -> &std::path::Path {
        &self.0
    }
}

impl Drop for TempFile {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// Writes `source` to a new folder and runs `command` on it.
fn run(name: &str, source: &str, command: &str, args: &[&str]) -> (TempDir, ExitValue, String) {
    let dir =
        TempDir(std::env::temp_dir().join(format!("bayleaf_wp40_{name}_{}", std::process::id())));
    std::fs::create_dir_all(&dir.0).expect("create folder");
    let file = dir.join("t.dfy");
    std::fs::write(&file, source).expect("write source");
    let file = file.to_string_lossy();
    let fixed = [
        command,
        &file,
        "--no-cache",
        "--show-snippets=false",
        "--use-basename-for-filename",
    ];
    let (exit, out) = cli(&[&fixed, args].concat(), None);
    (dir, exit, out)
}

/// BUG-D-029: the header, the columns and the names of the CSV log, and the line with its name.
#[test]
fn bug_d_029_csv_log() {
    let log =
        TempFile(std::env::temp_dir().join(format!("bayleaf_wp40_{}.csv", std::process::id())));
    let format = format!("csv;LogFileName={}", log.display());
    let args = ["--isolate-assertions", "--log-format", &format];
    let (_dir, exit, out) = run("csv", PROGRAM, "verify", &args);
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    assert!(
        out.ends_with(&format!(" 1 error\nResults File: {}\n", log.display())),
        "{out}"
    );
    let text = std::fs::read_to_string(&*log).expect("read log");
    let (header, rows) = text.split_once('\n').expect("a header");
    assert_eq!(
        header,
        "TestResult.DisplayName,TestResult.Outcome,TestResult.Duration,TestResult.ResourceCount,RandomSeed"
    );
    let columns: Vec<Vec<&str>> = rows.lines().map(|row| row.split(',').collect()).collect();
    assert!(
        columns.iter().all(|row| row.len() == 5 && row[4] == "0"),
        "{rows}"
    );
    assert!(
        columns.is_sorted_by(|a, b| a[2] >= b[2]),
        "the longest time comes first: {rows}"
    );
    let mut names: Vec<_> = columns.iter().map(|row| (row[0], row[1])).collect();
    names.sort_unstable();
    assert_eq!(
        names,
        [
            ("A.B.K._ctor (correctness)", "Passed"),
            ("A.B.K.f (correctness)", "Passed"),
            ("A.B.K.h (correctness) (assertion batch 1)", "Passed"),
            ("A.B.K.h (correctness) (assertion batch 2)", "Failed"),
            ("z (correctness)", "Passed"),
        ]
    );
}

/// BUG-D-030: the TRX log has the definition and the entry of each test, and the error of a test.
#[test]
fn bug_d_030_trx_log() {
    // A relative name is in the folder `TestResults`.
    let log =
        TempFile(std::env::temp_dir().join(format!("bayleaf_wp40_{}.trx", std::process::id())));
    let format = format!("trx;LogFileName={}", log.display());
    let (dir, _, out) = run("trx", PROGRAM, "verify", &["--log-format", &format]);
    assert!(
        out.ends_with(&format!("\nResults File: {}\n", log.display())),
        "{out}"
    );
    let (_dir2, _, out) = run("trx", PROGRAM, "verify", &["--log-format", &format]);
    let lines = format!(
        "\nWARNING: Overwriting results file: {0}\nResults File: {0}\n",
        log.display()
    );
    assert!(out.ends_with(&lines), "{out}");
    let text = std::fs::read_to_string(&*log).expect("read log");
    let source = dir.join("t.dfy");
    let source = source.display();
    for (part, count) in [
        ("<UnitTestResult ", 4),
        ("<UnitTest ", 4),
        ("<TestEntry ", 4),
        ("<Message>Invalid</Message>", 1),
        (" testId=\"", 8),
        (&format!("codeBase=\"{source}\""), 4),
        ("className=\"A.B.K\" name=\"h (correctness)\"", 1),
        ("className=\"t\" name=\"z (correctness)\"", 1),
        (
            "<Counters total=\"4\" executed=\"4\" passed=\"3\" failed=\"1\" ",
            1,
        ),
    ] {
        assert_eq!(text.matches(part).count(), count, "{part}\n{text}");
    }
}

/// A `text` log without a file name goes to the output, before the message about warnings.
#[test]
fn text_log_goes_to_the_output() {
    let source = "method A(a: int) { assert a == a; assume a == 3; }\n";
    let (_dir, exit, out) = run("text", source, "verify", &["--log-format", "text"]);
    assert_eq!(exit, ExitValue::DafnyError, "{out}");
    let start = "Dafny program verifier finished with 1 verified, 0 errors\n\nResults for A (correctness)\n  Overall outcome: Correct\n  Overall time: ";
    assert!(out.contains(start), "{out}");
    let end = "\nCompilation failed because warnings were found and --allow-warnings is false\n";
    assert!(out.ends_with(end), "{out}");
}

/// Dafny verifies the program also when the value of `--log-format` is wrong.
#[test]
fn wrong_log_formats() {
    let summary = "\nDafny program verifier finished with 1 verified, 0 errors\n";
    let correct = "method A() ensures true { assert 1 == 1; }\n";
    for (format, message) in [
        ("foo", "unsupported verification logger config: foo"),
        ("CSV", "unsupported verification logger config: CSV"),
        (
            "text;x",
            "unknown parameter to `/verificationLogger:csv`: x",
        ),
    ] {
        let (_dir, exit, out) = run("wrong", correct, "verify", &["--log-format", format]);
        assert_eq!(out, format!("CLI: Error: {message}\n{summary}"));
        assert_eq!(exit, ExitValue::VerificationError);
    }
    let wrong = "method A() { assert x; }\n";
    let (_dir, exit, out) = run("wrong_id", wrong, "verify", &["--log-format", "foo"]);
    let end = "\n1 resolution/type errors detected in t.dfy\nCLI: Error: unsupported verification logger config: foo\n";
    assert!(out.ends_with(end), "{out}");
    assert_eq!(exit, ExitValue::VerificationError);
}

/// The text with `N` in place of each resource count.
fn without_counts(out: &str) -> String {
    let lines = out.lines().map(|line| {
        let is_count = |text: &str| !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit());
        match line.rsplit_once(' ') {
            Some((start, count)) if is_count(count) && !line.starts_with("Starting") => {
                format!("{start} N\n")
            }
            _ => format!("{line}\n"),
        }
    });
    lines.collect()
}

/// BUG-D-014: the report of `measure-complexity`, with the seeds of Dafny.
#[test]
fn bug_d_014_measure_complexity() {
    let source = "method D(a: int) { assert a == a; }\n";
    let args = ["--mutations", "2", "--worst-amount", "3"];
    let isolated = [&args[..], &["--isolate-assertions"]].concat();
    for (args, position) in [(&args[..], "1,7"), (&isolated, "1,19")] {
        let (_dir, exit, out) = run("complexity", source, "measure-complexity", args);
        assert_eq!(exit, ExitValue::Success, "{out}");
        let report = without_counts(&out);
        let (start, worst) = report.split_once("resources:\n").expect("a list");
        assert_eq!(
            start,
            "Starting verification of mutation 1/2 with seed 0\nStarting verification of mutation 2/2 with seed 1559595546\nThe total consumed resources are N\nThe most demanding 3 verification tasks consumed these "
        );
        assert_eq!(worst, format!("t.dfy({position}): N\n").repeat(2));
    }
}
