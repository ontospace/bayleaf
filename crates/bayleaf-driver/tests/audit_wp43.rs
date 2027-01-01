//! Findings of the bug audit in options that had no effect (package WP-43).
//!
//! Each file `fixtures/options/*.expect` has the arguments and the output without snippets.
//! The fixtures started on Dafny 4.11.0. The `assume` warning follows the pinned nightly.
#![allow(clippy::unwrap_used)]

use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;

use bayleaf_core::parse_cli_args;
use bayleaf_driver::run_with_options;

fn is_snippet(line: &str) -> bool {
    let rest = line
        .trim_start()
        .trim_start_matches(|c: char| c.is_ascii_digit());
    line.is_empty() || rest.trim_start().starts_with('|')
}

/// Compares all fixtures whose name starts with `prefix`.
fn check(prefix: &str) {
    let folder = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/options");
    let mut count = 0;
    for entry in fs::read_dir(&folder).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        if !name.starts_with(prefix) || path.extension().is_none_or(|ext| ext != "expect") {
            continue;
        }
        count += 1;
        let text = fs::read_to_string(&path).unwrap();
        let (command, expected) = text.split_once('\n').unwrap();
        let mut args: Vec<String> = command
            .split(' ')
            .map(|arg| match folder.join(arg) {
                file if file.exists() => file.to_string_lossy().into_owned(),
                _ => arg.to_owned(),
            })
            .chain(["--use-basename-for-filename".to_owned()])
            .collect();
        if !args.iter().any(|a| a.contains("type-system-refresh")) {
            args.push("--type-system-refresh=false".to_owned());
        }
        if !args.iter().any(|a| a.contains("general-newtypes")) {
            args.push("--general-newtypes=false".to_owned());
        }
        if !args.iter().any(|a| a.contains("general-traits")) {
            args.push("--general-traits=legacy".to_owned());
        }
        let opts = parse_cli_args(&args).unwrap();
        let mut out = Vec::new();
        let exit = run_with_options(&opts, None, &mut out);
        let mut actual = String::new();
        let out = String::from_utf8(out).unwrap();
        for line in out.lines().filter(|line| !is_snippet(line)) {
            writeln!(actual, "{line}").unwrap();
        }
        writeln!(actual, "[exit {}]", exit.code()).unwrap();
        assert_eq!(actual, expected, "{name}: {command}");
    }
    assert!(count > 0, "no fixture for {prefix}");
}

#[test]
fn ext_1_warn_shadowing() {
    check("shadow");
}

#[test]
fn ext_23_resolver_warnings() {
    check("warnings");
}

#[test]
fn ext_23_failure_methods() {
    check("failure");
}

#[test]
fn ext_23_unusual_indentation() {
    check("indentation");
}

#[test]
fn order_of_included_files() {
    check("include-order");
}

#[test]
fn ext_23_redundant_branches() {
    check("branches");
}

#[test]
fn ext_1_warn_missing_constructor_parentheses() {
    check("parens");
}

#[test]
fn enforce_determinism() {
    check("determinism");
}

#[test]
fn expect_after_the_elephant_operator() {
    check("elephant");
}

#[test]
fn ext_2_project_options() {
    check("project");
}

#[test]
fn bug_d_039_format_reads_folders_and_gives_the_report_of_dafny() {
    check("format");
}

#[test]
fn bug_d_004_005_audit() {
    check("audit");
}

struct TempDir(std::path::PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn bug_d_005_audit_report_files() {
    let guard = TempDir(std::env::temp_dir().join(format!("bayleaf_wp41_{}", std::process::id())));
    let folder = &guard.0;
    fs::create_dir_all(folder).unwrap();
    let source = folder.join("a.dfy");
    fs::write(&source, "lemma {:axiom} L()\n").unwrap();
    let source = source.to_string_lossy().into_owned();
    let audit = |report: &str, extra: &[&str]| {
        let report = folder.join(report);
        let file = report.to_string_lossy().into_owned();
        let args = ["audit", &source, "--report-file", &file];
        let opts = parse_cli_args(args.iter().chain(extra)).unwrap();
        let mut out = Vec::new();
        let code = run_with_options(&opts, None, &mut out).code();
        let out = String::from_utf8(out).unwrap().replace(&file, "FILE");
        (code, out, fs::read_to_string(&report).ok())
    };
    let row = "| L | False | True | False | Declaration has explicit `{:axiom}` attribute. | Provide a proof or test. |\n";
    let summary = "Dafny auditor completed with 1 findings\n\nDafny program verifier did not attempt verification\n";
    let failure = "Returning exit code DAFNY_ERROR because errors were found\n";

    let (code, out, report) = audit("r.md", &[]);
    assert_eq!((code, out.as_str()), (0, summary));
    assert!(report.unwrap().ends_with(row));
    assert_eq!(audit("r.md", &["--compare-report"]).0, 0);

    fs::write(folder.join("old.md"), "old").unwrap();
    let (code, out, report) = audit("old.md", &["--compare-report"]);
    let error = "(0,-1): Error: Given report file (FILE) does not match text generated (and saved in FILE.expect).\n";
    assert_eq!((code, out), (2, format!("{error}{summary}{failure}")));
    assert_eq!(report.as_deref(), Some("old"));
    let expected = fs::read_to_string(folder.join("old.md.expect")).unwrap();
    assert!(expected.ends_with(row));

    let (code, out, _) = audit("no.txt", &["--compare-report"]);
    let error = "(0,-1): Error: I/O exception trying to read FILE (Could not find file 'FILE'.).\n";
    assert_eq!((code, out), (2, format!("{error}{summary}{failure}")));

    let (code, _, report) = audit("r.unknown", &[]);
    assert_eq!((code, report), (2, None));
}

/// The file names are those that Dafny 4.11.0 writes.
#[test]
fn bug_d_008_translate_writes_the_file_names_of_dafny() {
    let guard = TempDir(std::env::temp_dir().join(format!("bayleaf_wp43_{}", std::process::id())));
    let folder = &guard.0;
    fs::create_dir_all(folder).unwrap();
    let source = folder.join("m-n.dfy");
    fs::write(&source, "method Main() { print 1; }\n").unwrap();
    let source = source.to_string_lossy();
    for (target, by_input, by_output) in [
        ("cs", "m-n.cs", "out-cs/x.cs"),
        ("js", "m-n.js", "out-js/x.js"),
        ("py", "m-n-py/__main__.py", "out-py/x-py/__main__.py"),
        ("java", "m-n-java/m_n.java", "out-java/x-java/x.java"),
        ("go", "m-n-go/src/m-n.go", "out-go/x-go/src/x.go"),
        ("rs", "m-n-rust/src/m-n.rs", "out-rs/x-rust/src/x.rs"),
    ] {
        let output = folder.join(format!("out-{target}/x.y"));
        let output = output.to_string_lossy();
        let mut args = vec!["translate", target, "--no-verify", &source];
        if target == "rs" {
            args.push("--enforce-determinism");
        }
        for (extra, name) in [(&[][..], by_input), (&["-o", &*output][..], by_output)] {
            let opts = parse_cli_args(args.iter().chain(extra)).unwrap();
            let mut out = Vec::new();
            assert_eq!(run_with_options(&opts, None, &mut out).code(), 0);
            assert!(folder.join(name).is_file(), "{target}: {name}");
        }
    }
}

#[test]
fn a_library_can_be_a_source_file() {
    check("library");
}

/// Dafny does not check the constructor if the target is an out-parameter of a ghost method.
#[test]
fn a_ghost_method_can_return_a_new_object() {
    check("ghost");
}

#[test]
fn a_disjunctive_pattern_has_no_variables() {
    check("disjunctive");
}

/// Dafny widens the type of a local variable, so `var d := this;` can become null later.
#[test]
fn a_comparison_with_null_needs_a_non_null_type() {
    check("null");
}

#[test]
fn ext_1_verbose() {
    check("verbose");
}

#[test]
fn ext_1_progress() {
    check("progress");
}
