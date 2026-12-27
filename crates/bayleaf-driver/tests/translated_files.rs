//! `--spill-translation`, `--emit-uncompilable-code` and the lines of `--progress Batch`.
#![allow(clippy::unwrap_used)]

use std::fs;
use std::path::{Path, PathBuf};

use bayleaf_core::parse_cli_args;
use bayleaf_driver::run_with_options;

struct TempFolder(PathBuf);

impl TempFolder {
    fn new(name: &str) -> Self {
        let folder =
            std::env::temp_dir().join(format!("bayleaf-files-{name}-{}", std::process::id()));
        fs::create_dir_all(&folder).unwrap();
        Self(folder)
    }

    fn write(&self, name: &str, text: &str) -> String {
        let path = self.0.join(name);
        fs::write(&path, text).unwrap();
        path.to_string_lossy().into_owned()
    }
}

impl Drop for TempFolder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run(args: &[&str]) -> (i32, String) {
    let args: Vec<String> = args.iter().map(|&arg| arg.to_owned()).collect();
    let opts = parse_cli_args(&args).unwrap();
    let mut out = Vec::new();
    let exit = run_with_options(&opts, None, &mut out);
    (exit.code(), String::from_utf8(out).unwrap())
}

fn exists(folder: &Path, file: &str) -> bool {
    folder.join(file).is_file()
}

const HELLO: &str = "method Main() { print \"hi\\n\"; }\n";

#[test]
fn build_keeps_the_translated_files_of_each_target_that_dafny_keeps() {
    let folder = TempFolder::new("spill");
    let file = folder.write("ok.dfy", HELLO);
    let (exit, out) = run(&["build", "-t:py", &file, "--spill-translation"]);
    assert_eq!((exit, out.contains("Wrote")), (0, false), "{out}");
    assert!(exists(&folder.0, "ok-py/__main__.py"));
    let (exit, out) = run(&["build", "-t:js", &file, "--verbose"]);
    assert_eq!(exit, 0, "{out}");
    assert!(
        out.contains("\nWrote textual form of target program to ok.js\n"),
        "{out}"
    );
    assert!(exists(&folder.0, "ok.js"));
}

#[test]
fn translate_lists_its_files_only_with_verbose() {
    let folder = TempFolder::new("verbose");
    let file = folder.write("ok.dfy", HELLO);
    let args = ["translate", "py", &file];
    assert!(!run(&args).1.contains("Wrote"));
    let (exit, out) = run(&[&args[..], &["--verbose"]].concat());
    assert_eq!(exit, 0);
    assert!(
        out.contains("Wrote textual form of target program to ok-py/__main__.py\n"),
        "{out}"
    );
}

#[test]
fn rust_code_can_be_written_for_an_unsupported_type() {
    let folder = TempFolder::new("emit");
    let file = folder.write("u.dfy", "method Main() { var x: ORDINAL := 3; print x; }\n");
    let args = ["translate", "rs", &file, "--enforce-determinism"];
    assert_eq!(run(&args).0, 3);
    assert!(!exists(&folder.0, "u-rust/src/u.rs"));
    let (exit, out) = run(&[&args[..], &["--emit-uncompilable-code"]].concat());
    assert_eq!((exit, out.contains("Error")), (0, false), "{out}");
    assert!(exists(&folder.0, "u-rust/src/u.rs"));
    let args = ["translate", "rs", &file, "--emit-uncompilable-code"];
    let (exit, out) = run(&args);
    assert_eq!(exit, 3);
    assert!(out.contains("requires `--enforce-determinism`"), "{out}");
}

/// The time and the resource count are different in each run.
fn without_measures(line: &str) -> String {
    let (text, measures) = line.split_once(" (time: ").unwrap();
    let (time, count) = measures.split_once(", resource count: ").unwrap();
    assert!(time.starts_with("0:00:"), "{line}");
    let digits = count.strip_suffix(')').unwrap();
    assert!(digits.bytes().all(|b| b.is_ascii_digit()), "{line}");
    text.to_owned()
}

#[test]
fn progress_has_a_line_for_each_part() {
    let folder = TempFolder::new("batch");
    let program = "method A(x: int)\n  requires x > 0\n{\n  assert x > 1;\n  assert x > 2;\n}\n\
                   type S = x: int | x > 3 witness 4\n";
    let file = folder.write("p.dfy", program);
    let lines = |args: &[&str]| -> Vec<String> {
        let args = [
            &["verify", &file, "--progress", "Batch", "--no-cache"],
            args,
        ]
        .concat();
        (run(&args).1.lines())
            .filter(|line| line.contains("(time: "))
            .map(without_measures)
            .collect()
    };
    // The answers of Dafny 4.11.0.
    assert_eq!(
        lines(&[]),
        [
            "Verified 1/1 of A: entire body - could not be verified",
            "Verified 1/1 of S: contract consistency - verified successfully",
        ]
    );
    assert_eq!(
        lines(&["--isolate-assertions", "--filter-symbol", "A"]),
        [
            "Verified 1/2 of A: assertion at line 4 - could not be verified",
            "Verified 2/2 of A: assertion at line 5 - could not be verified",
        ]
    );
}
