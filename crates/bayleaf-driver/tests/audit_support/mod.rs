//! Helpers of the `audit_wpNN` tests. All expected texts are output of Dafny 4.11.0.
#![allow(dead_code)]

use std::sync::atomic::{AtomicUsize, Ordering};

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

/// All targets except Rust, which rejects some of the programs in Dafny too.
pub const MANAGED: &[&str] = &["js", "py", "go", "java", "cs"];
pub const ALL: &[&str] = &["js", "py", "go", "java", "cs", "rs"];

pub fn cli(args: &[&str], stdin: Option<&str>) -> (ExitValue, String) {
    let opts = parse_cli_args(args).expect("parse args");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, stdin.map(str::to_owned), &mut out);
    (exit, String::from_utf8_lossy(&out).into_owned())
}

/// Dafny's Rust backend rejects each program without `--enforce-determinism`.
pub fn required_flags(target: &str) -> &'static [&'static str] {
    if target == "rs" {
        &["--enforce-determinism"]
    } else {
        &[]
    }
}

/// The line of Dafny for a program that `--no-verify` does not verify.
pub const NOT_VERIFIED: &str = "\nDafny program verifier did not attempt verification\n";

pub fn run_target(target: &str, flags: &[&str], src: &str) -> (ExitValue, String) {
    let mut args = vec![
        "run",
        "--no-verify",
        "--allow-warnings",
        "--manual-triggers",
        "--target",
        target,
    ];
    args.extend(required_flags(target));
    args.extend(flags);
    args.push("--stdin");
    cli(&args, Some(src))
}

/// Runs `src` on each target and compares the program output.
pub fn check_with(targets: &[&str], flags: &[&str], src: &str, expected: &str) {
    let expected = [NOT_VERIFIED, expected].concat();
    for target in targets {
        let (exit, out) = run_target(target, flags, src);
        assert_eq!(out, expected, "target {target}");
        assert_eq!(exit, ExitValue::Success, "target {target}");
    }
}

pub fn check(targets: &[&str], src: &str, expected: &str) {
    check_with(targets, &[], src, expected);
}

/// Writes `files` to a new folder, runs `cmd` on the first one and compares output and exit code.
pub fn check_files(
    cmd: &str,
    targets: &[&str],
    flags: &[&str],
    files: &[(&str, &str)],
    program_args: &[&str],
    expected: &str,
    expected_exit: ExitValue,
) {
    struct TempDir(std::path::PathBuf);

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    static SEQ: AtomicUsize = AtomicUsize::new(0);
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir =
        TempDir(std::env::temp_dir().join(format!("bayleaf_audit_{}_{seq}", std::process::id())));
    let dir_path = &dir.0;
    std::fs::create_dir_all(dir_path).expect("create folder");
    for (name, src) in files {
        std::fs::write(dir_path.join(name), src).expect("write source");
    }
    // Dafny does not come to this line when the program has errors.
    let has_line = expected.contains("did not attempt verification");
    let expected = if has_line || expected.contains(" detected in ") {
        expected.to_owned()
    } else {
        [NOT_VERIFIED, expected].concat()
    };
    let main = dir_path.join(files[0].0).to_string_lossy().into_owned();
    for target in targets {
        let mut args = vec![cmd, "--no-verify", "--allow-warnings", "--target", target];
        args.extend(required_flags(target));
        args.extend(flags);
        args.push("--use-basename-for-filename");
        args.push(&main);
        args.extend(program_args);
        let (exit, out) = cli(&args, None);
        assert_eq!(out, expected, "target {target}");
        assert_eq!(exit, expected_exit, "target {target}");
    }
}
