//! The choice of a target, compared with Dafny 4.11.0.

mod audit_support;

use audit_support::cli;
use bayleaf_core::ExitValue;

const NEEDS_OPTION: &str = "\nDafny program verifier did not attempt verification\n(0,-1): Error: Unsupported Invalid Operation: The Rust compiler requires `--enforce-determinism`\n";
const HELLO: &str = "method Main() { print 1, \"\\n\"; }\n";

/// The output of `run --no-verify` for a program that prints `output`.
fn not_verified(output: &str) -> String {
    format!("\nDafny program verifier did not attempt verification\n{output}")
}

/// Writes `files` to a new folder and runs `args` on the last one.
fn run_in_folder(args: &[&str], files: &[(&str, &str)]) -> (ExitValue, String) {
    struct TempDir(std::path::PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
    let guard = TempDir(std::env::temp_dir().join(format!(
        "bayleaf_targets_{}_{}",
        std::process::id(),
        files.iter().map(|(_, text)| text.len()).sum::<usize>() + args.join("").len() * 1000
    )));
    let dir = &guard.0;
    std::fs::create_dir_all(dir).expect("create folder");
    let mut last = String::new();
    for (name, text) in files {
        last = dir.join(name).to_string_lossy().into_owned();
        std::fs::write(&last, text).expect("write file");
    }
    let mut args = args.to_vec();
    args.push(&last);
    cli(&args, None)
}

#[test]
fn rust_needs_enforce_determinism_in_each_command() {
    for args in [
        &["run", "-t", "rs"][..],
        &["build", "-t", "rs"],
        &["test", "-t", "rs"],
        &["translate", "rs"],
        &["run", "-t", "rs", "--enforce-determinism=false"],
    ] {
        let args = [args, &["--no-verify"]].concat();
        let (exit, out) = run_in_folder(&args, &[("ok.dfy", HELLO)]);
        assert_eq!(out, NEEDS_OPTION, "{args:?}");
        assert_eq!(exit, ExitValue::CompileError, "{args:?}");
    }
}

/// Dafny reports the other errors of the Rust backend, or of verification, and not this one.
#[test]
fn other_errors_come_before_the_missing_option() {
    for (src, message, expected) in [
        (
            "method Main() { assert false; }",
            "assertion could not be proved",
            ExitValue::VerificationError,
        ),
        (
            "iterator It() yields (x: int) { yield 1; }",
            "Feature not supported for this compilation target: Iterators.",
            ExitValue::CompileError,
        ),
        (
            "class C { }\nmethod Main() { var c := new C; print c == c; }",
            "Creation of object of type C requires a constructor",
            ExitValue::CompileError,
        ),
    ] {
        let (exit, out) = run_in_folder(&["run", "--no-cache", "-t", "rs"], &[("e.dfy", src)]);
        assert!(out.contains(message), "{out}");
        assert!(!out.contains("--enforce-determinism"), "{out}");
        assert_eq!(exit, expected);
    }
}

#[test]
fn a_project_file_gives_the_target_and_the_option() {
    let project = |options: &str| format!("includes = [\"ok.dfy\"]\n[options]\n{options}");
    let without = project("target = \"rs\"\n");
    let (exit, out) = run_in_folder(
        &["run", "--no-verify"],
        &[("ok.dfy", HELLO), ("dfyconfig.toml", &without)],
    );
    assert_eq!(
        (exit, out.as_str()),
        (ExitValue::CompileError, NEEDS_OPTION)
    );
    let with = project("target = \"rs\"\nenforce-determinism = true\n");
    let (exit, out) = run_in_folder(
        &["run", "--no-verify"],
        &[("ok.dfy", HELLO), ("dfyconfig.toml", &with)],
    );
    assert_eq!(
        (exit, out.as_str()),
        (ExitValue::Success, not_verified("1\n").as_str())
    );
}

#[test]
fn unknown_targets() {
    for target in ["rust", "RS", "foo"] {
        let (exit, out) = run_in_folder(&["run", "-t", target], &[("ok.dfy", HELLO)]);
        assert_eq!(
            out,
            format!(
                "*** Error: No compiler found for target \"{target}\"; expecting one of 'cs' (C#), 'js' (JavaScript), 'go' (Go), 'java' (Java), 'py' (Python), 'cpp' (C++), 'lib' (Dafny Library (.doo)), 'rs' (Rust), 'dfy' (ResolvedDesugaredExecutableDafny)\n"
            )
        );
        assert_eq!(exit, ExitValue::PreprocessingError);
    }
}

/// The default target is C#. If `dotnet` is not installed, the error names it.
#[test]
fn the_default_target_is_cs() {
    // Only C# prints this: in Java the number has a sign, and the other targets reduce the real.
    let program = r#"method Main() { print {1.0, 2.0 / 2.0}, [255 as bv8], "\n"; }"#;
    let (exit, out) = run_in_folder(&["run", "--no-verify"], &[("ok.dfy", program)]);
    match exit {
        ExitValue::Success => assert_eq!(out, not_verified("{1.0, 1.0}[255]\n")),
        _ => assert!(out.contains("C#") || out.contains("dotnet"), "{out}"),
    }
}

/// The command line wins against the project file.
#[test]
fn an_option_on_the_command_line_wins() {
    let config = "includes = [\"ok.dfy\"]\n[options]\nenforce-determinism = true\nunicode-char = false\ntarget = \"rs\"\n";
    let files = [
        (
            "ok.dfy",
            r#"method Main() { var x: int := *; print x, ["a"], "\n"; }"#,
        ),
        ("dfyconfig.toml", config),
    ];
    let args = ["run", "--no-verify", "-t", "js"];
    let (exit, out) = run_in_folder(&args, &files);
    assert!(out.contains("--enforce-determinism option"), "{out}");
    assert_eq!(exit, ExitValue::DafnyError);
    let args = [&args[..], &["--enforce-determinism:false"]].concat();
    assert_eq!(
        run_in_folder(&args, &files),
        (ExitValue::Success, not_verified("0[a]\n"))
    );
    let args = [&args[..], &["--unicode-char:true"]].concat();
    assert_eq!(
        run_in_folder(&args, &files),
        (ExitValue::Success, not_verified("0[['a']]\n"))
    );
}
