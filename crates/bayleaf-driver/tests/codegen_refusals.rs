//! The programs that Dafny does not compile, with Dafny's messages, positions and exit code.

mod audit_support;

use audit_support::{cli, required_flags};
use bayleaf_core::ExitValue;

struct Case<'a> {
    target: &'a str,
    name: &'a str,
    source: String,
    /// Dafny's messages, or nothing if Dafny accepts the program.
    messages: String,
}

fn cases(text: &str) -> Vec<Case<'_>> {
    let mut cases: Vec<Case<'_>> = Vec::new();
    let mut in_messages = false;
    for line in text.lines() {
        if let Some((target, name)) = line.strip_prefix("==== ").and_then(|l| l.split_once(' ')) {
            in_messages = false;
            cases.push(Case {
                target,
                name,
                source: String::new(),
                messages: String::new(),
            });
        } else if line == "----" {
            in_messages = true;
        } else if let Some(case) = cases.last_mut() {
            let part = if in_messages {
                &mut case.messages
            } else {
                &mut case.source
            };
            part.push_str(line);
            part.push('\n');
        }
    }
    cases
}

/// The lines of `output` without the warnings, which the fixture does not have, and without the
/// empty lines, because the snippets of Dafny have an empty line after them.
fn errors(output: &str) -> impl Iterator<Item = &str> {
    let mut in_warning = false;
    output.lines().filter(move |line| {
        let is_snippet =
            line.starts_with([' ', '|']) || line.starts_with(|c: char| c.is_ascii_digit());
        if line.contains("): Warning: ") {
            in_warning = true;
        } else if !is_snippet && !line.trim().is_empty() && !line.contains("): Related location") {
            in_warning = false;
        }
        !in_warning && !line.trim().is_empty()
    })
}

#[test]
fn refusals_are_those_of_dafny() {
    let cases = cases(include_str!("fixtures/dafny_refusals.txt"));
    assert!(cases.len() > 300);
    let dir = std::env::temp_dir().join(format!("bayleaf_refusals_{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create folder");
    let mut failures = Vec::new();
    for case in &cases {
        let file = dir.join(format!("{}.dfy", case.name));
        std::fs::write(&file, &case.source).expect("write source");
        let (file, out) = (file.to_string_lossy(), dir.join("out"));
        let out = out.to_string_lossy();
        let mut args = vec!["translate", case.target, &file, "-o", &out];
        args.extend([
            "--no-verify",
            "--allow-warnings",
            "--use-basename-for-filename",
        ]);
        args.extend(["--type-system-refresh", "--general-traits=datatype"]);
        // These programs have newtypes that are not numeric.
        if ["tz7", "tz8"].contains(&case.name) {
            args.push("--general-newtypes=true");
        }
        args.extend(required_flags(case.target));
        let (exit, output) = cli(&args, None);
        let is_correct = if case.messages.is_empty() {
            exit == ExitValue::Success
        } else {
            exit == ExitValue::CompileError && errors(&output).eq(case.messages.lines())
        };
        if !is_correct {
            let (target, name, expected) = (case.target, case.name, &case.messages);
            failures.push(format!(
                "{target} {name}: {exit:?}\n{output}expected:\n{expected}"
            ));
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
