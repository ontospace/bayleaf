//! Programs with refining modules, with the output of Dafny for `verify`.

mod audit_support;

use audit_support::cli;

struct Case {
    name: String,
    source: String,
    expected: String,
}

/// The cases of `topic` in the fixture.
fn cases(topic: &str) -> Vec<Case> {
    let mut cases: Vec<(String, Case)> = Vec::new();
    let mut in_output = false;
    for line in include_str!("fixtures/refinement.txt").lines() {
        if let Some((topic, name)) = line.strip_prefix("==== ").and_then(|l| l.split_once(' ')) {
            in_output = false;
            let case = Case {
                name: name.to_owned(),
                source: String::new(),
                expected: String::new(),
            };
            cases.push((topic.to_owned(), case));
        } else if line == "----" {
            in_output = true;
        } else if let Some((_, case)) = cases.last_mut() {
            let part = if in_output {
                &mut case.expected
            } else {
                &mut case.source
            };
            part.push_str(line);
            part.push('\n');
        }
    }
    let of_topic = cases.into_iter().filter(|(of, _)| of == topic);
    of_topic.map(|(_, case)| case).collect()
}

/// Compares the output of `verify` with that of Dafny for the cases of `topic`.
fn compare(topic: &str) {
    let cases = cases(topic);
    assert!(!cases.is_empty(), "no cases for {topic}");
    let mut failures = String::new();
    for case in &cases {
        let args = [
            "verify",
            "--stdin",
            "--no-cache",
            "--allow-warnings",
            "--show-snippets=false",
        ];
        let (_, out) = cli(&args, Some(&case.source));
        let lines: Vec<&str> = out.lines().filter(|l| !l.trim().is_empty()).collect();
        let expected: Vec<&str> = case.expected.lines().collect();
        if lines != expected {
            failures.push_str(&format!(
                "==== {}\n{}\n---- Dafny\n{}\n",
                case.name,
                lines.join("\n"),
                expected.join("\n")
            ));
        }
    }
    assert!(failures.is_empty(), "{failures}");
}

#[test]
fn module_names_and_cycles_come_before_other_errors() {
    compare("modules");
}
