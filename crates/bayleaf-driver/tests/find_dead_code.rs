//! `find-dead-code` against outputs that Dafny 4.11.0 gave for the same programs.

use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

const FIXTURES: &str = "tests/find_dead_code";

fn run(args: &[&str]) -> (ExitValue, String) {
    let mut all = vec!["find-dead-code", "--no-cache"];
    all.extend(args);
    let opts = parse_cli_args(&all).expect("valid options");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, None, &mut out);
    (exit, String::from_utf8(out).expect("UTF-8 output"))
}

fn fixture(name: &str) -> String {
    format!("{FIXTURES}/{name}.dfy")
}

/// The exit code and the output, without the directory in the paths. The order of the lines
/// depends on the counterexamples of the solver, so the lines are sorted.
fn observe(name: &str, options: &[&str]) -> Vec<String> {
    let path = fixture(name);
    let mut args = vec![path.as_str()];
    args.extend(options);
    let (exit, out) = run(&args);
    let directory = path.rsplit_once('/').map_or("", |(d, _)| d);
    let out = out.replace(&format!("{directory}/"), "");
    let mut lines: Vec<String> = out.lines().map(str::to_owned).collect();
    lines.sort();
    lines.insert(0, format!("exit {}", exit as i32));
    lines
}

fn check_directory(directory: &str) {
    let path = PathBuf::from(FIXTURES).join(directory);
    let mut names: Vec<String> = fs::read_dir(path)
        .expect("fixtures")
        .map(|e| e.expect("entry").path())
        .filter(|p| p.extension().is_some_and(|e| e == "dfy"))
        .map(|p| p.file_stem().expect("name").to_string_lossy().into_owned())
        .collect();
    names.sort();
    assert_ne!(names, Vec::<String>::new());
    let mut wrong = Vec::new();
    for name in names {
        let name = format!("{directory}{name}");
        let expected = fs::read_to_string(format!("{FIXTURES}/{name}.expected")).expect("expected");
        let mut lines = expected.lines().map(str::to_owned);
        let exit = lines.next();
        let mut expected: Vec<String> = lines.collect();
        expected.sort();
        expected.splice(0..0, exit);
        let actual = observe(&name, &[]);
        if actual != expected {
            wrong.push(format!(
                "{name}\nexpected {expected:#?}\nactual {actual:#?}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

#[test]
fn verdicts_are_those_of_dafny() {
    check_directory("");
}

/// Dafny gives other verdicts here, because an earlier probe changes its program. See the comment
/// of the module `dead_code`.
#[test]
fn verdicts_are_those_of_the_solver_where_dafny_keeps_an_old_probe() {
    check_directory("differences/");
}

#[test]
fn an_unrolled_loop_reaches_only_the_given_number_of_visits() {
    let dead = |visits: &str| -> Vec<String> {
        let lines = observe("while_break", &["--loop-unroll", visits]);
        let dead = lines.into_iter().filter(|l| l.contains("unreachable"));
        dead.map(|l| l.replace("Code at while_break.dfy", ""))
            .collect()
    };
    let after = |position: &str| format!("{position} is potentially unreachable.");
    assert!(dead("0").contains(&after("(18,11)")));
    assert!(!dead("0").contains(&after("(5,10)")));
    // The loop leaves at 3 with `break`, so no number of visits reaches the branch for 4.
    assert_eq!(dead("5"), [after("(12,18)")]);
}

#[test]
fn a_length_limit_restricts_the_sequences() {
    let last = |options: &[&str]| {
        let lines = observe("forall_stmt", options);
        lines.into_iter().find(|l| l.starts_with("Out of"))
    };
    let summary = |n: u32| Some(format!("Out of 10 basic blocks, {n} are reachable."));
    assert_eq!(last(&["--length-limit", "2"]), summary(0));
    assert_eq!(last(&["--length-limit", "5"]), summary(6));
}

#[test]
fn warnings_stop_the_command_unless_they_are_allowed() {
    assert_eq!(observe("class_param", &[])[0], "exit 2");
    let allowed = observe("class_param", &["--allow-warnings"]);
    assert_eq!(allowed[0], "exit 0");
    assert!(allowed.contains(&"Out of 6 basic blocks, 4 are reachable.".to_owned()));
}

#[test]
fn the_printed_program_has_the_captured_states() {
    let path = std::env::temp_dir().join(format!("bayleaf-dead-code-{}.bpl", std::process::id()));
    let target = path.to_string_lossy().into_owned();
    let lines = observe(
        "two_dead_branches",
        &["--print-bpl", &target, "--force-prune"],
    );
    assert_eq!(lines[0], "exit 0");
    let program = fs::read_to_string(&path).expect("printed program");
    fs::remove_file(&path).expect("remove");
    assert!(program.contains("{:captureState"), "{program}");
}

#[test]
fn a_coverage_report_marks_the_lines() {
    let root = std::env::temp_dir().join(format!("bayleaf-coverage-{}", std::process::id()));
    let target = root.to_string_lossy().into_owned();
    assert_eq!(
        observe(
            "two_dead_branches",
            &["--expected-coverage-report", &target]
        )[0],
        "exit 0"
    );
    let session = fs::read_dir(&root).expect("report").next();
    let session = session.expect("session").expect("entry").path();
    let page = fs::read_to_string(session.join("two_dead_branches.dfy_tests_expected.html"))
        .expect("page");
    let index = fs::read_to_string(session.join("index_tests_expected.html")).expect("index");
    assert!(session.join(".resources/coverage.css").exists());
    fs::remove_dir_all(&root).expect("remove");
    // Line 7 is dead and line 10 is not.
    assert!(page.contains("<span class=\"nc\" id=\"7:1\">"), "{page}");
    assert!(page.contains("<span class=\"fc\" id=\"10:1\">"), "{page}");
    let counts =
        "<td class=\"ctr2\">5</td>\n\t<td class=\"ctr2\">3</td>\n\t<td class=\"ctr2\">0</td>";
    assert!(index.contains(counts), "{index}");
}

/// With one query for each block, or for each copy of a block, these programs take minutes. With a
/// recursion for each copy, the last one overflows the stack.
#[test]
fn long_methods_and_many_loop_copies_are_fast() {
    let one = fs::read_to_string(fixture("if_else")).expect("program");
    let (header, _) = one.split_once("if").expect("statement");
    let mut src = format!("{header}r := 0;\n");
    for i in 0..120 {
        writeln!(src, "if x > {i} {{ r := r + {i}; }}").expect("write");
    }
    src.push_str("} }\n");
    let root = fs::canonicalize(std::env::temp_dir()).expect("directory");
    let path = root.join(format!("bayleaf-long-{}.dfy", std::process::id()));
    fs::write(&path, src).expect("write");
    let path = path.to_string_lossy().into_owned();
    let (exit, out) = run(&[&path]);
    fs::remove_file(&path).expect("remove");
    assert_eq!(exit, ExitValue::Success, "{out}");
    assert!(
        out.ends_with("Out of 123 basic blocks, 123 are reachable.\n"),
        "{out}"
    );
    // Dafny prints the full path of a file outside the current directory.
    assert!(out.starts_with(&format!("Code at {path}(")), "{out}");

    let nested = observe("differences/nested_loops", &["--loop-unroll", "12"]);
    assert!(nested.contains(&"Out of 13 basic blocks, 11 are reachable.".to_owned()));
    let long = observe("differences/while_noinv", &["--loop-unroll", "1500"]);
    assert!(long.contains(&"Out of 8 basic blocks, 7 are reachable.".to_owned()));
}

#[test]
fn wrong_inputs_are_errors() {
    let one = fixture("two_dead_branches");
    let (exit, out) = run(&[&one, &one.replace("two_dead_branches", "if_else")]);
    assert_eq!(exit, ExitValue::PreprocessingError);
    assert_eq!(
        out,
        "*** Error: Only one .dfy file can be specified for testing\n"
    );
    let (exit, out) = run(&[&fixture("missing")]);
    assert_eq!(exit, ExitValue::PreprocessingError);
    assert!(out.starts_with("CLI: Error: file "), "{out}");
    assert_eq!(run(&[]).0, ExitValue::PreprocessingError);
}
