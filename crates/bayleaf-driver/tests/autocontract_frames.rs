//! The source frame and the exit taken determine which ghost writes execute.

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

#[allow(clippy::literal_string_with_formatting_args)]
const REPLACE: &str = r"class {:autocontracts} Box {
  var data: array<int>
  ghost predicate Valid() { data.Length == 1 && data[0] == 0 }
  constructor Create() {
    data := new int[1] [0];
  }
  method Replace()
  {
    data := new int[1] [0];
  }
}
";

fn check(source: &str, expected: ExitValue, diagnostics: &str) {
    check_with(&[], source, expected, diagnostics);
}

fn check_with(flags: &[&str], source: &str, expected: ExitValue, diagnostics: &str) {
    let opts = parse_cli_args(
        [
            "verify",
            "--stdin",
            "--no-cache",
            "--cores:1",
            "--show-snippets:false",
        ]
        .into_iter()
        .chain(flags.iter().copied()),
    )
    .expect("verification options");
    let mut out = Vec::new();
    let code = run_with_options(&opts, Some(source.to_owned()), &mut out);
    let output = String::from_utf8(out).expect("diagnostics");
    assert_eq!(code, expected, "{output}");
    assert_eq!(output, diagnostics);
}

fn succeeds(source: &str) {
    check(
        source,
        ExitValue::Success,
        "\nDafny program verifier finished with 4 verified, 0 errors\n",
    );
}

fn fails_valid(source: &str, exit: &str, method: &str, conjunct: &str) {
    check(
        source,
        ExitValue::VerificationError,
        &format!(
            "<stdin>({exit}): Error: a postcondition could not be proved on this return path\n\
             <stdin>({method}): Related location: this is the postcondition that could not be proved\n\
             <stdin>({conjunct}): Related location: this proposition could not be proved\n\n\
             Dafny program verifier finished with 3 verified, 1 error\n"
        ),
    );
}

#[test]
fn an_explicit_frame_requires_an_explicit_repr_update() {
    succeeds(REPLACE);
    let framed = REPLACE.replace("Replace()", "Replace()\n    modifies this");
    fails_valid(&framed, "9,2", "7,9", "3,18");
    succeeds(&framed.replace("[0];\n  }\n}", "[0];\n    Repr := Repr + {data};\n  }\n}"));
}

#[test]
fn a_return_exits_before_the_generated_update() {
    let early = REPLACE
        .replace("Replace()", "Replace(done: bool)")
        .replace("[0];\n  }\n}", "[0];\n    if done { return; }\n  }\n}");
    fails_valid(&early, "10,14", "7,9", "3,18");
    fails_valid(
        &REPLACE.replace("[0];\n  }\n}", "[0];\n    return;\n  }\n}"),
        "10,4",
        "7,9",
        "3,18",
    );
}

#[test]
fn an_implicit_frame_reports_the_generated_exit_that_failed() {
    let wrong_value = REPLACE.replace("[0];\n  }\n}", "[1];\n  }\n}");
    fails_valid(&wrong_value, "7,2", "7,9", "3,56");
    let store = REPLACE.replace(
        "Replace()\n  {\n    data := new int[1] [0];",
        "Write()\n  {\n    data[0] := 1;",
    );
    fails_valid(&store, "7,9", "7,9", "3,56");
    succeeds(&store.replace(":= 1;", ":= 0;"));
}

#[test]
fn validity_precedes_an_explicit_postcondition_that_indexes_the_array() {
    let store = REPLACE.replace(
        "Replace()\n  {\n    data := new int[1] [0];",
        "Write()\n    ensures data[0] == 0\n  {\n    data[0] := 0;",
    );
    succeeds(&store);
    check(
        &store.replace("ensures data[0] == 0", "ensures data[0] == 1"),
        ExitValue::VerificationError,
        "<stdin>(7,9): Error: a postcondition could not be proved on this return path\n\
         <stdin>(8,20): Related location: this is the postcondition that could not be proved\n\n\
         Dafny program verifier finished with 3 verified, 1 error\n",
    );
    check(
        &REPLACE.replace("Create() {", "Create()\n    ensures data[0] == 0\n  {"),
        ExitValue::Success,
        "\nDafny program verifier finished with 5 verified, 0 errors\n",
    );
}

#[test]
fn constructor_sets_repr_after_the_source_body() {
    succeeds(&REPLACE.replace(
        "[0];\n  }\n  method",
        "[0];\n    new;\n    Repr := {};\n  }\n  method",
    ));
    let wrong = REPLACE.replace("[0];\n  }\n  method", "[1];\n  }\n  method");
    fails_valid(&wrong, "4,2", "4,14", "3,56");
}

#[test]
fn early_constructor_return_must_prove_validity_and_freshness_without_ghost_updates() {
    let source = REPLACE.replace(
        "[0];\n  }\n  method",
        "[0];\n    new;\n    return;\n  }\n  method",
    );
    let error = "<stdin>(7,4): Error: a postcondition could not be proved on this return path\n\
                 <stdin>(4,14): Related location: this is the postcondition that could not be proved\n";
    let nested = "<stdin>(3,18): Related location: this proposition could not be proved\n";
    for (flags, verified) in [(&[][..], 3), (&["--isolate-assertions"][..], 28)] {
        check_with(
            flags,
            &source,
            ExitValue::VerificationError,
            &format!(
                "{error}{error}{nested}{error}{nested}{error}{nested}\nDafny program verifier finished with {verified} verified, 4 errors\n"
            ),
        );
    }
}

#[test]
fn an_implicit_predicate_checks_the_references_in_its_generated_body() {
    let source = REPLACE.replace(
        "  ghost predicate Valid() { data.Length == 1 && data[0] == 0 }\n",
        "",
    );
    check(
        &source,
        ExitValue::Success,
        "\nDafny program verifier finished with 3 verified, 0 errors\n",
    );
    check(
        &source.replace("Replace()", "Replace()\n    modifies this"),
        ExitValue::VerificationError,
        "<stdin>(8,2): Error: a postcondition could not be proved on this return path\n\
         <stdin>(6,9): Related location: this is the postcondition that could not be proved\n\
         <stdin>(1,23): Related location: this proposition could not be proved\n\n\
         Dafny program verifier finished with 2 verified, 1 error\n",
    );
    let filter = ["--filter-symbol", "Box.Valid"];
    check_with(
        &filter,
        &source,
        ExitValue::Success,
        "\nDafny program verifier finished with 0 verified, 0 errors\n",
    );
    check_with(
        &filter,
        REPLACE,
        ExitValue::Success,
        "\nDafny program verifier finished with 1 verified, 0 errors\n",
    );
}

#[test]
fn a_set_initialized_at_new_can_contain_an_array_created_before_new() {
    let source = r"class Cell {
  var data: array<int>
  ghost var members: set<object?>
  constructor Create() {
    data := new int[1];
    new;
    assert data !in members;
  }
}
";
    for assertion in ["in", "!in"] {
        check(
            &source.replace("!in", assertion),
            ExitValue::VerificationError,
            "<stdin>(7,4): Error: assertion could not be proved\n\n\
             Dafny program verifier finished with 0 verified, 1 error\n",
        );
    }
    let initialized = source.replace("    new;", "    members := {data};\n    new;");
    check(
        &initialized,
        ExitValue::VerificationError,
        "<stdin>(8,4): Error: assertion could not be proved\n\n\
         Dafny program verifier finished with 0 verified, 1 error\n",
    );
    for valid in [
        initialized.replace("!in", "in"),
        initialized.replace("{data}", "{}"),
    ] {
        check(
            &valid,
            ExitValue::Success,
            "\nDafny program verifier finished with 1 verified, 0 errors\n",
        );
    }
}

#[test]
fn only_the_receiver_can_skip_the_null_check_on_a_write() {
    let source = r"class Counter {
  var value: int
  method Increase() modifies this {
    value := 1;
  }
}
";
    let flags = ["--isolate-assertions"];
    check_with(
        &flags,
        source,
        ExitValue::Success,
        "\nDafny program verifier finished with 1 verified, 0 errors\n",
    );
    let other = source
        .replace("() modifies this", "(other: Counter) modifies other")
        .replace("value :=", "other.value :=");
    check_with(
        &flags,
        &other,
        ExitValue::Success,
        "\nDafny program verifier finished with 2 verified, 0 errors\n",
    );
    check_with(
        &flags,
        &other.replace("Counter)", "Counter?)"),
        ExitValue::VerificationError,
        "<stdin>(4,10): Error: target object could not be proved to be non-null\n\n\
         Dafny program verifier finished with 1 verified, 1 error\n",
    );
}
