//! Custom assertion diagnostics. The expected messages and split count come
//! from the pinned Dafny nightly. Solver-generated definedness checks retain
//! their own diagnostics.

use bayleaf_core::parse_cli_args;
use bayleaf_driver::run_with_options;

fn output(source: &str) -> String {
    let opts = parse_cli_args(["verify", "--no-cache", "--allow-warnings", "--stdin"])
        .expect("parse opts");
    let mut out = Vec::new();
    run_with_options(&opts, Some(source.to_owned()), &mut out);
    String::from_utf8(out).expect("utf8")
}

fn messages(source: &str) -> Vec<String> {
    let mut messages: Vec<_> = output(source)
        .lines()
        .filter_map(|line| {
            line.split_once("): Error: ")
                .map(|(_, text)| text.to_owned())
        })
        .collect();
    messages.sort();
    messages
}

#[test]
fn reports_the_last_error_attributes_first_string_on_each_failed_goal() {
    let actual = messages(
        r#"
method Plain(x: int) { assert {:error "plain"} x > 0; }
method By(x: int) { assert {:error "by"} x < 0 by {} }
method Split(x: int) { assert {:error "both"} x > 0 && x < 0; }
method Multiple(x: int) { assert {:error "one"} {:error "two", "success"} x == 5; }
method Never() { assert {:error "false"} false; }
method Proved(x: int) { assert {:error "not reported"} x == x; }
"#,
    );
    assert_eq!(actual, ["both", "both", "by", "false", "plain", "two"]);
}

#[test]
fn preserves_escaped_and_verbatim_spelling_without_changing_string_values() {
    let actual = messages(
        r#"
method Escape(x: int) { assert {:error "bad\nchoice: \"x\""} x == 5; }
method Verbatim(x: int) { assert {:error @"a""b"} x == 5; }
method Empty(x: int) { assert {:error ""} x == 5; }
method Values() { assert {:error "wrong"} |"\n"| == 1 && |@"a""b"| == 3; }
"#,
    );
    assert_eq!(actual, ["", "a\"\"b", r#"bad\nchoice: \"x\""#]);
}

#[test]
fn custom_text_does_not_relabel_other_checks() {
    let actual = messages(
        r#"
method Divide(x: int) { assert {:error "calc"} 7 / x == 0; }
method Other(x: int) { assert {:msg "other"} x != 5; }
method Nested(x: int) { assert {:error "outer"} x == 4 by {assert x > 1;} }
method Unrelated(x: int) { assert {:error "precondition override subject to definite-assignment rules"} x == 5; }
"#,
    );
    assert_eq!(
        actual,
        [
            "assertion could not be proved",
            "assertion could not be proved",
            "calc",
            "outer",
            "possible division by zero",
            "precondition override subject to definite-assignment rules",
        ]
    );
}

#[test]
fn messages_follow_the_origin_of_the_contract() {
    let text = output(
        r#"
function Inc(x: int): int requires {:error "need zero"} x == 0 ensures {:error "wrong value"} Inc(x) == 2 { x + 1 }
method Caller(x: int) { var y := Inc(x); }
method Both(x: int) ensures {:error "split ensures"} x == 1 && x == 2 {}
method Needs(x: int) requires {:error "split requires"} x == 1 && x == 2 {}
method Call(x: int) { Needs(x); }
method Inner(x: int) { assert (assert {:error "assert expression"} x == 0; x == 0); }
"#,
    );
    assert_eq!(text.matches("): Error: need zero\n").count(), 1, "{text}");
    assert_eq!(
        text.matches("): Error: assert expression\n").count(),
        1,
        "{text}"
    );
    assert_eq!(
        text.matches("): Related location: wrong value\n").count(),
        1,
        "{text}"
    );
    for clause in ["ensures", "requires"] {
        let expected = format!("): Related location: split {clause}\n");
        assert_eq!(text.matches(&expected).count(), 2, "{text}");
    }
    assert!(
        text.contains("finished with 0 verified, 7 errors"),
        "{text}"
    );
}
