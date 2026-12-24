//! Findings of the bug audit in the formatter and the upstream sync scripts (package WP-42).
//! The expected formatter results are those of `dafny format` 4.11.0.
#![allow(clippy::unwrap_used)]

use std::fs;

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;
use bayleaf_syntax::format_dafny_source;

/// Compare the formatter's result with Dafny's. `None`: Dafny does not change the source.
fn check(cases: &[(&str, Option<&str>)]) {
    for (src, expected) in cases {
        assert_eq!(
            format_dafny_source(src),
            expected.unwrap_or(src),
            "source: {src:?}"
        );
    }
}

#[test]
fn bug_d_037_line_ends_are_kept() {
    check(&[
        // Inside a verbatim string.
        ("method A() {\n  var s := @\"a\r\nb\";\n}\n", None),
        ("method A() {\r\n  var s := @\"a\r\nb\";\r\n}\r\n", None),
        ("method A() {\n  var s := @\"  \r\n\r\n  \";\r\n}\n", None),
        // Dafny's scanner reads a lone CR in a string as LF, so this keeps the value.
        (
            "const s := @\"a\r\r\nb\r\"\r\n",
            Some("const s := @\"a\n\r\nb\n\"\r\n"),
        ),
        // Elsewhere.
        (
            "method A() {\r\n    var x := 1;\r\n\r\n\r\n}\r\n",
            Some("method A() {\r\n  var x := 1;\r\n\r\n\r\n}\r\n"),
        ),
        (
            "method A() {\r\nvar x := 1;\nvar y := 2;\r\n}\n",
            Some("method A() {\r\n  var x := 1;\n  var y := 2;\r\n}\n"),
        ),
        (
            "method A() {\r   var x := 1;   \r\r  \r}\r",
            Some("method A() {\r  var x := 1;\r\r\r}\r"),
        ),
        (
            "method A() {\r// c  \r      var y := 1;\n}\n",
            Some("method A() {\r  // c\r  var y := 1;\n}\n"),
        ),
        ("/* a  \r\n   b  \r\n*/\r\nmethod A() {}\r\n", None),
        ("method A() {\n  /* a\r b */\n}\n", None),
    ]);
}

#[test]
fn bug_d_037_a_lone_cr_ends_a_line_comment_and_is_lf_in_a_string() {
    let src = "method M() {\n  var s := @\"a\rb\";\n  assert s[1] == '\\n';\n  assert |s| == 3;\n  // c\r  assert false;\n}\n";
    let opts = parse_cli_args(["verify", "--no-cache", "--stdin"]).unwrap();
    let mut out = Vec::new();
    let exit = run_with_options(&opts, Some(src.to_owned()), &mut out);
    let out = String::from_utf8(out).unwrap();
    assert_eq!(exit, ExitValue::VerificationError, "{out}");
    assert_eq!(out.matches("Error:").count(), 1, "{out}");
}

#[test]
fn bug_d_038_blank_lines_are_kept() {
    check(&[
        ("method A() {}\n\n\n\nmethod B() {}\n", None),
        ("method A() {\n\n\n  var x := 1;\n\n\n}\n", None),
        ("method A()\n\n  requires true\n\n\n{\n}\n", None),
        ("\n\n\nmethod A() {}\n", None),
        ("\n\n// c\n\n\n\nmethod A() {}\n", None),
        ("method A() {}\n\n\n", None),
        ("method A() {}", None),
        ("", None),
        ("\n\n", None),
        // Spaces on a blank line go away, but not after the line of the last token.
        (
            "method A() {}\n   \n  \t\nmethod B() {}\n",
            Some("method A() {}\n\n\nmethod B() {}\n"),
        ),
        ("   \n  method A() {}\n", Some("\nmethod A() {}\n")),
        ("method A() {}\n  \n  ", None),
        ("method A() {}\n\t\n// x  \n   \n", None),
        ("method A() {}  // x  \n  ", Some("method A() {}  // x\n  ")),
        ("method A() {\n  }  ", Some("method A() {\n}  ")),
        ("// c  \n  ", None),
    ]);

    let file = std::env::temp_dir().join(format!("bayleaf_wp42_d038_{}.dfy", std::process::id()));
    fs::write(&file, "method A() {}\n\n\nmethod B() {}\n").unwrap();
    let opts = parse_cli_args(["format", "--check", &file.to_string_lossy()]).unwrap();
    let exit = run_with_options(&opts, None, &mut Vec::new());
    let _ = fs::remove_file(&file);
    assert_eq!(exit, ExitValue::Success);
}
