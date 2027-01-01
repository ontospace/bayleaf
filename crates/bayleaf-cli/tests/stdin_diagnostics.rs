//! A pipe is consumed during parsing. An included file can still supply a source line.

use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

fn run(dir: &Path, args: &[&str], source: &str, code: i32, expected: &str, stderr: &str) {
    let mut child = Command::new(env!("CARGO_BIN_EXE_bayleaf"))
        .current_dir(dir)
        .args(args)
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("run bayleaf");
    child
        .stdin
        .take()
        .expect("open stdin")
        .write_all(source.as_bytes())
        .expect("send program");
    let output = child.wait_with_output().expect("wait for bayleaf");
    assert_eq!(String::from_utf8_lossy(&output.stderr), stderr);
    assert_eq!(String::from_utf8_lossy(&output.stdout), expected);
    assert_eq!(output.status.code(), Some(code));
}

#[test]
fn consumed_stdin_keeps_positions_and_the_verification_outcome() {
    let dir = Path::new(".");
    run(
        dir,
        &["verify", "--no-cache"],
        "method Check(x: int) { assert x > 0; }\n",
        4,
        "<stdin>(1,23): Error: assertion could not be proved\n\n\
         Dafny program verifier finished with 0 verified, 1 error\n",
        "",
    );
    run(
        dir,
        &["verify", "--no-cache"],
        "method Check(x: int) requires x > 0 { assert x > 0; }\n",
        0,
        "\nDafny program verifier finished with 1 verified, 0 errors\n",
        "",
    );
}

#[test]
fn a_related_file_still_has_a_snippet() {
    let dir = std::env::temp_dir().join(format!("bayleaf-stream-{}", std::process::id()));
    fs::create_dir_all(&dir).expect("create the folder");
    fs::write(
        dir.join("decl.dfy"),
        "method Q(arg: int)\n  requires arg != 0\n{}\n",
    )
    .expect("write the precondition");
    run(
        &dir,
        &["verify", "--no-cache", "--show-snippets:true"],
        "include \"decl.dfy\"\nmethod Use() { Q(0); }\n",
        4,
        concat!(
            "<stdin>(2,16): Error: a precondition for this call could not be proved\n",
            "decl.dfy(2,15): Related location: this is the precondition that could not be proved\n",
            "  |\n2 |   requires arg != 0\n  |                ^^\n\n",
            "\nDafny program verifier finished with 0 verified, 1 error\n"
        ),
        "",
    );
    fs::remove_dir_all(dir).expect("remove the folder");
}

#[test]
fn parse_errors_name_the_project_or_the_format_input() {
    let dir = std::env::current_dir().expect("working directory");
    let project = dir.file_name().expect("project name").to_string_lossy();
    let src = "method H( { }\n";
    run(
        &dir,
        &["resolve"],
        src,
        2,
        &format!(
            "<stdin>(1,10): Error: closeparen expected\n1 parse errors detected in {project}\n"
        ),
        "",
    );
    run(
        &dir,
        &["format", "--print"],
        src,
        2,
        "<stdin>(1,10): Error: closeparen expected\n\n1 file failed to parse:\n  <stdin>\n",
        "1 parse errors detected in <stdin>\n",
    );
}
