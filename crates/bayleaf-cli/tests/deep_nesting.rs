//! BUG-D-006: Dafny accepts deep nesting, so the program must accept it and must not overflow.

use std::process::Command;

struct TempFile(std::path::PathBuf);

impl Drop for TempFile {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

fn resolve(name: &str, source: &str) -> (Option<i32>, String) {
    let file = TempFile(
        std::env::temp_dir().join(format!("bayleaf_deep_{name}_{}.dfy", std::process::id())),
    );
    std::fs::write(&file.0, source).expect("write source");
    let output = Command::new(env!("CARGO_BIN_EXE_bayleaf"))
        .args(["resolve", "--no-cache"])
        .arg(&file.0)
        .output()
        .expect("run bayleaf");
    let out = String::from_utf8_lossy(&output.stdout).into_owned();
    (output.status.code(), out)
}

/// Dafny 4.11.0 accepts each of these programs.
#[test]
fn bug_d_006_deep_nesting() {
    let statements: Vec<String> = (1..1500)
        .map(|i| format!("  else if x == {i} {{ r := {i}; }}\n"))
        .collect();
    let expressions: Vec<String> = (1..600)
        .map(|i| format!("  else if x == {i} then {i}\n"))
        .collect();
    let (statements, expressions) = (statements.concat(), expressions.concat());
    for (name, source) in [
        (
            "parentheses",
            format!("const c := {}1{}\n", "(".repeat(2000), ")".repeat(2000)),
        ),
        (
            "blocks",
            format!("method M() {{ {}{} }}\n", "{".repeat(400), "}".repeat(400)),
        ),
        (
            "statements",
            format!(
                "method M(x: int) returns (r: int) {{\n  if x == 0 {{ r := 0; }}\n{statements}}}\n"
            ),
        ),
        (
            "expressions",
            format!("function F(x: int): int {{\n  if x == 0 then 0\n{expressions}  else 1\n}}\n"),
        ),
    ] {
        let (code, out) = resolve(name, &source);
        assert_eq!(code, Some(0), "{name}: {out:.500}");
    }
}

/// Dafny overflows its stack here. This program gives an error.
#[test]
fn very_deep_nesting_gives_an_error() {
    for (name, open, close) in [("deep_parentheses", "(", ")"), ("deep_blocks", "{", "}")] {
        let (open, close) = (open.repeat(100_000), close.repeat(100_000));
        let source = if name == "deep_blocks" {
            format!("method M() {{ {open}{close} }}\n")
        } else {
            format!("const c := {open}1{close}\n")
        };
        let (code, out) = resolve(name, &source);
        assert_eq!(code, Some(2), "{name}: {out:.500}");
        assert!(out.contains("nesting exceeds parser depth limit"), "{name}");
    }
}
