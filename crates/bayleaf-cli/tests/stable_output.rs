//! The output must not depend on the order of a hash map, which changes with each process.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// `B` gets its own copy of each member of `A`.
fn program() -> String {
    let members: Vec<String> = (0..9)
        .map(|i| {
            format!(
                "  function F{i}(x: int): int {{ x + k + {i} }}\n  \
                 method M{i}(x: int) returns (r: int) ensures r == F{i}(x) {{ r := F{i}(x); }}\n"
            )
        })
        .collect();
    let members = members.concat();
    // The Boogie text has only the copies that a verified declaration uses.
    let calls: Vec<String> = (0..9).map(|i| format!("r := M{i}(0); ")).collect();
    let calls = calls.concat();
    format!(
        "abstract module K {{ function V(): int }}\n\
         module K1 refines K {{ function V(): int {{ 1 }} }}\n\
         abstract module A {{\n  import J : K\n  const k: int\n{members}}}\n\
         module B refines A {{\n  import J = K1\n  const k := 5\n  \
         method Main() {{ var r; {calls}r := M3(1); assert r == 9; print r, F2(0); }}\n}}\n"
    )
}

#[test]
fn each_process_writes_the_same_text() {
    let dir = TempDir(std::env::temp_dir().join(format!("bayleaf-stable-{}", std::process::id())));
    fs::create_dir_all(&dir.0).expect("create the folder");
    let source = dir.0.join("p.dfy");
    fs::write(&source, program()).expect("write the program");
    let boogie = dir.0.join("p.bpl");
    let run = |args: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_bayleaf"))
            .args(args)
            .arg(&source)
            .env("BAYLEAF_CACHE_DIR", dir.0.join("cache"))
            .output()
            .expect("run bayleaf");
        let out = String::from_utf8_lossy(&output.stdout).into_owned();
        assert!(output.status.success(), "{args:?}\n{out}");
        out
    };
    let bprint = boogie.to_str().expect("a UTF-8 path");
    let text = || {
        run(&["verify", "--no-cache", "--bprint", bprint]);
        let text = fs::read_to_string(&boogie).expect("read the Boogie text");
        (text, run(&["run", "--no-cache", "--no-verify"]))
    };
    let first = text();
    let positions: Vec<Option<usize>> = (0..9)
        .map(|i| first.0.find(&format!("function B.__default.F{i}(")))
        .collect();
    assert!(positions.iter().all(Option::is_some), "{positions:?}");
    assert!(positions.is_sorted(), "not the source order: {positions:?}");
    for _ in 0..4 {
        assert!(text() == first, "the text is different in a new process");
    }
}
