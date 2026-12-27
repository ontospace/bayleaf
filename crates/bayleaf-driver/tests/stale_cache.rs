//! A second run with the same cache after a change of another declaration. Dafny verifies each first
//! program, and the last number is its number of errors for the changed program.

mod audit_support;

use std::fs;
use std::process::Command;

use audit_support::cli;

const CHILD: &str = "BAYLEAF_STALE_CACHE_CHILD";

type Change = (
    &'static str,
    &'static str,
    &'static str,
    &'static str,
    usize,
);

/// A name, a program, a text in it, the new text and the number of errors.
const CHANGES: &[Change] = &[
    (
        "cycle",
        "ghost function F(n: int): int { L(n); 0 }\nlemma L(n: int) { }\n",
        "L(n: int) { }",
        "L(n: int) { var y := F(n); }",
        2,
    ),
    (
        "cycle_by_method",
        "function G(n: nat): int { n } by method { var y := K(n); return n; }\nmethod K(n: nat) returns (r: int) { r := 0; }\n",
        "r := 0;",
        "r := G(n);",
        2,
    ),
    (
        "subset",
        "function K(): int { 7 }\ntype S = x: int | x > K() witness *\nlemma T(q: seq<S>) requires |q| == 1 { assert q[0] > 6; }\n",
        "{ 7 }",
        "{ 5 }",
        1,
    ),
    (
        "subset_B",
        "abstract module A {\n  function K(): int\n  type S = x: int | x > K() witness *\n}\nmodule B refines A {\n  function K(): int { 7 }\n  lemma T(q: seq<S>) requires |q| == 1 { assert q[0] > 6; }\n}\n",
        "{ 7 }",
        "{ 5 }",
        1,
    ),
    (
        "trait_A",
        "abstract module A {\n  trait T { method M() returns (r: int) ensures r > 0 }\n}\nmodule B refines A {\n  class C extends T { method M() returns (r: int) ensures r > 0 { r := 1; } }\n}\n",
        "r > 0 }\n}",
        "r > 5 }\n}",
        1,
    ),
    (
        "trait",
        "trait T { method M() returns (r: int) ensures r > 0 }\nclass C extends T { method M() returns (r: int) ensures r > 0 { r := 1; } }\n",
        "r > 0 }\n",
        "r > 5 }\n",
        1,
    ),
    (
        "trait_up",
        "trait S { method M() returns (r: int) ensures r > 0 }\ntrait T extends S { }\nclass C extends T { method M() returns (r: int) ensures r > 0 { r := 1; } }\n",
        "r > 0 }\n",
        "r > 5 }\n",
        1,
    ),
    (
        "contract_fn",
        "ghost function K(): int { 7 }\nmethod N() returns (r: int) ensures r == K() { r := 7; }\nmethod M() { var r := N(); assert r == 7; }\n",
        "{ 7 }\n",
        "{ 5 }\n",
        2,
    ),
    (
        "class_callee",
        "method N() returns (r: int) ensures r > 0\nclass C { method M() { var r := N(); assert r > 0; } }\n",
        "ensures r > 0",
        "ensures r >= 0",
        1,
    ),
    (
        "opaque_iface",
        "function K(): int { 7 }\nopaque function O(): int ensures O() == K() { K() }\nlemma L() { assert O() == 7; }\n",
        "{ 7 }\n",
        "{ 5 }\n",
        1,
    ),
    (
        "dispatch",
        "trait T { function F(): int }\nclass C extends T { constructor () { } function F(): int { 7 } }\nmethod M(c: C) { var t: T := c; assert t.F() == 7; }\n",
        "{ 7 }",
        "{ 5 }",
        1,
    ),
    (
        "default",
        "function K(): int { 7 }\nfunction D(x: int := K()): int { x }\nlemma L() { assert D() == 7; }\n",
        "{ 7 }\n",
        "{ 5 }\n",
        1,
    ),
    (
        "newtype_w",
        "function K(): int { 7 }\nnewtype S = x: int | x > K() witness 8\nmethod T(q: seq<S>) requires |q| == 1 { assert q[0] as int > 6; }\n",
        "{ 7 }\n",
        "{ 5 }\n",
        1,
    ),
    (
        "const",
        "const k: int := 7\ntype S = x: int | x > k witness *\nlemma T(s: S) { assert s > 6; }\n",
        ":= 7",
        ":= 5",
        1,
    ),
];

/// The cache root comes from the environment, so the runs are in a child process.
#[test]
fn a_change_makes_old_results_invalid() {
    struct TempDir(std::path::PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let guard = TempDir(std::env::temp_dir().join(format!("bayleaf_stale_{}", std::process::id())));
    let dir = &guard.0;
    fs::create_dir_all(dir).expect("create cache root");
    let output = Command::new(std::env::current_exe().expect("test binary"))
        .args(["--exact", "runs_with_one_cache", "--ignored"])
        .env(CHILD, dir)
        .env("BAYLEAF_CACHE_DIR", dir.join("cache"))
        .output()
        .expect("run child test");
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(
        output.status.success() && stdout.contains("1 passed"),
        "{stdout}"
    );
}

#[test]
#[ignore = "runs as a child of a_change_makes_old_results_invalid"]
fn runs_with_one_cache() {
    let Some(dir) = std::env::var_os(CHILD) else {
        return;
    };
    for (name, before, old, new, errors) in CHANGES {
        let path = std::path::Path::new(&dir).join(format!("{name}.dfy"));
        let args = ["verify", "--allow-warnings", &path.to_string_lossy()];
        let after = before.replacen(old, new, 1);
        assert_ne!(*before, after, "{name}");
        for (program, errors) in [(*before, 0), (&after, *errors)] {
            fs::write(&path, program).expect("write program");
            let (_, out) = cli(&args, None);
            assert!(
                out.contains(&format!("verified, {errors} error")),
                "{name}: {out}"
            );
        }
    }
}
