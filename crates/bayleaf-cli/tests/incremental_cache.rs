use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempCase {
    dir: PathBuf,
    cache_dir: PathBuf,
}

impl TempCase {
    fn new(name: &str) -> Self {
        let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "bayleaf_inc_cli_{name}_{}_{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        let cache_dir = dir.join("cache");
        fs::create_dir_all(&cache_dir).expect("create cache dir");
        Self { dir, cache_dir }
    }

    fn write(&self, rel: &str, content: &str) -> PathBuf {
        let path = self.dir.join(rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("create parent");
        }
        fs::write(&path, content).expect("write file");
        path
    }

    fn run(&self, args: &[&str]) -> (i32, String, String) {
        let bin = env!("CARGO_BIN_EXE_bayleaf");
        let output = Command::new(bin)
            .args(args)
            .env("BAYLEAF_CACHE_DIR", &self.cache_dir)
            .env("BAYLEAF_PROFILE", "1")
            .output()
            .expect("run bayleaf");
        let code = output.status.code().unwrap_or(-1);
        let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
        let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
        (code, stdout, stderr)
    }
}

impl Drop for TempCase {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn profile_field<'a>(stderr: &'a str, field: &str) -> Option<&'a str> {
    let line = stderr
        .lines()
        .find(|l| l.contains("\"profile\":\"bayleaf\""))?;
    Some(line.split_once(&format!("\"{field}\":"))?.1)
}

fn leading_number<T: std::str::FromStr>(s: &str) -> Option<T> {
    let digits: String = s.chars().take_while(char::is_ascii_digit).collect();
    digits.parse().ok()
}

fn parse_profile_u64(stderr: &str, field: &str) -> Option<u64> {
    leading_number(profile_field(stderr, field)?)
}

fn parse_profile_str<'a>(stderr: &'a str, field: &str) -> Option<&'a str> {
    let value = profile_field(stderr, field)?.strip_prefix('"')?;
    value.split_once('"').map(|(v, _)| v)
}

fn json_line(stdout: &str) -> &str {
    stdout
        .lines()
        .find(|l| l.starts_with("{\"version\""))
        .expect("json log line")
}

fn find_member_line(json_txt: &str, name: &str) -> Option<usize> {
    let needle = format!("\"name\":\"{name}\"");
    let rest = json_txt.split_once(&needle)?.1;
    let line_part = rest.split_once("\"line\":")?.1;
    leading_number(line_part)
}

fn verify_file(case: &TempCase, file: &Path, extra: &[&str]) -> (i32, String, String) {
    let path_s = file.to_string_lossy().into_owned();
    let mut args = vec!["verify", "--log-format:json;LogFileName=-"];
    args.extend_from_slice(extra);
    args.push(&path_s);
    case.run(&args)
}

#[test]
fn tier1_warm_hit_is_byte_identical_for_pass_and_fail_and_no_cache_bypasses() {
    let case = TempCase::new("tier1");
    let ok_file = case.write(
        "ok.dfy",
        "method M(x: int) returns (y: int)\n  ensures y == x + 1\n{\n  y := x + 1;\n}\n",
    );
    let (c1, out1, err1) = verify_file(&case, &ok_file, &[]);
    assert_eq!(c1, 0, "out={out1}\nerr={err1}");
    assert_ne!(parse_profile_str(&err1, "cache_tier"), Some("program"));

    let (c2, out2, err2) = verify_file(&case, &ok_file, &[]);
    assert_eq!(c2, 0);
    assert_eq!(parse_profile_str(&err2, "cache_tier"), Some("program"));
    assert_eq!(out1, out2, "warm stdout must be byte-identical");

    let (c3, out3, err3) = verify_file(&case, &ok_file, &["--no-cache"]);
    assert_eq!(c3, 0);
    assert_ne!(parse_profile_str(&err3, "cache_tier"), Some("program"));
    assert_eq!(
        parse_profile_u64(&err3, "inc_hits"),
        Some(0),
        "no-cache must bypass Tier 2: err={err3}"
    );
    assert_eq!(
        parse_profile_u64(&err3, "vc_cache_hits"),
        Some(0),
        "no-cache must bypass Tier 3: err={err3}"
    );
    assert!(out3.contains("1 verified, 0 errors"));

    let fail_file = case.write(
        "fail.dfy",
        "method Bad(x: int) returns (y: int)\n  ensures y > x\n{\n  y := x;\n}\n",
    );
    let (fc1, fout1, ferr1) = verify_file(&case, &fail_file, &[]);
    assert_eq!(fc1, 4, "out={fout1}");
    assert_ne!(parse_profile_str(&ferr1, "cache_tier"), Some("program"));
    let (fc2, fout2, ferr2) = verify_file(&case, &fail_file, &[]);
    assert_eq!(fc2, 4);
    assert_eq!(parse_profile_str(&ferr2, "cache_tier"), Some("program"));
    assert_eq!(fout1, fout2, "warm failing stdout must be byte-identical");
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn tier1_replays_parser_and_resolver_warnings_with_the_exit_code() {
    let case = TempCase::new("warnings");
    // Each program has a warning of the parser; the others are of the resolver.
    let semicolon = "Warning: deprecated style: a semi-colon is not needed here";
    let assume = "Warning: program contains an assume statement (to suppress this warning, annotate the statement with {:axiom})";
    case.write("lib.dfy", "method L(x: int)\n  requires x == 1;\n{ }\n");
    let main = case.write(
        "main.dfy",
        "include \"lib.dfy\"\nmethod M()\n  ensures true;\n{\n  assume false;\n}\n",
    );
    let failing = case.write(
        "failing.dfy",
        "method F(x: int)\n  requires x == 1;\n{\n  assume x > 0;\n  assert x == 2;\n}\n",
    );
    for (file, flags, exit, semicolons) in [
        (&main, &[][..], 2, 2),
        (&main, &["--allow-warnings"][..], 0, 2),
        (&main, &["--allow-deprecation"][..], 2, 0),
        (
            &main,
            &["--allow-deprecation", "--allow-warnings"][..],
            0,
            0,
        ),
        (&failing, &[][..], 4, 1),
    ] {
        let (code1, out1, err1) = verify_file(&case, file, flags);
        assert_eq!(code1, exit, "{flags:?} out={out1}");
        assert_eq!(
            out1.matches(semicolon).count(),
            semicolons,
            "{flags:?} out={out1}"
        );
        assert_eq!(out1.matches(assume).count(), 1, "{flags:?} out={out1}");
        assert_ne!(parse_profile_str(&err1, "cache_tier"), Some("program"));

        let (code2, out2, err2) = verify_file(&case, file, flags);
        assert_eq!(parse_profile_str(&err2, "cache_tier"), Some("program"));
        assert_eq!((code2, out2), (code1, out1), "{flags:?}");
    }
}

#[test]
fn editing_included_file_invalidates_tier1() {
    let case = TempCase::new("include");
    let lib = case.write("lib.dfy", "function Inc(x: int): int { x + 1 }\n");
    let main = case.write(
        "main.dfy",
        "include \"lib.dfy\"\nmethod Main(x: int)\n{\n  assert Inc(x) == x + 1;\n}\n",
    );
    let (c1, out1, _) = verify_file(&case, &main, &[]);
    assert_eq!(c1, 0, "out={out1}");
    let (c2, _, err2) = verify_file(&case, &main, &[]);
    assert_eq!(c2, 0);
    assert_eq!(parse_profile_str(&err2, "cache_tier"), Some("program"));

    fs::write(&lib, "function Inc(x: int): int { x + 2 }\n").expect("edit lib");
    let (c3, out3, err3) = verify_file(&case, &main, &[]);
    assert_eq!(c3, 4, "editing include must invalidate Tier 1: out={out3}");
    assert_ne!(parse_profile_str(&err3, "cache_tier"), Some("program"));
}

#[test]
fn comments_keep_tier2_hits_and_update_line_numbers() {
    let case = TempCase::new("comments");
    let f = case.write(
        "m.dfy",
        "method A(x: int) returns (y: int)\n  ensures y == x + 1\n{\n  y := x + 1;\n}\n",
    );
    let (c1, out1, _) = verify_file(&case, &f, &[]);
    assert_eq!(c1, 0, "out={out1}");
    let line1 = find_member_line(json_line(&out1), "A").expect("line 1");

    // Prepend 3 blank/comment lines — Tier 1 misses (bytes changed), Tier 2 hits (span-free).
    fs::write(
        &f,
        "// c1\n// c2\n\nmethod A(x: int) returns (y: int)\n  ensures y == x + 1\n{\n  y := x + 1;\n}\n",
    )
    .expect("rewrite");
    let (c2, out2, err2) = verify_file(&case, &f, &[]);
    assert_eq!(c2, 0, "out={out2}\nerr={err2}");
    assert_ne!(parse_profile_str(&err2, "cache_tier"), Some("program"));
    assert_eq!(parse_profile_u64(&err2, "inc_hits"), Some(1), "err={err2}");
    assert_eq!(
        parse_profile_u64(&err2, "inc_misses"),
        Some(0),
        "err={err2}"
    );
    let line2 = find_member_line(json_line(&out2), "A").expect("line 2");
    assert_eq!(
        line2,
        line1 + 3,
        "JSON log line numbers must reflect new lines"
    );
}

#[test]
fn editing_one_method_body_re_verifies_only_that_method() {
    let case = TempCase::new("one_method");
    let f = case.write(
        "four.dfy",
        r"method M1(x: int) returns (y: int) ensures y == x + 1 { y := x + 1; }
method M2(x: int) returns (y: int) ensures y == x + 2 { y := x + 2; }
method M3(x: int) returns (y: int) ensures y == x + 3 { y := x + 3; }
method M4(x: int) returns (y: int) ensures y == x + 4 { y := x + 4; }
",
    );
    let (c1, out1, _) = verify_file(&case, &f, &[]);
    assert_eq!(c1, 0, "out={out1}");

    fs::write(
        &f,
        r"method M1(x: int) returns (y: int) ensures y == x + 1 { y := x + 1; }
method M2(x: int) returns (y: int) ensures y == x + 2 { var t := x + 1; y := t + 1; }
method M3(x: int) returns (y: int) ensures y == x + 3 { y := x + 3; }
method M4(x: int) returns (y: int) ensures y == x + 4 { y := x + 4; }
",
    )
    .expect("edit M2");
    let (c2, out2, err2) = verify_file(&case, &f, &[]);
    assert_eq!(c2, 0, "out={out2}\nerr={err2}");
    assert_eq!(parse_profile_u64(&err2, "inc_hits"), Some(3), "err={err2}");
    assert_eq!(
        parse_profile_u64(&err2, "inc_misses"),
        Some(1),
        "err={err2}"
    );
    assert!(out2.contains("4 verified, 0 errors"));
}

#[test]
fn callee_ensures_change_invalidates_caller() {
    let case = TempCase::new("callee_ensures");
    let f = case.write(
        "c.dfy",
        r"method Callee(x: int) returns (y: int)
  ensures y > x
{
  y := x + 1;
}
method Caller(x: int)
{
  var r := Callee(x);
  assert r > x;
}
",
    );
    assert_eq!(verify_file(&case, &f, &[]).0, 0);

    fs::write(
        &f,
        r"method Callee(x: int) returns (y: int)
  ensures y >= x
{
  y := x + 1;
}
method Caller(x: int)
{
  var r := Callee(x);
  assert r > x;
}
",
    )
    .expect("weaken ensures");
    let (c2, out2, _) = verify_file(&case, &f, &[]);
    assert_eq!(
        c2, 4,
        "weakened callee ensures must fail caller: out={out2}"
    );
}

#[test]
fn transparent_function_body_change_invalidates_caller() {
    let case = TempCase::new("trans_fn");
    let f = case.write(
        "f.dfy",
        r"function F(x: int): int { x + 1 }
method Caller(x: int)
{
  assert F(x) == x + 1;
}
",
    );
    assert_eq!(verify_file(&case, &f, &[]).0, 0);

    fs::write(
        &f,
        r"function F(x: int): int { x + 2 }
method Caller(x: int)
{
  assert F(x) == x + 1;
}
",
    )
    .expect("edit F body");
    let (c2, out2, _) = verify_file(&case, &f, &[]);
    assert_eq!(c2, 4, "out={out2}");
}

#[test]
fn opaque_function_body_change_only_invalidates_revealing_caller() {
    let case = TempCase::new("opaque_fn");
    let f = case.write(
        "o.dfy",
        r"opaque function Secret(x: int): int
  ensures Secret(x) >= x
{
  x + 1
}
method NoReveal(x: int)
{
  assert Secret(x) >= x;
}
method WithReveal(x: int)
{
  reveal Secret();
  assert Secret(x) == x + 1;
}
",
    );
    let (c1, out1, err1) = verify_file(&case, &f, &[]);
    assert_eq!(c1, 0, "out={out1}\nerr={err1}");

    fs::write(
        &f,
        r"opaque function Secret(x: int): int
  ensures Secret(x) >= x
{
  x + 2
}
method NoReveal(x: int)
{
  assert Secret(x) >= x;
}
method WithReveal(x: int)
{
  reveal Secret();
  assert Secret(x) == x + 1;
}
",
    )
    .expect("edit Secret body");
    let (c2, out2, err2) = verify_file(&case, &f, &[]);
    assert_eq!(c2, 4, "WithReveal must fail: out={out2}\nerr={err2}");
    // NoReveal must stay a Tier 2 hit while Secret + WithReveal miss!
    let hits = parse_profile_u64(&err2, "inc_hits").unwrap_or(0);
    assert!(hits >= 1, "NoReveal should remain a Tier 2 hit: err={err2}");
}

#[test]
fn subset_type_change_invalidates_dependent_members() {
    let case = TempCase::new("subset");
    let f = case.write(
        "s.dfy",
        r"type Pos = x: int | x > 0 witness 1
method Check(p: Pos)
{
  assert p > 0;
}
",
    );
    assert_eq!(verify_file(&case, &f, &[]).0, 0);

    fs::write(
        &f,
        r"type Pos = x: int | x >= 0 witness 0
method Check(p: Pos)
{
  assert p > 0;
}
",
    )
    .expect("weaken Pos");
    let (c2, out2, _) = verify_file(&case, &f, &[]);
    assert_eq!(c2, 4, "weakening subset type must fail Check: out={out2}");
}

#[test]
fn type_synonyms_hash_deterministically_across_comment_edits() {
    let case = TempCase::new("synonyms");
    let src = r"type A = int
type B = seq<int>
type C = (int, bool)
method M1(x: A) returns (y: A) ensures y == x + 1 { y := x + 1; }
method M2(s: B, p: C) returns (n: A) ensures n == |s| + p.0 { n := |s| + p.0; }
";
    let f = case.write("syn.dfy", src);
    let (c1, out1, err1) = verify_file(&case, &f, &[]);
    assert_eq!(c1, 0, "out={out1}\nerr={err1}");

    // Multiple comment edits exercise independent processes with randomized HashMap seeds.
    for i in 0..3 {
        fs::write(&f, format!("// comment {i}\n{src}")).expect("write comment");
        let (c2, out2, err2) = verify_file(&case, &f, &[]);
        assert_eq!(c2, 0, "iter={i} out={out2}\nerr={err2}");
        assert_eq!(
            parse_profile_u64(&err2, "inc_hits"),
            Some(2),
            "iter={i} err={err2}"
        );
        assert_eq!(
            parse_profile_u64(&err2, "inc_misses"),
            Some(0),
            "iter={i} err={err2}"
        );
    }
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn a_filtered_success_cannot_verify_the_unfiltered_member() {
    let case = TempCase::new("only");
    let file = case.write(
        "only.dfy",
        "method M(x: int) requires x >= 1 { assert {:only} x >= 0; assert false; }",
    );
    let (code, out, _) = verify_file(&case, &file, &["--allow-warnings"]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("1 verified, 0 errors"), "{out}");

    fs::write(
        &file,
        "method M(x: int) requires x >= 1 { assert x >= 0; assert false; }",
    )
    .expect("remove filter");
    let (code, out, err) = verify_file(&case, &file, &["--allow-warnings"]);
    assert_eq!(code, 4, "{out}");
    assert_eq!(parse_profile_u64(&err, "inc_hits"), Some(0), "{err}");
    assert!(out.contains("0 verified, 1 error"), "{out}");
}

#[test]
fn diagnostics_use_the_input_path_in_each_working_directory() {
    let case = TempCase::new("paths");
    let file = case.write("sub/only.dfy", "method M() { assume true; }");
    let file = fs::canonicalize(file).expect("absolute path as seen by the child");
    #[cfg(unix)]
    std::os::unix::fs::symlink(&file, case.dir.join("alias.dfy")).expect("symlink");
    for (cwd, input, shown) in [
        (case.dir.as_path(), file.as_path(), "sub/only.dfy"),
        (file.parent().expect("parent"), file.as_path(), "only.dfy"),
        #[cfg(unix)]
        (case.dir.as_path(), Path::new("./alias.dfy"), "alias.dfy"),
    ] {
        let result = Command::new(env!("CARGO_BIN_EXE_bayleaf"))
            .current_dir(cwd)
            .args(["verify", "--allow-warnings", "--show-snippets:false"])
            .arg(input)
            .env("BAYLEAF_CACHE_DIR", &case.cache_dir)
            .output()
            .expect("run bayleaf");
        let out = String::from_utf8(result.stdout).expect("stdout");
        assert!(result.status.success(), "{out}");
        assert!(
            out.starts_with(&format!(
                "{shown}(1,13): Warning: program contains an assume statement"
            )),
            "{out}"
        );
    }
}
