use std::fs;

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

fn run(args: &[&str], stdin: Option<&str>) -> (ExitValue, String) {
    let mut args = args.to_vec();
    if args.contains(&"rs") {
        // Dafny's Rust backend rejects each program without this option.
        args.push("--enforce-determinism");
    }
    let opts = parse_cli_args(&args).expect("parse args");
    let mut out = Vec::new();
    let exit = run_with_options(&opts, stdin.map(str::to_owned), &mut out);
    (exit, String::from_utf8_lossy(&out).into_owned())
}

struct TempDir(std::path::PathBuf);
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn codegen_translate_emits_all_six_targets() {
    let src = r#"
datatype Option<T> = None | Some(value: T)

function Double(x: int): int {
  x * 2
}

method Main() {
  var o := Some(Double(21));
  print "val=", o, "\n";
}
"#;
    let guard = TempDir(std::env::temp_dir().join(format!("bayleaf_cg_tr_{}", std::process::id())));
    let dir = &guard.0;
    let _ = fs::create_dir_all(dir);
    let in_file = dir.join("prog.dfy");
    fs::write(&in_file, src).expect("write prog.dfy");
    let in_s = in_file.to_string_lossy().into_owned();

    for (target, ext, marker) in [
        ("rs", "rs", "fn Double"),
        ("js", "js", "function Double"),
        ("py", "py", "def Double"),
        ("go", "go", "func Double"),
        ("cs", "cs", "Double("),
        ("java", "java", "Double("),
    ] {
        let out_file = dir.join(format!("out_{target}.{ext}"));
        let out_s = out_file.to_string_lossy().into_owned();
        let (exit, out) = run(
            &["translate", target, "--no-verify", "-o", &out_s, &in_s],
            None,
        );
        assert_eq!(exit, ExitValue::Success, "translate {target} failed: {out}");
        let code_file = match target {
            "rs" => dir.join("out_rs-rust/src/out_rs.rs"),
            "py" => dir.join("out_py-py/__main__.py"),
            "go" => dir.join("out_go-go/src/out_go.go"),
            "java" => dir.join("out_java-java/out_java.java"),
            _ => out_file,
        };
        let code = fs::read_to_string(&code_file).expect("read translated code");
        assert!(
            code.contains(marker),
            "target {target} missing '{marker}' in:\n{code}"
        );
    }
}

#[test]
fn codegen_run_executes_identically_on_all_six_targets() {
    let src = r#"
function Fib(n: nat): nat
  decreases n
{
  if n < 2 then n else Fib(n - 1) + Fib(n - 2)
}

function FastSum(n: nat): nat
  ensures FastSum(n) == n * (n + 1) / 2
{
  n * (n + 1) / 2
} by method {
  var acc := 0;
  var i := 1;
  while i <= n {
    acc := acc + i;
    i := i + 1;
  }
  return acc;
}

class Counter {
  var count: int
  constructor () { count := 0; }
  method Inc(delta: int)
    modifies this
  {
    count := count + delta;
  }
}

method Main() {
  print "Hello, Dafny! ", true, " ", -7 / 3, " ", -7 % 3, "\n";
  print "Fib(7)=", Fib(7), " Sum(5)=", FastSum(5), "\n";
  var c := new Counter();
  c.Inc(10);
  c.Inc(5);
  print "Counter=", c.count, "\n";
  var arr := new int[3](_ => 4);
  arr[1] := 9;
  print "Arr=", arr[0], ",", arr[1], ",", arr.Length, "\n";
}
"#;
    let expected = "\nDafny program verifier did not attempt verification\nHello, Dafny! true -3 2\nFib(7)=13 Sum(5)=15\nCounter=15\nArr=4,9,3\n";

    for target in ["rs", "js", "py", "java", "cs", "go"] {
        let (exit, out_s) = run(
            &["run", "--no-verify", "--target", target, "--stdin"],
            Some(src),
        );
        assert_eq!(exit, ExitValue::Success, "target={target}, out={out_s}");
        assert_eq!(out_s, expected, "target={target}");
    }

    let dt_src = r#"
datatype Boxed<T> = Empty | Full(val: T)

method Main() {
  var x := Full(42);
  var y: int := match x case Empty => 0 case Full(v) => v + 1;
  var s := [10, 20, 30];
  var t := {1, 2, 2};
  var m := map[7 := 77];
  print y, " ", x.Full?, " ", x.val, " ", |s|, " ", s[1], " ", |t|, " ", m[7], "\n";
}
"#;
    for target in ["rs", "js", "py", "cs", "java", "go"] {
        let (exit, out_s) = run(
            &["run", "--no-verify", "--target", target, "--stdin"],
            Some(dt_src),
        );
        assert_eq!(exit, ExitValue::Success, "target={target}, out={out_s}");
        assert_eq!(
            out_s, "\nDafny program verifier did not attempt verification\n43 true 42 3 20 2 77\n",
            "target={target}"
        );
    }
}

#[test]
fn codegen_expect_failure_and_verify_gate() {
    let expect_src = r#"
method Main() {
  expect 1 + 1 == 3, "math broke";
}
"#;
    for (target, shown) in [("rs", "\nLeft:\n2\nRight:\n3"), ("js", "math broke")] {
        let (exit, out_s) = run(
            &["run", "--no-verify", "--target", target, "--stdin"],
            Some(expect_src),
        );
        assert_eq!(
            exit,
            ExitValue::CompileError,
            "target={target}, out={out_s}"
        );
        assert!(out_s.contains(shown), "target={target}, out={out_s}");
    }

    let bad_verify_src = r#"
method Main()
  ensures false
{
  print "should not run\n";
}
"#;
    let (exit, v_out) = run(
        &["run", "--no-cache", "--target", "rs", "--stdin"],
        Some(bad_verify_src),
    );
    assert_eq!(exit, ExitValue::VerificationError, "{v_out}");
    assert!(
        !v_out.contains("should not run"),
        "must abort before execution on verification failure"
    );
}

#[test]
#[allow(clippy::literal_string_with_formatting_args)]
fn codegen_build_and_test_command() {
    let prog_src = r#"
method Main() {
  print "Built OK!\n";
}
"#;
    let guard =
        TempDir(std::env::temp_dir().join(format!("bayleaf_cg_bin_{}", std::process::id())));
    let dir = &guard.0;
    let _ = fs::create_dir_all(dir);
    let dfy_path = dir.join("hello.dfy");
    let bin_path = dir.join("hello_bin");
    fs::write(&dfy_path, prog_src).expect("write hello.dfy");

    let (exit, build_out) = run(
        &[
            "build",
            "--no-verify",
            "-t",
            "rs",
            "-o",
            &bin_path.to_string_lossy(),
            &dfy_path.to_string_lossy(),
        ],
        None,
    );
    assert_eq!(exit, ExitValue::Success, "build out={build_out}");
    let run_out = std::process::Command::new(&bin_path)
        .output()
        .expect("exec built binary");
    assert!(run_out.status.success());
    assert_eq!(String::from_utf8_lossy(&run_out.stdout), "Built OK!\n");
    drop(guard);

    let test_src = r#"
method {:test} PassingTest() {
  expect 2 + 2 == 4;
}

method {:test} FailingTest() {
  expect 2 + 2 == 5, "bad sum";
}
"#;
    for (target, shown) in [
        ("rs", "FailingTest: \nLeft:\n4\nRight:\n5"),
        ("js", "FailingTest: FAILED\n\t"),
    ] {
        let (exit, ps) = run(
            &[
                "test",
                "--no-verify",
                "-t",
                target,
                "--methods-to-test",
                "^Pass.*Test$",
                "--stdin",
            ],
            Some(test_src),
        );
        assert_eq!(exit, ExitValue::Success, "target={target}, out={ps}");
        assert!(ps.contains("PassingTest: PASSED\n"), "out={ps}");
        assert!(!ps.contains("FailingTest"), "out={ps}");

        let (exit, fs_out) = run(
            &["test", "--no-verify", "-t", target, "--stdin"],
            Some(test_src),
        );
        assert_eq!(
            exit,
            ExitValue::CompileError,
            "target={target}, out={fs_out}"
        );
        assert!(fs_out.contains("PassingTest: PASSED\n"), "out={fs_out}");
        assert!(fs_out.contains(shown), "out={fs_out}");
    }
}

#[test]
fn codegen_run_cs_executes_with_dotnet_or_reports_hint() {
    let has_dotnet = [
        "/opt/homebrew/opt/dotnet/bin/dotnet",
        "/opt/homebrew/opt/dotnet@8/bin/dotnet",
        "/opt/homebrew/bin/dotnet",
        "/usr/local/share/dotnet/dotnet",
    ]
    .iter()
    .any(|p| std::path::Path::new(p).is_file())
        || std::env::var_os("PATH")
            .is_some_and(|paths| std::env::split_paths(&paths).any(|d| d.join("dotnet").is_file()));
    let (exit, msg) = run(
        &["run", "--no-verify", "-t", "cs", "--stdin"],
        Some("method Main() { print \"hi\\n\"; }"),
    );
    if has_dotnet {
        assert_eq!(exit, ExitValue::Success, "msg={msg}");
        assert!(msg.ends_with("verification\nhi\n"), "msg={msg}");
    } else {
        assert_eq!(exit, ExitValue::CompileError, "msg={msg}");
        assert!(msg.contains("build cs"), "msg={msg}");
    }
}
