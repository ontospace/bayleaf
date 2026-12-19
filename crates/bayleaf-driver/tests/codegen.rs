use std::fs;

use bayleaf_core::{ExitValue, parse_cli_args};
use bayleaf_driver::run_with_options;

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
    let dir = std::env::temp_dir().join(format!("bayleaf_cg_tr_{}", std::process::id()));
    let _ = fs::create_dir_all(&dir);
    let in_file = dir.join("prog.dfy");
    fs::write(&in_file, src).expect("write prog.dfy");
    let in_s = in_file.to_string_lossy().into_owned();

    for (target, ext, marker) in [
        ("rs", "rs", "fn Double"),
        ("js", "js", "function Double"),
        ("py", "py", "def Double"),
        ("go", "go", "func Double"),
        ("cs", "cs", "Double("),
        ("java", "java", "public static BigInteger d_Double"),
    ] {
        let out_file = dir.join(format!("out_{target}.{ext}"));
        let out_s = out_file.to_string_lossy().into_owned();
        let opts = parse_cli_args(["translate", target, "--no-verify", "-o", &out_s, &in_s])
            .expect("parse translate");
        let mut out = Vec::new();
        assert_eq!(
            run_with_options(&opts, None, &mut out),
            ExitValue::Success,
            "translate {target} failed: {}",
            String::from_utf8_lossy(&out)
        );
        let code = fs::read_to_string(&out_file).expect("read translated code");
        assert!(
            code.contains(marker),
            "target {target} missing '{marker}' in:\n{code}"
        );
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn codegen_run_executes_identically_on_rs_js_py_java() {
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
  method Inc(delta: int)
    modifies this
  {
    count := count + delta;
  }
}

method Main() {
  print "Hello, Dafny! ", true, " ", -7 / 3, " ", -7 % 3, "\n";
  print "Fib(7)=", Fib(7), " Sum(5)=", FastSum(5), "\n";
  var c := new Counter;
  c.Inc(10);
  c.Inc(5);
  print "Counter=", c.count, "\n";
  var arr := new int[3](_ => 4);
  arr[1] := 9;
  print "Arr=", arr[0], ",", arr[1], ",", arr.Length, "\n";
}
"#;
    let expected = "Hello, Dafny! true -3 2\nFib(7)=13 Sum(5)=15\nCounter=15\nArr=4,9,3\n";

    for target in ["rs", "js", "py", "java", "cs"] {
        let opts = parse_cli_args(["run", "--no-verify", "--target", target, "--stdin"])
            .expect("parse run");
        let mut out = Vec::new();
        let exit = run_with_options(&opts, Some(src.to_owned()), &mut out);
        let out_s = String::from_utf8_lossy(&out);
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
    for target in ["rs", "js", "py", "cs"] {
        let opts = parse_cli_args(["run", "--no-verify", "--target", target, "--stdin"])
            .expect("parse dt run");
        let mut out = Vec::new();
        let exit = run_with_options(&opts, Some(dt_src.to_owned()), &mut out);
        let out_s = String::from_utf8_lossy(&out);
        assert_eq!(exit, ExitValue::Success, "target={target}, out={out_s}");
        assert_eq!(out_s, "43 true 42 3 20 2 77\n", "target={target}");
    }
}

#[test]
fn codegen_expect_failure_and_verify_gate() {
    let expect_src = r#"
method Main() {
  expect 1 + 1 == 3, "math broke";
}
"#;
    for target in ["rs", "js"] {
        let opts = parse_cli_args(["run", "--no-verify", "--target", target, "--stdin"])
            .expect("parse expect");
        let mut out = Vec::new();
        let exit = run_with_options(&opts, Some(expect_src.to_owned()), &mut out);
        let out_s = String::from_utf8_lossy(&out);
        assert_eq!(exit, ExitValue::DafnyError, "target={target}, out={out_s}");
        assert!(out_s.contains("math broke"), "target={target}, out={out_s}");
    }

    let bad_verify_src = r#"
method Main()
  ensures false
{
  print "should not run\n";
}
"#;
    let opts_verify =
        parse_cli_args(["run", "--no-cache", "--target", "rs", "--stdin"]).expect("parse");
    let mut v_out = Vec::new();
    assert_eq!(
        run_with_options(&opts_verify, Some(bad_verify_src.to_owned()), &mut v_out),
        ExitValue::VerificationError
    );
    assert!(
        !String::from_utf8_lossy(&v_out).contains("should not run"),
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
    let dir = std::env::temp_dir().join(format!("bayleaf_cg_bin_{}", std::process::id()));
    let _ = fs::create_dir_all(&dir);
    let dfy_path = dir.join("hello.dfy");
    let bin_path = dir.join("hello_bin");
    fs::write(&dfy_path, prog_src).expect("write hello.dfy");

    let opts_build = parse_cli_args([
        "build",
        "--no-verify",
        "-t",
        "rs",
        "-o",
        &bin_path.to_string_lossy(),
        &dfy_path.to_string_lossy(),
    ])
    .expect("parse build");
    let mut build_out = Vec::new();
    assert_eq!(
        run_with_options(&opts_build, None, &mut build_out),
        ExitValue::Success,
        "build out={}",
        String::from_utf8_lossy(&build_out)
    );
    let run_out = std::process::Command::new(&bin_path)
        .output()
        .expect("exec built binary");
    assert!(run_out.status.success());
    assert_eq!(String::from_utf8_lossy(&run_out.stdout), "Built OK!\n");
    let _ = fs::remove_dir_all(&dir);

    let test_src = r#"
method {:test} PassingTest() {
  expect 2 + 2 == 4;
}

method {:test} FailingTest() {
  expect 2 + 2 == 5, "bad sum";
}
"#;
    for target in ["rs", "js"] {
        let pass_only = parse_cli_args([
            "test",
            "--no-verify",
            "-t",
            target,
            "--filter-symbol",
            "Passing",
            "--stdin",
        ])
        .expect("parse filtered test");
        let mut pass_out = Vec::new();
        assert_eq!(
            run_with_options(&pass_only, Some(test_src.to_owned()), &mut pass_out),
            ExitValue::Success,
            "target={target}, out={}",
            String::from_utf8_lossy(&pass_out)
        );
        let ps = String::from_utf8_lossy(&pass_out);
        assert!(ps.contains("PASS PassingTest"), "out={ps}");
        assert!(ps.contains("1 passed, 0 failed"), "out={ps}");

        let all_tests =
            parse_cli_args(["test", "--no-verify", "-t", target, "--stdin"]).expect("parse tests");
        let mut fail_out = Vec::new();
        assert_eq!(
            run_with_options(&all_tests, Some(test_src.to_owned()), &mut fail_out),
            ExitValue::DafnyError
        );
        let fs_out = String::from_utf8_lossy(&fail_out);
        assert!(fs_out.contains("FAIL FailingTest"), "out={fs_out}");
        assert!(fs_out.contains("1 passed, 1 failed"), "out={fs_out}");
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
    let opts = parse_cli_args(["run", "--no-verify", "-t", "cs", "--stdin"]).expect("parse cs");
    let mut out = Vec::new();
    let exit = run_with_options(
        &opts,
        Some("method Main() { print \"hi\\n\"; }".to_owned()),
        &mut out,
    );
    let msg = String::from_utf8_lossy(&out);
    if has_dotnet {
        assert_eq!(exit, ExitValue::Success, "msg={msg}");
        assert_eq!(msg, "hi\n", "msg={msg}");
    } else {
        assert_eq!(exit, ExitValue::CompileError, "msg={msg}");
        assert!(msg.contains("build cs"), "msg={msg}");
    }
}
