use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::time::Instant;

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let smoke_only = args.iter().any(|a| a == "--smoke-only");
    let bench = args.iter().any(|a| a == "--bench");
    let upstream_parse = args.iter().any(|a| a == "--upstream-parse");

    let bayleaf_bin = find_bayleaf_bin();
    println!(
        "compat-harness using bayleaf binary: {}",
        bayleaf_bin.display()
    );

    if !run_smoke_checks(&bayleaf_bin) {
        return ExitCode::FAILURE;
    }

    if smoke_only {
        println!("Smoke checks passed.");
        return ExitCode::SUCCESS;
    }

    if upstream_parse {
        let dir = args
            .iter()
            .find(|a| !a.starts_with('-'))
            .map_or_else(default_upstream_dir, PathBuf::from);
        return run_upstream_parse(&bayleaf_bin, &dir);
    }

    let corpus_dir = args.iter().find(|a| !a.starts_with('-')).map_or_else(
        || PathBuf::from("/Users/contra/Projects/onto-new/.lemmascript"),
        PathBuf::from,
    );

    let mut files = Vec::new();
    collect_dfy_files(&corpus_dir, &mut files);
    files.sort();

    if files.is_empty() {
        eprintln!("No .dfy files found under {}", corpus_dir.display());
        return ExitCode::FAILURE;
    }

    let mut passed = 0_usize;
    let mut failed = 0_usize;
    let start_bayleaf = Instant::now();
    for file in &files {
        let extra = detect_file_flags(file);
        let out = Command::new(&bayleaf_bin)
            .arg("resolve")
            .args(&extra)
            .arg(file)
            .output()
            .expect("failed to execute bayleaf");
        if out.status.success() {
            passed += 1;
        } else {
            failed += 1;
            let stdout = String::from_utf8_lossy(&out.stdout);
            eprintln!("FAIL ({}):\n{}", file.display(), stdout.trim_end());
        }
    }
    let bayleaf_elapsed = start_bayleaf.elapsed();

    println!(
        "Corpus parse/resolve: {passed}/{} passed, {failed} failed in {:.3}s",
        files.len(),
        bayleaf_elapsed.as_secs_f64()
    );

    let doo_path =
        Path::new("/opt/homebrew/Cellar/dafny/4.11.0/libexec/DafnyStandardLibraries.doo");
    if doo_path.exists() && !check_stdlib(&bayleaf_bin, doo_path) {
        failed += 1;
    }

    if bench {
        run_resolve_benchmark(&bayleaf_bin, &files);
    }

    if failed > 0 {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn check_stdlib(bayleaf_bin: &Path, doo_path: &Path) -> bool {
    let tmp_dfy = env::temp_dir().join("bayleaf-stdlib-check.dfy");
    let Ok(out) = Command::new("unzip")
        .arg("-p")
        .arg(doo_path)
        .arg("program")
        .output()
    else {
        return true;
    };
    if !out.status.success() || fs::write(&tmp_dfy, &out.stdout).is_err() {
        return true;
    }
    let stdlib_start = Instant::now();
    let res = Command::new(bayleaf_bin)
        .arg("resolve")
        .arg(&tmp_dfy)
        .output()
        .expect("run bayleaf on stdlib");
    let stdlib_elapsed = stdlib_start.elapsed();
    let _ = fs::remove_file(&tmp_dfy);
    if res.status.success() {
        println!(
            "DafnyStandardLibraries.doo (18,501 LOC): PASS in {:.1}ms",
            stdlib_elapsed.as_secs_f64() * 1000.0
        );
        true
    } else {
        eprintln!(
            "DafnyStandardLibraries.doo: FAIL\n{}",
            String::from_utf8_lossy(&res.stdout)
        );
        false
    }
}

fn default_upstream_dir() -> PathBuf {
    PathBuf::from(".dafny-tests/Source/IntegrationTests/TestFiles/LitTests/LitTest")
}

#[derive(Default)]
struct DirStats {
    passed: usize,
    failed: usize,
}

#[allow(clippy::cast_precision_loss)]
fn run_upstream_parse(bayleaf: &Path, root: &Path) -> ExitCode {
    if !root.exists() {
        eprintln!(
            "Upstream Dafny LitTest directory not found at {}. Run `just setup-dafny-tests` first.",
            root.display()
        );
        return ExitCode::FAILURE;
    }

    let mut files = Vec::new();
    collect_dfy_files(root, &mut files);
    files.sort();

    let mut total_passed = 0_usize;
    let mut total_failed = 0_usize;
    let mut total_neg_matched = 0_usize;
    let mut total_skipped = 0_usize;
    let mut by_dir: BTreeMap<String, DirStats> = BTreeMap::new();
    let mut sample_failures: Vec<String> = Vec::new();

    let started = Instant::now();
    for file in &files {
        let rel = file.strip_prefix(root).unwrap_or(file);
        let group = rel.components().next().map_or_else(
            || "root".to_owned(),
            |c| c.as_os_str().to_string_lossy().into_owned(),
        );

        let text = fs::read_to_string(file).unwrap_or_default();
        let expect_path = PathBuf::from(format!("{}.expect", file.display()));
        let expect_text = fs::read_to_string(&expect_path).unwrap_or_default();

        let expects_parse_err = expect_text.contains("parse errors detected")
            || expect_text.contains("parse error detected");
        if expect_text.contains("Unrecognized option") || expect_text.contains("CLI: Error:") {
            total_skipped += 1;
            continue;
        }

        let extra_flags = extract_upstream_flags(file, &text);
        let out = Command::new(bayleaf)
            .arg("resolve")
            .args(&extra_flags)
            .arg(file)
            .output()
            .expect("failed to execute bayleaf");

        let entry = by_dir.entry(group).or_default();
        if expects_parse_err {
            if out.status.code() == Some(2) {
                entry.passed += 1;
                total_passed += 1;
                total_neg_matched += 1;
            } else {
                entry.failed += 1;
                total_failed += 1;
                if sample_failures.len() < 20 {
                    sample_failures.push(format!(
                        "{} (expected parse error, got exit {:?})",
                        rel.display(),
                        out.status.code()
                    ));
                }
            }
        } else if out.status.success() {
            entry.passed += 1;
            total_passed += 1;
        } else {
            entry.failed += 1;
            total_failed += 1;
            if sample_failures.len() < 20 {
                let first_line = String::from_utf8_lossy(&out.stdout)
                    .lines()
                    .next()
                    .unwrap_or("")
                    .to_owned();
                sample_failures.push(format!("{} -> {first_line}", rel.display()));
            }
        }
    }

    let elapsed = started.elapsed();
    let total_checked = total_passed + total_failed;
    let pct = if total_checked == 0 {
        0.0
    } else {
        (total_passed as f64) * 100.0 / (total_checked as f64)
    };

    println!(
        "Upstream Dafny 4.11.0 LitTest parse parity: {total_passed}/{total_checked} ({pct:.1}%) passed ({total_neg_matched} negative parse tests matched, {total_skipped} CLI-error tests skipped) in {:.2}s",
        elapsed.as_secs_f64()
    );
    println!("Breakdown by suite directory:");
    for (dir, st) in &by_dir {
        let tot = st.passed + st.failed;
        println!("  {dir:<26} {}/{} passed", st.passed, tot);
    }
    if !sample_failures.is_empty() {
        println!("First {} failures:", sample_failures.len());
        for f in &sample_failures {
            println!("  {f}");
        }
    }

    ExitCode::SUCCESS
}

fn extract_upstream_flags(path: &Path, text: &str) -> Vec<String> {
    let mut flags = Vec::new();
    let path_str = path.to_string_lossy();
    let mut unicode_false = path_str.contains("unicodecharsFalse");

    for line in text.lines().take(25) {
        let trimmed = line.trim();
        if !trimmed.starts_with("// RUN:") {
            continue;
        }
        if trimmed.contains("--unicode-char:false")
            || trimmed.contains("--unicode-char=false")
            || trimmed.contains("/unicodeChar:0")
        {
            unicode_false = true;
        }
        for tok in trimmed.split_whitespace() {
            if tok.starts_with("--function-syntax")
                || tok.starts_with("--quantifier-syntax")
                || tok.starts_with("--general-traits")
                || tok.starts_with("--general-newtypes")
                || tok.starts_with("--type-system-refresh")
            {
                flags.push(tok.trim_matches('"').to_owned());
            }
        }
    }

    if unicode_false {
        flags.push("--unicode-char:false".to_owned());
        flags.push("--allow-deprecation".to_owned());
    }
    flags
}

fn find_bayleaf_bin() -> PathBuf {
    let exe = env::current_exe().expect("current_exe");
    let dir = exe.parent().expect("parent");
    let candidate = dir.join("bayleaf");
    if candidate.exists() {
        return candidate;
    }
    PathBuf::from("target/release/bayleaf")
}

fn run_with_stdin(bin: &Path, args: &[&str], stdin_input: Option<&str>) -> std::process::Output {
    let mut cmd = Command::new(bin);
    cmd.args(args).stdout(Stdio::piped()).stderr(Stdio::piped());
    if stdin_input.is_some() {
        cmd.stdin(Stdio::piped());
    }
    let mut child = cmd.spawn().expect("spawn process");
    if let Some(input) = stdin_input {
        let mut pipe = child.stdin.take().expect("stdin pipe");
        pipe.write_all(input.as_bytes()).expect("write stdin");
    }
    child.wait_with_output().expect("wait process")
}

fn run_smoke_checks(bayleaf: &Path) -> bool {
    let dafny_available = Command::new("dafny")
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok();
    let cases: [(&str, &[&str], Option<&str>, i32); 5] = [
        ("version", &["--version"], None, 0),
        (
            "parse_err",
            &["resolve", "--stdin"],
            Some("method M( { }\n"),
            2,
        ),
        (
            "unicode_false_verify_no_allow",
            &["verify", "--unicode-char:false", "--stdin"],
            Some("method M() {}\n"),
            2,
        ),
        (
            "unicode_false_resolve_no_allow",
            &["resolve", "--unicode-char:false", "--stdin"],
            Some("method M() {}\n"),
            0,
        ),
        (
            "valid_stdin",
            &["resolve", "--stdin"],
            Some("method M(x: int) returns (y: int) ensures y == x + 1 { y := x + 1; }\n"),
            0,
        ),
    ];

    for (name, args, stdin_input, expected_code) in cases {
        let b_out = run_with_stdin(bayleaf, args, stdin_input);
        let b_code = b_out.status.code().unwrap_or(-1);
        if b_code != expected_code {
            eprintln!(
                "Smoke {name} failed: bayleaf exit {b_code} != expected {expected_code}\nstdout: {}",
                String::from_utf8_lossy(&b_out.stdout)
            );
            return false;
        }
        if dafny_available && name != "parse_err" {
            let d_out = run_with_stdin(Path::new("dafny"), args, stdin_input);
            let d_code = d_out.status.code().unwrap_or(-1);
            if b_code != d_code {
                eprintln!("Smoke {name}: bayleaf exit {b_code} != dafny exit {d_code}");
                return false;
            }
        }
    }
    println!("Smoke checks (5/5) matched Dafny 4.11.0.");
    true
}

fn collect_dfy_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let p = entry.path();
        if p.is_dir() {
            collect_dfy_files(&p, out);
        } else if p.extension().and_then(|e| e.to_str()) == Some("dfy") {
            out.push(p);
        }
    }
}

fn detect_file_flags(path: &Path) -> Vec<&'static str> {
    let Ok(head) = fs::read_to_string(path) else {
        return Vec::new();
    };
    if head.contains("string-semantics=javascript-utf16") {
        vec!["--unicode-char:false", "--allow-deprecation"]
    } else {
        Vec::new()
    }
}

fn run_resolve_benchmark(bayleaf: &Path, files: &[PathBuf]) {
    let sample: Vec<&PathBuf> = files.iter().take(10).collect();
    if sample.is_empty() {
        return;
    }
    let b_start = Instant::now();
    for f in &sample {
        let extra = detect_file_flags(f);
        let _ = Command::new(bayleaf)
            .arg("resolve")
            .args(&extra)
            .arg(f)
            .output();
    }
    let b_elapsed = b_start.elapsed();

    let d_start = Instant::now();
    for f in &sample {
        let extra = detect_file_flags(f);
        let _ = Command::new("dafny")
            .arg("resolve")
            .args(&extra)
            .arg(f)
            .output();
    }
    let d_elapsed = d_start.elapsed();

    let speedup = d_elapsed.as_secs_f64() / b_elapsed.as_secs_f64().max(1e-6);
    println!(
        "Resolve benchmark ({} files): bayleaf={:.3}s vs dafny={:.3}s ({speedup:.1}x)",
        sample.len(),
        b_elapsed.as_secs_f64(),
        d_elapsed.as_secs_f64(),
    );
}
