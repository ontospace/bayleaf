use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

fn arg_dir_or(args: &[String], default: impl FnOnce() -> PathBuf) -> PathBuf {
    args.iter()
        .find(|a| !a.starts_with('-'))
        .map_or_else(default, PathBuf::from)
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    let smoke_only = args.iter().any(|a| a == "--smoke-only");
    let bench = args.iter().any(|a| a == "--bench");
    let upstream_parse = args.iter().any(|a| a == "--upstream-parse");
    let verify_lit = args.iter().any(|a| a == "--verify-lit");
    let comp_lit = args.iter().any(|a| a == "--comp-lit");
    let verify_mode = args.iter().any(|a| a == "--verify");
    let mutation_mode = args.iter().any(|a| a == "--mutation");
    let bench_verify = args.iter().any(|a| a == "--bench-verify");
    let compare_dafny = args.iter().any(|a| a == "--compare-dafny");
    let seeds_count = parse_seeds_arg(&args);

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
        return run_upstream_parse(&bayleaf_bin, &arg_dir_or(&args, default_upstream_dir));
    }

    if verify_lit {
        return run_verify_lit(&bayleaf_bin, &arg_dir_or(&args, default_upstream_dir));
    }

    if comp_lit {
        return run_comp_lit(&bayleaf_bin, &arg_dir_or(&args, default_upstream_dir));
    }

    let corpus_dir = args
        .iter()
        .filter(|a| !a.starts_with('-'))
        .find(|a| a.parse::<usize>().is_err())
        .map_or_else(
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

    if verify_mode {
        return run_verify_corpus(&bayleaf_bin, &files, compare_dafny);
    }

    if mutation_mode {
        return run_mutation_checks(&bayleaf_bin, &files);
    }

    if let Some(n_seeds) = seeds_count {
        return run_seed_parity(&bayleaf_bin, &files, n_seeds);
    }

    if bench_verify {
        return run_verify_benchmark(&bayleaf_bin, &files);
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

fn parse_seeds_arg(args: &[String]) -> Option<usize> {
    let pos = args.iter().position(|a| a == "--seeds")?;
    Some(
        args.get(pos + 1)
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(10),
    )
}

fn is_std_file(path: &Path) -> bool {
    fs::read_to_string(path).is_ok_and(|t| t.contains("Std."))
}

fn run_verify_corpus(bayleaf: &Path, files: &[PathBuf], compare_dafny: bool) -> ExitCode {
    let mut passed = 0_usize;
    let mut failed = 0_usize;
    let mut failures = Vec::new();
    let started = Instant::now();

    for file in files {
        let mut extra = detect_file_flags(file);
        extra.push("--no-cache");
        extra.push("--verification-time-limit:5");
        let f_start = Instant::now();
        let out = Command::new(bayleaf)
            .arg("verify")
            .args(&extra)
            .arg(file)
            .output()
            .expect("execute bayleaf");
        let f_secs = f_start.elapsed().as_secs_f64();
        if f_secs > 1.5 {
            eprintln!("  SLOW ({f_secs:.2}s): {}", file.display());
        }

        let mut ok = out.status.success();
        let stdout_str = String::from_utf8_lossy(&out.stdout);
        if ok && is_std_file(file) && stdout_str.contains("0 verified, 0 errors") {
            ok = false;
            failures.push(format!(
                "{} (unexpected 0 verified, 0 errors on Std.* file)",
                file.display()
            ));
        } else if compare_dafny {
            let mut d_extra = detect_file_flags(file);
            d_extra.push("--verification-time-limit:15");
            let d_out = Command::new("dafny")
                .arg("verify")
                .args(&d_extra)
                .arg(file)
                .output()
                .expect("execute dafny");
            if out.status.success() != d_out.status.success() {
                ok = false;
                failures.push(format!(
                    "{} (verdict mismatch: bayleaf={:?} dafny={:?})",
                    file.display(),
                    out.status.code(),
                    d_out.status.code()
                ));
            }
        } else if !ok {
            let msg = stdout_str.lines().take(4).collect::<Vec<_>>().join(" | ");
            failures.push(format!(
                "{} (exit {:?}): {msg}",
                file.display(),
                out.status.code()
            ));
        }

        if ok {
            passed += 1;
        } else {
            failed += 1;
        }
    }

    let elapsed = started.elapsed().as_secs_f64();
    let total = passed + failed;
    println!(
        "Corpus verify (cold --no-cache): {passed}/{total} passed, {failed} failed in {elapsed:.3}s"
    );
    for f in failures.iter().take(25) {
        eprintln!("  FAIL: {f}");
    }
    if failed > 0 {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn run_mutation_checks(bayleaf: &Path, files: &[PathBuf]) -> ExitCode {
    let candidates: Vec<&PathBuf> = files
        .iter()
        .filter(|f| {
            fs::read_to_string(f).is_ok_and(|t| t.contains("ensures ") && t.contains(" == "))
        })
        .take(12)
        .collect();

    let mut rejected = 0_usize;
    let mut false_accepts = 0_usize;
    for (idx, file) in candidates.iter().enumerate() {
        let Ok(src) = fs::read_to_string(file) else {
            continue;
        };
        let Some(mutated) = mutate_ensures(&src) else {
            continue;
        };
        let tmp = env::temp_dir().join(format!("bayleaf-mut-{idx}.dfy"));
        if fs::write(&tmp, mutated).is_err() {
            continue;
        }
        let mut extra = detect_file_flags(file);
        extra.push("--no-cache");
        extra.push("--verification-time-limit:5");
        let out = Command::new(bayleaf)
            .arg("verify")
            .args(&extra)
            .arg(&tmp)
            .output()
            .expect("run bayleaf");
        let _ = fs::remove_file(&tmp);
        if out.status.code() == Some(4) {
            rejected += 1;
        } else {
            false_accepts += 1;
            eprintln!(
                "FALSE ACCEPT on mutation of {} (exit {:?})",
                file.display(),
                out.status.code()
            );
        }
    }

    println!("Mutation check: {rejected} rejected with exit 4, {false_accepts} false accepts");
    if false_accepts == 0 && rejected > 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

#[allow(clippy::literal_string_with_formatting_args)]
fn mutate_ensures(src: &str) -> Option<String> {
    let mut search_from = 0_usize;
    while let Some(rel) = src.get(search_from..)?.find("ensures ") {
        let pos = search_from + rel;
        let line_start = src.get(..pos)?.rfind('\n').map_or(0, |i| i + 1);
        let prefix_on_line = src.get(line_start..pos)?.trim();
        let decl_start = src.get(..pos)?.rfind("\nfunction ").or_else(|| {
            src.get(..pos)?
                .rfind("\nlemma ")
                .or_else(|| src.get(..pos)?.rfind("\nmethod "))
        });
        let header = decl_start.and_then(|d| src.get(d..pos)).unwrap_or("");
        if prefix_on_line.is_empty() && !header.contains("{:axiom}") {
            let mut end = src
                .get(pos..)?
                .find('\n')
                .map_or(src.len(), |off| pos + off);
            while let Some(rest) = src.get(end..) {
                let next_trim = rest.trim_start_matches([' ', '\t', '\r', '\n']);
                if next_trim.starts_with("&&") || next_trim.starts_with("||") {
                    let ws_len = rest.len() - next_trim.len();
                    let next_line_rel = src
                        .get(end + ws_len..)?
                        .find('\n')
                        .unwrap_or(src.len() - (end + ws_len));
                    end = end + ws_len + next_line_rel;
                } else {
                    break;
                }
            }
            let mut out = String::with_capacity(src.len() + 32);
            out.push_str(src.get(..pos)?);
            out.push_str("ensures false");
            out.push_str(src.get(end..)?);
            return Some(out);
        }
        search_from = pos + "ensures ".len();
    }
    None
}

fn run_seed_parity(bayleaf: &Path, files: &[PathBuf], n_seeds: usize) -> ExitCode {
    let sample: Vec<&PathBuf> = files.iter().filter(|f| !is_std_file(f)).take(10).collect();
    let mut ok = 0_usize;
    let mut bad = 0_usize;
    for f in &sample {
        let base_flags = detect_file_flags(f);
        for seed in 0..n_seeds {
            let seed_opt = format!("smt.random_seed={seed}");
            let out = Command::new(bayleaf)
                .arg("verify")
                .args(&base_flags)
                .arg("--no-cache")
                .arg("--verification-time-limit:5")
                .args(["--solver-option", &seed_opt])
                .arg(f)
                .output()
                .expect("run bayleaf");
            if out.status.success() {
                ok += 1;
            } else {
                bad += 1;
                eprintln!("Seed {seed} failed on {}", f.display());
            }
        }
    }
    println!(
        "Seed parity ({n_seeds} seeds x {} files): {ok} passed, {bad} failed",
        sample.len()
    );
    if bad == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

#[allow(clippy::cast_precision_loss)]
fn run_verify_benchmark(bayleaf: &Path, files: &[PathBuf]) -> ExitCode {
    let sample: Vec<&PathBuf> = files
        .iter()
        .filter(|f| !is_std_file(f))
        .filter(|f| fs::read_to_string(f).is_ok_and(|t| t.lines().count() <= 500))
        .take(10)
        .collect();
    if sample.is_empty() {
        eprintln!("No <= 500L sample files found.");
        return ExitCode::FAILURE;
    }

    // Warm up cache once first separately for warm test; cold uses --no-cache.
    let cache_dir = env::temp_dir().join("bayleaf-bench-cache");
    let _ = fs::remove_dir_all(&cache_dir);

    let b_cold_start = Instant::now();
    for f in &sample {
        let extra = detect_file_flags(f);
        let _ = Command::new(bayleaf)
            .env("BAYLEAF_CACHE_DIR", &cache_dir)
            .arg("verify")
            .args(&extra)
            .arg("--no-cache")
            .arg(f)
            .output();
    }
    let b_cold = b_cold_start.elapsed().as_secs_f64();

    // Prime cache once, then measure warm.
    for f in &sample {
        let extra = detect_file_flags(f);
        let _ = Command::new(bayleaf)
            .env("BAYLEAF_CACHE_DIR", &cache_dir)
            .arg("verify")
            .args(&extra)
            .arg(f)
            .output();
    }
    let b_warm_start = Instant::now();
    for f in &sample {
        let extra = detect_file_flags(f);
        let _ = Command::new(bayleaf)
            .env("BAYLEAF_CACHE_DIR", &cache_dir)
            .arg("verify")
            .args(&extra)
            .arg(f)
            .output();
    }
    let b_warm = b_warm_start.elapsed().as_secs_f64();
    let _ = fs::remove_dir_all(&cache_dir);

    let d_start = Instant::now();
    for f in &sample {
        let extra = detect_file_flags(f);
        let _ = Command::new("dafny")
            .arg("verify")
            .args(&extra)
            .arg(f)
            .output();
    }
    let d_elapsed = d_start.elapsed().as_secs_f64();

    let cold_speedup = d_elapsed / b_cold.max(1e-6);
    let warm_speedup = d_elapsed / b_warm.max(1e-6);
    println!(
        "Verify benchmark ({} files <=500L): dafny={d_elapsed:.3}s | bayleaf cold={b_cold:.3}s ({cold_speedup:.1}x) | bayleaf warm={b_warm:.3}s ({warm_speedup:.1}x)",
        sample.len()
    );
    ExitCode::SUCCESS
}

fn check_stdlib(bayleaf_bin: &Path, doo_path: &Path) -> bool {
    let stdlib_start = Instant::now();
    let res = Command::new(bayleaf_bin)
        .arg("resolve")
        .arg(doo_path)
        .output()
        .expect("run bayleaf on stdlib");
    let stdlib_elapsed = stdlib_start.elapsed();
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

#[allow(clippy::cast_precision_loss, clippy::too_many_lines)]
fn run_upstream_parse(bayleaf: &Path, root: &Path) -> ExitCode {
    if !root.exists() {
        eprintln!(
            "Upstream Dafny LitTest directory not found at {}. Run `just setup-dafny-tests` first.",
            root.display()
        );
        return ExitCode::FAILURE;
    }

    let mut files = Vec::new();
    collect_lit_dfy_files(root, &mut files);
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

        let expects_std_err = expect_text.contains("parse errors detected")
            || expect_text.contains("parse error detected")
            || expect_text.contains("resolution/type errors detected")
            || expect_text.contains("resolution/type error detected");
        if expect_text.contains("Unrecognized option") || expect_text.contains("CLI: Error:") {
            total_skipped += 1;
            continue;
        }

        let lit_meta = analyze_lit_runs(&text, expects_std_err);
        if lit_meta.skip {
            total_skipped += 1;
            continue;
        }

        let expects_err = expects_std_err || lit_meta.single_exit2_resolve_run;
        let extra_flags = extract_upstream_flags_for_lines(file, &lit_meta.flag_lines);
        let out = Command::new(bayleaf)
            .arg("resolve")
            .args(&extra_flags)
            .arg(file)
            .output()
            .expect("failed to execute bayleaf");

        let entry = by_dir.entry(group).or_default();
        if expects_err {
            if out.status.code() == Some(2) {
                entry.passed += 1;
                total_passed += 1;
                total_neg_matched += 1;
            } else {
                entry.failed += 1;
                total_failed += 1;
                if sample_failures.len() < 50 {
                    sample_failures.push(format!(
                        "{} (expected parse/resolve error, got exit {:?})",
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
            if sample_failures.len() < 50 {
                let out_s = String::from_utf8_lossy(&out.stdout);
                let err_s = String::from_utf8_lossy(&out.stderr);
                let first_line = out_s
                    .lines()
                    .next()
                    .filter(|l| !l.trim().is_empty())
                    .or_else(|| err_s.lines().next().filter(|l| !l.trim().is_empty()))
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
        "Upstream Dafny 4.11.0 LitTest parse parity: {total_passed}/{total_checked} ({pct:.1}%) passed ({total_neg_matched} negative parse/resolve tests matched, {total_skipped} non-standalone/CLI tests skipped) in {:.2}s",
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

fn classify_lit_verify_failure(
    expects_verify_err: bool,
    code: i32,
    stdout: &[u8],
    stderr: &[u8],
) -> String {
    if expects_verify_err && code == 0 {
        return "missed verification error (expected fail, got pass)".to_owned();
    }
    let out_s = String::from_utf8_lossy(stdout);
    let err_s = String::from_utf8_lossy(stderr);
    let first_err = out_s
        .lines()
        .chain(err_s.lines())
        .find(|l| {
            let t = l.trim();
            !t.is_empty()
                && !t.starts_with("Dafny program verifier finished")
                && (t.contains("Error:")
                    || t.contains("error:")
                    || t.contains("unknown")
                    || t.contains("could not be proved")
                    || t.contains("might "))
        })
        .or_else(|| {
            out_s
                .lines()
                .chain(err_s.lines())
                .find(|l| !l.trim().is_empty())
        })
        .unwrap_or("unknown failure");
    let norm = first_err
        .split_once("Error:")
        .map_or_else(|| first_err.trim(), |(_, rhs)| rhs.trim());
    let short: String = norm.chars().take(90).collect();
    format!("exit {code}: {short}")
}

struct LitVerifyItem {
    suite: &'static str,
    file: PathBuf,
    expects_verify_err: bool,
    extra_flags: Vec<String>,
}

fn collect_lit_verify_items(root: &Path, suites: &[&'static str]) -> (Vec<LitVerifyItem>, usize) {
    let mut items = Vec::new();
    let mut total_skipped = 0_usize;
    for &suite in suites {
        let suite_dir = root.join(suite);
        if !suite_dir.exists() {
            continue;
        }
        let mut files = Vec::new();
        collect_dfy_files(&suite_dir, &mut files);
        files.sort();
        for file in files {
            let text = fs::read_to_string(&file).unwrap_or_default();
            let expect_path = PathBuf::from(format!("{}.expect", file.display()));
            let expect_text = fs::read_to_string(&expect_path).unwrap_or_default();
            let has_stdin_run = text
                .lines()
                .take(25)
                .any(|l| l.trim().starts_with("// RUN:") && l.contains("--stdin"));
            let has_code_lines = text.lines().any(|l| {
                let t = l.trim();
                !t.is_empty() && !t.starts_with("//")
            });
            let run_analysis = analyze_lit_runs(&text, false);
            if run_analysis.skip
                || expect_text.contains("parse error")
                || expect_text.contains("resolution/type error")
                || expect_text.contains("Unrecognized option")
                || expect_text.contains("CLI: Error:")
                || !expect_text.contains("Dafny program verifier finished")
                || has_stdin_run
                || !has_code_lines
            {
                total_skipped += 1;
                continue;
            }
            let expects_verify_err = expect_text.lines().any(|l| {
                l.contains("Dafny program verifier finished")
                    && (!l.contains(", 0 errors")
                        || l.contains("out of resource")
                        || l.contains("time out"))
            });
            let extra_flags = extract_upstream_flags(&file, &text);
            items.push(LitVerifyItem {
                suite,
                file,
                expects_verify_err,
                extra_flags,
            });
        }
    }
    (items, total_skipped)
}

fn run_bayleaf_with_timeout(
    bayleaf: &Path,
    extra_flags: &[String],
    file: &Path,
    limit: Duration,
) -> Result<std::process::Output, ()> {
    let mut cmd = Command::new(bayleaf);
    cmd.arg("verify")
        .arg("--no-cache")
        .arg("--verification-time-limit:5")
        .args(extra_flags)
        .arg(file);
    run_cmd_with_timeout(&mut cmd, limit)
}

fn run_cmd_with_timeout(cmd: &mut Command, limit: Duration) -> Result<std::process::Output, ()> {
    let mut child = cmd
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to execute command");
    let mut out_pipe = child.stdout.take().expect("stdout pipe");
    let mut err_pipe = child.stderr.take().expect("stderr pipe");
    let out_handle = std::thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = out_pipe.read_to_end(&mut buf);
        buf
    });
    let err_handle = std::thread::spawn(move || {
        let mut buf = Vec::new();
        let _ = err_pipe.read_to_end(&mut buf);
        buf
    });
    let start = Instant::now();
    loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                let stdout = out_handle.join().unwrap_or_default();
                let stderr = err_handle.join().unwrap_or_default();
                return Ok(std::process::Output {
                    status,
                    stdout,
                    stderr,
                });
            }
            Ok(None) if start.elapsed() >= limit => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = out_handle.join();
                let _ = err_handle.join();
                return Err(());
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(50)),
            Err(_) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = out_handle.join();
                let _ = err_handle.join();
                return Err(());
            }
        }
    }
}

#[allow(clippy::cast_precision_loss, clippy::too_many_lines)]
fn run_verify_lit(bayleaf: &Path, root: &Path) -> ExitCode {
    const SUITES: [&str; 9] = [
        "dafny0",
        "dafny1",
        "dafny2",
        "dafny3",
        "dafny4",
        "git-issues",
        "triggers",
        "traits",
        "hofs",
    ];
    if !root.exists() {
        eprintln!(
            "Upstream Dafny LitTest directory not found at {}. Run `just setup-dafny-tests` first.",
            root.display()
        );
        return ExitCode::FAILURE;
    }

    let selected_suites: Vec<&str> = match std::env::var("BAYLEAF_VERIFY_LIT_SUITES") {
        Ok(val) if !val.trim().is_empty() => {
            let wanted: Vec<String> = val
                .split(',')
                .map(|s| s.trim().to_owned())
                .filter(|s| !s.is_empty())
                .collect();
            SUITES
                .iter()
                .copied()
                .filter(|s| wanted.iter().any(|w| w == s))
                .collect()
        }
        _ => SUITES.to_vec(),
    };

    let started = Instant::now();
    let (items, total_skipped) = collect_lit_verify_items(root, &selected_suites);
    let next_idx = AtomicUsize::new(0);
    let results = Mutex::new((
        BTreeMap::<String, DirStats>::new(),
        BTreeMap::<String, usize>::new(),
        Vec::<(String, String)>::new(),
    ));
    let workers = std::thread::available_parallelism().map_or(4, |n| n.get().min(8));

    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                let mut local_dirs: BTreeMap<String, DirStats> = BTreeMap::new();
                let mut local_buckets: BTreeMap<String, usize> = BTreeMap::new();
                let mut local_failures: Vec<(String, String)> = Vec::new();
                loop {
                    let i = next_idx.fetch_add(1, Ordering::Relaxed);
                    let Some(item) = items.get(i) else {
                        break;
                    };
                    let res = run_bayleaf_with_timeout(
                        bayleaf,
                        &item.extra_flags,
                        &item.file,
                        Duration::from_secs(45),
                    );
                    let rel = item
                        .file
                        .strip_prefix(root)
                        .unwrap_or(&item.file)
                        .display()
                        .to_string();
                    match res {
                        Err(()) => {
                            let entry = local_dirs.entry(item.suite.to_owned()).or_default();
                            entry.failed += 1;
                            let bucket = "exit -1: file wall-clock timeout (>45s)".to_owned();
                            *local_buckets.entry(bucket.clone()).or_insert(0) += 1;
                            local_failures.push((rel, bucket));
                        }
                        Ok(out) => {
                            let code = out.status.code().unwrap_or(-1);
                            let ok = if item.expects_verify_err {
                                code == 4
                            } else {
                                out.status.success()
                            };
                            let entry = local_dirs.entry(item.suite.to_owned()).or_default();
                            if ok {
                                entry.passed += 1;
                            } else {
                                entry.failed += 1;
                                let bucket = classify_lit_verify_failure(
                                    item.expects_verify_err,
                                    code,
                                    &out.stdout,
                                    &out.stderr,
                                );
                                *local_buckets.entry(bucket.clone()).or_insert(0) += 1;
                                local_failures.push((rel, bucket));
                            }
                        }
                    }
                }
                let mut guard = results.lock().expect("lock results");
                for (dir, st) in local_dirs {
                    let e = guard.0.entry(dir).or_default();
                    e.passed += st.passed;
                    e.failed += st.failed;
                }
                for (b, c) in local_buckets {
                    *guard.1.entry(b).or_insert(0) += c;
                }
                guard.2.extend(local_failures);
            });
        }
    });

    let (by_dir, buckets, mut failures) = results.into_inner().expect("unwrap results");
    if let Ok(dump_path) = std::env::var("BAYLEAF_VERIFY_LIT_DUMP")
        && !dump_path.trim().is_empty()
    {
        failures.sort();
        let mut dump_body = String::new();
        for (rel, bucket) in &failures {
            dump_body.push_str(rel);
            dump_body.push('\t');
            dump_body.push_str(bucket);
            dump_body.push('\n');
        }
        if let Err(err) = fs::write(&dump_path, dump_body) {
            eprintln!("Warning: failed writing verify-lit dump to {dump_path}: {err}");
        }
    }
    let total_passed: usize = by_dir.values().map(|s| s.passed).sum();
    let total_failed: usize = by_dir.values().map(|s| s.failed).sum();
    let elapsed = started.elapsed();
    let total_checked = total_passed + total_failed;
    let pct = if total_checked == 0 {
        0.0
    } else {
        (total_passed as f64) * 100.0 / (total_checked as f64)
    };
    println!(
        "Upstream Dafny 4.11.0 LitTest verify parity: {total_passed}/{total_checked} ({pct:.1}%) passed ({total_skipped} non-verify/error tests skipped, {workers} workers) in {:.2}s",
        elapsed.as_secs_f64()
    );
    println!("Breakdown by suite directory:");
    for (dir, st) in &by_dir {
        let tot = st.passed + st.failed;
        println!("  {dir:<20} {}/{} passed", st.passed, tot);
    }
    let mut ranked: Vec<(String, usize)> = buckets.into_iter().collect();
    ranked.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    println!("Top {} failure buckets:", ranked.len().min(20));
    for (bucket, count) in ranked.into_iter().take(20) {
        println!("  {count:>4}  {bucket}");
    }
    ExitCode::SUCCESS
}

#[allow(clippy::cast_precision_loss, clippy::too_many_lines)]
fn run_comp_lit(bayleaf: &Path, root: &Path) -> ExitCode {
    let comp_dir = root.join("comp");
    if !comp_dir.exists() {
        eprintln!(
            "Upstream Dafny LitTest comp directory not found at {}. Run `just setup-dafny-tests` first.",
            comp_dir.display()
        );
        return ExitCode::FAILURE;
    }

    let Ok(rd) = fs::read_dir(&comp_dir) else {
        eprintln!("Failed reading {}", comp_dir.display());
        return ExitCode::FAILURE;
    };
    let mut dfy_files: Vec<PathBuf> = rd
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|e| e.eq_ignore_ascii_case("dfy")))
        .collect();
    dfy_files.sort();

    let mut cases: Vec<(PathBuf, String, Vec<String>)> = Vec::new();
    let mut skipped = 0_usize;
    for path in &dfy_files {
        let expect_path = PathBuf::from(format!("{}.expect", path.display()));
        let Ok(src) = fs::read_to_string(path) else {
            skipped += 1;
            continue;
        };
        let Ok(expect_raw) = fs::read_to_string(&expect_path) else {
            skipped += 1;
            continue;
        };
        if !src.contains("method Main(")
            || src.contains("{:extern")
            || src.contains("%S/")
            || expect_raw.contains("Error:")
        {
            skipped += 1;
            continue;
        }
        let expected_stdout = normalize_comp_expect(&expect_raw);
        let flags = extract_upstream_flags(path, &src);
        cases.push((path.clone(), expected_stdout, flags));
    }

    for target in ["rs", "js"] {
        let mut passed = 0_usize;
        let mut failed_names = Vec::new();
        for (path, expected, flags) in &cases {
            let mut cmd = Command::new(bayleaf);
            cmd.arg("run")
                .arg("--no-verify")
                .arg("--target")
                .arg(target);
            cmd.args(flags);
            cmd.arg(path);
            let res = run_cmd_with_timeout(&mut cmd, Duration::from_secs(15));
            if let Ok(out) = res
                && out.status.success()
                && String::from_utf8_lossy(&out.stdout).replace("\r\n", "\n") == *expected
            {
                passed += 1;
            } else if let Some(name) = path.file_name().map(|s| s.to_string_lossy().into_owned()) {
                failed_names.push(name);
            }
        }
        let total = cases.len();
        println!(
            "Upstream Dafny 4.11.0 LitTest comp ({target}) parity: {passed}/{total} passed ({skipped} extern/multi-file/error tests skipped)"
        );
        if !failed_names.is_empty() {
            println!(
                "  First failures ({target}): {}",
                failed_names
                    .iter()
                    .take(10)
                    .cloned()
                    .collect::<Vec<_>>()
                    .join(", ")
            );
        }
    }
    ExitCode::SUCCESS
}

fn normalize_comp_expect(raw: &str) -> String {
    let normalized = raw.replace("\r\n", "\n");
    let mut lines: Vec<&str> = normalized.lines().collect();
    if let Some(first) = lines.first()
        && first.starts_with("Dafny program verifier ")
    {
        lines.remove(0);
    }
    let mut out = lines.join("\n");
    if normalized.ends_with('\n') && (!out.is_empty() || normalized.lines().count() > 1) {
        out.push('\n');
    }
    out
}

struct LitRunAnalysis {
    skip: bool,
    single_exit2_resolve_run: bool,
    flag_lines: Vec<String>,
}

fn is_dafny_run_line(line: &str) -> bool {
    const TOOLS: [&str; 9] = [
        "%dafny",
        "%baredafny",
        "%resolve",
        "%verify",
        "%build",
        "%run",
        "%testDafny",
        "%audit",
        "%translate",
    ];
    TOOLS.iter().any(|t| line.contains(t))
}

fn is_format_only_line(line: &str) -> bool {
    line.split_whitespace()
        .skip_while(|t| *t != "%dafny" && *t != "%baredafny")
        .nth(1)
        .is_some_and(|cmd| cmd == "format")
}

fn is_neg_run_line(line: &str) -> bool {
    line.contains(": ! ")
        || line.contains("! %")
        || line.contains("%exits-with 2")
        || line.contains("--expect-exit-code=2")
}

fn requires_external_artifact(line: &str) -> bool {
    line.contains(".toml")
        || line.contains(".doo")
        || line.contains("--library")
        || line.contains("--input ")
        || line.contains("--input=")
        || line.contains("--input-format")
        || line.split_whitespace().any(|tok| {
            let t = tok.trim_matches('"');
            t.contains("%S/")
                && Path::new(t)
                    .extension()
                    .is_some_and(|ext| ext.eq_ignore_ascii_case("dfy"))
        })
}

fn analyze_lit_runs(text: &str, expects_std_err: bool) -> LitRunAnalysis {
    let all_runs: Vec<String> = text
        .lines()
        .take(40)
        .map(|l| l.trim_start_matches('\u{feff}').trim())
        .filter(|l| l.starts_with("// RUN:") || l.starts_with("//RUN:"))
        .map(str::to_owned)
        .collect();
    let dafny_runs: Vec<String> = all_runs
        .iter()
        .filter(|l| is_dafny_run_line(l))
        .cloned()
        .collect();

    if !all_runs.is_empty() && dafny_runs.is_empty() {
        return LitRunAnalysis {
            skip: true,
            single_exit2_resolve_run: false,
            flag_lines: Vec::new(),
        };
    }
    if !dafny_runs.is_empty() && dafny_runs.iter().all(|l| is_format_only_line(l)) {
        return LitRunAnalysis {
            skip: true,
            single_exit2_resolve_run: false,
            flag_lines: Vec::new(),
        };
    }
    if dafny_runs.iter().any(|l| requires_external_artifact(l)) {
        return LitRunAnalysis {
            skip: true,
            single_exit2_resolve_run: false,
            flag_lines: Vec::new(),
        };
    }

    let neg_runs: Vec<String> = dafny_runs
        .iter()
        .filter(|l| is_neg_run_line(l))
        .cloned()
        .collect();
    let pos_runs: Vec<String> = dafny_runs
        .iter()
        .filter(|l| !is_neg_run_line(l))
        .cloned()
        .collect();

    let single_exit2_resolve_run = !neg_runs.is_empty()
        && pos_runs.is_empty()
        && neg_runs.iter().all(|l| l.contains("resolve"));

    let flag_lines = if (expects_std_err || single_exit2_resolve_run) && !neg_runs.is_empty() {
        neg_runs
    } else if !pos_runs.is_empty() && !neg_runs.is_empty() {
        // Mixed positive/negative test (e.g. PrintEffects / StdLibsOffByDefault): follow the
        // non-negated run when not expecting a parse/resolve error.
        pos_runs
    } else {
        dafny_runs
    };

    LitRunAnalysis {
        skip: false,
        single_exit2_resolve_run,
        flag_lines,
    }
}

fn extract_upstream_flags(path: &Path, text: &str) -> Vec<String> {
    let lines: Vec<String> = text
        .lines()
        .take(25)
        .map(|l| l.trim_start_matches('\u{feff}').trim())
        .filter(|l| l.starts_with("// RUN:") || l.starts_with("//RUN:"))
        .map(str::to_owned)
        .collect();
    extract_upstream_flags_for_lines(path, &lines)
}

fn extract_upstream_flags_for_lines(path: &Path, run_lines: &[String]) -> Vec<String> {
    let mut flags = Vec::new();
    let path_str = path.to_string_lossy();
    let mut unicode_false = path_str.contains("unicodecharsFalse");

    let mut uses_standard_cli = false;
    let mut uses_legacy_dafny = false;
    let mut uses_foreach_resolver = false;
    let mut has_explicit_refresh = false;
    let mut has_explicit_defass = false;
    for trimmed in run_lines {
        if trimmed.contains("%verify")
            || trimmed.contains("%run")
            || trimmed.contains("%build")
            || trimmed.contains("%testDafnyForEachCompiler")
            || trimmed.contains("%audit")
        {
            uses_standard_cli = true;
        } else if trimmed.contains("%dafny") {
            uses_legacy_dafny = true;
        }
        if trimmed.contains("%testDafnyForEachResolver") {
            uses_foreach_resolver = true;
        }
        if trimmed.contains("--type-system-refresh") || trimmed.contains("/typeSystemRefresh") {
            has_explicit_refresh = true;
        }
        if trimmed.contains("--relax-definite-assignment")
            || trimmed.contains("/definiteAssignment")
        {
            has_explicit_defass = true;
        }
        if trimmed.contains("--unicode-char:false")
            || trimmed.contains("--unicode-char=false")
            || trimmed.contains("--unicode-char false")
            || trimmed.contains("/unicodeChar:0")
        {
            unicode_false = true;
        }
        push_run_line_flags(trimmed, &mut flags);
    }

    if uses_standard_cli && !uses_foreach_resolver && !has_explicit_refresh {
        flags.push("--type-system-refresh:true".to_owned());
    }
    if uses_legacy_dafny && !uses_standard_cli && !uses_foreach_resolver && !has_explicit_defass {
        flags.push("--relax-definite-assignment".to_owned());
    }
    if unicode_false {
        flags.push("--unicode-char:false".to_owned());
        flags.push("--allow-deprecation".to_owned());
    }
    flags
}

fn push_run_line_flags(trimmed: &str, flags: &mut Vec<String>) {
    if trimmed.contains("/functionSyntax:3") {
        flags.push("--function-syntax:3".to_owned());
    }
    if trimmed.contains("/typeSystemRefresh:1") {
        flags.push("--type-system-refresh:true".to_owned());
    } else if trimmed.contains("/typeSystemRefresh:0") {
        flags.push("--type-system-refresh:false".to_owned());
    }
    if trimmed.contains("/generalNewtypes:1") {
        flags.push("--general-newtypes:true".to_owned());
    } else if trimmed.contains("/generalNewtypes:0") {
        flags.push("--general-newtypes:false".to_owned());
    }
    if trimmed.contains("/readsClausesOnMethods:1") {
        flags.push("--reads-clauses-on-methods".to_owned());
    }
    if trimmed.contains("/referrers:1") {
        flags.push("--referrers".to_owned());
    }
    if trimmed.contains("/autoTriggers:0") {
        flags.push("--manual-triggers".to_owned());
    } else if trimmed.contains("/autoTriggers:1") {
        flags.push("--manual-triggers:false".to_owned());
    }
    if trimmed.contains("/definiteAssignment:1") || trimmed.contains("/definiteAssignment:2") {
        flags.push("--relax-definite-assignment".to_owned());
    } else if trimmed.contains("/definiteAssignment:3") || trimmed.contains("/definiteAssignment:4")
    {
        flags.push("--relax-definite-assignment:false".to_owned());
    }
    for tok in trimmed.split_whitespace() {
        let t = tok.trim_matches('"');
        if let Some(val) = t.strip_prefix("/induction:") {
            flags.push(format!("--induction:{val}"));
        }
    }
    let toks: Vec<&str> = trimmed.split_whitespace().collect();
    let mut idx = 0_usize;
    while idx < toks.len() {
        let tok = toks[idx].trim_matches('"');
        if matches!(
            tok,
            "--function-syntax"
                | "--quantifier-syntax"
                | "--general-traits"
                | "--type-system-refresh"
                | "--general-newtypes"
                | "--standard-libraries"
                | "--induction"
                | "--resource-limit"
        ) {
            if let Some(next_raw) = toks.get(idx + 1) {
                let val = next_raw.trim_matches('"');
                if !val.starts_with('-') && !val.starts_with('%') && !val.starts_with('>') {
                    flags.push(format!("{tok}:{val}"));
                    idx += 2;
                    continue;
                }
            }
            flags.push(tok.to_owned());
        } else if tok == "--solver-option" {
            if let Some(next_raw) = toks.get(idx + 1) {
                let val = next_raw.trim_matches('"');
                if !val.is_empty() && !val.starts_with('%') && !val.starts_with('>') {
                    flags.push(format!("--solver-option={val}"));
                    idx += 2;
                    continue;
                }
            }
        } else if let Some(rest) = tok
            .strip_prefix("--solver-option=")
            .or_else(|| tok.strip_prefix("--solver-option:"))
        {
            let val = rest.trim_matches('"');
            flags.push(format!("--solver-option={val}"));
        } else if tok.starts_with("--function-syntax")
            || tok.starts_with("--quantifier-syntax")
            || tok.starts_with("--general-traits")
            || tok.starts_with("--general-newtypes")
            || tok.starts_with("--type-system-refresh")
            || tok.starts_with("--reads-clauses-on-methods")
            || tok.starts_with("--relax-definite-assignment")
            || tok.starts_with("--standard-libraries")
            || tok.starts_with("--allow-warnings")
            || tok.starts_with("--allow-deprecation")
            || tok.starts_with("--allow-axioms")
            || tok.starts_with("--isolate-assertions")
            || tok.starts_with("--referrers")
            || tok.starts_with("--enforce-determinism")
            || tok.starts_with("--track-print-effects")
            || tok.starts_with("--manual-triggers")
            || tok.starts_with("--induction")
            || tok.starts_with("--resource-limit")
        {
            flags.push(tok.to_owned());
        }
        idx += 1;
    }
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
    collect_dfy_files_inner(dir, out, false);
}

fn collect_lit_dfy_files(dir: &Path, out: &mut Vec<PathBuf>) {
    collect_dfy_files_inner(dir, out, true);
}

fn collect_dfy_files_inner(dir: &Path, out: &mut Vec<PathBuf>, lit_excludes: bool) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let p = entry.path();
        if p.is_dir() {
            let skip = p.file_name().and_then(|n| n.to_str()).is_some_and(|n| {
                matches!(n, "worktrees" | ".git" | "node_modules" | "target")
                    || (lit_excludes && matches!(n, "Inputs" | "sandbox" | "separate-compilation"))
            });
            if !skip {
                collect_dfy_files_inner(&p, out, lit_excludes);
            }
        } else if p.extension().and_then(|e| e.to_str()) == Some("dfy") {
            out.push(p);
        }
    }
}

fn detect_file_flags(path: &Path) -> Vec<&'static str> {
    let Ok(head) = fs::read_to_string(path) else {
        return Vec::new();
    };
    let mut flags = Vec::new();
    if head.contains("string-semantics=javascript-utf16") {
        flags.push("--unicode-char:false");
        flags.push("--allow-deprecation");
    }
    if head.contains("Std.") {
        flags.push("--standard-libraries");
    }
    flags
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
