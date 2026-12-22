use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use crate::corpus::collect_dfy_files;
use crate::process::run_bayleaf_with_timeout;

#[derive(Default)]
struct DirStats {
    passed: usize,
    failed: usize,
}

#[allow(clippy::literal_string_with_formatting_args)]
const ASSUME_NO_AXIOM_WARNING: &str = "assume statement has no {:axiom}";

#[allow(clippy::too_many_lines)]
pub fn run_upstream_parse(bayleaf: &Path, root: &Path, allow_failures: bool) -> ExitCode {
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

        let expects_err = expects_std_err
            || (expect_text.contains(ASSUME_NO_AXIOM_WARNING)
                && expect_text.contains("Compilation failed because warnings were found"))
            || lit_meta.single_exit2_resolve_run;
        let mut extra_flags = extract_upstream_flags_for_lines(file, &lit_meta.flag_lines);
        if !expects_err && !extra_flags.iter().any(|f| f.starts_with("--allow-axioms")) {
            extra_flags.push("--allow-axioms".to_owned());
        }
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

    print_upstream_parse_summary(
        total_passed,
        total_failed,
        total_neg_matched,
        total_skipped,
        started.elapsed(),
        &by_dir,
        &sample_failures,
    );

    if total_failed > 0 && !allow_failures {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn print_upstream_parse_summary(
    total_passed: usize,
    total_failed: usize,
    total_neg_matched: usize,
    total_skipped: usize,
    elapsed: Duration,
    by_dir: &BTreeMap<String, DirStats>,
    sample_failures: &[String],
) {
    let total_checked = total_passed + total_failed;
    #[allow(clippy::cast_precision_loss)]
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
    for (dir, st) in by_dir {
        let tot = st.passed + st.failed;
        println!("  {dir:<26} {}/{} passed", st.passed, tot);
    }
    if !sample_failures.is_empty() {
        println!("First {} failures:", sample_failures.len());
        for f in sample_failures {
            println!("  {f}");
        }
    }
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
                .take(40)
                .any(|l| l.trim().starts_with("// RUN:") && l.contains("--stdin"));
            let has_code_lines = text.lines().any(|l| {
                let t = l.trim();
                !t.is_empty() && !t.starts_with("//")
            });
            let run_analysis = analyze_lit_runs(&text, false);
            // Skip intentional-timeout stress tests (e.g. git-issues/git-issue-3855.dfy,
            // which carries {:timeLimit 30} and {:resource_limit 30000000} and expects 1 time out).
            if run_analysis.skip
                || expect_text.contains("parse error")
                || expect_text.contains("resolution/type error")
                || expect_text.contains("Unrecognized option")
                || expect_text.contains("CLI: Error:")
                || expect_text.contains("time out")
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
            let mut extra_flags = extract_upstream_flags_for_lines(&file, &run_analysis.flag_lines);
            if !expect_text.contains(ASSUME_NO_AXIOM_WARNING)
                && !extra_flags.iter().any(|f| f.starts_with("--allow-axioms"))
            {
                extra_flags.push("--allow-axioms".to_owned());
            } else if expect_text.contains(ASSUME_NO_AXIOM_WARNING)
                && !expect_text.contains("Compilation failed because warnings were found")
                && !extra_flags
                    .iter()
                    .any(|f| f.starts_with("--allow-warnings"))
            {
                extra_flags.push("--allow-warnings".to_owned());
            }
            if expects_verify_err
                && !extra_flags
                    .iter()
                    .any(|f| f.starts_with("--verification-time-limit"))
            {
                extra_flags.push("--verification-time-limit:5".to_owned());
            }
            items.push(LitVerifyItem {
                suite,
                file,
                expects_verify_err,
                extra_flags,
            });
        }
    }
    items.sort_by(|a, b| {
        let len_a = fs::metadata(&a.file).map_or(0, |m| m.len());
        let len_b = fs::metadata(&b.file).map_or(0, |m| m.len());
        len_b.cmp(&len_a)
    });
    (items, total_skipped)
}

const VERIFY_LIT_FILE_TIMEOUT_SECS: u64 = 180;

type LitVerifyResults = (
    BTreeMap<String, DirStats>,
    BTreeMap<String, usize>,
    Vec<(String, String)>,
);

fn run_verify_lit_worker(
    bayleaf: &Path,
    root: &Path,
    items: &[LitVerifyItem],
    next_idx: &AtomicUsize,
    results: &Mutex<LitVerifyResults>,
) {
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
            "verify",
            &item.extra_flags,
            &item.file,
            Duration::from_secs(VERIFY_LIT_FILE_TIMEOUT_SECS),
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
                let bucket =
                    format!("exit -1: file wall-clock timeout (>{VERIFY_LIT_FILE_TIMEOUT_SECS}s)");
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
}

#[allow(clippy::too_many_lines)]
pub fn run_verify_lit(bayleaf: &Path, root: &Path, allow_failures: bool) -> ExitCode {
    const SUITES: [&str; 19] = [
        "dafny0",
        "dafny1",
        "dafny2",
        "dafny3",
        "dafny4",
        "git-issues",
        "triggers",
        "traits",
        "hofs",
        "DafnyTests",
        "HigherOrderIntrinsicSpecification",
        "Landin",
        "contract-wrappers",
        "expectations",
        "ghost",
        "patterns",
        "proof-obligation-desc",
        "unicodecharsFalse",
        "verification",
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
    let results = Mutex::new(LitVerifyResults::default());
    let workers = std::thread::available_parallelism().map_or(2, |n| (n.get() / 3).clamp(2, 4));

    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| run_verify_lit_worker(bayleaf, root, &items, &next_idx, &results));
        }
    });

    let (by_dir, buckets, mut failures) = results.into_inner().expect("unwrap results");
    failures.sort();
    if let Ok(dump_path) = std::env::var("BAYLEAF_VERIFY_LIT_DUMP")
        && !dump_path.trim().is_empty()
    {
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
    #[allow(clippy::cast_precision_loss)]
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
    if !failures.is_empty() {
        let shown = failures.len().min(50);
        println!("First {shown} failures:");
        for (rel, bucket) in failures.iter().take(shown) {
            println!("  {rel} -> {bucket}");
        }
    }
    if total_failed > 0 && !allow_failures {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn comp_case_matches(
    bayleaf: &Path,
    path: &Path,
    expected: &str,
    alt_expected: Option<&str>,
    flags: &[String],
    target: &str,
) -> bool {
    let mut full_flags = vec![
        "--no-verify".to_owned(),
        "--target".to_owned(),
        target.to_owned(),
    ];
    full_flags.extend(flags.iter().cloned());
    let Ok(out) =
        run_bayleaf_with_timeout(bayleaf, "run", &full_flags, path, Duration::from_secs(60))
    else {
        return false;
    };
    if !out.status.success() {
        return false;
    }
    let actual = String::from_utf8_lossy(&out.stdout).replace("\r\n", "\n");
    actual == expected || alt_expected == Some(actual.as_str())
}

pub fn run_comp_lit(
    bayleaf: &Path,
    root: &Path,
    targets: &[String],
    allow_failures: bool,
) -> ExitCode {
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

    let mut cases: Vec<(PathBuf, String, Vec<String>, Vec<String>)> = Vec::new();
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
        let run_meta = analyze_lit_runs(&src, false);
        let flags = extract_upstream_flags_for_lines(path, &run_meta.flag_lines);
        cases.push((path.clone(), expect_raw, flags, run_meta.flag_lines));
    }

    let mut any_failed = false;
    for target in targets {
        let target = target.as_str();
        let mut passed = 0_usize;
        let mut failed_names = Vec::new();
        for (path, expect_raw, flags, run_lines) in &cases {
            let expected = normalize_comp_expect_for_target(expect_raw, run_lines, target);
            let target_expect_path = PathBuf::from(format!("{}.{target}.expect", path.display()));
            let alt_expected = fs::read_to_string(&target_expect_path)
                .ok()
                .map(|raw| normalize_comp_expect_for_target(&raw, run_lines, target));
            let expected = if target == "rs" && alt_expected.is_none() {
                normalize_rs_func_expect(&expected)
            } else {
                expected
            };
            if comp_case_matches(
                bayleaf,
                path,
                &expected,
                alt_expected.as_deref(),
                flags,
                target,
            ) {
                passed += 1;
            } else if let Some(name) = path.file_name().map(|s| s.to_string_lossy().into_owned()) {
                failed_names.push(name);
            }
        }
        if !failed_names.is_empty() {
            any_failed = true;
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
    if any_failed && !allow_failures {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn normalize_comp_expect_for_target(raw: &str, run_lines: &[String], target: &str) -> String {
    let run_targets: Vec<Option<String>> = run_lines
        .iter()
        .filter(|l| l.contains("%run"))
        .map(|l| {
            let toks: Vec<&str> = l.split_whitespace().collect();
            toks.windows(2)
                .find(|w| w[0] == "--target" || w[0] == "-t")
                .map(|w| w[1].trim_matches('"').to_owned())
        })
        .collect();
    let multi_target = run_targets.len() > 1 && run_lines.iter().any(|l| l.contains(">>"));
    if multi_target {
        let normalized = raw.replace("\r\n", "\n");
        let sections: Vec<&str> = normalized
            .split("Dafny program verifier did not attempt verification\n")
            .skip(1)
            .collect();
        if sections.len() == run_targets.len() {
            let chosen = run_targets
                .iter()
                .position(|t| t.as_deref() == Some(target))
                .or_else(|| run_targets.iter().position(|t| t.as_deref() == Some("js")))
                .unwrap_or(0);
            if let Some(sec) = sections.get(chosen) {
                let trimmed = sec.trim_matches('\n');
                return if trimmed.is_empty() {
                    String::new()
                } else {
                    format!("{trimmed}\n")
                };
            }
        }
    }
    normalize_comp_expect(raw)
}

fn normalize_rs_func_expect(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for line in raw.split_inclusive('\n') {
        let trimmed = line.strip_suffix('\n').unwrap_or(line);
        if trimmed.starts_with("System.Func`") {
            out.push_str("<function>");
            if line.ends_with('\n') {
                out.push('\n');
            }
        } else {
            out.push_str(line);
        }
    }
    out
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

pub struct LitRunAnalysis {
    pub skip: bool,
    pub single_exit2_resolve_run: bool,
    pub flag_lines: Vec<String>,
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

pub fn analyze_lit_runs(text: &str, expects_std_err: bool) -> LitRunAnalysis {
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

pub fn extract_upstream_flags_for_lines(path: &Path, run_lines: &[String]) -> Vec<String> {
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

fn push_legacy_run_flags(trimmed: &str, flags: &mut Vec<String>) {
    for (needle, flag) in [
        ("/functionSyntax:3", "--function-syntax:3"),
        ("/typeSystemRefresh:1", "--type-system-refresh:true"),
        ("/typeSystemRefresh:0", "--type-system-refresh:false"),
        ("/generalNewtypes:1", "--general-newtypes:true"),
        ("/generalNewtypes:0", "--general-newtypes:false"),
        ("/readsClausesOnMethods:1", "--reads-clauses-on-methods"),
        ("/referrers:1", "--referrers"),
        ("/autoTriggers:0", "--manual-triggers"),
        ("/autoTriggers:1", "--manual-triggers:false"),
        ("/definiteAssignment:1", "--relax-definite-assignment"),
        ("/definiteAssignment:2", "--relax-definite-assignment"),
        ("/definiteAssignment:3", "--relax-definite-assignment:false"),
        ("/definiteAssignment:4", "--relax-definite-assignment:false"),
    ] {
        if trimmed.contains(needle) {
            flags.push(flag.to_owned());
        }
    }
    for tok in trimmed.split_whitespace() {
        let t = tok.trim_matches('"');
        if let Some(val) = t.strip_prefix("/induction:") {
            flags.push(format!("--induction:{val}"));
        }
    }
}

fn push_run_line_flags(trimmed: &str, flags: &mut Vec<String>) {
    push_legacy_run_flags(trimmed, flags);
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
                | "--default-function-opacity"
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
                let val = next_raw.trim_matches(|c| c == '"' || c == '\'');
                if !val.is_empty()
                    && !val.contains('%')
                    && !val.starts_with('>')
                    && !val.starts_with("PROVER_PATH=")
                {
                    flags.push(format!("--solver-option={val}"));
                    idx += 2;
                    continue;
                }
            }
        } else if let Some(rest) = tok
            .strip_prefix("--solver-option=")
            .or_else(|| tok.strip_prefix("--solver-option:"))
        {
            let val = rest.trim_matches(|c| c == '"' || c == '\'');
            if !val.is_empty() && !val.contains('%') && !val.starts_with("PROVER_PATH=") {
                flags.push(format!("--solver-option={val}"));
            }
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
            || tok.starts_with("--optimize-erasable-datatype-wrapper")
            || tok.starts_with("--manual-triggers")
            || tok.starts_with("--induction")
            || tok.starts_with("--resource-limit")
            || tok.starts_with("--default-function-opacity")
        {
            flags.push(tok.to_owned());
        }
        idx += 1;
    }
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
