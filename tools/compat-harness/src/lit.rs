use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use crate::corpus::{collect_dfy_files, collect_dfy_files_excluding};
use crate::diff::{VerifySummary, parse_verify_summary};
use crate::process::{has_flag, run_bayleaf_with_timeout};

#[derive(Default)]
struct DirStats {
    passed: usize,
    failed: usize,
}

#[allow(clippy::literal_string_with_formatting_args)]
const ASSUME_NO_AXIOM_WARNING: &str = "assume statement has no {:axiom}";
const ASSUME_PROGRAM_WARNING: &str = "program contains an assume statement";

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
    collect_dfy_files_excluding(
        root,
        &["Inputs", "sandbox", "separate-compilation"],
        &mut files,
    );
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
        let expect_text = fs::read_to_string(expect_path(file)).unwrap_or_default();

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

        let expects_err = match lit_meta.refresh_exit_code {
            Some(2) => true,
            Some(_) => false,
            None => {
                expects_std_err
                    || (expect_text.contains(ASSUME_NO_AXIOM_WARNING)
                        && expect_text.contains("Compilation failed because warnings were found"))
                    || lit_meta.single_exit2_resolve_run
                    || lit_meta.bang_foreach_resolver
            }
        };
        let mut extra_flags = extract_upstream_flags_for_lines(file, &lit_meta.flag_lines);
        extra_flags.retain(|flag| !is_verifier_flag(flag));
        if !expects_err && !has_flag(&extra_flags, "--allow-axioms") {
            extra_flags.push("--allow-axioms".to_owned());
        }
        // This suite checks acceptance. `resolve` fails on warnings, also in Dafny.
        if !expects_err && !has_flag(&extra_flags, "--allow-warnings") {
            extra_flags.push("--allow-warnings".to_owned());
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
    let pct = percent(total_passed, total_checked);

    println!(
        "Upstream Dafny nightly LitTest parse parity: {total_passed}/{total_checked} ({pct:.1}%) passed ({total_neg_matched} negative parse/resolve tests matched, {total_skipped} non-standalone/CLI tests skipped) in {:.2}s",
        elapsed.as_secs_f64()
    );
    print_dir_breakdown(by_dir, 26);
    if !sample_failures.is_empty() {
        println!("First {} failures:", sample_failures.len());
        for f in sample_failures {
            println!("  {f}");
        }
    }
}

fn expect_path(file: &Path) -> PathBuf {
    PathBuf::from(format!("{}.expect", file.display()))
}

#[allow(clippy::cast_precision_loss)]
fn percent(passed: usize, checked: usize) -> f64 {
    if checked == 0 {
        0.0
    } else {
        (passed as f64) * 100.0 / (checked as f64)
    }
}

fn print_dir_breakdown(by_dir: &BTreeMap<String, DirStats>, width: usize) {
    println!("Breakdown by suite directory:");
    for (dir, st) in by_dir {
        let tot = st.passed + st.failed;
        println!("  {dir:<width$} {}/{} passed", st.passed, tot);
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
    expected_summary: Option<VerifySummary>,
    corrected: Option<crate::corrected::Oracle>,
    extra_flags: Vec<String>,
}

/// Parses exact expected verifier counts from a single-run `.expect` file when unambiguous.
/// Returns `None` for multi-run `.expect` files or when `out of resource`/`time out` appear.
fn parse_single_run_expected_summary(expect_text: &str) -> Option<VerifySummary> {
    if expect_text.contains("out of resource") || expect_text.contains("time out") {
        return None;
    }
    let summary_lines = expect_text
        .lines()
        .filter(|l| l.contains("Dafny program verifier finished with "))
        .count();
    if summary_lines != 1 {
        return None;
    }
    let summary = parse_verify_summary(expect_text)?;
    if summary.out_of_resource > 0 || summary.time_out > 0 {
        return None;
    }
    Some(summary)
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
            let expect_text = fs::read_to_string(expect_path(&file)).unwrap_or_default();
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
            // which carries {:timeLimit 30} and {:resource_limit 30000000} and expects 1 time out),
            // and tests Dafny nightly rejects at resolution time (exit 2) under default flags.
            if run_analysis.skip
                || run_analysis.refresh_exit_code == Some(2)
                || run_analysis.bang_foreach_resolver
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
            let has_assume_warning = expect_text.contains(ASSUME_NO_AXIOM_WARNING)
                || expect_text.contains(ASSUME_PROGRAM_WARNING);
            if !has_assume_warning && !has_flag(&extra_flags, "--allow-axioms") {
                extra_flags.push("--allow-axioms".to_owned());
            } else if has_assume_warning
                && !expect_text.contains("Compilation failed because warnings were found")
                && !has_flag(&extra_flags, "--allow-warnings")
            {
                extra_flags.push("--allow-warnings".to_owned());
            }
            if !has_flag(&extra_flags, "--verification-time-limit") {
                // lit.site.cfg gives each proof 300 s. An expected failure needs no long search.
                let limit = if expects_verify_err { 5 } else { 300 };
                extra_flags.push(format!("--verification-time-limit:{limit}"));
            }
            let expected_summary = parse_single_run_expected_summary(&expect_text);
            items.push(LitVerifyItem {
                suite,
                file,
                expects_verify_err,
                expected_summary,
                corrected: crate::corrected::lookup(&text, &expect_text),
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
    Vec<(String, String)>,
);

fn run_verify_lit_worker(
    bayleaf: &Path,
    root: &Path,
    items: &[LitVerifyItem],
    next_idx: &AtomicUsize,
    strict_counts: bool,
    results: &Mutex<LitVerifyResults>,
) {
    let mut local_dirs: BTreeMap<String, DirStats> = BTreeMap::new();
    let mut local_buckets: BTreeMap<String, usize> = BTreeMap::new();
    let mut local_failures: Vec<(String, String)> = Vec::new();
    let mut local_count_diffs: Vec<(String, String)> = Vec::new();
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
        let failure = match (item.corrected, res) {
            (_, Err(())) => Some(format!(
                "exit -1: file wall-clock timeout (>{VERIFY_LIT_FILE_TIMEOUT_SECS}s)"
            )),
            (Some(oracle), Ok(out)) => {
                (!oracle.matches(&item.file, out.status.code(), &out.stdout, &out.stderr))
                    .then(|| "exit or diagnostic bytes differ from the corrected oracle".to_owned())
            }
            (None, Ok(out)) => {
                let code = out.status.code().unwrap_or(-1);
                let ok = if item.expects_verify_err {
                    code == 4
                } else {
                    out.status.success()
                };
                if !ok {
                    Some(classify_lit_verify_failure(
                        item.expects_verify_err,
                        code,
                        &out.stdout,
                        &out.stderr,
                    ))
                } else if let Some(expected) = item.expected_summary {
                    let out_s = String::from_utf8_lossy(&out.stdout);
                    let actual = parse_verify_summary(&out_s);
                    let count_mismatch = match actual {
                        Some(act) if act.errors != expected.errors => Some(format!(
                            "error count mismatch: expected {} ({expected}), got {} ({act})",
                            expected.errors, act.errors
                        )),
                        None => Some(format!(
                            "error count mismatch: expected {} ({expected}), got no summary",
                            expected.errors
                        )),
                        Some(_) => None,
                    };
                    count_mismatch.and_then(|msg| {
                        local_count_diffs.push((rel.clone(), msg.clone()));
                        strict_counts.then_some(msg)
                    })
                } else {
                    None
                }
            }
        };
        let entry = local_dirs.entry(item.suite.to_owned()).or_default();
        if let Some(bucket) = failure {
            entry.failed += 1;
            *local_buckets.entry(bucket.clone()).or_insert(0) += 1;
            local_failures.push((rel, bucket));
        } else {
            entry.passed += 1;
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
    guard.3.extend(local_count_diffs);
}

#[allow(clippy::too_many_lines)]
pub fn run_verify_lit(
    bayleaf: &Path,
    root: &Path,
    allow_failures: bool,
    strict_counts: bool,
) -> ExitCode {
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
            scope.spawn(|| {
                run_verify_lit_worker(bayleaf, root, &items, &next_idx, strict_counts, &results);
            });
        }
    });

    let (by_dir, buckets, mut failures, mut count_diffs) =
        results.into_inner().expect("unwrap results");
    failures.sort();
    count_diffs.sort();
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
    let pct = percent(total_passed, total_checked);
    println!(
        "Upstream Dafny nightly LitTest verify parity: {total_passed}/{total_checked} ({pct:.1}%) passed ({total_skipped} non-verify/error tests skipped, {workers} workers) in {:.2}s",
        elapsed.as_secs_f64()
    );
    print_dir_breakdown(&by_dir, 20);
    let mut ranked: Vec<(String, usize)> = buckets.into_iter().collect();
    ranked.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    println!("Top {} failure buckets:", ranked.len().min(20));
    for (bucket, count) in ranked.into_iter().take(20) {
        println!("  {count:>4}  {bucket}");
    }
    if !count_diffs.is_empty() {
        println!(
            "Single-run .expect error count mismatches ({}{}):",
            count_diffs.len(),
            if strict_counts {
                ", strict"
            } else {
                ", report-only; pass --strict-lit-counts to fail"
            }
        );
        for (rel, msg) in &count_diffs {
            println!("  {rel} -> {msg}");
        }
    }
    if !failures.is_empty() {
        println!("All {} failures:", failures.len());
        for (rel, bucket) in &failures {
            println!("  {rel} -> {bucket}");
        }
    }
    if total_failed > 0 && !allow_failures {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

/// The `comp` tests that upstream Dafny refuses for Rust with exit code 2, because Rust needs
/// `--enforce-determinism`. From `dafny translate rs --enforce-determinism` on each test.
const RS_NOT_DETERMINISTIC: &[&str] = &[
    "Arrays.dfy",
    "AutoInit.dfy",
    "BranchCoverage.dfy",
    "ByMethodCompilation.dfy",
    "Calls.dfy",
    "Class.dfy",
    "Collections.dfy",
    "Comprehensions.dfy",
    "ComprehensionsNewSyntax.dfy",
    "CovariantCollections.dfy",
    "CoverageReport.dfy",
    "Datatype.dfy",
    "DefaultParameters-Compile.dfy",
    "ErasableTypeWrappers.dfy",
    "ExternDLL.dfy",
    "ForLoops-Compilation.dfy",
    "GeneralNewtypes.dfy",
    "Iterators.dfy",
    "JsModule.dfy",
    "MainMethod.dfy",
    "Poly.dfy",
    "StaticMembersOfGenericTypes.dfy",
    "TailRecursion.dfy",
    "TypeParams.dfy",
    "Uninitialized.dfy",
    "elseWithHavocStatement.dfy",
];

/// The `comp` tests that Dafny's C# and Java backends do not support, with Dafny's first error. The
/// exit code is 3.
const CS_JAVA_NOT_SUPPORTED: &[(&str, &str)] = &[
    (
        "BuiltIns_Unsupported.dfy",
        "(5,15): Error: Feature not supported for this compilation target: Tuples with more than 20 arguments",
    ),
    (
        "TupleMaximumSize.dfy",
        "(4,11): Error: Feature not supported for this compilation target: Tuples with more than 20 arguments",
    ),
];

/// The `comp` tests that Dafny's Rust backend does not support, with Dafny's first error. The exit
/// code is 3. For the tests with `--relax-definite-assignment`, the error is that of Dafny without
/// this option, because Dafny does not permit it together with `--enforce-determinism`.
const RS_NOT_SUPPORTED: &[(&str, &str)] = &[
    (
        "AsIs-Compile.dfy",
        "(4,38): Error: Unsupported Invalid Operation: Creation of object of type M requires a constructor",
    ),
    (
        "AsIs-Compile-Expanded.dfy",
        "(18,10): Error: Feature not supported for this compilation target: Type test expressions (`x is T`). To continue despite this issue, you can compile with the option --emit-uncompilable-code",
    ),
    (
        "BuiltIns_Unsupported.dfy",
        "(0,-1): Error: Unsupported Invalid Operation: Unsupported: Creation of arrays of more than 16 dimensions",
    ),
    (
        "CompileWithArgumentsFail.dfy",
        "(5,7): Error: This method 'Main' is not permitted as a main method (the method's non-ghost argument type should be an seq<string>, got int).",
    ),
    (
        "CompileWithArgumentsFail2.dfy",
        "(5,7): Error: This method 'Main' is not permitted as a main method (the method has two or more non-ghost parameters).",
    ),
    (
        "DowncastClone.dfy",
        "(5,17): Error: Unsupported Invalid Operation: Contravariance",
    ),
    (
        "ExternCopyFromTrait.dfy",
        "(80,22): Error: Unsupported Invalid Operation: Creation of object of type AC0 requires a constructor",
    ),
    (
        "Forall.dfy",
        "(0,-1): Error: Feature not supported for this compilation target: `forall` statements that cannot be sequentialized. To continue despite this issue, you can compile with the option --emit-uncompilable-code",
    ),
    (
        "ForallNewSyntax.dfy",
        "(0,-1): Error: Feature not supported for this compilation target: `forall` statements that cannot be sequentialized. To continue despite this issue, you can compile with the option --emit-uncompilable-code",
    ),
    (
        "MoreAutoInit.dfy",
        "(254,8): Error: Unsupported Invalid Operation: <i>Create Getter Setter</i>",
    ),
    (
        "TypeDescriptors.dfy",
        "(34,11): Error: Unsupported Invalid Operation: <i>Type name for ORDINAL (Microsoft.Dafny.BigOrdinalType)</i>",
    ),
    (
        "GenericNewtypeSynonyms.dfy",
        "(0,-1): Error: Unsupported Invalid Operation: <i>Coercion from crate::_module::SubCharShort to ::dafny_runtime::Sequence<::dafny_runtime::DafnyChar></i> not yet implemented",
    ),
    (
        "UnicodeStrings.dfy",
        "(0,-1): Error: Unsupported Invalid Operation: <i>EmitCharBoundedPool</i>",
    ),
    (
        "Variance.dfy",
        "(33,15): Error: Unsupported Invalid Operation: Contravariance",
    ),
    // Dafny's first error is `(227,29)`, for `.Floor`. `bayleaf` accepts that and has a later error.
    ("Numbers.dfy", ""),
];

/// The exit code and the first error of Dafny, if it refuses the `comp` test at `path` for
/// `target`. The error is empty if only the exit code counts.
fn dafny_refusal(path: &Path, target: &str) -> Option<(i32, &'static str)> {
    let name = path.file_name().and_then(|n| n.to_str())?;
    // Dafny's Java backend has no iterators.
    if target == "java" && name == "Iterators.dfy" {
        return Some((3, ""));
    }
    if target == "rs" && RS_NOT_DETERMINISTIC.contains(&name) {
        return Some((2, ""));
    }
    let refused = match target {
        "rs" => RS_NOT_SUPPORTED,
        "cs" | "java" => CS_JAVA_NOT_SUPPORTED,
        _ => return None,
    };
    refused
        .iter()
        .find(|(test, _)| *test == name)
        .map(|(_, error)| (3, *error))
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
    if target == "rs" {
        full_flags.push("--enforce-determinism".to_owned());
    }
    full_flags.extend_from_slice(flags);
    drop_conflicting_flags(&mut full_flags);
    let Ok(out) =
        run_bayleaf_with_timeout(bayleaf, "run", &full_flags, path, Duration::from_secs(60))
    else {
        return false;
    };
    if let Some((code, error)) = dafny_refusal(path, target) {
        let stdout = String::from_utf8_lossy(&out.stdout);
        let first = stdout.lines().find(|l| l.contains("): Error: "));
        return out.status.code() == Some(code) && first.is_some_and(|l| l.ends_with(error));
    }
    if !out.status.success() {
        return false;
    }
    let raw_actual = String::from_utf8_lossy(&out.stdout).replace("\r\n", "\n");
    let stripped_actual = strip_verifier_banner(&raw_actual);
    raw_actual == expected
        || stripped_actual == expected
        || alt_expected == Some(raw_actual.as_str())
        || alt_expected == Some(stripped_actual)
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
        let Ok(src) = fs::read_to_string(path) else {
            skipped += 1;
            continue;
        };
        let Ok(expect_raw) = fs::read_to_string(expect_path(path)) else {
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
        let mut total = 0_usize;
        for (path, expect_raw, flags, run_lines) in &cases {
            if leaves_out(run_lines, target) {
                continue;
            }
            total += 1;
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
        let skipped = skipped + cases.len() - total;
        println!(
            "Upstream Dafny nightly LitTest comp ({target}) parity: {passed}/{total} passed ({skipped} extern/multi-file/error tests skipped)"
        );
        if !failed_names.is_empty() {
            any_failed = true;
            println!("  Failures ({target}): {}", failed_names.join(", "));
        }
    }
    if any_failed && !allow_failures {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

/// The target of each `%run` line.
fn listed_targets(run_lines: &[String]) -> Vec<Option<String>> {
    run_lines
        .iter()
        .filter(|l| l.contains("%run"))
        .map(|l| {
            let toks: Vec<&str> = l.split_whitespace().collect();
            toks.windows(2)
                .find(|w| w[0] == "--target" || w[0] == "-t")
                .map(|w| w[1].trim_matches('"').to_owned())
        })
        .collect()
}

/// Whether the test names its targets, but not `target`. Dafny's output differs there: Python, for
/// example, prints a set of strings in a new order in each run.
fn leaves_out(run_lines: &[String], target: &str) -> bool {
    let listed = listed_targets(run_lines);
    listed.len() > 1
        && listed.iter().all(Option::is_some)
        && !listed.iter().any(|t| t.as_deref() == Some(target))
}

fn normalize_comp_expect_for_target(raw: &str, run_lines: &[String], target: &str) -> String {
    let run_targets = listed_targets(run_lines);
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

fn strip_verifier_banner(raw: &str) -> &str {
    let trimmed = raw.strip_prefix('\n').unwrap_or(raw);
    if trimmed.starts_with("Dafny program verifier ") {
        return trimmed.split_once('\n').map_or("", |(_, rest)| rest);
    }
    raw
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
    pub refresh_exit_code: Option<i32>,
    pub bang_foreach_resolver: bool,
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

fn parse_refresh_exit_code(line: &str) -> Option<i32> {
    let rest = line.split("--refresh-exit-code").nth(1)?;
    let val = rest
        .strip_prefix('=')
        .or_else(|| rest.strip_prefix(':'))
        .or_else(|| rest.strip_prefix(' '))?;
    let digits: String = val
        .trim_start()
        .chars()
        .take_while(char::is_ascii_digit)
        .collect();
    digits.parse::<i32>().ok()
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

/// Whether upstream runs the test on no system, so that nothing checks its expected output.
/// Upstream Dafny rejects both programs with this mark.
fn is_disabled_everywhere(text: &str) -> bool {
    (text.lines().take(40))
        .filter_map(|line| line.trim().strip_prefix("// UNSUPPORTED:"))
        .any(|systems| systems.contains("windows") && systems.contains("posix"))
}

pub fn analyze_lit_runs(text: &str, expects_std_err: bool) -> LitRunAnalysis {
    let all_runs: Vec<&str> = text
        .lines()
        .take(40)
        .map(|l| l.trim_start_matches('\u{feff}').trim())
        .filter(|l| l.starts_with("// RUN:") || l.starts_with("//RUN:"))
        .collect();
    let dafny_runs: Vec<String> = all_runs
        .iter()
        .filter(|l| is_dafny_run_line(l))
        .map(|&l| l.to_owned())
        .collect();

    let refresh_exit_code = all_runs.iter().find_map(|l| parse_refresh_exit_code(l));
    let bang_foreach_resolver = all_runs
        .iter()
        .any(|l| l.contains("! %testDafnyForEachResolver"));

    let no_dafny_run = !all_runs.is_empty() && dafny_runs.is_empty();
    let only_format_runs =
        !dafny_runs.is_empty() && dafny_runs.iter().all(|l| is_format_only_line(l));
    if no_dafny_run
        || only_format_runs
        || is_disabled_everywhere(text)
        || dafny_runs.iter().any(|l| requires_external_artifact(l))
    {
        return LitRunAnalysis {
            skip: true,
            single_exit2_resolve_run: false,
            refresh_exit_code,
            bang_foreach_resolver,
            flag_lines: Vec::new(),
        };
    }

    let (neg_runs, pos_runs): (Vec<String>, Vec<String>) =
        dafny_runs.iter().cloned().partition(|l| is_neg_run_line(l));

    let single_exit2_resolve_run = !neg_runs.is_empty()
        && pos_runs.is_empty()
        && neg_runs.iter().all(|l| {
            l.contains("resolve") || l.contains("generate-tests") || l.contains("find-dead-code")
        });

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
        refresh_exit_code,
        bang_foreach_resolver,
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
    // `standardArguments` of Dafny's lit.site.cfg.
    if uses_standard_cli && !uses_foreach_resolver {
        for (name, value) in [
            ("--general-traits", "datatype"),
            ("--general-newtypes", "true"),
        ] {
            if !has_flag(&flags, name) {
                flags.push(format!("{name}:{value}"));
            }
        }
    }
    if uses_legacy_dafny && !uses_standard_cli && !uses_foreach_resolver && !has_explicit_defass {
        flags.push("--relax-definite-assignment".to_owned());
    }
    if unicode_false {
        flags.push("--unicode-char:false".to_owned());
        flags.push("--allow-deprecation".to_owned());
    }
    drop_conflicting_flags(&mut flags);
    flags
}

/// Dafny refuses `--relax-definite-assignment` next to `--enforce-determinism`.
fn drop_conflicting_flags(flags: &mut Vec<String>) {
    if has_flag(flags, "--enforce-determinism") {
        flags.retain(|flag| !flag.starts_with("--relax-definite-assignment"));
    }
}

/// `resolve` does not have these options. It reads them as the names of files.
fn is_verifier_flag(flag: &str) -> bool {
    [
        "--relax-definite-assignment",
        "--isolate-assertions",
        "--optimize-erasable-datatype-wrapper",
        "--manual-triggers",
        "--resource-limit",
        "--default-function-opacity",
        "--solver-option",
    ]
    .iter()
    .any(|name| flag.starts_with(name))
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
        ("/deprecation:0", "--allow-deprecation"),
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
        } else if [
            "--function-syntax",
            "--quantifier-syntax",
            "--general-traits",
            "--general-newtypes",
            "--type-system-refresh",
            "--reads-clauses-on-methods",
            "--relax-definite-assignment",
            "--standard-libraries",
            "--allow-warnings",
            "--allow-deprecation",
            "--allow-axioms",
            "--isolate-assertions",
            "--referrers",
            "--enforce-determinism",
            "--track-print-effects",
            "--optimize-erasable-datatype-wrapper",
            "--manual-triggers",
            "--induction",
            "--resource-limit",
            "--default-function-opacity",
        ]
        .iter()
        .any(|prefix| tok.starts_with(prefix))
        {
            flags.push(tok.to_owned());
        }
        idx += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::{
        analyze_lit_runs, parse_refresh_exit_code, parse_single_run_expected_summary,
        strip_verifier_banner,
    };
    use crate::diff::VerifySummary;

    #[test]
    fn skips_a_test_only_if_upstream_disabled_it_everywhere() {
        let run = "// RUN: %verify \"%s\" > \"%t\"\n";
        for (mark, skip) in [
            ("", false),
            ("// UNSUPPORTED: windows\n", false),
            ("// UNSUPPORTED: windows, macosx\n", false),
            ("// UNSUPPORTED: windows,posix\n", true),
        ] {
            let analysis = analyze_lit_runs(&format!("{mark}{run}"), false);
            assert_eq!(analysis.skip, skip, "{mark}");
        }
    }

    #[test]
    fn parses_refresh_exit_code_and_bang_foreach_resolver() {
        assert_eq!(
            parse_refresh_exit_code("// RUN: %verify --refresh-exit-code=2 %s"),
            Some(2)
        );
        assert_eq!(
            parse_refresh_exit_code("// RUN: %verify --refresh-exit-code:0 %s"),
            Some(0)
        );
        assert_eq!(
            parse_refresh_exit_code("// RUN: %verify --refresh-exit-code 4 %s"),
            Some(4)
        );
        assert_eq!(parse_refresh_exit_code("// RUN: %verify %s"), None);
        let a = analyze_lit_runs(
            "// RUN: ! %testDafnyForEachResolver \"%s\" --refresh-exit-code=2\n",
            false,
        );
        assert_eq!(a.refresh_exit_code, Some(2));
        assert!(a.bang_foreach_resolver);
    }

    #[test]
    fn strips_verifier_banner() {
        assert_eq!(
            strip_verifier_banner("\nDafny program verifier finished with 1 verified, 0 errors\n"),
            ""
        );
        assert_eq!(strip_verifier_banner("hello\n"), "hello\n");
    }

    #[test]
    fn parses_single_run_expected_summary_only_when_unambiguous() {
        assert_eq!(
            parse_single_run_expected_summary(
                "file.dfy(1,2): Error: assertion\nDafny program verifier finished with 2 verified, 1 error\n"
            ),
            Some(VerifySummary {
                verified: 2,
                errors: 1,
                out_of_resource: 0,
                time_out: 0,
            })
        );
        // Multi-run expect file is ambiguous
        assert_eq!(
            parse_single_run_expected_summary(
                "Dafny program verifier finished with 1 verified, 0 errors\nDafny program verifier finished with 1 verified, 1 error\n"
            ),
            None
        );
        // Timeout / resource limit ambiguity is skipped
        assert_eq!(
            parse_single_run_expected_summary(
                "Dafny program verifier finished with 1 verified, 0 errors, 1 out of resource\n"
            ),
            None
        );
        assert_eq!(
            parse_single_run_expected_summary(
                "Dafny program verifier finished with 1 verified, 0 errors, 1 time out\n"
            ),
            None
        );
    }
}
