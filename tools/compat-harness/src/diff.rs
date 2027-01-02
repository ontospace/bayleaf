use std::collections::BTreeSet;
use std::env;
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::fs;
#[cfg(unix)]
use std::os::unix::process::CommandExt as _;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Output, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use crate::corpus::collect_dfy_files;
use crate::process::{drain, kill_process_tree};

const KNOWN_CRASHES_FILE: &str = "tools/compat-harness/known-upstream-crashes.txt";
const KNOWN_FIXTURE_DIFFS_FILE: &str = "tools/compat-harness/known-fixture-diffs.txt";
const CORPUS_JOBS_DIR: &str = "tools/compat-harness/corpus/jobs";
const CORPUS_KNOWN_CRASHES_FILE: &str = "tools/compat-harness/corpus/known-upstream-crashes.txt";
const CORPUS_KNOWN_DIFFS_FILE: &str = "tools/compat-harness/corpus/known-diffs.txt";
const DEFAULT_CORPUS_BASE: &str = ".dafny-corpus";

const UPSTREAM_CRASH_MARKERS: &[&str] = &[
    "Unhandled exception",
    "Process terminated. Assertion failed",
    "Encountered internal compilation exception",
    "Internal error occurred during verification",
    "Stack overflow",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifySummary {
    pub verified: usize,
    pub errors: usize,
    pub out_of_resource: usize,
    pub time_out: usize,
}

impl std::fmt::Display for VerifySummary {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} verified, {} errors", self.verified, self.errors)?;
        if self.out_of_resource > 0 {
            write!(f, ", {} out of resource", self.out_of_resource)?;
        }
        if self.time_out > 0 {
            write!(f, ", {} time out", self.time_out)?;
        }
        Ok(())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DiffOutcome {
    Matched,
    BayleafCrash,
    UpstreamCrash,
    ExitDiff,
    CountDiff,
    OutputDiff,
    Corrected,
    UntrackedCrash,
    KnownDiff,
    Timeout,
    Missing,
}

impl DiffOutcome {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Matched => "matched",
            Self::BayleafCrash => "bayleaf_crash",
            Self::UpstreamCrash => "upstream_crash",
            Self::ExitDiff => "exit_diff",
            Self::CountDiff => "count_diff",
            Self::OutputDiff => "output_diff",
            Self::Corrected => "corrected",
            Self::UntrackedCrash => "untracked_crash",
            Self::KnownDiff => "known_diff",
            Self::Timeout => "timeout",
            Self::Missing => "missing",
        }
    }

    pub fn is_failure(self) -> bool {
        !matches!(self, Self::Matched | Self::Corrected | Self::UpstreamCrash)
    }
}

pub fn resolve_dafny_oracle() -> Option<PathBuf> {
    let env_bin = env::var("BAYLEAF_DAFNY_BIN").ok();
    let path_var = env::var_os("PATH");
    resolve_dafny_oracle_from(
        env_bin.as_deref(),
        Path::new(".dafny-bin/dafny/dafny"),
        path_var.as_deref(),
    )
}

fn absolutize(p: PathBuf) -> PathBuf {
    std::path::absolute(&p).unwrap_or(p)
}

fn resolve_dafny_oracle_from(
    env_bin: Option<&str>,
    repo_default: &Path,
    path_var: Option<&OsStr>,
) -> Option<PathBuf> {
    if let Some(raw) = env_bin {
        let trimmed = raw.trim();
        if !trimmed.is_empty() {
            let p = PathBuf::from(trimmed);
            if p.exists() {
                return Some(absolutize(p));
            }
        }
    }
    if repo_default.exists() {
        return Some(absolutize(repo_default.to_path_buf()));
    }
    if let Some(paths) = path_var {
        for dir in env::split_paths(paths) {
            let candidate = dir.join("dafny");
            if candidate.is_file() {
                return Some(absolutize(candidate));
            }
            #[cfg(windows)]
            {
                let exe = dir.join("dafny.exe");
                if exe.is_file() {
                    return Some(absolutize(exe));
                }
            }
        }
    }
    None
}

fn oracle_spawn_error(err: &std::io::Error) -> (DiffOutcome, String) {
    (
        DiffOutcome::Missing,
        format!("failed to spawn oracle: {err}"),
    )
}

pub fn is_upstream_crash(exit_code: i32, stdout: &str, stderr: &str) -> bool {
    if !(0..=5).contains(&exit_code) {
        return true;
    }
    stdout.lines().chain(stderr.lines()).any(|line| {
        // A diagnostic can quote a source line that mentions a crash.
        let text = line.trim_start();
        UPSTREAM_CRASH_MARKERS
            .iter()
            .any(|marker| text.starts_with(marker))
            || (!text.contains(" | ")
                && text.contains("): Error: Internal error occurred during verification"))
    })
}

pub fn is_bayleaf_crash(exit_code: i32, stdout: &str, stderr: &str) -> bool {
    !(0..=5).contains(&exit_code)
        || stdout.lines().chain(stderr.lines()).any(|line| {
            let text = line.trim_start();
            text.starts_with("panicked at")
                || (text.starts_with("thread ") && text.contains(" panicked at"))
        })
}

pub fn parse_verify_summary(output: &str) -> Option<VerifySummary> {
    let mut last: Option<VerifySummary> = None;
    for line in output.lines() {
        let Some((_, rest)) = line.split_once("Dafny program verifier finished with ") else {
            continue;
        };
        let mut verified: Option<usize> = None;
        let mut errors: Option<usize> = None;
        let mut out_of_resource = 0_usize;
        let mut time_out = 0_usize;
        for part in rest.split([',', ';']) {
            let t = part.trim();
            let digit_bytes = t.bytes().take_while(u8::is_ascii_digit).count();
            if digit_bytes == 0 {
                continue;
            }
            let Some((num_s, label_raw)) = t.split_at_checked(digit_bytes) else {
                continue;
            };
            let Ok(num) = num_s.parse::<usize>() else {
                continue;
            };
            let label = label_raw.trim().trim_end_matches('.');
            if label == "verified" {
                verified = Some(num);
            } else if label == "error" || label == "errors" {
                errors = Some(num);
            } else if label.starts_with("out of resource") {
                out_of_resource = num;
            } else if label.starts_with("time out") || label.starts_with("timed out") {
                time_out = num;
            }
        }
        if let (Some(v), Some(e)) = (verified, errors) {
            last = Some(VerifySummary {
                verified: v,
                errors: e,
                out_of_resource,
                time_out,
            });
        }
    }
    last
}

pub fn compare_commands(b: &Output, d: &Output, documented_crash: bool) -> (DiffOutcome, String) {
    let (outcome, detail) = compare_verify_outputs(
        b.status.code().unwrap_or(-1),
        &b.stdout,
        &b.stderr,
        d.status.code().unwrap_or(-1),
        &d.stdout,
        &d.stderr,
    );
    if outcome == DiffOutcome::UpstreamCrash
        && (!documented_crash
            || !is_upstream_crash(
                0,
                &String::from_utf8_lossy(&d.stdout),
                &String::from_utf8_lossy(&d.stderr),
            ))
    {
        (DiffOutcome::UntrackedCrash, detail)
    } else {
        (outcome, detail)
    }
}

fn byte_diff(stream: &str, a: &[u8], b: &[u8]) -> Option<String> {
    if a == b {
        return None;
    }
    let i = a
        .iter()
        .zip(b)
        .position(|(x, y)| x != y)
        .unwrap_or_else(|| a.len().min(b.len()));
    let excerpt = |s: &[u8]| {
        let end = s.len().min(i + 56);
        format!("{:?}", String::from_utf8_lossy(&s[i..end]))
    };
    Some(format!(
        "{stream} differs at byte {i}: bayleaf ({} bytes) {} vs dafny ({} bytes) {}",
        a.len(),
        excerpt(a),
        b.len(),
        excerpt(b)
    ))
}

fn compare_verify_outputs(
    b_code: i32,
    b_stdout: &[u8],
    b_stderr: &[u8],
    d_code: i32,
    d_stdout: &[u8],
    d_stderr: &[u8],
) -> (DiffOutcome, String) {
    // Decoding is for classification and error messages only.
    let b_out = &*String::from_utf8_lossy(b_stdout);
    let b_err = &*String::from_utf8_lossy(b_stderr);
    let d_out = &*String::from_utf8_lossy(d_stdout);
    let d_err = &*String::from_utf8_lossy(d_stderr);
    if is_bayleaf_crash(b_code, b_out, b_err) {
        let snippet = first_nonempty_line(b_err, b_out);
        return (
            DiffOutcome::BayleafCrash,
            format!("bayleaf crashed (exit {b_code}): {snippet}"),
        );
    }
    if is_upstream_crash(d_code, d_out, d_err) {
        let snippet = first_nonempty_line(d_err, d_out);
        return (
            DiffOutcome::UpstreamCrash,
            format!("upstream dafny crashed (exit {d_code}): {snippet}"),
        );
    }
    if b_code != d_code {
        let b_sum =
            parse_verify_summary(b_out).map_or_else(|| "no summary".to_owned(), |s| s.to_string());
        let d_sum =
            parse_verify_summary(d_out).map_or_else(|| "no summary".to_owned(), |s| s.to_string());
        return (
            DiffOutcome::ExitDiff,
            format!("exit mismatch: bayleaf={b_code} ({b_sum}) vs dafny={d_code} ({d_sum})"),
        );
    }
    let b_sum = parse_verify_summary(b_out);
    let d_sum = parse_verify_summary(d_out);
    if b_sum != d_sum {
        let b_s = b_sum.map_or_else(|| "no summary".to_owned(), |s| s.to_string());
        let d_s = d_sum.map_or_else(|| "no summary".to_owned(), |s| s.to_string());
        return (
            DiffOutcome::CountDiff,
            format!("summary mismatch (exit {b_code}): bayleaf=({b_s}) vs dafny=({d_s})"),
        );
    }
    if let Some(detail) =
        byte_diff("stdout", b_stdout, d_stdout).or_else(|| byte_diff("stderr", b_stderr, d_stderr))
    {
        return (DiffOutcome::OutputDiff, detail);
    }
    (DiffOutcome::Matched, String::new())
}

fn first_nonempty_line(primary: &str, secondary: &str) -> String {
    primary
        .lines()
        .chain(secondary.lines())
        .map(str::trim)
        .find(|l| !l.is_empty())
        .unwrap_or("")
        .chars()
        .take(140)
        .collect()
}

pub fn run_cmd_with_timeout(
    bin: &Path,
    args: &[String],
    cwd: Option<&Path>,
    limit: Duration,
) -> Result<Output, std::io::Error> {
    let mut cmd = Command::new(bin);
    cmd.args(args).stdout(Stdio::piped()).stderr(Stdio::piped());
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
    }
    #[cfg(unix)]
    cmd.process_group(0);

    let mut child = cmd.spawn()?;
    let out_handle = drain(child.stdout.take().expect("stdout pipe"));
    let err_handle = drain(child.stderr.take().expect("stderr pipe"));
    let start = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break Some(status),
            Ok(None) if start.elapsed() < limit => std::thread::sleep(Duration::from_millis(25)),
            Ok(None) | Err(_) => break None,
        }
    };
    if status.is_none() {
        kill_process_tree(&mut child);
        let _ = out_handle.join();
        let _ = err_handle.join();
        return Err(std::io::Error::new(
            std::io::ErrorKind::TimedOut,
            format!("timed out after {}s", limit.as_secs()),
        ));
    }
    let stdout = out_handle.join().unwrap_or_default();
    let stderr = err_handle.join().unwrap_or_default();
    status
        .map(|status| Output {
            status,
            stdout,
            stderr,
        })
        .ok_or_else(|| std::io::Error::new(std::io::ErrorKind::TimedOut, "process wait failed"))
}

fn load_allowlist(rel_path: &str, manifest_rel: &str) -> BTreeSet<String> {
    let candidates = [
        PathBuf::from(rel_path),
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(manifest_rel),
    ];
    let Some(path) = candidates.into_iter().find(|p| p.exists()) else {
        return BTreeSet::new();
    };
    let Ok(text) = fs::read_to_string(path) else {
        return BTreeSet::new();
    };
    text.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .map(|l| l.replace('\\', "/"))
        .collect()
}

fn load_known_upstream_crashes() -> BTreeSet<String> {
    load_allowlist(KNOWN_CRASHES_FILE, "known-upstream-crashes.txt")
}

fn load_corpus_upstream_crashes() -> BTreeSet<String> {
    load_allowlist(
        CORPUS_KNOWN_CRASHES_FILE,
        "corpus/known-upstream-crashes.txt",
    )
}

fn load_known_diffs(
    override_path: Option<&Path>,
    strict: bool,
    default_rel: &str,
    default_manifest_rel: &str,
) -> BTreeSet<String> {
    if strict {
        return BTreeSet::new();
    }
    if let Some(p) = override_path {
        let Ok(text) = fs::read_to_string(p) else {
            eprintln!("Warning: could not read known-diffs file {}", p.display());
            return BTreeSet::new();
        };
        return text
            .lines()
            .map(str::trim)
            .filter(|l| !l.is_empty() && !l.starts_with('#'))
            .map(|l| l.replace('\\', "/"))
            .collect();
    }
    load_allowlist(default_rel, default_manifest_rel)
}

/// Label previously reported differences for triage. They still fail the run.
/// `BayleafCrash` and `Missing` are never downgraded. Returns IDs that now matched.
fn apply_known_diffs(records: &mut [DiffRecord], known_diffs: &BTreeSet<String>) -> Vec<String> {
    let mut fixed = Vec::new();
    for rec in records {
        if !known_diffs.contains(&rec.id) {
            continue;
        }
        match rec.outcome {
            DiffOutcome::ExitDiff | DiffOutcome::CountDiff | DiffOutcome::OutputDiff => {
                rec.outcome = DiffOutcome::KnownDiff;
            }
            DiffOutcome::Matched => fixed.push(rec.id.clone()),
            _ => {}
        }
    }
    fixed.sort();
    fixed
}

fn worker_count() -> usize {
    std::thread::available_parallelism().map_or(2, |n| (n.get() / 2).clamp(2, 6))
}

#[derive(Debug, Clone)]
struct DiffRecord {
    id: String,
    suite: Option<String>,
    outcome: DiffOutcome,
    detail: String,
    dafny_ms: Option<f64>,
    bayleaf_ms: Option<f64>,
    speedup: Option<f64>,
}

impl DiffRecord {
    fn simple(id: String, outcome: DiffOutcome, detail: String) -> Self {
        Self {
            id,
            suite: None,
            outcome,
            detail,
            dafny_ms: None,
            bayleaf_ms: None,
            speedup: None,
        }
    }
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn compute_speedup(dafny_ms: f64, bayleaf_ms: f64) -> Option<f64> {
    if bayleaf_ms > 0.0 && dafny_ms.is_finite() && bayleaf_ms.is_finite() {
        Some(dafny_ms / bayleaf_ms)
    } else {
        None
    }
}

fn perf_stats(records: &[DiffRecord]) -> (usize, Option<f64>, Vec<&DiffRecord>, Vec<&DiffRecord>) {
    let mut ratios = Vec::new();
    let mut slower = Vec::new();
    let mut sub_2x = Vec::new();
    for rec in records {
        if let Some(sp) = rec.speedup {
            ratios.push(sp.max(1e-9));
            if sp < 1.0 {
                slower.push(rec);
            } else if sp < 2.0 {
                sub_2x.push(rec);
            }
        }
    }
    let cmp_speedup = |a: &&DiffRecord, b: &&DiffRecord| {
        a.speedup
            .unwrap_or(f64::INFINITY)
            .total_cmp(&b.speedup.unwrap_or(f64::INFINITY))
    };
    slower.sort_by(cmp_speedup);
    sub_2x.sort_by(cmp_speedup);
    let geomean = if ratios.is_empty() {
        None
    } else {
        #[allow(clippy::cast_precision_loss)]
        let mean_ln = ratios.iter().map(|r| r.ln()).sum::<f64>() / ratios.len() as f64;
        Some(mean_ln.exp())
    };
    (ratios.len(), geomean, slower, sub_2x)
}

fn format_opt_f64(val: Option<f64>) -> String {
    val.map_or_else(|| "null".to_owned(), |v| format!("{v:.3}"))
}

fn write_json_report(path: &Path, records: &[DiffRecord]) -> std::io::Result<()> {
    let categories = [
        DiffOutcome::Matched,
        DiffOutcome::BayleafCrash,
        DiffOutcome::ExitDiff,
        DiffOutcome::CountDiff,
        DiffOutcome::OutputDiff,
        DiffOutcome::Corrected,
        DiffOutcome::UntrackedCrash,
        DiffOutcome::KnownDiff,
        DiffOutcome::UpstreamCrash,
        DiffOutcome::Timeout,
        DiffOutcome::Missing,
    ];
    let (measured, geomean, slower, sub_2x) = perf_stats(records);
    let mut out = String::from("{\n");
    out.push_str("  \"summary\": {\n");
    for (i, cat) in categories.iter().enumerate() {
        let count = records.iter().filter(|r| r.outcome == *cat).count();
        let comma = if i + 1 < categories.len() { "," } else { "" };
        let _ = writeln!(out, "    \"{}\": {count}{comma}", cat.as_str());
    }
    out.push_str("  },\n");
    if measured > 0 {
        out.push_str("  \"perf_summary\": {\n");
        let _ = writeln!(out, "    \"measured\": {measured},");
        let _ = writeln!(out, "    \"geomean_speedup\": {},", format_opt_f64(geomean));
        let _ = writeln!(out, "    \"slower_than_dafny\": {},", slower.len());
        let _ = writeln!(out, "    \"under_2x\": {}", sub_2x.len());
        out.push_str("  },\n");
    }
    for (ci, cat) in categories.iter().enumerate() {
        let _ = writeln!(out, "  \"{}\": [", cat.as_str());
        let matching: Vec<&DiffRecord> = records.iter().filter(|r| r.outcome == *cat).collect();
        for (ri, rec) in matching.iter().enumerate() {
            let comma = if ri + 1 < matching.len() { "," } else { "" };
            let suite_field = rec
                .suite
                .as_deref()
                .map_or_else(String::new, |s| format!(", \"suite\": {}", json_escape(s)));
            let timing_fields = if rec.dafny_ms.is_some() || rec.bayleaf_ms.is_some() {
                format!(
                    ", \"dafny_ms\": {}, \"bayleaf_ms\": {}, \"speedup\": {}",
                    format_opt_f64(rec.dafny_ms),
                    format_opt_f64(rec.bayleaf_ms),
                    format_opt_f64(rec.speedup)
                )
            } else {
                String::new()
            };
            let _ = writeln!(
                out,
                "    {{\"id\": {}, \"detail\": {}{suite_field}{timing_fields}}}{comma}",
                json_escape(&rec.id),
                json_escape(&rec.detail)
            );
        }
        let cat_comma = if ci + 1 < categories.len() { "," } else { "" };
        let _ = writeln!(out, "  ]{cat_comma}");
    }
    out.push_str("}\n");
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    fs::write(path, out)
}

fn print_perf_outliers(records: &[DiffRecord]) {
    let (measured, geomean, slower, sub_2x) = perf_stats(records);
    if measured == 0 {
        return;
    }
    let geo_s = geomean.map_or_else(|| "n/a".to_owned(), |g| format!("{g:.2}x"));
    println!(
        "Perf summary ({measured} timed jobs): geomean_speedup={geo_s} | slower_than_dafny (<1.0x)={} | 1.0x..2.0x={}",
        slower.len(),
        sub_2x.len()
    );
    if !slower.is_empty() {
        println!(
            "  Top slower than Dafny (<1.0x, showing {} of {}):",
            slower.len().min(15),
            slower.len()
        );
        for rec in slower.iter().take(15) {
            println!(
                "    {:>5.2}x  bayleaf={:>7.1}ms  dafny={:>7.1}ms  {}",
                rec.speedup.unwrap_or(0.0),
                rec.bayleaf_ms.unwrap_or(0.0),
                rec.dafny_ms.unwrap_or(0.0),
                rec.id
            );
        }
    }
    if !sub_2x.is_empty() {
        println!(
            "  Top under 2x faster (1.0x..2.0x, showing {} of {}):",
            sub_2x.len().min(15),
            sub_2x.len()
        );
        for rec in sub_2x.iter().take(15) {
            println!(
                "    {:>5.2}x  bayleaf={:>7.1}ms  dafny={:>7.1}ms  {}",
                rec.speedup.unwrap_or(0.0),
                rec.bayleaf_ms.unwrap_or(0.0),
                rec.dafny_ms.unwrap_or(0.0),
                rec.id
            );
        }
    }
}

fn print_diff_summary_with_fixed(
    label: &str,
    records: &[DiffRecord],
    fixed_known_diffs: &[String],
    elapsed: Duration,
) -> ExitCode {
    let count = |o: DiffOutcome| records.iter().filter(|r| r.outcome == o).count();
    let matched = count(DiffOutcome::Matched);
    let bayleaf_crash = count(DiffOutcome::BayleafCrash);
    let exit_diff = count(DiffOutcome::ExitDiff);
    let count_diff = count(DiffOutcome::CountDiff);
    let known_diff = count(DiffOutcome::KnownDiff);
    let upstream_crash = count(DiffOutcome::UpstreamCrash);
    let timeout = count(DiffOutcome::Timeout);
    let missing = count(DiffOutcome::Missing);
    let output_diff = count(DiffOutcome::OutputDiff);
    let corrected = count(DiffOutcome::Corrected);
    let untracked_crash = count(DiffOutcome::UntrackedCrash);
    let failures = records.iter().filter(|r| r.outcome.is_failure()).count();

    println!(
        "{label}: {matched}/{} matched | bayleaf_crash={bayleaf_crash} exit_diff={exit_diff} count_diff={count_diff} output_diff={output_diff} corrected={corrected} untracked_crash={untracked_crash} known_diff={known_diff} upstream_crash={upstream_crash} timeout={timeout} missing={missing} in {:.2}s",
        records.len(),
        elapsed.as_secs_f64()
    );
    print_perf_outliers(records);
    for rec in records {
        if rec.outcome.is_failure() {
            eprintln!("  [{}] {}: {}", rec.outcome.as_str(), rec.id, rec.detail);
        } else if rec.outcome != DiffOutcome::Matched {
            println!("  [{}] {}: {}", rec.outcome.as_str(), rec.id, rec.detail);
        }
    }
    for id in fixed_known_diffs {
        println!("  [fixed-known-diff] {id}");
    }
    if failures > 0 {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn print_diff_summary(label: &str, records: &[DiffRecord], elapsed: Duration) -> ExitCode {
    print_diff_summary_with_fixed(label, records, &[], elapsed)
}

pub fn run_diff_fixtures(
    bayleaf: &Path,
    timeout_secs: u64,
    out_json: Option<&Path>,
    known_diffs_override: Option<&Path>,
    strict_diffs: bool,
) -> ExitCode {
    let Some(oracle) = resolve_dafny_oracle() else {
        eprintln!(
            "Dafny oracle not found. Set BAYLEAF_DAFNY_BIN, run `just setup-dafny`, or put `dafny` on PATH."
        );
        return ExitCode::FAILURE;
    };
    let timeout = Duration::from_secs(timeout_secs.max(1));
    let known_crashes = load_known_upstream_crashes();

    let mut files = Vec::new();
    for dir in [
        "crates/bayleaf-driver/tests/fixtures",
        "crates/bayleaf-boogie/tests/golden",
    ] {
        collect_dfy_files(Path::new(dir), &mut files);
    }
    files.sort();
    if files.is_empty() {
        eprintln!("No fixture .dfy files found.");
        return ExitCode::FAILURE;
    }

    println!(
        "diff-fixtures: oracle={} fixtures={} timeout={}s",
        oracle.display(),
        files.len(),
        timeout.as_secs()
    );
    let started = Instant::now();
    let next_idx = AtomicUsize::new(0);
    let results = Mutex::new(Vec::<DiffRecord>::with_capacity(files.len()));
    let workers = worker_count();

    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    let Some(file) = files.get(idx) else {
                        break;
                    };
                    let id = file.to_string_lossy().replace('\\', "/");
                    let documented_crash = known_crashes.contains(&id);
                    let rec = compare_single_fixture(
                        bayleaf,
                        &oracle,
                        file,
                        &id,
                        documented_crash,
                        timeout,
                    );
                    results.lock().expect("lock results").push(rec);
                }
            });
        }
    });

    let mut records = results.into_inner().expect("unwrap results");
    records.sort_by(|a, b| a.id.cmp(&b.id));
    let known_diffs = load_known_diffs(
        known_diffs_override,
        strict_diffs,
        KNOWN_FIXTURE_DIFFS_FILE,
        "known-fixture-diffs.txt",
    );
    let fixed_known_diffs = apply_known_diffs(&mut records, &known_diffs);
    if let Some(out_path) = out_json
        && let Err(err) = write_json_report(out_path, &records)
    {
        eprintln!(
            "Warning: failed writing JSON report to {}: {err}",
            out_path.display()
        );
    }
    print_diff_summary_with_fixed(
        "diff-fixtures",
        &records,
        &fixed_known_diffs,
        started.elapsed(),
    )
}

fn compare_single_fixture(
    bayleaf: &Path,
    oracle: &Path,
    file: &Path,
    id: &str,
    documented_crash: bool,
    timeout: Duration,
) -> DiffRecord {
    let b_args = vec![
        "verify".to_owned(),
        "--allow-warnings".to_owned(),
        "--no-cache".to_owned(),
        id.to_owned(),
    ];
    let b_res = run_cmd_with_timeout(bayleaf, &b_args, None, timeout);
    let b_out = match b_res {
        Ok(out) => out,
        Err(err) if err.kind() == std::io::ErrorKind::TimedOut => {
            return DiffRecord::simple(
                id.to_owned(),
                DiffOutcome::Timeout,
                format!("bayleaf timed out after {}s", timeout.as_secs()),
            );
        }
        Err(err) => {
            return DiffRecord::simple(
                id.to_owned(),
                DiffOutcome::BayleafCrash,
                format!("failed to spawn bayleaf: {err}"),
            );
        }
    };
    let b_code = b_out.status.code().unwrap_or(-1);
    let b_stdout = String::from_utf8_lossy(&b_out.stdout);
    let b_stderr = String::from_utf8_lossy(&b_out.stderr);
    if is_bayleaf_crash(b_code, &b_stdout, &b_stderr) {
        return DiffRecord::simple(
            id.to_owned(),
            DiffOutcome::BayleafCrash,
            format!(
                "bayleaf crashed (exit {b_code}): {}",
                first_nonempty_line(&b_stderr, &b_stdout)
            ),
        );
    }
    let d_args = vec![
        "verify".to_owned(),
        "--allow-warnings".to_owned(),
        id.to_owned(),
    ];
    let d_res = run_cmd_with_timeout(oracle, &d_args, None, timeout);
    let d_out = match d_res {
        Ok(out) => out,
        Err(err) if err.kind() == std::io::ErrorKind::TimedOut => {
            return DiffRecord::simple(
                id.to_owned(),
                DiffOutcome::Timeout,
                format!("oracle timed out after {}s", timeout.as_secs()),
            );
        }
        Err(err) => {
            let (outcome, detail) = oracle_spawn_error(&err);
            return DiffRecord::simple(id.to_owned(), outcome, detail);
        }
    };
    let source = match fs::read(file) {
        Ok(s) => s,
        Err(e) => return DiffRecord::simple(id.to_owned(), DiffOutcome::Missing, e.to_string()),
    };
    let (outcome, detail) = crate::verification_oracle::compare(&source, id, &b_out, &d_out)
        .unwrap_or_else(|| compare_commands(&b_out, &d_out, documented_crash));
    DiffRecord::simple(id.to_owned(), outcome, detail)
}

struct TsvJob {
    suite: Option<String>,
    id: String,
    workdir: String,
    args: Vec<String>,
}

fn parse_tsv_jobs(text: &str, suite: Option<&str>, limit: Option<usize>) -> Vec<TsvJob> {
    let mut jobs = Vec::new();
    for line in text.lines() {
        let trimmed = line.trim_end_matches('\r');
        if trimmed.trim().is_empty() || trimmed.trim_start().starts_with('#') {
            continue;
        }
        let mut cols = trimmed.split('\t');
        let Some(id) = cols.next() else {
            continue;
        };
        let Some(workdir) = cols.next() else {
            continue;
        };
        let args: Vec<String> = cols.filter(|s| !s.is_empty()).map(str::to_owned).collect();
        if args.is_empty() {
            continue;
        }
        jobs.push(TsvJob {
            suite: suite.map(str::to_owned),
            id: id.to_owned(),
            workdir: workdir.to_owned(),
            args,
        });
        if let Some(max) = limit
            && jobs.len() >= max
        {
            break;
        }
    }
    jobs
}

fn prepare_verify_args(raw_args: &[String], add_no_cache: bool) -> Vec<String> {
    let mut out = Vec::with_capacity(raw_args.len() + 2);
    let skip = usize::from(raw_args.first().map(String::as_str) == Some("verify"));
    out.push("verify".to_owned());
    if add_no_cache && !raw_args.iter().any(|a| a == "--no-cache") {
        out.push("--no-cache".to_owned());
    }
    out.extend(raw_args.iter().skip(skip).cloned());
    out
}

fn missing_job_target(cwd: &Path, args: &[String]) -> Option<String> {
    if !cwd.exists() {
        return Some(format!("missing workdir: {}", cwd.display()));
    }
    for arg in args {
        if arg.starts_with('-') {
            continue;
        }
        if Path::new(arg)
            .extension()
            .is_some_and(|e| e.eq_ignore_ascii_case("dfy"))
        {
            let p = Path::new(arg);
            if !p.exists() && !cwd.join(p).exists() {
                return Some(format!(
                    "missing input file: {} (cwd={})",
                    arg,
                    cwd.display()
                ));
            }
        }
    }
    None
}

#[derive(Debug, Clone, Copy)]
pub struct TsvRunOptions<'a> {
    pub out_json: Option<&'a Path>,
    pub limit: Option<usize>,
    pub timeout_secs: u64,
    pub workers: Option<usize>,
    pub cold: bool,
    pub known_diffs: Option<&'a Path>,
    pub strict_diffs: bool,
    pub suites: Option<&'a [String]>,
}

pub fn run_diff_tsv(
    bayleaf: &Path,
    tsv_path: &Path,
    base: &Path,
    opts: TsvRunOptions<'_>,
) -> ExitCode {
    let Some(oracle) = resolve_dafny_oracle() else {
        eprintln!(
            "Dafny oracle not found. Set BAYLEAF_DAFNY_BIN, run `just setup-dafny`, or put `dafny` on PATH."
        );
        return ExitCode::FAILURE;
    };
    let text = match fs::read_to_string(tsv_path) {
        Ok(s) => s,
        Err(err) => {
            eprintln!("Failed to read TSV {}: {err}", tsv_path.display());
            return ExitCode::FAILURE;
        }
    };
    let jobs = parse_tsv_jobs(&text, None, opts.limit);
    if jobs.is_empty() {
        eprintln!("No jobs parsed from {}", tsv_path.display());
        return ExitCode::FAILURE;
    }
    let known_crashes = load_corpus_upstream_crashes();
    run_tsv_jobs(
        "diff-tsv",
        bayleaf,
        &oracle,
        base,
        &jobs,
        &known_crashes,
        opts,
    )
}

pub fn run_diff_corpus(bayleaf: &Path, base: Option<&Path>, opts: TsvRunOptions<'_>) -> ExitCode {
    let Some(oracle) = resolve_dafny_oracle() else {
        eprintln!(
            "Dafny oracle not found. Set BAYLEAF_DAFNY_BIN, run `just setup-dafny`, or put `dafny` on PATH."
        );
        return ExitCode::FAILURE;
    };
    let base_dir = base.unwrap_or_else(|| Path::new(DEFAULT_CORPUS_BASE));
    let jobs_dir = [
        PathBuf::from(CORPUS_JOBS_DIR),
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("corpus/jobs"),
    ]
    .into_iter()
    .find(|p| p.is_dir());
    let Some(jobs_dir) = jobs_dir else {
        eprintln!("Corpus jobs directory not found at {CORPUS_JOBS_DIR}");
        return ExitCode::FAILURE;
    };
    let Ok(rd) = fs::read_dir(&jobs_dir) else {
        eprintln!("Failed to read corpus jobs dir {}", jobs_dir.display());
        return ExitCode::FAILURE;
    };
    let mut tsv_files: Vec<PathBuf> = rd
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|e| e.eq_ignore_ascii_case("tsv")))
        .collect();
    tsv_files.sort();
    if tsv_files.is_empty() {
        eprintln!("No *.tsv files found under {}", jobs_dir.display());
        return ExitCode::FAILURE;
    }

    let mut all_jobs = Vec::new();
    for tsv_path in &tsv_files {
        let suite = tsv_path.file_stem().map_or_else(
            || "unknown".to_owned(),
            |s| s.to_string_lossy().into_owned(),
        );
        if let Some(filter) = opts.suites
            && !filter.iter().any(|wanted| wanted == &suite)
        {
            continue;
        }
        let text = match fs::read_to_string(tsv_path) {
            Ok(s) => s,
            Err(err) => {
                eprintln!("Failed to read TSV {}: {err}", tsv_path.display());
                return ExitCode::FAILURE;
            }
        };
        let remaining = opts.limit.map(|max| max.saturating_sub(all_jobs.len()));
        if remaining == Some(0) {
            break;
        }
        all_jobs.extend(parse_tsv_jobs(&text, Some(&suite), remaining));
    }
    if all_jobs.is_empty() {
        eprintln!("No jobs parsed from {}", jobs_dir.display());
        return ExitCode::FAILURE;
    }

    let known_crashes = load_corpus_upstream_crashes();
    run_tsv_jobs(
        "diff-corpus",
        bayleaf,
        &oracle,
        base_dir,
        &all_jobs,
        &known_crashes,
        opts,
    )
}

fn run_tsv_jobs(
    label: &str,
    bayleaf: &Path,
    oracle: &Path,
    base: &Path,
    jobs: &[TsvJob],
    known_crashes: &BTreeSet<String>,
    opts: TsvRunOptions<'_>,
) -> ExitCode {
    let timeout = Duration::from_secs(opts.timeout_secs.max(1));
    let workers = opts.workers.map_or_else(worker_count, |w| w.max(1));
    println!(
        "{label}: oracle={} jobs={} base={} workers={} cold={} timeout={}s",
        oracle.display(),
        jobs.len(),
        base.display(),
        workers,
        opts.cold,
        timeout.as_secs()
    );
    let started = Instant::now();
    let next_idx = AtomicUsize::new(0);
    let results = Mutex::new(Vec::<DiffRecord>::with_capacity(jobs.len()));

    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    let Some(job) = jobs.get(idx) else {
                        break;
                    };
                    let documented_crash = known_crashes.contains(&job.id);
                    let rec = run_single_tsv_job(
                        bayleaf,
                        oracle,
                        base,
                        job,
                        documented_crash,
                        opts.cold,
                        timeout,
                    );
                    results.lock().expect("lock results").push(rec);
                }
            });
        }
    });

    let mut records = results.into_inner().expect("unwrap results");
    records.sort_by(|a, b| a.id.cmp(&b.id));
    let known_diffs = if label == "diff-corpus" || opts.known_diffs.is_some() {
        load_known_diffs(
            opts.known_diffs,
            opts.strict_diffs,
            CORPUS_KNOWN_DIFFS_FILE,
            "corpus/known-diffs.txt",
        )
    } else {
        BTreeSet::new()
    };
    let fixed_known_diffs = apply_known_diffs(&mut records, &known_diffs);
    if let Some(out_path) = opts.out_json
        && let Err(err) = write_json_report(out_path, &records)
    {
        eprintln!(
            "Warning: failed writing JSON report to {}: {err}",
            out_path.display()
        );
    }
    print_diff_summary_with_fixed(label, &records, &fixed_known_diffs, started.elapsed())
}

#[allow(clippy::too_many_lines)]
fn run_single_tsv_job(
    bayleaf: &Path,
    oracle: &Path,
    base: &Path,
    job: &TsvJob,
    documented_crash: bool,
    cold: bool,
    timeout: Duration,
) -> DiffRecord {
    let cwd = if job.workdir.is_empty() || job.workdir == "." {
        base.to_path_buf()
    } else {
        base.join(&job.workdir)
    };
    if let Some(reason) = missing_job_target(&cwd, &job.args) {
        return DiffRecord {
            id: job.id.clone(),
            suite: job.suite.clone(),
            outcome: DiffOutcome::Missing,
            detail: reason,
            dafny_ms: None,
            bayleaf_ms: None,
            speedup: None,
        };
    }
    let job_timeout = effective_job_timeout(&job.args, timeout);
    let b_args = prepare_verify_args(&job.args, cold);
    let d_args = prepare_verify_args(&job.args, false);

    let b_start = Instant::now();
    let b_out = match run_cmd_with_timeout(bayleaf, &b_args, Some(&cwd), job_timeout) {
        Ok(out) => out,
        Err(err) if err.kind() == std::io::ErrorKind::TimedOut => {
            return DiffRecord {
                id: job.id.clone(),
                suite: job.suite.clone(),
                outcome: DiffOutcome::Timeout,
                detail: format!("bayleaf timed out after {}s", job_timeout.as_secs()),
                dafny_ms: None,
                bayleaf_ms: Some(b_start.elapsed().as_secs_f64() * 1000.0),
                speedup: None,
            };
        }
        Err(err) => {
            return DiffRecord {
                id: job.id.clone(),
                suite: job.suite.clone(),
                outcome: DiffOutcome::BayleafCrash,
                detail: format!("failed to spawn bayleaf: {err}"),
                dafny_ms: None,
                bayleaf_ms: None,
                speedup: None,
            };
        }
    };
    let bayleaf_ms = b_start.elapsed().as_secs_f64() * 1000.0;
    let b_code = b_out.status.code().unwrap_or(-1);
    let b_stdout = String::from_utf8_lossy(&b_out.stdout);
    let b_stderr = String::from_utf8_lossy(&b_out.stderr);
    if is_bayleaf_crash(b_code, &b_stdout, &b_stderr) {
        return DiffRecord {
            id: job.id.clone(),
            suite: job.suite.clone(),
            outcome: DiffOutcome::BayleafCrash,
            detail: format!(
                "bayleaf crashed (exit {b_code}): {}",
                first_nonempty_line(&b_stderr, &b_stdout)
            ),
            dafny_ms: None,
            bayleaf_ms: Some(bayleaf_ms),
            speedup: None,
        };
    }
    let d_start = Instant::now();
    let d_out = match run_cmd_with_timeout(oracle, &d_args, Some(&cwd), job_timeout) {
        Ok(out) => out,
        Err(err) if err.kind() == std::io::ErrorKind::TimedOut => {
            return DiffRecord {
                id: job.id.clone(),
                suite: job.suite.clone(),
                outcome: DiffOutcome::Timeout,
                detail: format!("oracle timed out after {}s", job_timeout.as_secs()),
                dafny_ms: Some(d_start.elapsed().as_secs_f64() * 1000.0),
                bayleaf_ms: Some(bayleaf_ms),
                speedup: None,
            };
        }
        Err(err) => {
            let (outcome, detail) = oracle_spawn_error(&err);
            return DiffRecord {
                id: job.id.clone(),
                suite: job.suite.clone(),
                outcome,
                detail,
                dafny_ms: None,
                bayleaf_ms: Some(bayleaf_ms),
                speedup: None,
            };
        }
    };
    let dafny_ms = d_start.elapsed().as_secs_f64() * 1000.0;
    let (outcome, detail) = compare_commands(&b_out, &d_out, documented_crash);
    let speedup = if matches!(outcome, DiffOutcome::UpstreamCrash) {
        None
    } else {
        compute_speedup(dafny_ms, bayleaf_ms)
    };
    DiffRecord {
        id: job.id.clone(),
        suite: job.suite.clone(),
        outcome,
        detail,
        dafny_ms: Some(dafny_ms),
        bayleaf_ms: Some(bayleaf_ms),
        speedup,
    }
}

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed.wrapping_add(0x9E37_79B9_7F4A_7C15))
    }

    fn next_u64(&mut self) -> u64 {
        let mut z = self.0;
        self.0 = z.wrapping_add(0x9E37_79B9_7F4A_7C15);
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn pick(&mut self, len: usize) -> usize {
        if len == 0 {
            return 0;
        }
        usize::try_from(self.next_u64() % (len as u64)).unwrap_or(0)
    }
}

#[derive(Debug, Clone)]
struct Mutant {
    source_path: String,
    op: &'static str,
    note: String,
    content: String,
}

fn code_mask(src: &str) -> Vec<bool> {
    let bytes = src.as_bytes();
    let mut mask = vec![true; bytes.len()];
    let mut i = 0_usize;
    let mut in_line_comment = false;
    let mut block_depth = 0_usize;
    let mut in_string = false;
    let mut in_char = false;
    while i < bytes.len() {
        let b = bytes[i];
        let next = bytes.get(i + 1).copied();
        if in_line_comment {
            mask[i] = false;
            if b == b'\n' {
                in_line_comment = false;
            }
            i += 1;
            continue;
        }
        if block_depth > 0 {
            mask[i] = false;
            if b == b'/' && next == Some(b'*') {
                if i + 1 < bytes.len() {
                    mask[i + 1] = false;
                }
                block_depth += 1;
                i += 2;
            } else if b == b'*' && next == Some(b'/') {
                if i + 1 < bytes.len() {
                    mask[i + 1] = false;
                }
                block_depth -= 1;
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        if in_string {
            mask[i] = false;
            if b == b'\\' && next.is_some() {
                if i + 1 < bytes.len() {
                    mask[i + 1] = false;
                }
                i += 2;
            } else {
                if b == b'"' {
                    in_string = false;
                }
                i += 1;
            }
            continue;
        }
        if in_char {
            mask[i] = false;
            if b == b'\\' && next.is_some() {
                if i + 1 < bytes.len() {
                    mask[i + 1] = false;
                }
                i += 2;
            } else {
                if b == b'\'' {
                    in_char = false;
                }
                i += 1;
            }
            continue;
        }
        if b == b'/' && next == Some(b'/') {
            mask[i] = false;
            in_line_comment = true;
            i += 1;
        } else if b == b'/' && next == Some(b'*') {
            mask[i] = false;
            if i + 1 < bytes.len() {
                mask[i + 1] = false;
            }
            block_depth = 1;
            i += 2;
        } else if b == b'"' {
            mask[i] = false;
            in_string = true;
            i += 1;
        } else if b == b'\'' {
            mask[i] = false;
            in_char = true;
            i += 1;
        } else {
            i += 1;
        }
    }
    mask
}

fn replace_range(src: &str, start: usize, end: usize, repl: &str) -> Option<String> {
    let prefix = src.get(..start)?;
    let suffix = src.get(end..)?;
    let mut out = String::with_capacity(prefix.len() + repl.len() + suffix.len());
    out.push_str(prefix);
    out.push_str(repl);
    out.push_str(suffix);
    Some(out)
}

#[allow(clippy::too_many_lines)]
fn collect_mutations(src: &str, source_path: &str) -> Vec<Mutant> {
    let mask = code_mask(src);
    let bytes = src.as_bytes();
    let mut out = Vec::new();
    let mut i = 0_usize;

    while i < bytes.len() {
        if !mask[i] {
            i += 1;
            continue;
        }
        let slice3 = src.get(i..i + 3);
        let slice2 = src.get(i..i + 2);
        let prev = i.checked_sub(1).and_then(|p| bytes.get(p).copied());
        let next2 = bytes.get(i + 2).copied();

        // Skip multi-character arrows/implications
        if matches!(slice3, Some("==>" | "<==" | "<=>")) || slice2 == Some("<-") {
            i += slice3.map_or(2, str::len);
            continue;
        }

        // Flip relational / equality operators
        let rel_swap = match slice2 {
            Some("==") if next2 != Some(b'=') && next2 != Some(b'>') => Some(("==", "!=", 2)),
            Some("!=") if prev != Some(b'!') => Some(("!=", "==", 2)),
            Some("<=") if prev != Some(b'<') && next2 != Some(b'>') && next2 != Some(b'=') => {
                Some(("<=", "<", 2))
            }
            Some(">=") => Some((">=", ">", 2)),
            Some("&&") => Some(("&&", "||", 2)),
            Some("||") => Some(("||", "&&", 2)),
            _ => None,
        };
        if let Some((from, to, len)) = rel_swap
            && let Some(content) = replace_range(src, i, i + len, to)
        {
            out.push(Mutant {
                source_path: source_path.to_owned(),
                op: "flip_op",
                note: format!("@{i}: {from} -> {to}"),
                content,
            });
            i += len;
            continue;
        }

        if bytes[i] == b'<'
            && prev == Some(b' ')
            && bytes.get(i + 1) == Some(&b' ')
            && let Some(content) = replace_range(src, i, i + 1, "<=")
        {
            out.push(Mutant {
                source_path: source_path.to_owned(),
                op: "flip_cmp",
                note: format!("@{i}: < -> <="),
                content,
            });
            i += 1;
            continue;
        }
        if bytes[i] == b'>'
            && prev == Some(b' ')
            && bytes.get(i + 1) == Some(&b' ')
            && let Some(content) = replace_range(src, i, i + 1, ">=")
        {
            out.push(Mutant {
                source_path: source_path.to_owned(),
                op: "flip_cmp",
                note: format!("@{i}: > -> >="),
                content,
            });
            i += 1;
            continue;
        }
        if bytes[i] == b'+'
            && prev == Some(b' ')
            && bytes.get(i + 1) == Some(&b' ')
            && let Some(content) = replace_range(src, i, i + 1, "-")
        {
            out.push(Mutant {
                source_path: source_path.to_owned(),
                op: "swap_arith",
                note: format!("@{i}: + -> -"),
                content,
            });
            i += 1;
            continue;
        }
        if bytes[i] == b'-'
            && prev == Some(b' ')
            && bytes.get(i + 1) == Some(&b' ')
            && let Some(content) = replace_range(src, i, i + 1, "+")
        {
            out.push(Mutant {
                source_path: source_path.to_owned(),
                op: "swap_arith",
                note: format!("@{i}: - -> +"),
                content,
            });
            i += 1;
            continue;
        }

        // Replace standalone integer literals with 0 or -1
        if bytes[i].is_ascii_digit()
            && !prev.is_some_and(|p| p.is_ascii_alphanumeric() || p == b'_' || p == b'.')
        {
            let mut end = i;
            while end < bytes.len() && bytes[end].is_ascii_digit() {
                end += 1;
            }
            let after = bytes.get(end).copied();
            if !after.is_some_and(|a| a.is_ascii_alphanumeric() || a == b'_' || a == b'.')
                && let Some(lit) = src.get(i..end)
            {
                let repl = if lit == "0" { "-1" } else { "0" };
                if let Some(content) = replace_range(src, i, end, repl) {
                    out.push(Mutant {
                        source_path: source_path.to_owned(),
                        op: "replace_int",
                        note: format!("@{i}: {lit} -> {repl}"),
                        content,
                    });
                }
            }
            i = end;
            continue;
        }
        i += 1;
    }

    // Line-based mutations: drop spec clauses and negate `if` conditions.
    let mut offset = 0_usize;
    for line in src.split_inclusive('\n') {
        let line_no_nl = line.trim_end_matches(['\r', '\n']);
        let trimmed = line_no_nl.trim_start();
        let leading_ws = line_no_nl.len() - trimmed.len();
        for kw in ["requires ", "ensures ", "invariant ", "modifies ", "reads "] {
            if trimmed.starts_with(kw)
                && !trimmed.contains('{')
                && let Some(content) =
                    replace_range(src, offset, offset + line_no_nl.len(), "// dropped clause")
            {
                out.push(Mutant {
                    source_path: source_path.to_owned(),
                    op: "drop_clause",
                    note: format!("line @{offset}: dropped `{}`", kw.trim()),
                    content,
                });
            }
        }
        if let Some(rest) = trimmed.strip_prefix("if ")
            && let Some((cond, after_brace)) = rest.split_once('{')
        {
            let cond_trimmed = cond.trim();
            if !cond_trimmed.is_empty()
                && !cond_trimmed.contains("//")
                && after_brace.trim().is_empty()
            {
                let new_line = format!(
                    "{}if !({cond_trimmed}) {{",
                    line_no_nl.get(..leading_ws).unwrap_or("")
                );
                if let Some(content) =
                    replace_range(src, offset, offset + line_no_nl.len(), &new_line)
                {
                    out.push(Mutant {
                        source_path: source_path.to_owned(),
                        op: "negate_if",
                        note: format!("line @{offset}: negated `if {cond_trimmed}`"),
                        content,
                    });
                }
            }
        }
        offset += line.len();
    }

    out
}

struct TempFileGuard(PathBuf);

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

#[allow(clippy::too_many_lines)]
pub fn run_diff_mutate(
    bayleaf: &Path,
    corpus_dir: Option<&Path>,
    count: usize,
    seed: u64,
    timeout_secs: u64,
) -> ExitCode {
    let Some(oracle) = resolve_dafny_oracle() else {
        eprintln!(
            "Dafny oracle not found. Set BAYLEAF_DAFNY_BIN, run `just setup-dafny`, or put `dafny` on PATH."
        );
        return ExitCode::FAILURE;
    };
    let timeout = Duration::from_secs(timeout_secs.max(1));

    let mut files = Vec::new();
    if let Some(dir) = corpus_dir {
        collect_dfy_files(dir, &mut files);
    } else {
        for dir in [
            "crates/bayleaf-driver/tests/fixtures",
            "crates/bayleaf-boogie/tests/golden",
        ] {
            collect_dfy_files(Path::new(dir), &mut files);
        }
    }
    files.sort();

    let mut pool = Vec::new();
    for file in &files {
        let rel = file.to_string_lossy().replace('\\', "/");
        let Ok(src) = fs::read_to_string(file) else {
            continue;
        };
        if src.contains("include ") || src.lines().count() > 600 {
            continue;
        }
        pool.push((file.clone(), rel, src));
    }

    if pool.is_empty() {
        eprintln!("diff-mutate: no candidate .dfy files found");
        return ExitCode::FAILURE;
    }

    let mut rng = Rng::new(seed);
    // Shuffle candidate order deterministically and keep files that pass bayleaf verify.
    for i in (1..pool.len()).rev() {
        let j = rng.pick(i + 1);
        pool.swap(i, j);
    }
    let mut all_mutants = Vec::new();
    let max_bases = (count.max(1) / 2).clamp(8, 32);
    let mut accepted_bases = 0_usize;
    for (file, rel, src) in &pool {
        if accepted_bases >= max_bases {
            break;
        }
        let args = vec![
            "verify".to_owned(),
            "--allow-warnings".to_owned(),
            "--no-cache".to_owned(),
            file.to_string_lossy().into_owned(),
        ];
        if let Ok(out) = run_cmd_with_timeout(bayleaf, &args, None, timeout)
            && out.status.success()
        {
            let mut muts = collect_mutations(src, rel);
            if !muts.is_empty() {
                for i in (1..muts.len()).rev() {
                    let j = rng.pick(i + 1);
                    muts.swap(i, j);
                }
                all_mutants.extend(muts.into_iter().take(8));
                accepted_bases += 1;
            }
        }
    }
    for i in (1..all_mutants.len()).rev() {
        let j = rng.pick(i + 1);
        all_mutants.swap(i, j);
    }
    all_mutants.truncate(count);
    if all_mutants.is_empty() {
        eprintln!("diff-mutate: no passing base files yielded mutations");
        return ExitCode::FAILURE;
    }

    let profiles: [(&str, &[&str]); 2] = [
        ("nightly", &["--allow-warnings"]),
        (
            "legacy",
            &[
                "--allow-warnings",
                "--type-system-refresh:false",
                "--general-traits=legacy",
                "--general-newtypes:false",
            ],
        ),
    ];

    println!(
        "diff-mutate: oracle={} mutants={} profiles=2 seed={seed} timeout={}s",
        oracle.display(),
        all_mutants.len(),
        timeout.as_secs()
    );
    let started = Instant::now();
    let pid = std::process::id();
    let next_idx = AtomicUsize::new(0);
    let results = Mutex::new(Vec::<DiffRecord>::with_capacity(all_mutants.len() * 2));
    let workers = worker_count();

    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                    let Some(mutant) = all_mutants.get(idx) else {
                        break;
                    };
                    let tmp = env::temp_dir().join(format!("bayleaf-diff-mut-{pid}-{idx}.dfy"));
                    if fs::write(&tmp, &mutant.content).is_err() {
                        continue;
                    }
                    let _guard = TempFileGuard(tmp.clone());
                    for (profile_name, flags) in profiles {
                        let rec = run_mutant_profile(
                            bayleaf,
                            &oracle,
                            &tmp,
                            mutant,
                            profile_name,
                            flags,
                            timeout,
                        );
                        results.lock().expect("lock results").push(rec);
                    }
                }
            });
        }
    });

    let mut records = results.into_inner().expect("unwrap results");
    records.sort_by(|a, b| a.id.cmp(&b.id));
    print_diff_summary("diff-mutate", &records, started.elapsed())
}

fn effective_job_timeout(args: &[String], base: Duration) -> Duration {
    let mut vtl: u64 = 30;
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        if let Some(rest) = a
            .strip_prefix("--verification-time-limit:")
            .or_else(|| a.strip_prefix("--verification-time-limit="))
            .or_else(|| a.strip_prefix("--time-limit:"))
            .or_else(|| a.strip_prefix("--time-limit="))
        {
            if let Ok(n) = rest.parse::<u64>() {
                vtl = n;
            }
        } else if (a == "--verification-time-limit" || a == "--time-limit")
            && let Some(next) = args.get(i + 1)
            && let Ok(n) = next.parse::<u64>()
        {
            vtl = n;
            i += 1;
        }
        i += 1;
    }
    base.max(Duration::from_secs(
        vtl.saturating_mul(4).saturating_add(60),
    ))
}

fn run_mutant_profile(
    bayleaf: &Path,
    oracle: &Path,
    tmp: &Path,
    mutant: &Mutant,
    profile_name: &str,
    flags: &[&str],
    timeout: Duration,
) -> DiffRecord {
    let id = format!(
        "{} [{} {} {}]",
        mutant.source_path, mutant.op, mutant.note, profile_name
    );
    let tmp_s = tmp.to_string_lossy().into_owned();
    let vtl = (timeout.as_secs() / 2).clamp(5, 15);
    let vtl_flag = format!("--verification-time-limit:{vtl}");
    let mut b_args = vec![
        "verify".to_owned(),
        "--no-cache".to_owned(),
        vtl_flag.clone(),
    ];
    b_args.extend(flags.iter().copied().map(str::to_owned));
    b_args.push(tmp_s.clone());
    let mut d_args = vec!["verify".to_owned(), vtl_flag];
    d_args.extend(flags.iter().copied().map(str::to_owned));
    d_args.push(tmp_s);

    let b_out = match run_cmd_with_timeout(bayleaf, &b_args, None, timeout) {
        Ok(out) => out,
        Err(err) if err.kind() == std::io::ErrorKind::TimedOut => {
            return DiffRecord::simple(
                id,
                DiffOutcome::Timeout,
                format!("bayleaf timed out after {}s", timeout.as_secs()),
            );
        }
        Err(err) => {
            return DiffRecord::simple(
                id,
                DiffOutcome::BayleafCrash,
                format!("failed to spawn bayleaf: {err}"),
            );
        }
    };
    let d_out = match run_cmd_with_timeout(oracle, &d_args, None, timeout) {
        Ok(out) => out,
        Err(err) if err.kind() == std::io::ErrorKind::TimedOut => {
            return DiffRecord::simple(
                id,
                DiffOutcome::Timeout,
                format!("oracle timed out after {}s", timeout.as_secs()),
            );
        }
        Err(err) => {
            let (outcome, detail) = oracle_spawn_error(&err);
            return DiffRecord::simple(id, outcome, detail);
        }
    };

    let (outcome, detail) = compare_commands(&b_out, &d_out, false);
    DiffRecord::simple(id, outcome, detail)
}

#[cfg(test)]
mod tests {
    use super::{
        DiffOutcome, DiffRecord, VerifySummary, collect_mutations, compare_verify_outputs,
        compute_speedup, is_bayleaf_crash, is_upstream_crash, json_escape, parse_tsv_jobs,
        parse_verify_summary, perf_stats, prepare_verify_args, resolve_dafny_oracle_from,
    };
    use std::path::Path;

    #[test]
    fn parses_verify_summaries() {
        assert_eq!(
            parse_verify_summary("Dafny program verifier finished with 3 verified, 0 errors\n"),
            Some(VerifySummary {
                verified: 3,
                errors: 0,
                out_of_resource: 0,
                time_out: 0,
            })
        );
        assert_eq!(
            parse_verify_summary(
                "foo\nDafny program verifier finished with 1 verified, 2 errors, 1 out of resource, 3 time out\n"
            ),
            Some(VerifySummary {
                verified: 1,
                errors: 2,
                out_of_resource: 1,
                time_out: 3,
            })
        );
        assert_eq!(
            parse_verify_summary("Dafny program verifier finished with 1 verified, 1 error"),
            Some(VerifySummary {
                verified: 1,
                errors: 1,
                out_of_resource: 0,
                time_out: 0,
            })
        );
        assert_eq!(parse_verify_summary("no verifier line"), None);
    }

    #[test]
    fn classifies_crashes_and_diffs() {
        assert!(is_upstream_crash(134, "", ""));
        assert!(is_upstream_crash(
            0,
            "Unhandled exception. System.NullReferenceException",
            ""
        ));
        assert!(is_upstream_crash(
            1,
            "",
            "Process terminated. Assertion failed."
        ));
        assert!(is_upstream_crash(
            3,
            "Encountered internal compilation exception",
            ""
        ));
        assert!(is_upstream_crash(
            4,
            "Internal error occurred during verification",
            ""
        ));
        assert!(is_upstream_crash(0, "Stack overflow.", ""));
        assert!(!is_upstream_crash(
            4,
            "Dafny program verifier finished with 0 verified, 1 error",
            ""
        ));

        assert!(is_bayleaf_crash(101, "", ""));
        assert!(is_bayleaf_crash(
            0,
            "",
            "thread 'main' panicked at src/main.rs:1:1"
        ));
        assert!(!is_bayleaf_crash(
            4,
            "Dafny program verifier finished with 0 verified, 1 error",
            ""
        ));

        let (o, _) = compare_verify_outputs(
            4,
            b"Dafny program verifier finished with 1 verified, 1 error\n",
            b"",
            4,
            b"Dafny program verifier finished with 1 verified, 1 error\n",
            b"",
        );
        assert_eq!(o, DiffOutcome::Matched);

        let (o, _) = compare_verify_outputs(
            4,
            b"Dafny program verifier finished with 1 verified, 1 error\n",
            b"",
            4,
            b"Dafny program verifier finished with 0 verified, 2 errors\n",
            b"",
        );
        assert_eq!(o, DiffOutcome::CountDiff);

        let (o, _) = compare_verify_outputs(0, b"", b"", 4, b"", b"");
        assert_eq!(o, DiffOutcome::ExitDiff);

        let (o, _) = compare_verify_outputs(0, b"", b"", 134, b"Unhandled exception", b"");
        assert_eq!(o, DiffOutcome::UpstreamCrash);

        let (o, _) = compare_verify_outputs(101, b"", b"panicked at x", 134, b"", b"");
        assert_eq!(o, DiffOutcome::BayleafCrash);
    }

    #[test]
    fn resolves_oracle_precedence() {
        let missing = Path::new("/nonexistent/bayleaf-test-dafny");
        assert_eq!(
            resolve_dafny_oracle_from(Some("/bin/sh"), missing, None),
            Some(Path::new("/bin/sh").to_path_buf())
        );
        assert_eq!(
            resolve_dafny_oracle_from(Some("/nonexistent/x"), Path::new("/bin/sh"), None),
            Some(Path::new("/bin/sh").to_path_buf())
        );
        let rel = Path::new("Cargo.toml");
        if rel.exists() {
            let resolved = resolve_dafny_oracle_from(None, rel, None).expect("resolved");
            assert!(
                resolved.is_absolute(),
                "expected absolute path, got {resolved:?}"
            );
        }
        let spawn_err = std::io::Error::new(std::io::ErrorKind::NotFound, "missing");
        let (outcome, _) = super::oracle_spawn_error(&spawn_err);
        assert_eq!(outcome, DiffOutcome::Missing);
        assert_ne!(outcome, DiffOutcome::UpstreamCrash);
    }

    #[test]
    fn parses_tsv_and_escapes_json() {
        let tsv = "# comment\njob1\tsub/dir\t--allow-warnings\ta.dfy\njob2\t.\tb.dfy\r\n";
        let jobs = parse_tsv_jobs(tsv, Some("demo"), None);
        assert_eq!(jobs.len(), 2);
        assert_eq!(jobs[0].suite.as_deref(), Some("demo"));
        assert_eq!(jobs[0].id, "job1");
        assert_eq!(jobs[0].workdir, "sub/dir");
        assert_eq!(jobs[0].args, vec!["--allow-warnings", "a.dfy"]);
        assert_eq!(jobs[1].id, "job2");
        assert_eq!(parse_tsv_jobs(tsv, None, Some(1)).len(), 1);
        assert_eq!(json_escape("a\"b\\c\n"), "\"a\\\"b\\\\c\\n\"");
    }

    #[test]
    fn collects_safe_mutations() {
        let src = "method M(x: int) returns (y: int)\n  requires x > 0\n  ensures y >= x + 1\n{\n  if x == 1 {\n    y := x + 1;\n  } else {\n    y := x + 2;\n  }\n}\n";
        let muts = collect_mutations(src, "test.dfy");
        assert!(muts.iter().any(|m| m.op == "flip_op"));
        assert!(muts.iter().any(|m| m.op == "swap_arith"));
        assert!(muts.iter().any(|m| m.op == "replace_int"));
        assert!(muts.iter().any(|m| m.op == "drop_clause"));
        assert!(muts.iter().any(|m| m.op == "negate_if"));
        // Verify comments/strings are masked out.
        let commented = "// ensures x == 1\nconst s := \"x == 2\";\n";
        assert!(collect_mutations(commented, "c.dfy").is_empty());
    }

    #[test]
    fn tracks_perf_outliers_and_cold_flag() {
        assert_eq!(
            prepare_verify_args(&["a.dfy".to_owned()], true),
            vec!["verify", "--no-cache", "a.dfy"]
        );
        assert_eq!(
            prepare_verify_args(&["verify".to_owned(), "a.dfy".to_owned()], false),
            vec!["verify", "a.dfy"]
        );
        let mk = |id: &str, d: f64, b: f64| DiffRecord {
            id: id.to_owned(),
            suite: Some("s".to_owned()),
            outcome: DiffOutcome::Matched,
            detail: String::new(),
            dafny_ms: Some(d),
            bayleaf_ms: Some(b),
            speedup: compute_speedup(d, b),
        };
        let recs = [
            mk("slow", 100.0, 200.0),
            mk("mid", 150.0, 100.0),
            mk("fast", 400.0, 100.0),
        ];
        let (measured, geo, slower, sub_2x) = perf_stats(&recs);
        assert_eq!(measured, 3);
        assert!(geo.is_some_and(|g| (g - 3.0_f64.cbrt()).abs() < 1e-6));
        assert_eq!(slower.len(), 1);
        assert_eq!(slower[0].id, "slow");
        assert_eq!(sub_2x.len(), 1);
        assert_eq!(sub_2x[0].id, "mid");
    }
    #[test]
    fn identical_counts_require_identical_streams() {
        let out = b"a(2,3): Error\n\nDafny program verifier finished with 0 verified, 1 error\n";
        for changed in [
            b"a(2,4): Error\n\nDafny program verifier finished with 0 verified, 1 error\n"
                .as_slice(),
            b"a(2,3): Error\nDafny program verifier finished with 0 verified, 1 error\n",
            &out[..out.len() - 1],
        ] {
            let (outcome, message) = compare_verify_outputs(4, out, b"", 4, changed, b"");
            assert_eq!(outcome, DiffOutcome::OutputDiff);
            assert!(message.contains("stdout differs at byte"));
        }
        let (outcome, message) = compare_verify_outputs(4, out, b"\xfe", 4, out, b"\xff");
        assert_eq!(outcome, DiffOutcome::OutputDiff);
        assert!(message.contains("stderr differs at byte 0"));
        assert_eq!(
            compare_verify_outputs(0, b" 4 | print \"Stack overflow\";", b"", 0, b"", b"").0,
            DiffOutcome::OutputDiff
        );
        for failed in [
            DiffOutcome::Timeout,
            DiffOutcome::Missing,
            DiffOutcome::KnownDiff,
            DiffOutcome::OutputDiff,
            DiffOutcome::UntrackedCrash,
        ] {
            assert!(failed.is_failure());
        }
    }
}
