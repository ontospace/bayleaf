use std::fmt::Write as _;
use std::fs;
use std::path::Path;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LogMemberOutcome {
    Correct,
    Errors,
    TimedOut,
    OutOfResource,
    Inconclusive,
}

impl LogMemberOutcome {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Correct => "Correct",
            Self::Errors => "Errors",
            Self::TimedOut => "TimedOut",
            Self::OutOfResource => "OutOfResource",
            Self::Inconclusive => "Inconclusive",
        }
    }

    #[must_use]
    pub const fn as_batch_outcome(self) -> &'static str {
        match self {
            Self::Correct => "Valid",
            Self::Errors => "Invalid",
            Self::TimedOut => "TimedOut",
            Self::OutOfResource => "OutOfResource",
            Self::Inconclusive => "Inconclusive",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogMemberResult {
    pub name: String,
    pub kind: String,
    pub outcome: LogMemberOutcome,
    pub duration_micros: u64,
    pub resource_count: u64,
    pub assertions: Vec<String>,
}

fn format_duration(micros: u64) -> String {
    let secs = micros / 1_000_000;
    let rem_hundred_ns = (micros % 1_000_000) * 10;
    let hours = secs / 3600;
    let mins = (secs % 3600) / 60;
    let rem_secs = secs % 60;
    format!("{hours:02}:{mins:02}:{rem_secs:02}.{rem_hundred_ns:07}")
}

fn ensure_parent_dir(path: &Path) -> std::io::Result<()> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    Ok(())
}

/// Write Dafny 4.11.0's `--log-format text` schema parsed by LemmaScript's `run-log.js`.
///
/// # Errors
/// Returns an `std::io::Error` if writing the log file fails.
pub fn write_text_log(path: &Path, members: &[LogMemberResult]) -> std::io::Result<()> {
    ensure_parent_dir(path)?;
    let mut out = String::new();
    for m in members {
        let dur = format_duration(m.duration_micros);
        let _ = writeln!(out, "\nResults for {} ({})", m.name, m.kind);
        let _ = writeln!(out, "  Overall outcome: {}", m.outcome.as_str());
        let _ = writeln!(out, "  Overall time: {dur}");
        let _ = writeln!(out, "  Overall resource count: {}", m.resource_count);
        let _ = writeln!(out, "  Maximum assertion batch time: {dur}");
        let _ = writeln!(
            out,
            "  Maximum assertion batch resource count: {}",
            m.resource_count
        );
        let _ = writeln!(out, "\n  Assertion batch 1:");
        let _ = writeln!(out, "    Outcome: {}", m.outcome.as_batch_outcome());
        let _ = writeln!(out, "    Duration: {dur}");
        let _ = writeln!(out, "    Resource count: {}", m.resource_count);
        if !m.assertions.is_empty() {
            let _ = writeln!(out, "\n    Assertions:");
            for a in &m.assertions {
                let _ = writeln!(out, "      {a}");
            }
        }
    }
    fs::write(path, out)
}

/// Write verification results in CSV format matching `--log-format csv`.
///
/// # Errors
/// Returns an `std::io::Error` if writing the log file fails.
pub fn write_csv_log(path: &Path, members: &[LogMemberResult]) -> std::io::Result<()> {
    ensure_parent_dir(path)?;
    let mut out = String::from("TestResult,DisplayName,Outcome,Duration,ResourceCount\n");
    for m in members {
        let name_escaped = m.name.replace('"', "\"\"");
        let dur = format_duration(m.duration_micros);
        let outcome = if m.outcome == LogMemberOutcome::Correct {
            "Passed"
        } else {
            "Failed"
        };
        let _ = writeln!(
            out,
            "{outcome},\"{name_escaped} ({})\",{},{dur},{}",
            m.kind,
            m.outcome.as_str(),
            m.resource_count
        );
    }
    fs::write(path, out)
}

/// Write verification results in VSTest TRX XML format matching `--log-format trx`.
///
/// # Errors
/// Returns an `std::io::Error` if writing the log file fails.
pub fn write_trx_log(path: &Path, members: &[LogMemberResult]) -> std::io::Result<()> {
    ensure_parent_dir(path)?;
    let total = members.len();
    let passed = members
        .iter()
        .filter(|m| m.outcome == LogMemberOutcome::Correct)
        .count();
    let failed = total.saturating_sub(passed);
    let mut out = String::from("<?xml version=\"1.0\" encoding=\"utf-8\"?>\n");
    let _ = writeln!(
        out,
        "<TestRun xmlns=\"http://microsoft.com/schemas/VisualStudio/TeamTest/2010\">"
    );
    let _ = writeln!(out, "  <Results>");
    for (idx, m) in members.iter().enumerate() {
        let outcome = if m.outcome == LogMemberOutcome::Correct {
            "Passed"
        } else {
            "Failed"
        };
        let escaped_name = xml_escape(&format!("{} ({})", m.name, m.kind));
        let dur = format_duration(m.duration_micros);
        let _ = writeln!(
            out,
            "    <UnitTestResult testId=\"{idx}\" testName=\"{escaped_name}\" outcome=\"{outcome}\" duration=\"{dur}\" />"
        );
    }
    let _ = writeln!(out, "  </Results>");
    let overall = if failed == 0 { "Completed" } else { "Failed" };
    let _ = writeln!(
        out,
        "  <ResultSummary outcome=\"{overall}\"><Counters total=\"{total}\" executed=\"{total}\" passed=\"{passed}\" failed=\"{failed}\" /></ResultSummary>"
    );
    let _ = writeln!(out, "</TestRun>");
    fs::write(path, out)
}

fn xml_escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
        .replace('\'', "&apos;")
}
