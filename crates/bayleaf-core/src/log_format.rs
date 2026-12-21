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
pub struct LogSpan {
    pub file: String,
    pub line: usize,
    pub column: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogAssertionDetail {
    pub file: String,
    pub line: usize,
    pub column: usize,
    pub message: String,
    pub failed: bool,
    pub related: Option<LogSpan>,
    pub related_message: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogBinding {
    pub name: String,
    pub value: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogCounterexample {
    pub raw: String,
    pub bindings: Vec<LogBinding>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogMemberResult {
    pub name: String,
    pub kind: String,
    pub outcome: LogMemberOutcome,
    pub duration_micros: u64,
    pub resource_count: u64,
    pub assertions: Vec<String>,
    pub span: Option<LogSpan>,
    pub assertion_details: Vec<LogAssertionDetail>,
    pub counterexample: Option<LogCounterexample>,
}

/// Parse `name = value` entries from a formatted Bayleaf counterexample block.
#[must_use]
pub fn parse_counterexample_bindings(raw: &str) -> Vec<LogBinding> {
    let mut bindings = Vec::new();
    for line in raw.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed == "Counterexample:" || trimmed.starts_with("//") {
            continue;
        }
        if let Some((name, value)) = trimmed.split_once(" = ") {
            let clean_name = name.trim();
            let clean_val = value.trim();
            if !clean_name.is_empty() {
                bindings.push(LogBinding {
                    name: clean_name.to_owned(),
                    value: clean_val.to_owned(),
                });
            }
        }
    }
    bindings
}

impl LogCounterexample {
    #[must_use]
    pub fn from_raw(raw: String) -> Self {
        let bindings = parse_counterexample_bindings(&raw);
        Self { raw, bindings }
    }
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

/// Write Dafny 4.11.0's `--log-format text` schema.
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

/// Escape a string as a JSON string literal (including surrounding quotes).
#[must_use]
pub fn json_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0C}' => out.push_str("\\f"),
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

fn format_json_span(out: &mut String, span: &LogSpan) {
    let _ = write!(
        out,
        "{{\"file\":{},\"line\":{},\"column\":{}}}",
        json_string(&span.file),
        span.line,
        span.column
    );
}

fn format_json_assertion(out: &mut String, detail: &LogAssertionDetail) {
    let _ = write!(
        out,
        "{{\"file\":{},\"line\":{},\"column\":{},\"message\":{},\"failed\":{},\"related\":",
        json_string(&detail.file),
        detail.line,
        detail.column,
        json_string(&detail.message),
        detail.failed
    );
    if let Some(rel) = &detail.related {
        format_json_span(out, rel);
    } else {
        out.push_str("null");
    }
    out.push_str(",\"related_message\":");
    if let Some(msg) = &detail.related_message {
        out.push_str(&json_string(msg));
    } else {
        out.push_str("null");
    }
    out.push('}');
}

fn format_json_counterexample(out: &mut String, ce: &LogCounterexample) {
    let _ = write!(out, "{{\"raw\":{},\"bindings\":[", json_string(&ce.raw));
    for (i, b) in ce.bindings.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"name\":{},\"value\":{}}}",
            json_string(&b.name),
            json_string(&b.value)
        );
    }
    out.push_str("]}");
}

/// Format verification results as structured JSON matching `--log-format json`.
#[must_use]
pub fn format_json_log(members: &[LogMemberResult]) -> String {
    let mut out = String::from("{\"version\":1,\"members\":[");
    for (i, m) in members.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"name\":{},\"kind\":{},\"outcome\":{},\"span\":",
            json_string(&m.name),
            json_string(&m.kind),
            json_string(m.outcome.as_str())
        );
        if let Some(sp) = &m.span {
            format_json_span(&mut out, sp);
        } else {
            out.push_str("null");
        }
        let _ = write!(
            out,
            ",\"duration_micros\":{},\"resource_count\":{},\"assertions\":[",
            m.duration_micros, m.resource_count
        );
        for (j, detail) in m.assertion_details.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            format_json_assertion(&mut out, detail);
        }
        out.push_str("],\"counterexample\":");
        if let Some(ce) = &m.counterexample {
            format_json_counterexample(&mut out, ce);
        } else {
            out.push_str("null");
        }
        out.push('}');
    }
    out.push_str("]}\n");
    out
}

/// Write verification results in structured JSON format matching `--log-format json`.
///
/// # Errors
/// Returns an `std::io::Error` if writing the log file fails.
pub fn write_json_log(path: &Path, members: &[LogMemberResult]) -> std::io::Result<()> {
    ensure_parent_dir(path)?;
    fs::write(path, format_json_log(members))
}

fn xml_escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
        .replace('\'', "&apos;")
}
