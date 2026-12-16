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
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LogMemberResult {
    pub name: String,
    pub kind: String,
    pub outcome: LogMemberOutcome,
    pub duration_micros: u64,
    pub resource_count: u64,
}

/// Write Dafny 4.11.0's `--log-format text` schema parsed by LemmaScript's `run-log.js`.
///
/// # Errors
/// Returns an `std::io::Error` if writing the log file fails.
pub fn write_text_log(path: &Path, members: &[LogMemberResult]) -> std::io::Result<()> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    let mut out = String::new();
    for m in members {
        let secs = m.duration_micros / 1_000_000;
        let rem_hundred_ns = (m.duration_micros % 1_000_000) * 10;
        let hours = secs / 3600;
        let mins = (secs % 3600) / 60;
        let rem_secs = secs % 60;
        let _ = writeln!(out, "Results for {} ({})", m.name, m.kind);
        let _ = writeln!(out, "  Overall outcome: {}", m.outcome.as_str());
        let _ = writeln!(
            out,
            "  Overall time: {hours:02}:{mins:02}:{rem_secs:02}.{rem_hundred_ns:07}"
        );
        let _ = writeln!(out, "  Overall resource count: {}", m.resource_count);
        out.push('\n');
    }
    fs::write(path, out)
}
