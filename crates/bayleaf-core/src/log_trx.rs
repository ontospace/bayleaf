//! The `trx` log of verification results, as the TRX logger of `VSTest` writes it.

use std::fmt::Write as _;
use std::path::Path;
use std::time::Duration;

use crate::hash::hash_hex;
use crate::log_format::{
    LogMemberOutcome, LogMemberResult, display_names, format_duration, xml_escape,
};

const TEST_TYPE: &str = "13cdc9d9-ddb5-4fa4-a97d-d965ccfc6d4b";
const NO_LIST: &str = "8c84fa94-04c1-424b-9868-57a2d4851a1d";
const ALL_LIST: &str = "19431567-8539-422a-85d7-44ee4e166bda";
const EXECUTOR: &str = "executor://dafnyverifier/v1";

/// The end of a test run, and the computer that it was on.
#[derive(Debug, Clone)]
pub struct TestRunInfo {
    /// The time since 1970 in UTC.
    pub now: Duration,
    /// The offset of the local time from UTC.
    pub offset_minutes: i64,
    pub computer: String,
}

impl TestRunInfo {
    /// The local time `ago` before the end of the run, as year, month, day, hour, minute, second and
    /// microsecond.
    fn local(&self, ago: Duration) -> ([i64; 6], u32) {
        let time = self.now.saturating_sub(ago);
        let seconds = i64::try_from(time.as_secs()).unwrap_or(0) + self.offset_minutes * 60;
        let (days, second) = (seconds.div_euclid(86_400), seconds.rem_euclid(86_400));
        // The calendar repeats after 400 years, which here start on March 1.
        let days = days + 719_468;
        let (era, day_of_era) = (days.div_euclid(146_097), days.rem_euclid(146_097));
        let year_of_era =
            (day_of_era - day_of_era / 1_460 + day_of_era / 36_524 - day_of_era / 146_096) / 365;
        let day_of_year = day_of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100);
        let month = (5 * day_of_year + 2) / 153;
        let day = day_of_year - (153 * month + 2) / 5 + 1;
        let month = if month < 10 { month + 3 } else { month - 9 };
        let year = era * 400 + year_of_era + i64::from(month <= 2);
        let clock = [second / 3_600, second / 60 % 60, second % 60];
        (
            [year, month, day, clock[0], clock[1], clock[2]],
            time.subsec_micros(),
        )
    }

    /// The local time in the form of file names, such as `2025-12-31_23_59_59`.
    #[must_use]
    pub fn file_stamp(&self) -> String {
        let ([year, month, day, hour, minute, second], _) = self.local(Duration::ZERO);
        format!("{year:04}-{month:02}-{day:02}_{hour:02}_{minute:02}_{second:02}")
    }

    fn timestamp(&self, ago: Duration) -> String {
        let ([year, month, day, hour, minute, second], micros) = self.local(ago);
        let sign = if self.offset_minutes < 0 { '-' } else { '+' };
        let offset = self.offset_minutes.abs();
        format!(
            "{year:04}-{month:02}-{day:02}T{hour:02}:{minute:02}:{second:02}.{micros:06}0{sign}{:02}:{:02}",
            offset / 60,
            offset % 60
        )
    }

    /// A new identifier for each `purpose`.
    fn new_id(&self, purpose: &str) -> String {
        let seed = format!("{:?} {} {purpose}", self.now, std::process::id());
        let mut digits: Vec<char> = hash_hex(seed.as_bytes()).chars().take(32).collect();
        // The version and the variant of a random identifier.
        for (at, digit) in [(12, '4'), (16, 'a')] {
            if let Some(place) = digits.get_mut(at) {
                *place = digit;
            }
        }
        with_dashes(&digits)
    }
}

fn with_dashes(digits: &[char]) -> String {
    let mut id = String::new();
    for (at, digit) in digits.iter().enumerate() {
        if [8, 12, 16, 20].contains(&at) {
            id.push('-');
        }
        id.push(*digit);
    }
    id
}

/// The identifier that `VSTest` gives to the test `name` in `source`.
fn test_id(source: &str, name: &str) -> String {
    let file = Path::new(source)
        .file_name()
        .map_or_else(String::new, |file| file.to_string_lossy().into_owned());
    let text = format!("{EXECUTOR}{file}{name}");
    let bytes: Vec<u8> = text.encode_utf16().flat_map(u16::to_le_bytes).collect();
    let hash = sha1(&bytes);
    // The first three parts of an identifier are numbers with the low byte first.
    let order = [3, 2, 1, 0, 5, 4, 7, 6, 8, 9, 10, 11, 12, 13, 14, 15];
    let digits: String =
        (order.iter())
            .filter_map(|at| hash.get(*at))
            .fold(String::new(), |mut digits, byte| {
                let _ = write!(digits, "{byte:02x}");
                digits
            });
    with_dashes(&digits.chars().collect::<Vec<_>>())
}

fn sha1(bytes: &[u8]) -> Vec<u8> {
    let mut message = bytes.to_vec();
    message.push(0x80);
    while message.len() % 64 != 56 {
        message.push(0);
    }
    message.extend((bytes.len() as u64 * 8).to_be_bytes());
    let mut state: [u32; 5] = [
        0x6745_2301,
        0xefcd_ab89,
        0x98ba_dcfe,
        0x1032_5476,
        0xc3d2_e1f0,
    ];
    for block in message.as_chunks::<64>().0 {
        let mut words: Vec<u32> = (block.as_chunks::<4>().0.iter())
            .map(|word| u32::from_be_bytes(*word))
            .collect();
        for i in 16..80 {
            words
                .push((words[i - 3] ^ words[i - 8] ^ words[i - 14] ^ words[i - 16]).rotate_left(1));
        }
        let mut now = state;
        for (i, word) in words.iter().enumerate() {
            let [first, b, c, d, last] = now;
            let (mix, constant) = match i {
                0..20 => (b & c | !b & d, 0x5a82_7999),
                20..40 => (b ^ c ^ d, 0x6ed9_eba1),
                40..60 => (b & c | b & d | c & d, 0x8f1b_bcdc_u32),
                _ => (b ^ c ^ d, 0xca62_c1d6),
            };
            let next = (first.rotate_left(5))
                .wrapping_add(mix)
                .wrapping_add(last)
                .wrapping_add(constant)
                .wrapping_add(*word);
            now = [next, first, b.rotate_left(30), c, d];
        }
        for (sum, value) in state.iter_mut().zip(now) {
            *sum = sum.wrapping_add(value);
        }
    }
    state.iter().flat_map(|word| word.to_be_bytes()).collect()
}

/// The class and the method in the name of a test. A name without a class gets that of the file.
fn class_and_method(source: &str, name: &str) -> (String, String) {
    let end = name.find(" (").unwrap_or(name.len());
    let (path, kind) = name.split_at(end);
    path.rsplit_once('.').map_or_else(
        || {
            let stem = Path::new(source).file_stem();
            let class = stem.map_or_else(String::new, |stem| stem.to_string_lossy().into_owned());
            (class, name.to_owned())
        },
        |(class, method)| (class.to_owned(), format!("{method}{kind}")),
    )
}

/// The text of a `trx` log.
#[must_use]
pub fn format_trx_log(members: &[LogMemberResult], run: &TestRunInfo) -> String {
    let computer = xml_escape(&run.computer);
    let total = members.len();
    let passed = (members.iter())
        .filter(|m| m.outcome == LogMemberOutcome::Correct)
        .count();
    let failed = total - passed;
    let spent = |m: &LogMemberResult| Duration::from_micros(m.duration_micros);
    let longest = members.iter().map(spent).max().unwrap_or_default();
    let now = run.timestamp(Duration::ZERO);
    let start = run.timestamp(longest);
    let stamp = run.file_stamp();
    let (date, time) = stamp.split_once('_').unwrap_or((&stamp, ""));
    let mut results = String::new();
    let mut definitions = String::new();
    let mut entries = String::new();
    for (i, (m, full_name)) in members.iter().zip(display_names(members)).enumerate() {
        let source = m.span.as_ref().map_or("", |span| span.file.as_str());
        let id = test_id(source, &full_name);
        let execution = run.new_id(&format!("execution {i}"));
        let name = xml_escape(&full_name);
        let (duration, start) = (format_duration(m.duration_micros), run.timestamp(spent(m)));
        let is_passed = m.outcome == LogMemberOutcome::Correct;
        let outcome = if is_passed { "Passed" } else { "Failed" };
        let _ = write!(
            results,
            "    <UnitTestResult executionId=\"{execution}\" testId=\"{id}\" testName=\"{name}\" computerName=\"{computer}\" duration=\"{duration}\" startTime=\"{start}\" endTime=\"{now}\" testType=\"{TEST_TYPE}\" outcome=\"{outcome}\" testListId=\"{NO_LIST}\" relativeResultsDirectory=\"{execution}\""
        );
        if is_passed {
            results.push_str(" />\n");
        } else {
            let _ = writeln!(
                results,
                ">\n      <Output>\n        <ErrorInfo>\n          <Message>{}</Message>\n        </ErrorInfo>\n      </Output>\n    </UnitTestResult>",
                m.outcome.as_batch_outcome()
            );
        }
        let (class, method) = class_and_method(source, &full_name);
        let (class, method, source) = (xml_escape(&class), xml_escape(&method), xml_escape(source));
        let _ = writeln!(
            definitions,
            "    <UnitTest name=\"{name}\" storage=\"{}\" id=\"{id}\">\n      <Execution id=\"{execution}\" />\n      <TestMethod codeBase=\"{source}\" adapterTypeName=\"{EXECUTOR}\" className=\"{class}\" name=\"{method}\" />\n    </UnitTest>",
            source.to_lowercase()
        );
        let _ = writeln!(
            entries,
            "    <TestEntry testId=\"{id}\" executionId=\"{execution}\" testListId=\"{NO_LIST}\" />"
        );
    }
    let overall = if failed == 0 { "Completed" } else { "Failed" };
    format!(
        "\u{feff}<?xml version=\"1.0\" encoding=\"utf-8\"?>
<TestRun id=\"{}\" name=\"@{computer} {date} {}\" xmlns=\"http://microsoft.com/schemas/VisualStudio/TeamTest/2010\">
  <Times creation=\"{now}\" queuing=\"{now}\" start=\"{start}\" finish=\"{now}\" />
  <TestSettings name=\"default\" id=\"{}\">
    <Deployment runDeploymentRoot=\"_{computer}_{}\" />
  </TestSettings>
  <Results>
{results}  </Results>
  <TestDefinitions>
{definitions}  </TestDefinitions>
  <TestEntries>
{entries}  </TestEntries>
  <TestLists>
    <TestList name=\"Results Not in a List\" id=\"{NO_LIST}\" />
    <TestList name=\"All Loaded Results\" id=\"{ALL_LIST}\" />
  </TestLists>
  <ResultSummary outcome=\"{overall}\">
    <Counters total=\"{total}\" executed=\"{total}\" passed=\"{passed}\" failed=\"{failed}\" error=\"0\" timeout=\"0\" aborted=\"0\" inconclusive=\"0\" passedButRunAborted=\"0\" notRunnable=\"0\" notExecuted=\"0\" disconnected=\"0\" warning=\"0\" completed=\"0\" inProgress=\"0\" pending=\"0\" />
  </ResultSummary>
</TestRun>",
        run.new_id("run"),
        time.replace('_', ":"),
        run.new_id("settings"),
        stamp,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::log_format::LogSpan;

    /// The identifiers are those of a real run of Dafny.
    #[test]
    fn bug_d_030_trx_log() {
        assert_eq!(
            test_id("/x/lg.dfy", "D (correctness)"),
            "792a7ffd-463c-8ea4-0e7c-dde4efc07b64"
        );
        let member = |name: &str, outcome| LogMemberResult {
            random_seed: 0,
            name: name.to_owned(),
            kind: "correctness".to_owned(),
            outcome,
            duration_micros: 1_500_000,
            resource_count: 1,
            assertions: Vec::new(),
            span: Some(LogSpan {
                file: "/X/lg.dfy".to_owned(),
                line: 1,
                column: 1,
            }),
            assertion_details: Vec::new(),
            counterexample: None,
        };
        let run = TestRunInfo {
            now: Duration::from_micros(1_709_164_800_000_001),
            offset_minutes: -420,
            computer: "PC".to_owned(),
        };
        let members = [
            member("M.A", LogMemberOutcome::Correct),
            member("D", LogMemberOutcome::Errors),
        ];
        let log = format_trx_log(&members, &run);
        for part in [
            "name=\"@PC 2024-02-28 17:00:00\"",
            "runDeploymentRoot=\"_PC_2024-02-28_17_00_00\"",
            "testId=\"b5bd9727-4407-b1d2-bce2-d1f5280e3cc6\" testName=\"M.A (correctness)\" computerName=\"PC\" duration=\"00:00:01.5000000\" startTime=\"2024-02-28T16:59:58.5000010-07:00\" endTime=\"2024-02-28T17:00:00.0000010-07:00\"",
            "          <Message>Invalid</Message>\n",
            "storage=\"/x/lg.dfy\"",
            "codeBase=\"/X/lg.dfy\" adapterTypeName=\"executor://dafnyverifier/v1\" className=\"M\" name=\"A (correctness)\" />",
            "className=\"lg\" name=\"D (correctness)\" />",
            "<ResultSummary outcome=\"Failed\">",
            "total=\"2\" executed=\"2\" passed=\"1\" failed=\"1\"",
        ] {
            assert!(log.contains(part), "{part}\n{log}");
        }
        assert!(log.ends_with("</TestRun>"));
    }
}
