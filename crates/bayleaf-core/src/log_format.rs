use std::fmt::Write as _;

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
    pub random_seed: u64,
}

impl LogMemberResult {
    /// The results of a scope with one seed are its assertion batches.
    #[must_use]
    pub fn is_same_scope(&self, other: &Self) -> bool {
        (&self.name, &self.kind, self.random_seed) == (&other.name, &other.kind, other.random_seed)
    }
}

/// Parse `name = value` entries from a formatted Bayleaf counterexample block.
#[must_use]
pub fn parse_counterexample_bindings(raw: &str) -> Vec<LogBinding> {
    raw.lines()
        .map(str::trim)
        .filter(|line| !line.starts_with("//"))
        .filter_map(|line| line.split_once(" = "))
        .filter_map(|(name, value)| {
            let name = name.trim();
            (!name.is_empty()).then(|| LogBinding {
                name: name.to_owned(),
                value: value.trim().to_owned(),
            })
        })
        .collect()
}

impl LogCounterexample {
    #[must_use]
    pub fn from_raw(raw: String) -> Self {
        let bindings = parse_counterexample_bindings(&raw);
        Self { raw, bindings }
    }
}

pub(crate) fn format_duration(micros: u64) -> String {
    let secs = micros / 1_000_000;
    let rem_hundred_ns = (micros % 1_000_000) * 10;
    let hours = secs / 3600;
    let mins = (secs % 3600) / 60;
    let rem_secs = secs % 60;
    let fraction = match rem_hundred_ns {
        0 => String::new(),
        ticks => format!(".{ticks:07}"),
    };
    format!("{hours:02}:{mins:02}:{rem_secs:02}{fraction}")
}

/// The results of each scope: the assertion batches of a scope follow each other.
fn scopes(members: &[LogMemberResult]) -> impl Iterator<Item = &[LogMemberResult]> {
    members.chunk_by(LogMemberResult::is_same_scope)
}

/// The name of each result in the `csv` and `trx` logs.
pub(crate) fn display_names(members: &[LogMemberResult]) -> Vec<String> {
    let names = scopes(members).flat_map(|scope| {
        (1..).zip(scope).map(|(number, m)| {
            let batch = if scope.len() > 1 {
                format!(" (assertion batch {number})")
            } else {
                String::new()
            };
            format!("{} ({}){batch}", m.name, m.kind)
        })
    });
    names.collect()
}

/// Format verification results as `--log-format text`.
#[must_use]
pub fn format_text_log(members: &[LogMemberResult]) -> String {
    let mut out = String::new();
    for scope in scopes(members) {
        let Some(first) = scope.first() else { continue };
        let outcome = (scope.iter())
            .map(|m| m.outcome)
            .find(|outcome| *outcome != LogMemberOutcome::Correct)
            .unwrap_or(LogMemberOutcome::Correct);
        let time = |micros: Option<u64>| format_duration(micros.unwrap_or(0));
        let total = time(Some(scope.iter().map(|m| m.duration_micros).sum()));
        let longest = time(scope.iter().map(|m| m.duration_micros).max());
        let resources: u64 = scope.iter().map(|m| m.resource_count).sum();
        let most = scope.iter().map(|m| m.resource_count).max().unwrap_or(0);
        let _ = writeln!(out, "\nResults for {} ({})", first.name, first.kind);
        let _ = writeln!(out, "  Overall outcome: {}", outcome.as_str());
        let _ = writeln!(out, "  Overall time: {total}");
        let _ = writeln!(out, "  Overall resource count: {resources}");
        let _ = writeln!(out, "  Maximum assertion batch time: {longest}");
        let _ = writeln!(out, "  Maximum assertion batch resource count: {most}");
        for (number, m) in (1..).zip(scope) {
            let _ = writeln!(out, "\n  Assertion batch {number}:");
            let _ = writeln!(out, "    Outcome: {}", m.outcome.as_batch_outcome());
            if m.random_seed != 0 {
                let _ = writeln!(out, "    Random seed: {}", m.random_seed);
            }
            let _ = writeln!(out, "    Duration: {}", format_duration(m.duration_micros));
            let _ = writeln!(out, "    Resource count: {}", m.resource_count);
            let _ = writeln!(out, "\n    Assertions:");
            for a in &m.assertions {
                let _ = writeln!(out, "      {a}");
            }
        }
    }
    out
}

/// Format verification results as `--log-format csv`: the longest result comes first.
#[must_use]
pub fn format_csv_log(members: &[LogMemberResult]) -> String {
    let mut out = String::from(
        "TestResult.DisplayName,TestResult.Outcome,TestResult.Duration,TestResult.ResourceCount,RandomSeed\n",
    );
    let mut rows: Vec<_> = members.iter().zip(display_names(members)).collect();
    rows.sort_by_key(|(m, _)| std::cmp::Reverse(m.duration_micros));
    for (m, name) in rows {
        let outcome = if m.outcome == LogMemberOutcome::Correct {
            "Passed"
        } else {
            "Failed"
        };
        let duration = format_duration(m.duration_micros);
        let _ = writeln!(
            out,
            "{name},{outcome},{duration},{},{}",
            m.resource_count, m.random_seed
        );
    }
    out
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

pub(crate) fn xml_escape(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
        .replace('\'', "&apos;")
}

fn is_internal_model_sym(raw_name: &str) -> bool {
    const LIT_BUILTINS: [&str; 10] = [
        "LitInt",
        "LitBool",
        "LitChar",
        "LitReal",
        "LitSeq",
        "LitSet",
        "LitMultiSet",
        "LitMap",
        "LitDt",
        "LitBox",
    ];
    let has_digit_suffix = |prefix: &str| {
        raw_name
            .strip_prefix(prefix)
            .is_some_and(|rest| !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()))
    };
    has_digit_suffix("bb_in_")
        || has_digit_suffix("step_")
        || has_digit_suffix("bayleaf_fail_")
        || LIT_BUILTINS.contains(&raw_name)
        || raw_name.starts_with('$')
        || raw_name.starts_with("Seq#")
        || raw_name.starts_with("Set#")
        || raw_name.starts_with("Map#")
        || raw_name.starts_with("MultiSet#")
        || raw_name.starts_with("decr_init_")
        || raw_name == "old_heap"
        || raw_name.starts_with("old_heap_")
        || raw_name.starts_with("heap_lbl")
}

fn find_matching_sexp_end(s: &str) -> Option<usize> {
    let mut depth = 0_usize;
    let mut in_string = false;
    let mut in_pipe = false;
    let mut escaped = false;
    for (i, ch) in s.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        if in_string {
            if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_string = false;
            }
            continue;
        }
        if in_pipe {
            if ch == '|' {
                in_pipe = false;
            }
            continue;
        }
        match ch {
            '"' => in_string = true,
            '|' => in_pipe = true,
            '(' => depth += 1,
            ')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(i + 1);
                }
            }
            _ => {}
        }
    }
    None
}

fn extract_define_fun_value(s: &str) -> Option<String> {
    let after_ret = if s.starts_with('(') {
        let end = find_matching_sexp_end(s)?;
        s.get(end..)?
    } else {
        let end = s.find(char::is_whitespace).unwrap_or(s.len());
        s.get(end..)?
    };
    let val_start = after_ret.trim_start();
    if val_start.starts_with('(') {
        let end = find_matching_sexp_end(val_start)?;
        val_start.get(..end).map(str::to_owned)
    } else if val_start.starts_with('"') {
        let mut escaped = false;
        for (i, ch) in val_start.char_indices().skip(1) {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                return val_start.get(..=i).map(str::to_owned);
            }
        }
        None
    } else {
        let end = val_start
            .find(|c: char| c.is_whitespace() || c == ')')
            .unwrap_or(val_start.len());
        let tok = val_start.get(..end)?;
        (!tok.is_empty()).then(|| tok.to_owned())
    }
}

/// Format a raw Z3 `(get-model)` response (as lines) into a readable counterexample block.
#[must_use]
pub fn format_counterexample_lines(lines: &[String]) -> Option<String> {
    let joined = lines.join(" ");
    let mut entries = Vec::new();
    let mut rest = joined.as_str();
    while let Some(pos) = rest.find("(define-fun ") {
        let Some(next_rest) = rest.get(pos + "(define-fun ".len()..) else {
            break;
        };
        rest = next_rest;
        let trimmed = rest.trim_start();
        let (raw_name, after_name) = if let Some(inner) = trimmed.strip_prefix('|') {
            let Some(end_pipe) = inner.find('|') else {
                continue;
            };
            let (Some(n), Some(after)) = (inner.get(..end_pipe), inner.get(end_pipe + 1..)) else {
                continue;
            };
            (n, after)
        } else {
            let end_tok = trimmed
                .find(|c: char| c.is_whitespace() || c == '(')
                .unwrap_or(trimmed.len());
            let (Some(n), Some(after)) = (trimmed.get(..end_tok), trimmed.get(end_tok..)) else {
                continue;
            };
            (n, after)
        };
        let after_ws = after_name.trim_start();
        let Some(body_area_raw) = after_ws.strip_prefix("()") else {
            continue;
        };
        let body_area = body_area_raw.trim_start();
        let Some(val) = extract_define_fun_value(body_area) else {
            continue;
        };
        if is_internal_model_sym(raw_name) {
            continue;
        }
        entries.push((raw_name.to_owned(), val));
    }
    if entries.is_empty() {
        let mut brace_depth = 0_usize;
        for line in lines {
            let clean = line.trim().trim_matches('"').trim();
            if brace_depth > 0 {
                let opens = clean.matches('{').count();
                let closes = clean.matches('}').count();
                brace_depth = (brace_depth + opens).saturating_sub(closes);
                continue;
            }
            if clean.ends_with('{') {
                let opens = clean.matches('{').count();
                let closes = clean.matches('}').count();
                brace_depth = opens.saturating_sub(closes);
                continue;
            }
            if let Some((raw_lhs, rhs)) = clean.split_once(" -> ") {
                let raw_name = raw_lhs
                    .trim()
                    .strip_prefix('|')
                    .and_then(|s| s.strip_suffix('|'))
                    .unwrap_or_else(|| raw_lhs.trim());
                let val = rhs.trim();
                if !raw_name.is_empty() && !val.starts_with('{') && !is_internal_model_sym(raw_name)
                {
                    entries.push((raw_name.to_owned(), val.to_owned()));
                }
            }
        }
    }
    if entries.is_empty() {
        return None;
    }
    let mut out = String::from("Counterexample:\n");
    for (k, v) in entries {
        let _ = writeln!(out, "  {k} = {v}");
    }
    Some(out)
}

/// Format a raw Z3 `(get-model)` response string into a readable counterexample block.
#[must_use]
pub fn format_counterexample_text(model_text: &str) -> Option<String> {
    let lines: Vec<String> = model_text.lines().map(str::to_owned).collect();
    format_counterexample_lines(&lines)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn counterexample_parser_handles_sexps_negatives_strings_and_filtering() {
        let model = "\
(model
  (define-fun step_count () Int 42)
  (define-fun neg () Int (- 5))
  (define-fun msg () String \"a ) b\")
  (define-fun step_0 () Bool true)
  (define-fun bayleaf_fail_0 () Bool true)
  (define-fun $heap () Int 0)
  (define-fun Seq#Empty () Int 0)
  (define-fun LitInt () Int 0)
)
";
        let ce = format_counterexample_text(model).expect("counterexample parsed");
        assert!(ce.contains("step_count = 42"), "ce={ce}");
        assert!(ce.contains("neg = (- 5)"), "ce={ce}");
        assert!(ce.contains("msg = \"a ) b\""), "ce={ce}");
        assert!(!ce.contains("step_0"), "ce={ce}");
        assert!(!ce.contains("bayleaf_fail_0"), "ce={ce}");
        assert!(!ce.contains("$heap"), "ce={ce}");
        assert!(!ce.contains("Seq#Empty"), "ce={ce}");
        assert!(!ce.contains("LitInt"), "ce={ce}");
        let bindings = parse_counterexample_bindings(&ce);
        assert_eq!(bindings.len(), 3);
        assert_eq!(bindings[0].name, "step_count");
        assert_eq!(bindings[1].value, "(- 5)");
    }
}
