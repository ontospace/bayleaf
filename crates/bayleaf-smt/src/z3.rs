use std::collections::HashMap;
use std::env;
use std::io::{BufRead as _, BufReader, BufWriter, Write as _};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::{LazyLock, Mutex};
use std::time::Instant;

use bayleaf_core::DafnyOptions;

use crate::checks::Checks;
use crate::strategy::{
    self, Answer, Backend, Outcome, Query, QueryLimits, UserLimits, WHOLE_RLIMIT,
};

static Z3_VERSION_CACHE: LazyLock<Mutex<HashMap<PathBuf, String>>> =
    LazyLock::new(|| Mutex::new(HashMap::new()));

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Z3Status {
    Unsat,
    Sat,
    TimedOut,
    OutOfResource,
    Unknown,
}

#[derive(Debug, Clone)]
pub struct Z3EvalOutput {
    pub status: Z3Status,
    pub failing_flags: Vec<usize>,
    pub resource_count: u64,
    pub error_detail: Option<String>,
    pub counterexample: Option<String>,
    pub uncertain: bool,
    pub unsat_core: Vec<String>,
}

/// Locate the Z3 executable using CLI override, environment variable, `PATH`, or Homebrew defaults.
#[must_use]
pub fn find_z3_binary(opts: &DafnyOptions) -> Option<PathBuf> {
    if let Some(p) = &opts.solver_path
        && p.exists()
    {
        return Some(p.clone());
    }
    if let Some(p) = env::var_os("BAYLEAF_Z3_PATH").map(PathBuf::from)
        && p.exists()
    {
        return Some(p);
    }
    if Command::new("z3")
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
    {
        return Some(PathBuf::from("z3"));
    }
    [
        "/opt/homebrew/bin/z3",
        "/usr/local/bin/z3",
        "/usr/bin/z3",
        "/opt/homebrew/opt/dafny/libexec/z3/bin/z3",
        "/usr/local/opt/dafny/libexec/z3/bin/z3",
    ]
    .into_iter()
    .map(PathBuf::from)
    .find(|p| p.exists())
}

/// Return the Z3 version string cached per solver binary path.
#[must_use]
pub fn query_z3_version(path: &Path) -> String {
    let key = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    if let Ok(guard) = Z3_VERSION_CACHE.lock()
        && let Some(cached) = guard.get(&key)
    {
        return cached.clone();
    }
    let version = Command::new(path)
        .arg("--version")
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_owned())
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "unknown".to_owned());
    if let Ok(mut guard) = Z3_VERSION_CACHE.lock() {
        guard.insert(key, version.clone());
    }
    version
}

pub struct Z3Worker {
    path: PathBuf,
    child: Child,
    stdin: BufWriter<ChildStdin>,
    stdout: BufReader<ChildStdout>,
    strict_fresh: bool,
}

impl Z3Worker {
    /// Spawn a persistent Z3 child process speaking SMT-LIB2 over stdin/stdout pipes.
    ///
    /// # Errors
    /// Returns an `std::io::Error` if spawning `z3` fails.
    pub fn spawn(path: &Path, strict_fresh: bool) -> std::io::Result<Self> {
        let mut child = Command::new(path)
            .args(["-smt2", "-in"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()?;
        let stdin_pipe = child
            .stdin
            .take()
            .ok_or_else(|| std::io::Error::other("missing z3 stdin pipe"))?;
        let stdout_pipe = child
            .stdout
            .take()
            .ok_or_else(|| std::io::Error::other("missing z3 stdout pipe"))?;
        Ok(Self {
            path: path.to_path_buf(),
            child,
            stdin: BufWriter::new(stdin_pipe),
            stdout: BufReader::new(stdout_pipe),
            strict_fresh,
        })
    }

    /// As [`Self::eval_checks`], for a VC with one check for each flag.
    pub fn eval_vc(
        &mut self,
        smt2: &str,
        flag_names: &[String],
        extract_counterexample: bool,
    ) -> Z3EvalOutput {
        self.eval_checks(smt2, &Checks::new(flag_names), extract_counterexample)
    }

    pub fn eval_checks(
        &mut self,
        smt2: &str,
        checks: &Checks<'_>,
        extract_counterexample: bool,
    ) -> Z3EvalOutput {
        let user = UserLimits {
            timeout_ms: last_option(smt2, "timeout"),
            rlimit: last_option(smt2, "rlimit"),
        };
        let mut vc = PipeVc {
            body: smt2
                .rsplit_once("(check-sat)")
                .map_or(smt2, |(body, _)| body),
            base: smt2.rsplit_once("\n(assert ").map(|(base, _)| base),
            worker: self,
            checks,
            parts: None,
            excluded: String::new(),
            started: Instant::now(),
            loaded: None,
        };
        let outcome = strategy::solve(&mut vc, checks.flag_names().len(), user);
        let unsat_core =
            if outcome.status == Z3Status::Unsat && smt2.contains(":produce-unsat-cores") {
                vc.worker.query_unsat_core()
            } else {
                Vec::new()
            };
        let resource_count = vc.worker.query_rlimit_count();
        let counterexample = (outcome.status == Z3Status::Sat && extract_counterexample)
            .then(|| vc.counterexample(&outcome))
            .flatten();
        let failed = outcome.status == Z3Status::Unknown;
        if self.strict_fresh || failed || !self.reset() {
            self.respawn();
        }
        Z3EvalOutput {
            status: outcome.status,
            failing_flags: checks.positions(&outcome.failing),
            resource_count,
            error_detail: outcome.detail,
            counterexample,
            uncertain: outcome.uncertain,
            unsat_core,
        }
    }

    /// Check a disjunctive VC batch once. Only `Unsat` counts; `smt2` can set other limits.
    pub(crate) fn check_batch(&mut self, smt2: &str, rlimit: u32) -> (Z3Status, u64) {
        let script = format!("(set-option :rlimit {rlimit})\n{smt2}");
        let status = self
            .send_script(&script, "__BAYLEAF_RES__")
            .map_or(Z3Status::Unknown, |lines| {
                parse_check_sat_with_errors(&lines).0
            });
        let resource_count = self.query_rlimit_count();
        if self.strict_fresh || !self.reset() {
            self.respawn();
        }
        (status, resource_count)
    }

    fn query_rlimit_count(&mut self) -> u64 {
        self.send_and_read("(get-info :all-statistics)\n", "__BAYLEAF_STATS__")
            .map_or(0_u64, |stat_lines| {
                parse_rlimit_count(&stat_lines.join(" "))
            })
    }

    fn query_unsat_core(&mut self) -> Vec<String> {
        self.send_and_read("(get-unsat-core)\n", "__BAYLEAF_CORE__")
            .map_or_else(Vec::new, |lines| parse_unsat_core(&lines.join(" ")))
    }

    fn reset(&mut self) -> bool {
        self.send_and_read("(reset)\n", "__BAYLEAF_RESET__")
            .is_some()
    }

    fn pop(&mut self) -> bool {
        self.send_and_read("(pop 1)\n", "__BAYLEAF_POP__").is_some()
    }

    fn reason_unknown(&mut self, marker: &str) -> Option<String> {
        self.send_and_read("(get-info :reason-unknown)\n", marker)
            .map(|lines| lines.join(" "))
    }

    /// Load `script` into an empty solver.
    fn load(&mut self, script: &str) -> Result<(), String> {
        if !self.reset() {
            self.respawn();
        }
        let Some(lines) = self.send_script(script, "__BAYLEAF_BASE__") else {
            self.respawn();
            return Err("z3 communication failed".to_owned());
        };
        lines
            .into_iter()
            .find(|line| line.trim().starts_with("(error"))
            .map_or(Ok(()), Err)
    }

    /// Send newline-terminated commands and collect output up to the echoed `marker`.
    fn send_and_read(&mut self, body: &str, marker: &str) -> Option<Vec<String>> {
        self.exchange(body, &format!("(echo \"{marker}\")\n"), marker)
    }

    /// Like [`Self::send_and_read`], for scripts that may not end in a newline.
    fn send_script(&mut self, script: &str, marker: &str) -> Option<Vec<String>> {
        self.exchange(script, &format!("\n(echo \"{marker}\")\n"), marker)
    }

    fn exchange(&mut self, body: &str, sentinel: &str, marker: &str) -> Option<Vec<String>> {
        if body.len() > 8192 {
            let stdin = &mut self.stdin;
            let stdout = &mut self.stdout;
            let (write_res, read_res) = std::thread::scope(|scope| {
                let writer = scope.spawn(move || write_and_flush_pipe(stdin, body, sentinel));
                let read = read_until_pipe(stdout, marker);
                let write = writer
                    .join()
                    .unwrap_or_else(|_| Err(std::io::Error::other("z3 writer thread panicked")));
                (write, read)
            });
            write_res.ok()?;
            read_res
        } else {
            write_and_flush_pipe(&mut self.stdin, body, sentinel).ok()?;
            read_until_pipe(&mut self.stdout, marker)
        }
    }

    fn respawn(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
        if let Ok(fresh) = Self::spawn(&self.path, self.strict_fresh) {
            *self = fresh;
        }
    }
}

/// The last value that the script gives to a numeric option, or zero.
fn last_option(smt2: &str, name: &str) -> u64 {
    let prefix = format!("(set-option :{name} ");
    smt2.lines()
        .rev()
        .filter_map(|line| line.trim().strip_prefix(&prefix))
        .find_map(|rest| rest.strip_suffix(')')?.trim().parse().ok())
        .unwrap_or(0)
}

/// One VC in SMT-LIB2 form, solved by an external Z3 process.
struct PipeVc<'a> {
    worker: &'a mut Z3Worker,
    /// The script without its final `(check-sat)`.
    body: &'a str,
    /// The script without the goal assertion.
    base: Option<&'a str>,
    checks: &'a Checks<'a>,
    /// The script with the parts of the assertions, after the first use.
    parts: Option<String>,
    /// The assumptions for the next `Query::Again`.
    excluded: String,
    started: Instant,
    /// The solver is incremental and holds exactly `base`, or `parts` if this is `true`.
    loaded: Option<bool>,
}

impl PipeVc<'_> {
    fn goal(&self, lo: usize, hi: usize) -> String {
        let flags = self.checks.flags(lo, hi).iter();
        let parts: Vec<String> = flags.map(|flag| bayleaf_vc::smt2::smt_sym(flag)).collect();
        if parts.len() == 1 {
            format!("(assert {})\n", parts[0])
        } else {
            format!("(assert (or {}))\n", parts.join(" "))
        }
    }

    /// Loads the script that defines the flag of the assertion or part `idx`.
    fn load_for(&mut self, idx: usize) -> Result<(), String> {
        self.loaded = None;
        let script = if self.checks.is_part(idx) {
            if self.parts.is_none() {
                self.parts = self.checks.parts_script();
            }
            self.parts.as_deref()
        } else {
            self.base
        };
        self.worker
            .load(script.ok_or_else(|| "missing goal assertion".to_owned())?)
    }

    fn try_check(&mut self, query: Query, limits: QueryLimits) -> Result<(Answer, u64), String> {
        let goal = match query {
            Query::Whole | Query::WholeIncremental => {
                self.loaded = None;
                self.worker.load(self.body)?;
                if query == Query::Whole {
                    ""
                } else {
                    "(push 1)\n"
                }
                .to_owned()
            }
            Query::Again => std::mem::take(&mut self.excluded),
            Query::AllParts => {
                let first = self.checks.flag_names().len();
                self.load_for(first)?;
                let end = first + self.checks.all_part_flags().len();
                format!("(push 1)\n{}", self.goal(first, end))
            }
            Query::WholeAfterLoad => {
                self.load_for(0)?;
                let count = self.checks.flag_names().len();
                format!("(push 1)\n{}", self.goal(0, count))
            }
            Query::Single(idx) => {
                self.load_for(idx)?;
                self.goal(idx, idx + 1)
            }
            Query::Range(lo, hi) => {
                if self.loaded != Some(self.checks.is_part(lo)) {
                    self.load_for(lo)?;
                }
                format!("(push 1)\n{}", self.goal(lo, hi))
            }
            Query::OtherArith(_) => return Ok((Answer::Cut, 0)),
        };
        let before = self.worker.query_rlimit_count();
        // `4294967295` is the Z3 value for "no timeout".
        let script = format!(
            "(set-option :timeout {})\n(set-option :rlimit {})\n{goal}(check-sat)\n",
            limits.timeout_ms.unwrap_or(u32::MAX),
            limits.rlimit
        );
        let lines = self
            .worker
            .send_and_read(&script, "__BAYLEAF_RES__")
            .ok_or_else(|| "z3 communication failed".to_owned())?;
        let (status, error) = parse_check_sat_with_errors(&lines);
        if let Some(error) = error {
            return Err(error);
        }
        let answer = match status {
            Z3Status::Unsat => Answer::Unsat,
            Z3Status::Sat => Answer::Sat,
            Z3Status::Unknown | Z3Status::TimedOut | Z3Status::OutOfResource => {
                let reason = self.worker.reason_unknown("__BAYLEAF_REASON__");
                Answer::from_unknown_reason(&reason.unwrap_or_default())
            }
        };
        let used = self.worker.query_rlimit_count().saturating_sub(before);
        if let Query::Range(lo, _) = query {
            // A cut search can leave a large state behind, so start again after one.
            let is_clean = self.worker.pop() && answer != Answer::Cut;
            self.loaded = is_clean.then_some(self.checks.is_part(lo));
        }
        Ok((answer, used))
    }

    fn counterexample(&mut self, outcome: &Outcome) -> Option<String> {
        if !outcome.whole_model {
            let first = *outcome.failing.first()?;
            let goal = self.goal(first, first + 1);
            self.load_for(first).ok()?;
            let query =
                format!("(set-option :rlimit {WHOLE_RLIMIT})\n(push 1)\n{goal}(check-sat)\n");
            self.worker.send_and_read(&query, "__BAYLEAF_SUBMOD__")?;
        }
        let model = self
            .worker
            .send_and_read("(get-model)\n", "__BAYLEAF_MODEL__")?;
        format_counterexample(&model)
    }
}

impl Backend for PipeVc<'_> {
    fn model_limit(&self) -> usize {
        self.checks.model_limit
    }

    fn check(&mut self, query: Query, limits: QueryLimits) -> (Answer, u64) {
        self.try_check(query, limits)
            .unwrap_or_else(|detail| (Answer::Failed(detail), 0))
    }

    fn exclude(&mut self, failed: &[usize]) {
        for idx in failed {
            let flag = bayleaf_vc::smt2::smt_sym(&self.checks.flags(*idx, idx + 1)[0]);
            let _ = std::fmt::Write::write_fmt(
                &mut self.excluded,
                format_args!("(assert (not {flag}))\n"),
            );
        }
    }

    fn model_flags(&mut self, asked: Range<usize>) -> Vec<usize> {
        let flag_names = self.checks.flags(asked.start, asked.end);
        if flag_names.is_empty() {
            return Vec::new();
        }
        let symbols: Vec<String> = flag_names
            .iter()
            .map(|flag| bayleaf_vc::smt2::smt_sym(flag))
            .collect();
        let query = format!("(get-value ({}))\n", symbols.join(" "));
        self.worker
            .send_and_read(&query, "__BAYLEAF_VALS__")
            .map_or_else(Vec::new, |values| {
                let failing = parse_failing_flags(&values.join(" "), flag_names);
                failing.into_iter().map(|idx| asked.start + idx).collect()
            })
    }

    fn parts(&self, idx: usize) -> Range<usize> {
        self.checks.parts(idx)
    }

    fn has_other_arith(&self) -> bool {
        false
    }

    fn elapsed_ms(&self) -> u64 {
        u64::try_from(self.started.elapsed().as_millis()).unwrap_or(u64::MAX)
    }
}

fn write_and_flush_pipe(
    stdin: &mut BufWriter<ChildStdin>,
    body: &str,
    sentinel: &str,
) -> std::io::Result<()> {
    stdin.write_all(body.as_bytes())?;
    stdin.write_all(sentinel.as_bytes())?;
    stdin.flush()
}

fn read_until_pipe(stdout: &mut BufReader<ChildStdout>, marker: &str) -> Option<Vec<String>> {
    let mut out = Vec::new();
    let mut line = String::new();
    loop {
        line.clear();
        match stdout.read_line(&mut line) {
            Ok(0) | Err(_) => return None,
            Ok(_) => {
                let trimmed = line.trim();
                if trimmed == marker || trimmed.trim_matches('"') == marker {
                    return Some(out);
                }
                if !trimmed.is_empty() {
                    out.push(trimmed.to_owned());
                }
            }
        }
    }
}

impl Drop for Z3Worker {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn parse_check_sat_with_errors(lines: &[String]) -> (Z3Status, Option<String>) {
    let mut status = Z3Status::Unknown;
    let mut error_detail = None;
    for line in lines {
        let trimmed = line.trim();
        match trimmed {
            "unsat" => status = Z3Status::Unsat,
            "sat" => status = Z3Status::Sat,
            "unknown" => status = Z3Status::Unknown,
            other if other.starts_with("(error") => {
                error_detail = Some(other.to_owned());
            }
            _ => {}
        }
    }
    if error_detail.is_some() {
        status = Z3Status::Unknown;
    }
    (status, error_detail)
}

fn parse_failing_flags(raw: &str, flag_names: &[String]) -> Vec<usize> {
    flag_names
        .iter()
        .enumerate()
        .filter(|(_, flag)| {
            let sym = bayleaf_vc::smt2::smt_sym(flag);
            raw.contains(&format!("({sym} true)"))
        })
        .map(|(idx, _)| idx)
        .collect()
}

fn parse_rlimit_count(stats: &str) -> u64 {
    stats
        .split_once(":rlimit-count")
        .and_then(|(_, rest)| rest.split_whitespace().next())
        .and_then(|tok| tok.trim_end_matches(')').parse().ok())
        .unwrap_or(0)
}

fn parse_unsat_core(raw: &str) -> Vec<String> {
    let trimmed = raw.trim();
    if trimmed.starts_with("(error") {
        return Vec::new();
    }
    let inner = trimmed
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .unwrap_or(trimmed);
    inner
        .split_whitespace()
        .map(|tok| {
            let sym = tok.trim_matches('|');
            sym.strip_prefix("__uc_").unwrap_or(sym).to_owned()
        })
        .filter(|s| !s.is_empty())
        .collect()
}

pub(crate) fn format_counterexample(lines: &[String]) -> Option<String> {
    bayleaf_core::format_counterexample_lines(lines)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn error_lines_override_unsat_status() {
        let lines = vec![
            "(error \"line 10 column 2: unknown sort\")".to_owned(),
            "unsat".to_owned(),
        ];
        let (status, err) = parse_check_sat_with_errors(&lines);
        assert_eq!(status, Z3Status::Unknown);
        assert!(err.is_some());
    }

    #[test]
    fn counterexample_parser_handles_strings_and_user_names() {
        let model = vec![
            "(model (define-fun step_count () Int 42)".to_owned(),
            "(define-fun msg () String \"a ) b\")".to_owned(),
            "(define-fun step_0 () Bool true))".to_owned(),
        ];
        let ce = format_counterexample(&model).expect("counterexample parsed");
        assert!(ce.contains("step_count = 42"), "ce={ce}");
        assert!(ce.contains("msg = \"a ) b\""), "ce={ce}");
        assert!(!ce.contains("step_0"), "ce={ce}");
    }
}
