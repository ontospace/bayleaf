use std::collections::HashMap;
use std::env;
use std::io::{BufRead as _, BufReader, BufWriter, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::{LazyLock, Mutex};

use bayleaf_core::DafnyOptions;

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
    pub from_incomplete: bool,
}

/// Locate the Z3 executable using CLI override, environment variable, `PATH`, or Homebrew defaults.
#[must_use]
pub fn find_z3_binary(opts: &DafnyOptions) -> Option<PathBuf> {
    if let Some(p) = &opts.solver_path
        && p.exists()
    {
        return Some(p.clone());
    }
    if let Some(env_p) = env::var_os("BAYLEAF_Z3_PATH") {
        let p = PathBuf::from(env_p);
        if p.exists() {
            return Some(p);
        }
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
    for candidate in [
        "/opt/homebrew/bin/z3",
        "/usr/local/bin/z3",
        "/usr/bin/z3",
        "/opt/homebrew/opt/dafny/libexec/z3/bin/z3",
        "/usr/local/opt/dafny/libexec/z3/bin/z3",
        "/opt/homebrew/Cellar/dafny/4.11.0/libexec/z3/bin/z3",
    ] {
        let p = PathBuf::from(candidate);
        if p.exists() {
            return Some(p);
        }
    }
    None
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
        .map_or_else(
            || "unknown".to_owned(),
            |o| {
                let s = String::from_utf8_lossy(&o.stdout).trim().to_owned();
                if s.is_empty() {
                    "unknown".to_owned()
                } else {
                    s
                }
            },
        );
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

struct RangeEvalOutcome {
    failing: Vec<usize>,
    err: Option<Z3Status>,
}

impl RangeEvalOutcome {
    const fn ok(failing: Vec<usize>) -> Self {
        Self { failing, err: None }
    }

    const fn err(err: Z3Status) -> Self {
        Self {
            failing: Vec::new(),
            err: Some(err),
        }
    }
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

    #[allow(clippy::too_many_lines)]
    pub fn eval_vc(
        &mut self,
        smt2: &str,
        flag_names: &[String],
        extract_counterexample: bool,
    ) -> Z3EvalOutput {
        let Some(lines) =
            self.send_and_read(smt2, "\n(echo \"__BAYLEAF_RES__\")\n", "__BAYLEAF_RES__")
        else {
            self.respawn();
            return Z3EvalOutput {
                status: Z3Status::Unknown,
                failing_flags: Vec::new(),
                resource_count: 0,
                error_detail: Some("z3 communication failed".to_owned()),
                counterexample: None,
                from_incomplete: false,
            };
        };

        let (mut status, mut error_detail) = parse_check_sat_with_errors(&lines);
        let mut used_split = false;
        let mut incomplete_single = false;
        if status == Z3Status::Unknown
            && error_detail.is_none()
            && let Some(rlines) = self.send_and_read(
                "(get-info :reason-unknown)\n",
                "(echo \"__BAYLEAF_REASON__\")\n",
                "__BAYLEAF_REASON__",
            )
        {
            let joined = rlines.join(" ");
            if joined.contains("timeout") || joined.contains("canceled") {
                status = Z3Status::TimedOut;
            } else if joined.contains("rlimit") || joined.contains("resource") {
                status = Z3Status::OutOfResource;
            } else if joined.contains("incomplete") && flag_names.len() <= 1 {
                status = Z3Status::Sat;
                incomplete_single = true;
            }
        }

        let mut failing_flags = Vec::new();
        let mut split_rlimit = 0_u64;
        if status == Z3Status::Sat && !flag_names.is_empty() {
            if incomplete_single {
                failing_flags = vec![0];
            } else {
                let query = format!(
                    "(get-value ({}))\n",
                    flag_names
                        .iter()
                        .map(|f| bayleaf_vc::smt2::smt_sym(f))
                        .collect::<Vec<_>>()
                        .join(" ")
                );
                if let Some(val_lines) =
                    self.send_and_read(&query, "(echo \"__BAYLEAF_VALS__\")\n", "__BAYLEAF_VALS__")
                {
                    failing_flags = parse_failing_flags(&val_lines.join(" "), flag_names);
                }
            }
        } else if matches!(
            status,
            Z3Status::Unknown | Z3Status::TimedOut | Z3Status::OutOfResource
        ) && error_detail.is_none()
            && flag_names.len() > 1
            && let Some((base_smt2, _)) = smt2.rsplit_once("\n(assert ")
        {
            used_split = true;
            let split_out = self.eval_split_flags(base_smt2, flag_names);
            split_rlimit = split_out.rlimit;
            match split_out.result {
                Ok(found) if found.is_empty() => {
                    status = Z3Status::Unsat;
                }
                Ok(found) => {
                    status = Z3Status::Sat;
                    failing_flags = found;
                }
                Err((sub_status, partial_found)) => {
                    if partial_found.is_empty() {
                        status = sub_status;
                    } else {
                        status = Z3Status::Sat;
                        failing_flags = partial_found;
                        error_detail =
                            Some("some assertions remained inconclusive during split".to_owned());
                    }
                }
            }
        }

        let counterexample = if status == Z3Status::Sat && extract_counterexample {
            let model_ready = if incomplete_single {
                smt2.rsplit_once("(check-sat)").is_some_and(|(prefix, _)| {
                    self.load_base(prefix)
                        && self
                            .send_and_read(
                                "(push 1)\n(check-sat)\n",
                                "(echo \"__BAYLEAF_MOD_PREP__\")\n",
                                "__BAYLEAF_MOD_PREP__",
                            )
                            .is_some()
                })
            } else if used_split
                && let Some(&fidx) = failing_flags.first()
                && let Some(flag_name) = flag_names.get(fidx)
                && let Some((base_smt2, _)) = smt2.rsplit_once("\n(assert ")
                && self.load_base(base_smt2)
            {
                let sym = bayleaf_vc::smt2::smt_sym(flag_name);
                let q = format!("(push 1)\n(assert {sym})\n(check-sat)\n");
                self.send_and_read(&q, "(echo \"__BAYLEAF_SUBMOD__\")\n", "__BAYLEAF_SUBMOD__")
                    .is_some()
            } else {
                true
            };
            if model_ready
                && let Some(mlines) = self.send_and_read(
                    "(get-model)\n",
                    "(echo \"__BAYLEAF_MODEL__\")\n",
                    "__BAYLEAF_MODEL__",
                )
            {
                format_counterexample(&mlines)
            } else {
                None
            }
        } else {
            None
        };

        let resource_count = if used_split {
            split_rlimit
        } else {
            self.query_rlimit_count()
        };

        if self.strict_fresh
            || error_detail.is_some()
            || self
                .send_and_read(
                    "(reset)\n",
                    "(echo \"__BAYLEAF_RESET__\")\n",
                    "__BAYLEAF_RESET__",
                )
                .is_none()
        {
            self.respawn();
        }

        Z3EvalOutput {
            status,
            failing_flags,
            resource_count,
            error_detail,
            counterexample,
            from_incomplete: incomplete_single,
        }
    }

    fn query_rlimit_count(&mut self) -> u64 {
        self.send_and_read(
            "(get-info :all-statistics)\n",
            "(echo \"__BAYLEAF_STATS__\")\n",
            "__BAYLEAF_STATS__",
        )
        .map_or(0_u64, |stat_lines| {
            parse_rlimit_count(&stat_lines.join(" "))
        })
    }

    fn load_base(&mut self, base_smt2: &str) -> bool {
        if self
            .send_and_read(
                "(reset)\n",
                "(echo \"__BAYLEAF_RESET__\")\n",
                "__BAYLEAF_RESET__",
            )
            .is_none()
        {
            self.respawn();
        }
        let Some(lines) = self.send_and_read(
            base_smt2,
            "\n(echo \"__BAYLEAF_BASE__\")\n",
            "__BAYLEAF_BASE__",
        ) else {
            self.respawn();
            return false;
        };
        if lines.iter().any(|l| l.trim().starts_with("(error")) {
            self.respawn();
            return false;
        }
        true
    }

    fn eval_split_flags(&mut self, base_smt2: &str, flag_names: &[String]) -> SplitEvalOutcome {
        let mut rlimit = self.query_rlimit_count();
        let mut base_loaded = self.load_base(base_smt2);
        if !base_loaded {
            return SplitEvalOutcome {
                result: Err((Z3Status::Unknown, Vec::new())),
                rlimit,
            };
        }
        let per_vc_ms = base_smt2
            .lines()
            .rfind(|l| l.trim().starts_with("(set-option :timeout "))
            .and_then(|l| {
                l.trim()
                    .strip_prefix("(set-option :timeout ")
                    .and_then(|rest| rest.trim().strip_suffix(')'))
                    .and_then(|n| n.trim().parse::<u64>().ok())
            })
            .filter(|&n| n > 0)
            .unwrap_or(5000);
        let split_budget_ms = if flag_names.len() > 64 {
            per_vc_ms.saturating_mul(3).clamp(15_000, 30_000)
        } else {
            per_vc_ms.saturating_mul(2).clamp(10_000, 30_000)
        };
        let budget = SplitBudget {
            start: std::time::Instant::now(),
            limit: std::time::Duration::from_millis(split_budget_ms),
            per_vc_ms,
        };
        let mut failing = Vec::new();
        let mut first_err: Option<Z3Status> = None;
        let chunk_size = if flag_names.len() > 64 {
            16
        } else if flag_names.len() > 16 {
            8
        } else {
            4
        };
        let mut start = 0_usize;
        while start < flag_names.len() {
            if budget.start.elapsed() >= budget.limit {
                if first_err.is_none() {
                    first_err = Some(Z3Status::TimedOut);
                }
                break;
            }
            let end = (start + chunk_size).min(flag_names.len());
            let mut sub =
                self.eval_flag_range(base_smt2, flag_names, start, end, &mut base_loaded, budget);
            failing.append(&mut sub.failing);
            if let Some(err) = sub.err {
                if first_err.is_none() {
                    first_err = Some(err);
                }
                if matches!(err, Z3Status::TimedOut | Z3Status::OutOfResource) {
                    break;
                }
            }
            start = end;
        }
        rlimit = rlimit.saturating_add(self.query_rlimit_count());
        let result = match first_err {
            Some(err_status) => Err((err_status, failing)),
            None => Ok(failing),
        };
        SplitEvalOutcome { result, rlimit }
    }

    fn eval_flag_range(
        &mut self,
        base_smt2: &str,
        flag_names: &[String],
        start: usize,
        end: usize,
        base_loaded: &mut bool,
        budget: SplitBudget,
    ) -> RangeEvalOutcome {
        if budget.start.elapsed() >= budget.limit {
            return RangeEvalOutcome::err(Z3Status::TimedOut);
        }
        if !*base_loaded {
            *base_loaded = self.load_base(base_smt2);
            if !*base_loaded {
                return RangeEvalOutcome::err(Z3Status::Unknown);
            }
        }
        let slice = flag_names.get(start..end).unwrap_or(&[]);
        if slice.is_empty() {
            return RangeEvalOutcome::ok(Vec::new());
        }
        let cond = if slice.len() == 1 {
            bayleaf_vc::smt2::smt_sym(&slice[0])
        } else {
            let parts: Vec<String> = slice.iter().map(|f| bayleaf_vc::smt2::smt_sym(f)).collect();
            format!("(or {})", parts.join(" "))
        };
        let rem_ms = split_rem_ms(budget);
        let large_vc = flag_names.len() > 64;
        let q_ms = if slice.len() > 1 {
            rem_ms.min(if large_vc { 350 } else { 1000 })
        } else {
            rem_ms.min(if large_vc { 400 } else { 1500 })
        };
        let query =
            format!("(set-option :timeout {q_ms})\n(push 1)\n(assert {cond})\n(check-sat)\n");
        let Some(lines) =
            self.send_and_read(&query, "(echo \"__BAYLEAF_SUB__\")\n", "__BAYLEAF_SUB__")
        else {
            *base_loaded = false;
            return RangeEvalOutcome::err(Z3Status::Unknown);
        };
        let (sub_status, _) = parse_check_sat_with_errors(&lines);
        if self
            .send_and_read(
                "(pop 1)\n",
                "(echo \"__BAYLEAF_POP__\")\n",
                "__BAYLEAF_POP__",
            )
            .is_none()
        {
            *base_loaded = false;
        }

        match sub_status {
            Z3Status::Unsat => RangeEvalOutcome::ok(Vec::new()),
            Z3Status::Sat if slice.len() == 1 => RangeEvalOutcome::ok(vec![start]),
            _ if slice.len() > 1 => {
                if large_vc && !matches!(sub_status, Z3Status::Sat) {
                    *base_loaded = false;
                }
                let mid = start + slice.len() / 2;
                let mut found = Vec::new();
                let mut first_err: Option<Z3Status> = None;
                for (lo, hi) in [(start, mid), (mid, end)] {
                    if budget.start.elapsed() >= budget.limit {
                        if first_err.is_none() {
                            first_err = Some(Z3Status::TimedOut);
                        }
                        break;
                    }
                    let mut sub =
                        self.eval_flag_range(base_smt2, flag_names, lo, hi, base_loaded, budget);
                    found.append(&mut sub.failing);
                    if let Some(err) = sub.err {
                        if first_err.is_none() {
                            first_err = Some(err);
                        }
                        if matches!(err, Z3Status::TimedOut | Z3Status::OutOfResource) {
                            break;
                        }
                    }
                }
                RangeEvalOutcome {
                    failing: found,
                    err: first_err,
                }
            }
            other => {
                *base_loaded = false;
                if budget.start.elapsed() >= budget.limit {
                    return RangeEvalOutcome::err(Z3Status::TimedOut);
                }
                let fresh_ms = split_rem_ms(budget);
                let use_push = base_smt2.len() > 65_536 || flag_names.len() > 32;
                self.eval_single_flag_fresh(
                    base_smt2,
                    &cond,
                    start,
                    fresh_ms,
                    use_push,
                    other,
                    base_loaded,
                )
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_single_flag_fresh(
        &mut self,
        base_smt2: &str,
        cond: &str,
        flag_idx: usize,
        fresh_ms: u64,
        use_push: bool,
        warm_status: Z3Status,
        base_loaded: &mut bool,
    ) -> RangeEvalOutcome {
        if !self.load_base(base_smt2) {
            *base_loaded = false;
            return RangeEvalOutcome::err(warm_status);
        }
        let fresh_q = if use_push {
            format!("(set-option :timeout {fresh_ms})\n(push 1)\n(assert {cond})\n(check-sat)\n")
        } else {
            format!("(set-option :timeout {fresh_ms})\n(assert {cond})\n(check-sat)\n")
        };
        let Some(flines) = self.send_and_read(
            &fresh_q,
            "(echo \"__BAYLEAF_FRESH__\")\n",
            "__BAYLEAF_FRESH__",
        ) else {
            *base_loaded = false;
            return RangeEvalOutcome::err(Z3Status::Unknown);
        };
        let (fresh_status, fresh_err) = parse_check_sat_with_errors(&flines);
        if fresh_err.is_some() {
            *base_loaded = false;
            return RangeEvalOutcome::err(Z3Status::Unknown);
        }
        match fresh_status {
            Z3Status::Unsat => {
                *base_loaded = use_push
                    && self
                        .send_and_read(
                            "(pop 1)\n",
                            "(echo \"__BAYLEAF_POP__\")\n",
                            "__BAYLEAF_POP__",
                        )
                        .is_some();
                RangeEvalOutcome::ok(Vec::new())
            }
            Z3Status::Sat => {
                *base_loaded = false;
                RangeEvalOutcome::ok(vec![flag_idx])
            }
            Z3Status::Unknown => {
                *base_loaded = false;
                if let Some(rlines) = self.send_and_read(
                    "(get-info :reason-unknown)\n",
                    "(echo \"__BAYLEAF_FREASON__\")\n",
                    "__BAYLEAF_FREASON__",
                ) {
                    let joined = rlines.join(" ");
                    if joined.contains("incomplete") {
                        return RangeEvalOutcome::ok(vec![flag_idx]);
                    }
                    if joined.contains("timeout") || joined.contains("canceled") {
                        return RangeEvalOutcome::err(Z3Status::TimedOut);
                    }
                    if joined.contains("rlimit") || joined.contains("resource") {
                        return RangeEvalOutcome::err(Z3Status::OutOfResource);
                    }
                }
                RangeEvalOutcome::err(Z3Status::Unknown)
            }
            s => {
                *base_loaded = false;
                RangeEvalOutcome::err(s)
            }
        }
    }

    fn send_and_read(&mut self, body: &str, sentinel: &str, marker: &str) -> Option<Vec<String>> {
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

#[derive(Clone, Copy)]
struct SplitBudget {
    start: std::time::Instant,
    limit: std::time::Duration,
    per_vc_ms: u64,
}

struct SplitEvalOutcome {
    result: Result<Vec<usize>, (Z3Status, Vec<usize>)>,
    rlimit: u64,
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

fn split_rem_ms(budget: SplitBudget) -> u64 {
    let max_ms = budget.per_vc_ms.max(500);
    u64::try_from(
        budget
            .limit
            .saturating_sub(budget.start.elapsed())
            .as_millis(),
    )
    .unwrap_or(max_ms)
    .clamp(500, max_ms)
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
    let mut failing = Vec::new();
    for (idx, flag) in flag_names.iter().enumerate() {
        let sym = bayleaf_vc::smt2::smt_sym(flag);
        let pat_true = format!("({sym} true)");
        if raw.contains(&pat_true) {
            failing.push(idx);
        }
    }
    failing
}

fn parse_rlimit_count(stats: &str) -> u64 {
    if let Some(pos) = stats.find(":rlimit-count")
        && let Some(rest) = stats.get(pos + ":rlimit-count".len()..)
        && let Some(tok) = rest.split_whitespace().next()
    {
        let clean = tok.trim_end_matches(')');
        if let Ok(v) = clean.parse::<u64>() {
            return v;
        }
    }
    0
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

pub(crate) fn format_counterexample(lines: &[String]) -> Option<String> {
    use std::fmt::Write as _;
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
