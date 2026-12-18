use std::env;
use std::io::{BufRead as _, BufReader, BufWriter, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::sync::OnceLock;

use bayleaf_core::DafnyOptions;

static Z3_VERSION_CACHE: OnceLock<String> = OnceLock::new();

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
}

/// Locate the Z3 executable using CLI override, environment variable, PATH, or Homebrew defaults.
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
    for candidate in [
        "/opt/homebrew/bin/z3",
        "/usr/local/bin/z3",
        "/usr/bin/z3",
        "/opt/homebrew/Cellar/dafny/4.11.0/libexec/z3/bin/z3",
    ] {
        let p = PathBuf::from(candidate);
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
    None
}

/// Return the Z3 version string cached once per process.
#[must_use]
pub fn query_z3_version(path: &Path) -> String {
    Z3_VERSION_CACHE
        .get_or_init(|| {
            Command::new(path)
                .arg("--version")
                .output()
                .ok()
                .map_or_else(
                    || "unknown".to_owned(),
                    |o| String::from_utf8_lossy(&o.stdout).trim().to_owned(),
                )
        })
        .clone()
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

    #[allow(clippy::too_many_lines)]
    pub fn eval_vc(
        &mut self,
        smt2: &str,
        flag_names: &[String],
        extract_counterexample: bool,
    ) -> Z3EvalOutput {
        if let Err(err) = self.write_and_flush(smt2, "\n(echo \"__BAYLEAF_RES__\")\n") {
            self.respawn();
            return Z3EvalOutput {
                status: Z3Status::Unknown,
                failing_flags: Vec::new(),
                resource_count: 0,
                error_detail: Some(format!("z3 write failed: {err}")),
                counterexample: None,
            };
        }

        let lines = self.read_until("__BAYLEAF_RES__");
        let mut status = Z3Status::Unknown;
        let mut error_detail = None;

        for line in &lines {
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

        let mut used_split = false;
        let mut incomplete_single = false;
        if status == Z3Status::Unknown
            && error_detail.is_none()
            && self
                .write_and_flush(
                    "(get-info :reason-unknown)\n",
                    "(echo \"__BAYLEAF_REASON__\")\n",
                )
                .is_ok()
        {
            let rlines = self.read_until("__BAYLEAF_REASON__");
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
                if self
                    .write_and_flush(&query, "(echo \"__BAYLEAF_VALS__\")\n")
                    .is_ok()
                {
                    let val_lines = self.read_until("__BAYLEAF_VALS__");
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
            match self.eval_split_flags(base_smt2, flag_names) {
                Ok(found) if found.is_empty() => {
                    status = Z3Status::Unsat;
                }
                Ok(found) => {
                    status = Z3Status::Sat;
                    failing_flags = found;
                }
                Err(sub_status) => {
                    status = sub_status;
                }
            }
        }

        let counterexample = if status == Z3Status::Sat && extract_counterexample {
            let model_ready = if incomplete_single {
                if let Some((prefix, _)) = smt2.rsplit_once("(check-sat)") {
                    if self.load_base(prefix) {
                        let q = "(push 1)\n(check-sat)\n(echo \"__BAYLEAF_MOD_PREP__\")\n";
                        if self.write_and_flush(q, "").is_ok() {
                            let _ = self.read_until("__BAYLEAF_MOD_PREP__");
                            true
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                } else {
                    false
                }
            } else if used_split
                && let Some(&fidx) = failing_flags.first()
                && let Some(flag_name) = flag_names.get(fidx)
                && let Some((base_smt2, _)) = smt2.rsplit_once("\n(assert ")
                && self.load_base(base_smt2)
            {
                let sym = bayleaf_vc::smt2::smt_sym(flag_name);
                let q = format!(
                    "(push 1)\n(assert {sym})\n(check-sat)\n(echo \"__BAYLEAF_SUBMOD__\")\n"
                );
                if self.write_and_flush(&q, "").is_ok() {
                    let _ = self.read_until("__BAYLEAF_SUBMOD__");
                    true
                } else {
                    false
                }
            } else {
                true
            };
            if model_ready
                && self
                    .write_and_flush("(get-model)\n", "(echo \"__BAYLEAF_MODEL__\")\n")
                    .is_ok()
            {
                let mlines = self.read_until("__BAYLEAF_MODEL__");
                format_counterexample(&mlines)
            } else {
                None
            }
        } else {
            None
        };

        let resource_count = if self
            .write_and_flush(
                "(get-info :all-statistics)\n",
                "(echo \"__BAYLEAF_STATS__\")\n",
            )
            .is_ok()
        {
            let stat_lines = self.read_until("__BAYLEAF_STATS__");
            parse_rlimit_count(&stat_lines.join(" "))
        } else {
            0_u64
        };

        if self.strict_fresh
            || error_detail.is_some()
            || self
                .write_and_flush("(reset)\n", "(echo \"__BAYLEAF_RESET__\")\n")
                .is_err()
        {
            self.respawn();
        } else {
            let _ = self.read_until("__BAYLEAF_RESET__");
        }

        Z3EvalOutput {
            status,
            failing_flags,
            resource_count,
            error_detail,
            counterexample,
        }
    }

    fn load_base(&mut self, base_smt2: &str) -> bool {
        if self
            .write_and_flush("(reset)\n", "(echo \"__BAYLEAF_RESET__\")\n")
            .is_err()
        {
            self.respawn();
        } else {
            let _ = self.read_until("__BAYLEAF_RESET__");
        }
        if self
            .write_and_flush(base_smt2, "\n(echo \"__BAYLEAF_BASE__\")\n")
            .is_err()
        {
            return false;
        }
        let _ = self.read_until("__BAYLEAF_BASE__");
        true
    }

    fn eval_split_flags(
        &mut self,
        base_smt2: &str,
        flag_names: &[String],
    ) -> Result<Vec<usize>, Z3Status> {
        let mut base_loaded = self.load_base(base_smt2);
        if !base_loaded {
            return Err(Z3Status::Unknown);
        }
        let per_vc_ms = base_smt2
            .lines()
            .find_map(|l| {
                l.trim()
                    .strip_prefix("(set-option :timeout ")
                    .and_then(|rest| rest.trim().strip_suffix(')'))
                    .and_then(|n| n.trim().parse::<u64>().ok())
            })
            .unwrap_or(5000);
        let split_budget_ms = if flag_names.len() > 64 {
            per_vc_ms.saturating_mul(3).clamp(15_000, 20_000)
        } else {
            per_vc_ms.saturating_mul(2).clamp(10_000, 20_000)
        };
        let budget = (
            std::time::Instant::now(),
            std::time::Duration::from_millis(split_budget_ms),
            per_vc_ms,
        );
        let mut failing = Vec::new();
        let chunk_size = if flag_names.len() > 64 {
            16
        } else if flag_names.len() > 16 {
            8
        } else {
            4
        };
        let mut start = 0_usize;
        while start < flag_names.len() {
            let end = (start + chunk_size).min(flag_names.len());
            let mut found =
                self.eval_flag_range(base_smt2, flag_names, start, end, &mut base_loaded, budget)?;
            failing.append(&mut found);
            start = end;
        }
        Ok(failing)
    }

    fn eval_flag_range(
        &mut self,
        base_smt2: &str,
        flag_names: &[String],
        start: usize,
        end: usize,
        base_loaded: &mut bool,
        budget: (std::time::Instant, std::time::Duration, u64),
    ) -> Result<Vec<usize>, Z3Status> {
        let (split_start, split_budget, per_vc_ms) = budget;
        if split_start.elapsed() >= split_budget {
            return Err(Z3Status::TimedOut);
        }
        if !*base_loaded {
            *base_loaded = self.load_base(base_smt2);
            if !*base_loaded {
                return Err(Z3Status::Unknown);
            }
        }
        let slice = flag_names.get(start..end).unwrap_or(&[]);
        if slice.is_empty() {
            return Ok(Vec::new());
        }
        let cond = if slice.len() == 1 {
            bayleaf_vc::smt2::smt_sym(&slice[0])
        } else {
            let parts: Vec<String> = slice.iter().map(|f| bayleaf_vc::smt2::smt_sym(f)).collect();
            format!("(or {})", parts.join(" "))
        };
        let rem_ms = split_rem_ms(split_start, split_budget, per_vc_ms);
        let large_vc = flag_names.len() > 64;
        let q_ms = if slice.len() > 1 {
            rem_ms.min(if large_vc { 350 } else { 1000 })
        } else {
            rem_ms.min(if large_vc { 400 } else { 1500 })
        };
        let query = format!(
            "(set-option :timeout {q_ms})\n(push 1)\n(assert {cond})\n(check-sat)\n(echo \"__BAYLEAF_SUB__\")\n"
        );
        if self.write_and_flush(&query, "").is_err() {
            return Err(Z3Status::Unknown);
        }
        let lines = self.read_until("__BAYLEAF_SUB__");
        let sub_status = parse_check_sat_status(&lines);
        if self
            .write_and_flush("(pop 1)\n", "(echo \"__BAYLEAF_POP__\")\n")
            .is_ok()
        {
            let _ = self.read_until("__BAYLEAF_POP__");
        } else {
            *base_loaded = false;
        }

        match sub_status {
            Z3Status::Unsat => Ok(Vec::new()),
            Z3Status::Sat if slice.len() == 1 => Ok(vec![start]),
            _ if slice.len() > 1 => {
                if large_vc && !matches!(sub_status, Z3Status::Sat) {
                    *base_loaded = false;
                }
                let mid = start + slice.len() / 2;
                let mut left =
                    self.eval_flag_range(base_smt2, flag_names, start, mid, base_loaded, budget)?;
                let mut right =
                    self.eval_flag_range(base_smt2, flag_names, mid, end, base_loaded, budget)?;
                left.append(&mut right);
                Ok(left)
            }
            other => {
                if split_start.elapsed() >= split_budget {
                    return Err(Z3Status::TimedOut);
                }
                *base_loaded = false;
                let fresh_ms = split_rem_ms(split_start, split_budget, per_vc_ms);
                let use_push = base_smt2.len() > 65_536 || flag_names.len() > 32;
                let (found, base_ready) = self
                    .eval_single_flag_fresh(base_smt2, &cond, start, fresh_ms, use_push, other)?;
                *base_loaded = base_ready;
                Ok(found)
            }
        }
    }

    fn query_reason_unknown(&mut self) -> Option<String> {
        self.write_and_flush(
            "(get-info :reason-unknown)\n",
            "(echo \"__BAYLEAF_REASON__\")\n",
        )
        .ok()
        .map(|()| self.read_until("__BAYLEAF_REASON__").join(" "))
    }

    fn eval_single_flag_fresh(
        &mut self,
        base_smt2: &str,
        cond: &str,
        start: usize,
        fresh_ms: u64,
        use_push: bool,
        prior: Z3Status,
    ) -> Result<(Vec<usize>, bool), Z3Status> {
        if !self.load_base(base_smt2) {
            return Err(prior);
        }
        let fresh_q = if use_push {
            format!(
                "(set-option :timeout {fresh_ms})\n(push 1)\n(assert {cond})\n(check-sat)\n(echo \"__BAYLEAF_FRESH__\")\n"
            )
        } else {
            format!(
                "(set-option :timeout {fresh_ms})\n(assert {cond})\n(check-sat)\n(echo \"__BAYLEAF_FRESH__\")\n"
            )
        };
        if self.write_and_flush(&fresh_q, "").is_err() {
            return Err(Z3Status::Unknown);
        }
        let flines = self.read_until("__BAYLEAF_FRESH__");
        match parse_check_sat_status(&flines) {
            Z3Status::Unsat => {
                let base_ready = use_push
                    && self
                        .write_and_flush("(pop 1)\n", "(echo \"__BAYLEAF_POP__\")\n")
                        .is_ok()
                    && {
                        let _ = self.read_until("__BAYLEAF_POP__");
                        true
                    };
                Ok((Vec::new(), base_ready))
            }
            Z3Status::Sat => Ok((vec![start], false)),
            Z3Status::Unknown => {
                if let Some(joined) = self.query_reason_unknown() {
                    if joined.contains("incomplete") {
                        return Ok((vec![start], false));
                    }
                    if joined.contains("timeout") || joined.contains("canceled") {
                        return Err(Z3Status::TimedOut);
                    }
                    if joined.contains("rlimit") || joined.contains("resource") {
                        return Err(Z3Status::OutOfResource);
                    }
                }
                Err(Z3Status::Unknown)
            }
            s => Err(s),
        }
    }

    fn write_and_flush(&mut self, body: &str, sentinel: &str) -> std::io::Result<()> {
        self.stdin.write_all(body.as_bytes())?;
        self.stdin.write_all(sentinel.as_bytes())?;
        self.stdin.flush()
    }

    fn read_until(&mut self, marker: &str) -> Vec<String> {
        let mut out = Vec::new();
        let mut line = String::new();
        loop {
            line.clear();
            match self.stdout.read_line(&mut line) {
                Ok(0) | Err(_) => break,
                Ok(_) => {
                    let trimmed = line.trim();
                    if trimmed == marker {
                        break;
                    }
                    if !trimmed.is_empty() {
                        out.push(trimmed.to_owned());
                    }
                }
            }
        }
        out
    }

    fn respawn(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
        if let Ok(fresh) = Self::spawn(&self.path, self.strict_fresh) {
            *self = fresh;
        }
    }
}

impl Drop for Z3Worker {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn split_rem_ms(
    split_start: std::time::Instant,
    split_budget: std::time::Duration,
    per_vc_ms: u64,
) -> u64 {
    u64::try_from(
        split_budget
            .saturating_sub(split_start.elapsed())
            .as_millis(),
    )
    .unwrap_or(per_vc_ms)
    .clamp(500, per_vc_ms)
}

fn parse_check_sat_status(lines: &[String]) -> Z3Status {
    let mut status = Z3Status::Unknown;
    for line in lines {
        match line.trim() {
            "unsat" => status = Z3Status::Unsat,
            "sat" => status = Z3Status::Sat,
            "unknown" => status = Z3Status::Unknown,
            _ => {}
        }
    }
    status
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
    raw_name.starts_with("bb_in_")
        || raw_name.starts_with("step_")
        || raw_name.starts_with("bayleaf_fail_")
        || raw_name.starts_with("Lit")
        || raw_name.starts_with('$')
        || raw_name.starts_with("Seq#")
        || raw_name.starts_with("Set#")
        || raw_name.starts_with("Map#")
        || raw_name.starts_with("MultiSet#")
        || raw_name.starts_with("decr_init_")
        || raw_name.starts_with("old_heap")
        || raw_name.starts_with("call_")
        || raw_name.starts_with("ctor_")
        || raw_name.starts_with("loop_")
        || raw_name.starts_with("heap_lbl")
}

fn format_counterexample(lines: &[String]) -> Option<String> {
    use std::fmt::Write as _;
    let joined = lines.join(" ");
    let mut entries = Vec::new();
    let mut rest = joined.as_str();
    while let Some(pos) = rest.find("(define-fun ") {
        rest = rest.get(pos + "(define-fun ".len()..)?;
        let trimmed = rest.trim_start();
        let (raw_name, after_name) = if let Some(inner) = trimmed.strip_prefix('|')
            && let Some(end_pipe) = inner.find('|')
        {
            (inner.get(..end_pipe)?, inner.get(end_pipe + 1..)?)
        } else {
            let end_tok = trimmed
                .find(|c: char| c.is_whitespace() || c == '(')
                .unwrap_or(trimmed.len());
            (trimmed.get(..end_tok)?, trimmed.get(end_tok..)?)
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

fn extract_define_fun_value(s: &str) -> Option<String> {
    let after_ret = if s.starts_with('(') {
        let mut depth = 0_usize;
        let mut end = 0_usize;
        for (i, ch) in s.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        end = i + 1;
                        break;
                    }
                }
                _ => {}
            }
        }
        s.get(end..)?
    } else {
        let end = s.find(char::is_whitespace).unwrap_or(s.len());
        s.get(end..)?
    };
    let val_start = after_ret.trim_start();
    if val_start.starts_with('(') {
        let mut depth = 0_usize;
        let mut end = 0_usize;
        for (i, ch) in val_start.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        end = i + 1;
                        break;
                    }
                }
                _ => {}
            }
        }
        val_start.get(..end).map(str::to_owned)
    } else {
        let end = val_start
            .find(|c: char| c.is_whitespace() || c == ')')
            .unwrap_or(val_start.len());
        let tok = val_start.get(..end)?;
        (!tok.is_empty()).then(|| tok.to_owned())
    }
}
