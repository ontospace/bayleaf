//! In-process Node.js / Bun N-API v8 addon for Bayleaf.
//!
//! Zero hand-written `unsafe` code; only the `#[napi]` proc-macro emits the
//! required C-ABI shims.

use std::fmt::Write as _;
use std::time::Instant;

use bayleaf_core::{
    Command, DafnyOptions, ExitValue, JsonVal, LogFormatKind, LogFormatSpec, json_string,
    parse_json,
};
use bayleaf_driver::{DAFNY_COMPAT_VERSION, DEEP_NESTING_STACK_BYTES, allow_deep_nesting};
use bayleaf_smt::{
    CancelToken, RawSmtOptions, SolverVerdict, eval_raw_smt2, inproc_z3_version, with_cancel_token,
};
use napi::Task;
use napi::bindgen_prelude::*;
use napi_derive::napi;

const JSON_LOG_PREFIX: &str = "{\"version\":1,\"members\":[";

fn opt_json_str(v: Option<&str>) -> String {
    v.map_or_else(|| "null".to_owned(), json_string)
}

fn duration_ms(elapsed: std::time::Duration) -> f64 {
    elapsed.as_secs_f64() * 1000.0
}

fn parse_raw_smt_options(opts_json: Option<&str>) -> std::result::Result<RawSmtOptions, String> {
    let Some(raw) = opts_json.map(str::trim).filter(|s| !s.is_empty()) else {
        return Ok(RawSmtOptions::default());
    };
    let val = parse_json(raw).map_err(|e| format!("invalid optsJson: {e}"))?;
    Ok(RawSmtOptions {
        timeout_ms: val.get("timeoutMs").and_then(JsonVal::as_u64),
        rlimit: val.get("rlimit").and_then(JsonVal::as_u64),
        seed: val.get("seed").and_then(JsonVal::as_u64),
    })
}

#[derive(Debug, Default)]
#[allow(clippy::struct_excessive_bools)]
struct VerifyRequestOptions {
    timeout_secs: Option<u64>,
    rlimit: Option<u64>,
    seed: Option<u64>,
    unicode_char: Option<bool>,
    filter_symbol: Option<String>,
    arithmetic_solver: Option<u64>,
    extract_counterexample: bool,
    allow_warnings: bool,
    standard_libraries: bool,
    disable_nonlinear_arithmetic: bool,
}

fn parse_verify_options(
    opts_json: Option<&str>,
) -> std::result::Result<VerifyRequestOptions, String> {
    let Some(raw) = opts_json.map(str::trim).filter(|s| !s.is_empty()) else {
        return Ok(VerifyRequestOptions::default());
    };
    let val = parse_json(raw).map_err(|e| format!("invalid optsJson: {e}"))?;
    Ok(VerifyRequestOptions {
        timeout_secs: val.get("timeoutSecs").and_then(JsonVal::as_u64),
        rlimit: val.get("rlimit").and_then(JsonVal::as_u64),
        seed: val.get("seed").and_then(JsonVal::as_u64),
        unicode_char: val.get("unicodeChar").and_then(JsonVal::as_bool),
        arithmetic_solver: val
            .get("arithmeticSolver")
            .map(|v| match v.as_u64() {
                Some(6) => Ok(6),
                _ => Err("arithmeticSolver must be 6".to_owned()),
            })
            .transpose()?,
        filter_symbol: val
            .get("filterSymbol")
            .map(|v| {
                v.as_str()
                    .map(str::to_owned)
                    .ok_or_else(|| "filterSymbol must be a string".to_owned())
            })
            .transpose()?,
        extract_counterexample: val
            .get("extractCounterexample")
            .and_then(JsonVal::as_bool)
            .unwrap_or(false),
        allow_warnings: val
            .get("allowWarnings")
            .and_then(JsonVal::as_bool)
            .unwrap_or(false),
        standard_libraries: val
            .get("standardLibraries")
            .and_then(JsonVal::as_bool)
            .unwrap_or(false),
        disable_nonlinear_arithmetic: val
            .get("disableNonlinearArithmetic")
            .and_then(JsonVal::as_bool)
            .unwrap_or(false),
    })
}

fn build_dafny_opts(req: &VerifyRequestOptions, extract_ce: bool) -> DafnyOptions {
    let mut opts = DafnyOptions {
        command: Command::Verify,
        stdin: true,
        no_cache: true,
        verification_time_limit: req.timeout_secs,
        resource_limit: req.rlimit,
        random_seed: req.seed,
        filter_symbol: req.filter_symbol.iter().cloned().collect(),
        extract_counterexample: extract_ce,
        allow_warnings: req.allow_warnings,
        standard_libraries: req.standard_libraries,
        disable_nonlinear_arithmetic: req.disable_nonlinear_arithmetic,
        show_snippets: false,
        log_format: vec![LogFormatSpec {
            kind: LogFormatKind::Json,
            log_file_name: None,
        }],
        ..DafnyOptions::default()
    };
    if let Some(solver) = req.arithmetic_solver {
        opts.solver_options
            .push(format!("smt.arith.solver={solver}"));
    }
    if let Some(enabled) = req.unicode_char {
        opts.unicode_char = enabled;
        opts.unicode_char_explicit_false = !enabled;
    }
    opts
}

fn run_verify_pass(
    source: String,
    req: &VerifyRequestOptions,
    extract_ce: bool,
    token: Option<CancelToken>,
) -> (ExitValue, String) {
    let opts = build_dafny_opts(req, extract_ce);
    let handle = std::thread::Builder::new()
        .name("bayleaf-napi-verify".to_owned())
        .stack_size(DEEP_NESTING_STACK_BYTES)
        .spawn(move || {
            allow_deep_nesting();
            let verify = || {
                let mut out = Vec::new();
                let exit = bayleaf_driver::run_with_options(&opts, Some(source), &mut out);
                (exit, String::from_utf8_lossy(&out).into_owned())
            };
            // The driver starts on this larger stack, not the libuv thread.
            // Its solver pool inherits the token from the thread that calls it.
            if let Some(token) = token {
                return with_cancel_token(&token, verify);
            }
            verify()
        });
    match handle.map(std::thread::JoinHandle::join) {
        Ok(Ok(res)) => res,
        Ok(Err(_)) => (
            ExitValue::PreprocessingError,
            "Error: verification worker panicked\n".to_owned(),
        ),
        Err(err) => (
            ExitValue::PreprocessingError,
            format!("Error: failed to spawn verification worker: {err}\n"),
        ),
    }
}

fn extract_json_log_line(stdout: &str) -> Option<&str> {
    stdout
        .lines()
        .rev()
        .find(|line| line.starts_with(JSON_LOG_PREFIX))
}

fn extract_members_json(json_line: &str) -> Option<&str> {
    let rest = json_line.strip_prefix("{\"version\":1,\"members\":")?;
    let members = rest.strip_suffix('}')?;
    Some(members)
}

fn summarize_members(json_line: &str) -> (String, usize, Option<String>) {
    let Ok(parsed) = parse_json(json_line) else {
        return ("Inconclusive".to_owned(), 0, None);
    };
    let Some(JsonVal::Array(members)) = parsed.get("members") else {
        return ("Inconclusive".to_owned(), 0, None);
    };
    let mut has_error = false;
    let mut has_timeout = false;
    let mut has_oor = false;
    let mut has_inconclusive = false;
    let mut assertion_count = 0_usize;
    let mut first_ce: Option<String> = None;

    for member in members {
        if let Some(JsonVal::Array(asserts)) = member.get("assertions") {
            assertion_count += asserts.len();
        }
        if first_ce.is_none()
            && let Some(ce) = member.get("counterexample")
            && let Some(raw) = ce.get("raw").and_then(JsonVal::as_str)
            && !raw.is_empty()
        {
            first_ce = Some(raw.to_owned());
        }
        match member.get("outcome").and_then(JsonVal::as_str) {
            Some("Correct") => {}
            Some("Errors") => has_error = true,
            Some("TimedOut") => has_timeout = true,
            Some("OutOfResource") => has_oor = true,
            _ => has_inconclusive = true,
        }
    }

    let status = if has_error {
        "Errors"
    } else if has_timeout {
        "TimedOut"
    } else if has_oor {
        "OutOfResource"
    } else if has_inconclusive {
        "Inconclusive"
    } else {
        "Correct"
    };
    (status.to_owned(), assertion_count, first_ce)
}

fn strip_json_log_from_reason(stdout: &str) -> String {
    let mut lines: Vec<&str> = stdout
        .lines()
        .filter(|line| !line.starts_with(JSON_LOG_PREFIX))
        .collect();
    while lines.last().is_some_and(|l| l.trim().is_empty()) {
        lines.pop();
    }
    lines.join("\n")
}

fn execute_verify_dafny(
    source: &str,
    opts_json: Option<&str>,
    token: Option<&CancelToken>,
) -> String {
    let started = Instant::now();
    let solver_ver = inproc_z3_version();
    let cancelled = || token.is_some_and(CancelToken::is_cancelled);
    let incomplete = || {
        format!(
            "{{\"ok\":false,\"status\":\"Inconclusive\",\"members\":[],\"counterexample\":null,\"reason\":\"cancelled\",\"assertionCount\":0,\"durationMs\":{:.3},\"solverVersion\":{}}}",
            duration_ms(started.elapsed()),
            json_string(&solver_ver),
        )
    };
    if cancelled() {
        return incomplete();
    }
    let req = match parse_verify_options(opts_json) {
        Ok(r) => r,
        Err(msg) => {
            return format!(
                "{{\"ok\":false,\"status\":\"Error\",\"members\":[],\"counterexample\":null,\"reason\":{},\"assertionCount\":0,\"durationMs\":{:.3},\"solverVersion\":{}}}",
                json_string(&msg),
                duration_ms(started.elapsed()),
                json_string(&solver_ver),
            );
        }
    };

    let (mut exit, mut stdout) = run_verify_pass(source.to_owned(), &req, false, token.cloned());
    if cancelled() {
        return incomplete();
    }
    let mut json_line = extract_json_log_line(&stdout).map(str::to_owned);
    let mut status_summary = json_line.as_deref().map(summarize_members);

    if req.extract_counterexample
        && matches!(status_summary.as_ref(), Some((st, _, _)) if st == "Errors")
    {
        let (ce_exit, ce_stdout) = run_verify_pass(source.to_owned(), &req, true, token.cloned());
        if cancelled() {
            return incomplete();
        }
        exit = ce_exit;
        stdout = ce_stdout;
        json_line = extract_json_log_line(&stdout).map(str::to_owned);
        status_summary = json_line.as_deref().map(summarize_members);
    }

    let elapsed = duration_ms(started.elapsed());
    let (status, assertion_count, counterexample, members_json, reason) =
        if let (Some(line), Some((st, count, ce))) = (json_line.as_deref(), status_summary) {
            let members = extract_members_json(line).unwrap_or("[]").to_owned();
            let r = if st == "Correct" {
                None
            } else {
                let text = strip_json_log_from_reason(&stdout);
                (!text.is_empty()).then_some(text)
            };
            (st, count, ce, members, r)
        } else if exit == ExitValue::Success {
            ("Correct".to_owned(), 0, None, "[]".to_owned(), None)
        } else {
            let text = strip_json_log_from_reason(&stdout);
            let reason = if text.is_empty() { None } else { Some(text) };
            ("Error".to_owned(), 0, None, "[]".to_owned(), reason)
        };

    let ok = exit == ExitValue::Success && status == "Correct";
    let mut out = String::with_capacity(members_json.len() + 192);
    let _ = write!(
        out,
        "{{\"ok\":{ok},\"status\":{},\"members\":{members_json},\"counterexample\":{},\"reason\":{},\"assertionCount\":{assertion_count},\"durationMs\":{elapsed:.3},\"solverVersion\":{}}}",
        json_string(&status),
        opt_json_str(counterexample.as_deref()),
        opt_json_str(reason.as_deref()),
        json_string(&solver_ver),
    );
    out
}

fn execute_solve_smt2(smt2: &str, opts_json: Option<&str>) -> String {
    let started = Instant::now();
    let solver_ver = inproc_z3_version();
    let opts = match parse_raw_smt_options(opts_json) {
        Ok(o) => o,
        Err(msg) => {
            return format!(
                "{{\"status\":\"error\",\"model\":null,\"reason\":{},\"durationMs\":{:.3},\"solverVersion\":{}}}",
                json_string(&msg),
                duration_ms(started.elapsed()),
                json_string(&solver_ver),
            );
        }
    };

    match eval_raw_smt2(smt2, &opts) {
        Ok(res) => {
            let status = match res.verdict {
                SolverVerdict::Sat => "sat",
                SolverVerdict::Unsat => "unsat",
                SolverVerdict::Unknown => "unknown",
            };
            format!(
                "{{\"status\":{},\"model\":{},\"reason\":{},\"durationMs\":{:.3},\"solverVersion\":{}}}",
                json_string(status),
                opt_json_str(res.model.as_deref()),
                opt_json_str(res.reason_unknown.as_deref()),
                duration_ms(started.elapsed()),
                json_string(&solver_ver),
            )
        }
        Err(msg) => format!(
            "{{\"status\":\"error\",\"model\":null,\"reason\":{},\"durationMs\":{:.3},\"solverVersion\":{}}}",
            json_string(&msg),
            duration_ms(started.elapsed()),
            json_string(&solver_ver),
        ),
    }
}

pub struct VerifyDafnyTask {
    source: String,
    opts_json: Option<String>,
    token: Option<CancelToken>,
}

impl Task for VerifyDafnyTask {
    type Output = String;
    type JsValue = String;

    fn compute(&mut self) -> Result<Self::Output> {
        Ok(execute_verify_dafny(
            &self.source,
            self.opts_json.as_deref(),
            self.token.as_ref(),
        ))
    }

    fn resolve(&mut self, _env: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(output)
    }
}

pub struct SolveSmt2Task {
    smt2: String,
    opts_json: Option<String>,
    token: Option<CancelToken>,
}

impl Task for SolveSmt2Task {
    type Output = String;
    type JsValue = String;

    fn compute(&mut self) -> Result<Self::Output> {
        let solve = || execute_solve_smt2(&self.smt2, self.opts_json.as_deref());
        Ok(self
            .token
            .as_ref()
            .map_or_else(solve, |token| with_cancel_token(token, solve)))
    }

    fn resolve(&mut self, _env: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(output)
    }
}

/// Verify Dafny source code in-memory on the libuv worker pool and return a JSON result string.
#[napi]
#[must_use]
pub fn verify_dafny(source: String, opts_json: Option<String>) -> AsyncTask<VerifyDafnyTask> {
    AsyncTask::new(VerifyDafnyTask {
        source,
        opts_json,
        token: None,
    })
}

/// Solve a raw SMT-LIB2 query in-process using bundled Z3 and return a JSON result string.
#[napi]
#[must_use]
pub fn solve_smt2(smt2: String, opts_json: Option<String>) -> AsyncTask<SolveSmt2Task> {
    AsyncTask::new(SolveSmt2Task {
        smt2,
        opts_json,
        token: None,
    })
}

/// A JS-owned cancellation handle. Each queued task holds its own reference to
/// the token, so collecting the JS object cannot invalidate a running solve.
#[napi]
#[derive(Default)]
pub struct SolveCancellation {
    token: CancelToken,
}

#[napi]
impl SolveCancellation {
    #[napi(constructor)]
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    #[napi]
    pub fn cancel(&self) {
        self.token.cancel();
    }

    #[napi]
    #[must_use]
    pub fn verify_dafny(
        &self,
        source: String,
        opts_json: Option<String>,
    ) -> AsyncTask<VerifyDafnyTask> {
        AsyncTask::new(VerifyDafnyTask {
            source,
            opts_json,
            token: Some(self.token.clone()),
        })
    }

    #[napi]
    #[must_use]
    pub fn solve_smt2(&self, smt2: String, opts_json: Option<String>) -> AsyncTask<SolveSmt2Task> {
        AsyncTask::new(SolveSmt2Task {
            smt2,
            opts_json,
            token: Some(self.token.clone()),
        })
    }
}

fn execute_program_facts(
    source: String,
    filename: String,
    opts_json: Option<&str>,
) -> std::result::Result<String, String> {
    let unicode_char = parse_verify_options(opts_json)?
        .unicode_char
        .unwrap_or_else(|| DafnyOptions::default().unicode_char);
    std::thread::Builder::new()
        .name("bayleaf-napi-facts".to_owned())
        .stack_size(DEEP_NESTING_STACK_BYTES)
        .spawn(move || {
            allow_deep_nesting();
            bayleaf_syntax::program_facts(&source, &filename, unicode_char)
        })
        .map_err(|err| format!("failed to spawn parser thread: {err}"))?
        .join()
        .map_err(|_| "parser thread panicked".to_owned())
}

/// Parse Dafny source code in-memory and return its members, specifications, proof statements
/// and attributes as a JSON string.
///
/// # Errors
///
/// Returns an error if `opts_json` is not valid, or if the parser stops.
#[napi]
#[allow(clippy::needless_pass_by_value)] // napi requires owned String arguments across the JS boundary
pub fn program_facts(
    source: String,
    filename: String,
    opts_json: Option<String>,
) -> Result<String> {
    execute_program_facts(source, filename, opts_json.as_deref()).map_err(Error::from_reason)
}

/// List lexer ranges in JavaScript UTF-16 coordinates, including comments.
#[napi]
#[must_use]
#[allow(clippy::needless_pass_by_value)] // N-API hands us an owned UTF-8 string.
pub fn source_ranges(source: String) -> String {
    bayleaf_syntax::source_ranges(&source)
}

/// Return the bundled Z3 version string.
#[napi]
#[must_use]
pub fn z3_version() -> String {
    inproc_z3_version()
}

/// Return the Bayleaf package version together with its Dafny compatibility target.
#[napi]
#[must_use]
pub fn bayleaf_version() -> String {
    format!(
        "{} (dafny {DAFNY_COMPAT_VERSION})",
        env!("CARGO_PKG_VERSION")
    )
}
