use std::sync::Once;
use std::time::{Duration, Instant};

use z3::ast::Bool;
use z3::{Config, Params, SatResult, Solver, StatisticsValue};

use crate::z3::{Z3EvalOutput, Z3Status, format_counterexample};

static INIT_Z3_DEFAULTS: Once = Once::new();

fn ensure_global_defaults() {
    INIT_Z3_DEFAULTS.call_once(|| {
        for (k, v) in [
            ("auto_config", "false"),
            ("type_check", "true"),
            ("smt.qi.eager_threshold", "44"),
            ("smt.delay_units", "true"),
            ("model_evaluator.completion", "true"),
            ("model.completion", "true"),
            ("model.compact", "false"),
            ("smt.case_split", "3"),
            ("smt.mbqi", "false"),
            ("model.v2", "true"),
            ("pp.bv_literals", "false"),
            ("smt.arith.solver", "2"),
        ] {
            z3::set_global_param(k, v);
        }
    });
}

/// Return the bundled Z3 version string.
#[must_use]
pub fn inproc_z3_version() -> String {
    z3::full_version().to_owned()
}

/// Run a closure on a fresh thread-local Z3 context configured for Dafny verification.
pub fn with_dafny_z3_context<R: Send + Sync>(f: impl FnOnce() -> R + Send + Sync) -> R {
    ensure_global_defaults();
    let mut cfg = Config::new();
    cfg.set_model_generation(true);
    cfg.set_bool_param_value("auto_config", false);
    z3::with_z3_config(&cfg, f)
}

#[derive(Debug, Default)]
struct ParsedSmt2 {
    options: Vec<(String, String)>,
    body: String,
    timeout_ms: u64,
    rlimit: u64,
}

fn split_smt2_for_inproc(smt2: &str) -> ParsedSmt2 {
    let mut options = Vec::new();
    let mut body = String::with_capacity(smt2.len());
    let mut timeout_ms = 0_u64;
    let mut rlimit = 0_u64;

    for line in smt2.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("(set-option :")
            && let Some(inner) = rest.strip_suffix(')')
        {
            let mut parts = inner.split_whitespace();
            if let Some(key) = parts.next() {
                let val = parts.collect::<Vec<_>>().join(" ");
                if key == "timeout"
                    && let Ok(ms) = val.parse::<u64>()
                {
                    timeout_ms = ms;
                } else if key == "rlimit"
                    && let Ok(rl) = val.parse::<u64>()
                {
                    rlimit = rl;
                }
                if !matches!(
                    key,
                    "print-success" | "produce-models" | "type_check" | "model.v2"
                ) {
                    options.push((key.to_owned(), val));
                }
            }
            continue;
        }
        if trimmed == "(check-sat)" {
            continue;
        }
        body.push_str(line);
        body.push('\n');
    }

    ParsedSmt2 {
        options,
        body,
        timeout_ms,
        rlimit,
    }
}

fn build_solver_params(solver: &Solver, options: &[(String, String)]) -> Params {
    let mut params = Params::new();
    params.set_u32("solver2_unknown", 0);
    let valid_descrs = solver.get_param_descrs().ok();
    for (key, val) in options {
        let key_norm = key.replace('-', "_");
        let candidate = if let Some(ref descrs) = valid_descrs {
            let descrs_s = descrs.to_string();
            if descrs_s.contains(key.as_str()) {
                key.as_str()
            } else if descrs_s.contains(key_norm.as_str()) {
                key_norm.as_str()
            } else {
                continue;
            }
        } else {
            key_norm.as_str()
        };
        if val == "true" {
            params.set_bool(candidate, true);
        } else if val == "false" {
            params.set_bool(candidate, false);
        } else if let Ok(n) = val.parse::<u32>() {
            params.set_u32(candidate, n);
        } else if let Ok(f) = val.parse::<f64>() {
            params.set_f64(candidate, f);
        } else if !val.is_empty() {
            params.set_symbol(candidate, val.as_str());
        }
    }
    params
}

fn read_rlimit_count(solver: &Solver) -> u64 {
    let stats = solver.get_statistics();
    match stats.value("rlimit count") {
        Some(StatisticsValue::UInt(v)) => u64::from(v),
        Some(StatisticsValue::Double(d)) if d.is_finite() && d >= 0.0 => {
            #[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
            {
                d as u64
            }
        }
        _ => 0,
    }
}

fn eval_model_failing_flags(solver: &Solver, flag_names: &[String]) -> Vec<usize> {
    let Some(model) = solver.get_model() else {
        return Vec::new();
    };
    let mut failing = Vec::new();
    for (idx, flag) in flag_names.iter().enumerate() {
        let b = Bool::new_const(flag.as_str());
        if model
            .eval(&b, true)
            .and_then(|v| v.as_bool())
            .unwrap_or(false)
        {
            failing.push(idx);
        }
    }
    failing
}

fn extract_model_counterexample(solver: &Solver) -> Option<String> {
    let model = solver.get_model()?;
    let lines: Vec<String> = model.to_string().lines().map(str::to_owned).collect();
    format_counterexample(&lines)
}

fn map_unknown_reason(solver: &Solver, flag_count: usize, rlimit: u64) -> (Z3Status, bool) {
    let reason = solver.get_reason_unknown().unwrap_or_default();
    if reason.contains("rlimit")
        || reason.contains("resource")
        || (rlimit > 0 && reason.contains("canceled"))
    {
        (Z3Status::OutOfResource, false)
    } else if reason.contains("timeout") || reason.contains("canceled") {
        (Z3Status::TimedOut, false)
    } else if reason.contains("incomplete") && flag_count <= 1 {
        (Z3Status::Sat, true)
    } else {
        (Z3Status::Unknown, false)
    }
}

fn strip_trailing_goal_assert(body: &str) -> Option<&str> {
    body.trim_end()
        .rsplit_once("\n(assert ")
        .map(|(base, _)| base)
}

fn make_timeout_params(timeout_ms: u64) -> Params {
    let mut params = Params::new();
    params.set_u32("timeout", u32::try_from(timeout_ms).unwrap_or(u32::MAX));
    params
}

fn make_flag_or_expr(flag_names: &[String]) -> Bool {
    let refs: Vec<Bool> = flag_names
        .iter()
        .map(|f| Bool::new_const(f.as_str()))
        .collect();
    let borrowed: Vec<&Bool> = refs.iter().collect();
    if borrowed.len() == 1 {
        borrowed[0].clone()
    } else {
        Bool::or(&borrowed)
    }
}

#[derive(Clone, Copy)]
struct SplitBudget {
    start: Instant,
    limit: Duration,
    per_vc_ms: u64,
}

impl SplitBudget {
    fn rem_ms(self) -> u64 {
        let max_ms = self.per_vc_ms.max(500);
        u64::try_from(self.limit.saturating_sub(self.start.elapsed()).as_millis())
            .unwrap_or(max_ms)
            .clamp(500, max_ms)
    }
}

struct SplitEvalOutcome {
    result: Result<Vec<usize>, (Z3Status, Vec<usize>)>,
    rlimit: u64,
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

/// Persistent in-process Z3 worker backed by the vendored `z3` crate.
pub struct InProcZ3Worker {
    solver: Solver,
}

fn make_smt_solver() -> Solver {
    Solver::new()
}

impl InProcZ3Worker {
    /// Create a new in-process Z3 solver on the current thread's Z3 context.
    #[must_use]
    pub fn new() -> Self {
        Self {
            solver: make_smt_solver(),
        }
    }

    /// Evaluate a single verification condition in-process.
    pub fn eval_vc(
        &mut self,
        smt2: &str,
        flag_names: &[String],
        extract_counterexample: bool,
    ) -> Z3EvalOutput {
        let parsed = split_smt2_for_inproc(smt2);
        self.solver = make_smt_solver();
        let params = build_solver_params(&self.solver, &parsed.options);
        if let Err(err) = self.solver.set_params(&params) {
            return Z3EvalOutput {
                status: Z3Status::Unknown,
                failing_flags: Vec::new(),
                resource_count: 0,
                error_detail: Some(format!("z3 param error: {err}")),
                counterexample: None,
            };
        }
        if let Err(err) = self.solver.load_smtlib2(parsed.body.as_bytes()) {
            return Z3EvalOutput {
                status: Z3Status::Unknown,
                failing_flags: Vec::new(),
                resource_count: 0,
                error_detail: Some(format!("(error \"{err}\")")),
                counterexample: None,
            };
        }

        let status = match self.solver.check() {
            SatResult::Unsat => Z3Status::Unsat,
            SatResult::Sat => Z3Status::Sat,
            SatResult::Unknown => Z3Status::Unknown,
        };
        let mut error_detail = None;
        let mut used_split = false;
        let (mut status, mut incomplete_single) = if status == Z3Status::Unknown {
            map_unknown_reason(&self.solver, flag_names.len(), parsed.rlimit)
        } else {
            (status, false)
        };
        if (status == Z3Status::Unknown || incomplete_single)
            && let Some((inc_status, inc_single)) =
                self.retry_whole_vc_incremental(&parsed, flag_names.len())
        {
            status = inc_status;
            incomplete_single = inc_single;
        }

        let mut failing_flags = Vec::new();
        let mut split_rlimit = 0_u64;
        if status == Z3Status::Sat && !flag_names.is_empty() {
            failing_flags = if incomplete_single {
                vec![0]
            } else {
                eval_model_failing_flags(&self.solver, flag_names)
            };
        } else if matches!(
            status,
            Z3Status::Unknown | Z3Status::TimedOut | Z3Status::OutOfResource
        ) && flag_names.len() > 1
            && let Some(base_body) = strip_trailing_goal_assert(&parsed.body)
        {
            used_split = true;
            let split_out =
                self.eval_split_flags(base_body, &parsed.options, parsed.timeout_ms, flag_names);
            split_rlimit = split_out.rlimit;
            match split_out.result {
                Ok(found) if found.is_empty() => status = Z3Status::Unsat,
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
            self.extract_vc_counterexample(
                &parsed,
                flag_names,
                incomplete_single,
                used_split,
                &failing_flags,
            )
        } else {
            None
        };

        let resource_count = if used_split {
            split_rlimit
        } else {
            read_rlimit_count(&self.solver)
        };

        self.solver.reset();
        Z3EvalOutput {
            status,
            failing_flags,
            resource_count,
            error_detail,
            counterexample,
        }
    }

    fn extract_vc_counterexample(
        &mut self,
        parsed: &ParsedSmt2,
        flag_names: &[String],
        incomplete_single: bool,
        used_split: bool,
        failing_flags: &[usize],
    ) -> Option<String> {
        if incomplete_single {
            if self.load_base(&parsed.body, &parsed.options) {
                self.solver.push();
                let _ = self.solver.check();
            }
        } else if used_split
            && let Some(&fidx) = failing_flags.first()
            && let Some(flag_name) = flag_names.get(fidx)
            && let Some(base_body) = strip_trailing_goal_assert(&parsed.body)
            && self.load_base(base_body, &parsed.options)
        {
            self.solver.push();
            self.solver.assert(Bool::new_const(flag_name.as_str()));
            let _ = self.solver.check();
        }
        extract_model_counterexample(&self.solver)
    }

    fn load_base(&mut self, base_body: &str, options: &[(String, String)]) -> bool {
        self.solver = make_smt_solver();
        let params = build_solver_params(&self.solver, options);
        if self.solver.set_params(&params).is_err() {
            return false;
        }
        self.solver.push();
        self.solver.load_smtlib2(base_body.as_bytes()).is_ok()
    }

    fn retry_whole_vc_incremental(
        &mut self,
        parsed: &ParsedSmt2,
        flag_count: usize,
    ) -> Option<(Z3Status, bool)> {
        self.solver = make_smt_solver();
        let params = build_solver_params(&self.solver, &parsed.options);
        if self.solver.set_params(&params).is_err() {
            return None;
        }
        self.solver.push();
        if self.solver.load_smtlib2(parsed.body.as_bytes()).is_err() {
            return None;
        }
        Some(match self.solver.check() {
            SatResult::Unsat => (Z3Status::Unsat, false),
            SatResult::Sat => (Z3Status::Sat, false),
            SatResult::Unknown => map_unknown_reason(&self.solver, flag_count, parsed.rlimit),
        })
    }

    fn eval_split_flags(
        &mut self,
        base_body: &str,
        options: &[(String, String)],
        timeout_ms: u64,
        flag_names: &[String],
    ) -> SplitEvalOutcome {
        let mut rlimit = read_rlimit_count(&self.solver);
        let mut base_loaded = self.load_base(base_body, options);
        if !base_loaded {
            return SplitEvalOutcome {
                result: Err((Z3Status::Unknown, Vec::new())),
                rlimit,
            };
        }
        let per_vc_ms = if timeout_ms > 0 { timeout_ms } else { 5000 };
        let split_budget_ms = if flag_names.len() > 64 {
            per_vc_ms.saturating_mul(3).clamp(15_000, 30_000)
        } else {
            per_vc_ms.saturating_mul(2).clamp(10_000, 30_000)
        };
        let budget = SplitBudget {
            start: Instant::now(),
            limit: Duration::from_millis(split_budget_ms),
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
            let mut sub = self.eval_flag_range(
                base_body,
                options,
                flag_names,
                start,
                end,
                &mut base_loaded,
                budget,
            );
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
        rlimit = rlimit.saturating_add(read_rlimit_count(&self.solver));
        let result = match first_err {
            Some(err_status) => Err((err_status, failing)),
            None => Ok(failing),
        };
        SplitEvalOutcome { result, rlimit }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_flag_range(
        &mut self,
        base_body: &str,
        options: &[(String, String)],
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
            *base_loaded = self.load_base(base_body, options);
            if !*base_loaded {
                return RangeEvalOutcome::err(Z3Status::Unknown);
            }
        }
        let slice = flag_names.get(start..end).unwrap_or(&[]);
        if slice.is_empty() {
            return RangeEvalOutcome::ok(Vec::new());
        }
        let rem_ms = budget.rem_ms();
        let large_vc = flag_names.len() > 64;
        let q_ms = if slice.len() > 1 {
            rem_ms.min(if large_vc { 350 } else { 1000 })
        } else {
            rem_ms.min(if large_vc { 400 } else { 1500 })
        };
        let params = make_timeout_params(q_ms);
        let _ = self.solver.set_params(&params);
        self.solver.push();
        self.solver.assert(make_flag_or_expr(slice));
        let sub_status = match self.solver.check() {
            SatResult::Unsat => Z3Status::Unsat,
            SatResult::Sat => Z3Status::Sat,
            SatResult::Unknown => map_unknown_reason(&self.solver, slice.len(), 0).0,
        };
        if self.solver.pop(1).is_err() {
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
                    let mut sub = self.eval_flag_range(
                        base_body,
                        options,
                        flag_names,
                        lo,
                        hi,
                        base_loaded,
                        budget,
                    );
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
                self.eval_single_flag_fresh(base_body, options, slice, start, other, budget)
            }
        }
    }

    fn eval_single_flag_fresh(
        &mut self,
        base_body: &str,
        options: &[(String, String)],
        slice: &[String],
        flag_idx: usize,
        warm_status: Z3Status,
        budget: SplitBudget,
    ) -> RangeEvalOutcome {
        if budget.start.elapsed() >= budget.limit {
            return RangeEvalOutcome::err(Z3Status::TimedOut);
        }
        if !self.load_base(base_body, options) {
            return RangeEvalOutcome::err(warm_status);
        }
        let fresh_ms = budget.rem_ms();
        let _ = self.solver.set_params(&make_timeout_params(fresh_ms));
        self.solver.assert(make_flag_or_expr(slice));
        match self.solver.check() {
            SatResult::Unsat => RangeEvalOutcome::ok(Vec::new()),
            SatResult::Sat => RangeEvalOutcome::ok(vec![flag_idx]),
            SatResult::Unknown => {
                let reason = self.solver.get_reason_unknown().unwrap_or_default();
                if reason.contains("incomplete") {
                    RangeEvalOutcome::ok(vec![flag_idx])
                } else if reason.contains("timeout") || reason.contains("canceled") {
                    RangeEvalOutcome::err(Z3Status::TimedOut)
                } else if reason.contains("rlimit") || reason.contains("resource") {
                    RangeEvalOutcome::err(Z3Status::OutOfResource)
                } else {
                    RangeEvalOutcome::err(Z3Status::Unknown)
                }
            }
        }
    }
}

impl Default for InProcZ3Worker {
    fn default() -> Self {
        Self::new()
    }
}
