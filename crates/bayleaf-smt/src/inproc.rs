use std::borrow::Cow;
use std::collections::HashSet;
use std::ops::Range;
use std::sync::{Once, OnceLock};
use std::time::Instant;

use bayleaf_vc::VerificationCondition;
use z3::ast::Bool;
use z3::{Config, Params, SatResult, Solver, StatisticsValue};

use crate::cancel::{current_token, interruptible, is_cancelled, with_inherited_token};
use crate::checks::Checks;
use crate::strategy::{
    self, Answer, Backend, Outcome, Query, QueryLimits, UserLimits, WHOLE_RLIMIT,
};
use crate::z3::{Z3EvalOutput, Z3Status, format_counterexample};

const GLOBAL_Z3_DEFAULTS: [(&str, &str); 12] = [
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
];

static INIT_Z3_DEFAULTS: Once = Once::new();
static VALID_SOLVER_PARAMS: OnceLock<HashSet<String>> = OnceLock::new();

fn ensure_global_defaults() {
    INIT_Z3_DEFAULTS.call_once(|| {
        for (k, v) in GLOBAL_Z3_DEFAULTS {
            z3::set_global_param(k, v);
        }
    });
}

fn is_global_default(key: &str, val: &str) -> bool {
    GLOBAL_Z3_DEFAULTS
        .iter()
        .any(|&(k, v)| k == key && v == val)
}

fn parse_param_names(descrs_text: &str) -> HashSet<String> {
    let trimmed = descrs_text.trim();
    let inner = trimmed
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .unwrap_or(trimmed);
    inner
        .split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
        .collect()
}

/// The names of the solver parameters.
///
/// The lookup has its own context. It makes Z3 build a solver, and a context that already built
/// one searches differently: some proofs that take 10 ms in a new context then never end.
fn valid_solver_params() -> &'static HashSet<String> {
    VALID_SOLVER_PARAMS.get_or_init(|| {
        with_z3_context_models(false, || {
            Solver::new()
                .get_param_descrs()
                .map_or_default(|d| parse_param_names(&d.to_string()))
        })
    })
}

/// Return the bundled Z3 version string.
#[must_use]
pub fn inproc_z3_version() -> String {
    z3::full_version().to_owned()
}

/// Run a closure on a fresh thread-local Z3 context configured for Dafny verification.
pub fn with_dafny_z3_context<R: Send + Sync>(f: impl FnOnce() -> R + Send + Sync) -> R {
    with_z3_context_models(true, f)
}

/// Run a closure on a fresh Z3 context that never builds models.
///
/// Disjunctive batch checks only distinguish `unsat` from everything else, and
/// any other answer falls back to per-VC solving with models enabled.
pub fn with_batch_z3_context<R: Send + Sync>(f: impl FnOnce() -> R + Send + Sync) -> R {
    with_z3_context_models(false, f)
}

fn with_z3_context_models<R: Send + Sync>(models: bool, f: impl FnOnce() -> R + Send + Sync) -> R {
    ensure_global_defaults();
    let mut cfg = Config::new();
    cfg.set_model_generation(models);
    cfg.set_bool_param_value("auto_config", false);
    let token = current_token();
    z3::with_z3_config(&cfg, move || {
        with_inherited_token(token.as_ref(), || interruptible(f))
    })
}

#[derive(Debug)]
pub(super) struct ParsedSmt2<'a> {
    pub(super) options: Vec<(&'a str, &'a str)>,
    /// A script can select the same arithmetic solver as the global context.
    /// In that case no extra Z3 parameter is needed, but the choice still binds.
    arithmetic_solver_set: bool,
    pub(super) body: Cow<'a, str>,
    assumptions: Vec<&'a str>,
    pub(super) timeout_ms: u64,
    pub(super) rlimit: u64,
}

fn parse_option_line(trimmed: &str) -> Option<(&str, &str)> {
    let inner = trimmed.strip_prefix("(set-option :")?.strip_suffix(')')?;
    let mut parts = inner.split_whitespace();
    let key = parts.next()?;
    let val = inner
        .strip_prefix(key)
        .map_or("", str::trim_start)
        .trim_end();
    Some((key, val))
}

fn record_option<'a>(
    key: &'a str,
    val: &'a str,
    options: &mut Vec<(&'a str, &'a str)>,
    timeout_ms: &mut u64,
    rlimit: &mut u64,
    saw_arith_solver: &mut bool,
) {
    if key == "timeout" {
        if let Ok(ms) = val.parse::<u64>() {
            *timeout_ms = ms;
        }
        return;
    }
    if key == "rlimit" {
        if let Ok(rl) = val.parse::<u64>() {
            *rlimit = rl;
        }
        return;
    }
    // A later setting of 2 can override a previous choice even though
    // its value equals the global default.
    let repeated_arith = key == "smt.arith.solver" && std::mem::replace(saw_arith_solver, true);
    if !matches!(
        key,
        "print-success" | "produce-models" | "produce-unsat-cores" | "type_check" | "model.v2"
    ) && (repeated_arith || !is_global_default(key, val))
    {
        options.push((key, val));
    }
}

pub(super) fn split_smt2_for_inproc(smt2: &str) -> ParsedSmt2<'_> {
    let mut options = Vec::new();
    let mut timeout_ms = 0_u64;
    let mut rlimit = 0_u64;
    let mut saw_arith_solver = false;

    // Fast path: consume leading set-option/set-info/blank lines and borrow the body zero-copy.
    let mut body_start = 0_usize;
    for chunk in smt2.split_inclusive('\n') {
        let trimmed = chunk.trim();
        if trimmed.is_empty() || trimmed.starts_with("(set-info ") {
            body_start += chunk.len();
            continue;
        }
        if let Some((key, val)) = parse_option_line(trimmed) {
            record_option(
                key,
                val,
                &mut options,
                &mut timeout_ms,
                &mut rlimit,
                &mut saw_arith_solver,
            );
            body_start += chunk.len();
            continue;
        }
        break;
    }
    let tail = smt2.get(body_start..).unwrap_or("");
    let trimmed_tail = tail.trim_end();
    let borrowed_body = trimmed_tail.strip_suffix("(check-sat)").unwrap_or(tail);
    if !borrowed_body.contains("(set-option :")
        && !borrowed_body.contains("(check-sat)")
        && !borrowed_body.contains(":named ")
    {
        return ParsedSmt2 {
            options,
            arithmetic_solver_set: saw_arith_solver,
            body: Cow::Borrowed(borrowed_body),
            assumptions: Vec::new(),
            timeout_ms,
            rlimit,
        };
    }

    // Fallback when set-option, check-sat, or named unsat-core assumption directives appear.
    options.clear();
    timeout_ms = 0;
    rlimit = 0;
    saw_arith_solver = false;
    let mut body = String::with_capacity(smt2.len());
    let mut assumptions = Vec::new();
    for line in smt2.lines() {
        let trimmed = line.trim();
        if let Some((key, val)) = parse_option_line(trimmed) {
            record_option(
                key,
                val,
                &mut options,
                &mut timeout_ms,
                &mut rlimit,
                &mut saw_arith_solver,
            );
            continue;
        }
        if trimmed == "(check-sat)" {
            continue;
        }
        if let Some(id) = parse_named_assumption_line(trimmed) {
            assumptions.push(id);
            continue;
        }
        body.push_str(line);
        body.push('\n');
    }

    ParsedSmt2 {
        options,
        arithmetic_solver_set: saw_arith_solver,
        body: Cow::Owned(body),
        assumptions,
        timeout_ms,
        rlimit,
    }
}

fn parse_named_assumption_line(trimmed: &str) -> Option<&str> {
    let rest = trimmed.strip_prefix("(assert (! ")?;
    let (id, tail) = rest.split_once(" :named ")?;
    let named = tail.strip_suffix("))")?;
    let stripped = named.strip_prefix("__uc_").unwrap_or(named);
    (id == stripped && !id.is_empty()).then_some(id)
}

/// Set both limits each time, because a solver keeps the parameters of its previous check.
pub(super) fn set_limits(params: &mut Params, limits: QueryLimits) {
    params.set_u32("timeout", limits.timeout_ms.unwrap_or(u32::MAX));
    params.set_u32("rlimit", limits.rlimit);
}

pub(super) fn build_solver_params(options: &[(&str, &str)]) -> Params {
    let mut params = Params::new();
    params.set_u32("solver2_unknown", 0);
    if options.is_empty() {
        return params;
    }
    let valid = valid_solver_params();
    for &(key, val) in options {
        let candidate = if valid.is_empty() || valid.contains(key) {
            Cow::Borrowed(key)
        } else if let Some(stripped) = key.strip_prefix("smt.")
            && valid.contains(stripped)
        {
            Cow::Borrowed(stripped)
        } else {
            let key_norm = key.replace('-', "_");
            if valid.contains(key_norm.as_str()) {
                Cow::Owned(key_norm)
            } else if let Some(stripped) = key_norm.strip_prefix("smt.")
                && valid.contains(stripped)
            {
                Cow::Owned(stripped.to_owned())
            } else {
                continue;
            }
        };
        let is_double_param = matches!(
            candidate.as_ref(),
            "qi.eager_threshold"
                | "qi.lazy_threshold"
                | "restart_factor"
                | "arith.branch_cut_ratio"
                | "dack.factor"
                | "dack.gc_inv_decay"
        );
        if let Ok(flag) = val.parse::<bool>() {
            params.set_bool(candidate.as_ref(), flag);
        } else if is_double_param && let Ok(f) = val.parse::<f64>() {
            params.set_f64(candidate.as_ref(), f);
        } else if let Ok(n) = val.parse::<u32>() {
            params.set_u32(candidate.as_ref(), n);
        } else if let Ok(f) = val.parse::<f64>() {
            params.set_f64(candidate.as_ref(), f);
        } else if !val.is_empty() {
            params.set_symbol(candidate.as_ref(), val);
        }
    }
    params
}

/// Run `solver.check()`, or return `Unknown` at once when the current solve was cancelled.
///
/// One evaluation runs several checks, and an interrupt only reaches the one in progress.
fn checked(solver: &Solver) -> SatResult {
    if is_cancelled() {
        SatResult::Unknown
    } else {
        solver.check()
    }
}

fn check_status(solver: &Solver) -> Z3Status {
    match checked(solver) {
        SatResult::Unsat => Z3Status::Unsat,
        SatResult::Sat => Z3Status::Sat,
        SatResult::Unknown => Z3Status::Unknown,
    }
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
    flag_names
        .iter()
        .enumerate()
        .filter(|(_, flag)| {
            model
                .eval(&Bool::new_const(flag.as_str()), true)
                .and_then(|v| v.as_bool())
                .unwrap_or(false)
        })
        .map(|(idx, _)| idx)
        .collect()
}

fn extract_model_counterexample(solver: &Solver) -> Option<String> {
    let model = solver.get_model()?;
    let lines: Vec<String> = model.to_string().lines().map(str::to_owned).collect();
    format_counterexample(&lines)
}

/// Run one check and return its answer and the resources that it used.
pub(super) fn check_counted(solver: &Solver) -> (Answer, u64) {
    let before = read_rlimit_count(solver);
    let answer = match checked(solver) {
        SatResult::Unsat => Answer::Unsat,
        SatResult::Sat => Answer::Sat,
        SatResult::Unknown => {
            Answer::from_unknown_reason(&solver.get_reason_unknown().unwrap_or_default())
        }
    };
    (answer, read_rlimit_count(solver).saturating_sub(before))
}

/// One solver that holds a condition without its goal, to ask about some of the checks at a time.
pub(crate) struct ProbeSession<'a> {
    solver: Solver,
    parsed: ParsedSmt2<'a>,
    flags: &'a [String],
}

impl<'a> ProbeSession<'a> {
    pub(crate) fn new(vc: &'a VerificationCondition) -> Option<Self> {
        let mut probes = Self {
            solver: Solver::new(),
            parsed: split_smt2_for_inproc(&vc.smt2),
            flags: &vc.flag_names,
        };
        probes.load().then_some(probes)
    }

    fn load(&mut self) -> bool {
        let Some(base) = strip_trailing_goal_assert(&self.parsed.body) else {
            return false;
        };
        let mut params = build_solver_params(&self.parsed.options);
        let limits = QueryLimits {
            rlimit: u32::try_from(self.parsed.rlimit).unwrap_or(u32::MAX),
            timeout_ms: u32::try_from(self.parsed.timeout_ms)
                .ok()
                .filter(|&ms| ms > 0),
        };
        set_limits(&mut params, limits);
        self.solver = Solver::new();
        if self.solver.set_params(&params).is_err() {
            return false;
        }
        self.solver.push();
        self.solver.load_smtlib2(base.as_bytes()).is_ok()
    }

    /// Ask whether one of the checks `asked` can fail, and which of all checks fail in the model.
    pub(crate) fn check(&mut self, asked: &[usize]) -> Option<(Z3Status, Vec<usize>)> {
        self.solver.push();
        let asked: Vec<String> = asked.iter().map(|&i| self.flags[i].clone()).collect();
        self.solver.assert(make_flag_or_expr(&asked));
        let status = match check_counted(&self.solver).0 {
            Answer::Unsat => Z3Status::Unsat,
            // An incomplete answer has a model too, so take it as for one check.
            Answer::Sat | Answer::Incomplete => Z3Status::Sat,
            Answer::Cut => Z3Status::TimedOut,
            Answer::Failed(_) => Z3Status::Unknown,
        };
        let failing = match status {
            Z3Status::Sat | Z3Status::Unknown => eval_model_failing_flags(&self.solver, self.flags),
            _ => Vec::new(),
        };
        let is_popped = self.solver.pop(1).is_ok();
        if (status == Z3Status::TimedOut || !is_popped) && !self.load() {
            return None;
        }
        Some((status, failing))
    }
}

fn strip_trailing_goal_assert(body: &str) -> Option<&str> {
    body.trim_end()
        .rsplit_once("\n(assert ")
        .map(|(base, _)| base)
}

fn vc_tail_has_exists(body: &str) -> bool {
    let vc_tail = body
        .find("(declare-const b0_")
        .or_else(|| body.find("(declare-const bayleaf_"))
        .and_then(|pos| body.get(pos..))
        .unwrap_or(body);
    vc_tail.contains("(exists ")
}

fn body_uses_real(body: &str) -> bool {
    body.contains(" Real)")
        || body.contains(" Real ")
        || body.contains("(to_real ")
        || body.contains("(to_int ")
        || body.contains("|Real#")
}

fn check_smt2_with_arith_solver_6(
    body: &str,
    options: &[(&str, &str)],
    cap_ms: u64,
    extra_flag: Option<&str>,
) -> bool {
    with_batch_z3_context(|| {
        let solver = Solver::new();
        let mut params = build_solver_params_with_timeout(options, (cap_ms > 0).then_some(cap_ms));
        params.set_u32("arith.solver", 6);
        if solver.set_params(&params).is_err() {
            return false;
        }
        // Use Z3's incremental engine for this optional second arithmetic
        // strategy. The one-shot preprocessing path can spend the entire
        // deadline on nonlinear lemmas before reaching its resource limit.
        // Load exactly the same assertions and keep both user limits.
        solver.push();
        if solver.load_smtlib2(body.as_bytes()).is_err() {
            return false;
        }
        if let Some(flag) = extra_flag {
            solver.assert(Bool::new_const(flag));
        }
        matches!(checked(&solver), SatResult::Unsat)
    })
}

fn build_solver_params_with_timeout(
    options: &[(&str, &str)],
    timeout_override_ms: Option<u64>,
) -> Params {
    let mut params = build_solver_params(options);
    if let Some(ms) = timeout_override_ms {
        params.set_u32("timeout", u32::try_from(ms).unwrap_or(u32::MAX));
    }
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

/// In-process Z3 session holding a shared preamble loaded once, answering eligible VCs
/// with `(push) <delta> (check-sat) (pop)` on a sound `Unsat`-only fast path.
pub(crate) struct SharedPreambleSession {
    solver: Solver,
    preamble_body: String,
    preamble_options: Vec<(String, String)>,
    healthy: bool,
}

impl SharedPreambleSession {
    pub(crate) fn new(preamble_smt2: &str) -> Option<Self> {
        let parsed = split_smt2_for_inproc(preamble_smt2);
        let solver = Solver::new();
        let params = build_solver_params(&parsed.options);
        solver.set_params(&params).ok()?;
        solver.load_smtlib2(parsed.body.as_bytes()).ok()?;
        let preamble_options = parsed
            .options
            .iter()
            .map(|&(k, v)| (k.to_owned(), v.to_owned()))
            .collect();
        Some(Self {
            solver,
            preamble_body: parsed.body.into_owned(),
            preamble_options,
            healthy: true,
        })
    }

    /// Test one delta script. Returns `Some(rlimit)` strictly when proved `Unsat`.
    pub(crate) fn try_unsat(&mut self, delta_smt2: &str, limits: QueryLimits) -> Option<u64> {
        if !self.healthy {
            let solver = Solver::new();
            let opts: Vec<(&str, &str)> = self
                .preamble_options
                .iter()
                .map(|(k, v)| (k.as_str(), v.as_str()))
                .collect();
            let params = build_solver_params(&opts);
            solver.set_params(&params).ok()?;
            solver.load_smtlib2(self.preamble_body.as_bytes()).ok()?;
            self.solver = solver;
            self.healthy = true;
        }
        let body = delta_smt2
            .trim_end()
            .strip_suffix("(check-sat)")
            .unwrap_or(delta_smt2);
        let mut params = Params::new();
        params.set_u32("solver2_unknown", 0);
        set_limits(&mut params, limits);
        if self.solver.set_params(&params).is_err() {
            self.healthy = false;
            return None;
        }
        self.solver.push();
        if self.solver.load_smtlib2(body.as_bytes()).is_err() {
            self.healthy = self.solver.pop(1).is_ok();
            return None;
        }
        let (answer, used) = check_counted(&self.solver);
        let pop_ok = self.solver.pop(1).is_ok();
        if !pop_ok || answer == Answer::Cut {
            self.healthy = false;
        }
        (answer == Answer::Unsat).then_some(used)
    }
}

/// In-process Z3 worker backed by the vendored `z3` crate.
pub struct InProcZ3Worker;

impl InProcZ3Worker {
    /// Create a new lightweight in-process Z3 worker handle.
    #[must_use]
    pub const fn new() -> Self {
        Self
    }

    /// Check a disjunctive VC batch once, within `limits` unless the batch sets a nonzero `:rlimit`.
    ///
    /// Returns the raw status and the resource count. Callers treat anything
    /// other than `Unsat` as "solve the members one by one".
    pub(crate) fn check_batch(smt2: &str, limits: QueryLimits) -> (Z3Status, u64) {
        let parsed = split_smt2_for_inproc(smt2);
        let solver = Solver::new();
        let mut params = build_solver_params(&parsed.options);
        if parsed.rlimit == 0 {
            set_limits(&mut params, limits);
        }
        if solver.set_params(&params).is_err() {
            return (Z3Status::Unknown, 0);
        }
        // A typed proof query can select incremental mode explicitly. Run
        // its scope command through the API before loading the declarations.
        let body = if let Some(rest) = parsed
            .body
            .strip_prefix(bayleaf_vc::smt2::INCREMENTAL_SCOPE)
        {
            solver.push();
            rest
        } else {
            if !vc_tail_has_exists(&parsed.body) {
                solver.push();
            }
            parsed.body.as_ref()
        };
        if solver.load_smtlib2(body.as_bytes()).is_err() {
            return (Z3Status::Unknown, 0);
        }
        (check_status(&solver), read_rlimit_count(&solver))
    }

    /// Evaluate a single verification condition in the current context.
    ///
    /// As [`Self::eval_checks`], for a VC with one check for each flag.
    pub fn eval_vc(
        &mut self,
        smt2: &str,
        flag_names: &[String],
        extract_counterexample: bool,
    ) -> Z3EvalOutput {
        self.eval_checks(smt2, &Checks::new(flag_names), extract_counterexample)
    }

    /// The context must be new. When Z3 already built a solver in it, some proofs that are
    /// immediate in a new context (and in a Z3 process) do not end.
    pub fn eval_checks(
        &mut self,
        smt2: &str,
        checks: &Checks<'_>,
        extract_counterexample: bool,
    ) -> Z3EvalOutput {
        self.eval_checks_with_started(smt2, checks, extract_counterexample, Instant::now())
    }

    /// Like [`Self::eval_checks`], but accounts elapsed time against `started` (so pre-passes
    /// such as backward WP share the same per-VC time limit).
    pub fn eval_checks_with_started(
        &mut self,
        smt2: &str,
        checks: &Checks<'_>,
        extract_counterexample: bool,
        started: Instant,
    ) -> Z3EvalOutput {
        let parsed = split_smt2_for_inproc(smt2);
        if !parsed.assumptions.is_empty() {
            return eval_with_unsat_core(&parsed, checks, extract_counterexample);
        }
        let user = UserLimits {
            timeout_ms: parsed.timeout_ms,
            rlimit: parsed.rlimit,
        };
        let mut vc = InProcVc {
            base: strip_trailing_goal_assert(&parsed.body),
            parsed: &parsed,
            checks,
            parts: None,
            started,
            solver: Solver::new(),
            loaded: None,
            candidate_flags: Vec::new(),
        };
        let outcome = strategy::solve(&mut vc, checks.flag_names().len(), user);
        let resource_count = read_rlimit_count(&vc.solver);
        let counterexample = (outcome.status == Z3Status::Sat && extract_counterexample)
            .then(|| vc.counterexample(&outcome))
            .flatten();
        Z3EvalOutput {
            status: outcome.status,
            failing_flags: checks.positions(&outcome.failing),
            resource_count,
            error_detail: outcome.detail,
            counterexample,
            uncertain: outcome.uncertain,
            unsat_core: Vec::new(),
        }
    }
}

fn minimize_unsat_core(solver: &Solver, initial: Vec<Bool>) -> Vec<Bool> {
    if initial.len() <= 1 || initial.len() > 64 {
        return initial;
    }
    let mut active = vec![true; initial.len()];
    let mut subset = Vec::with_capacity(initial.len());
    for i in 0..initial.len() {
        if is_cancelled() {
            break;
        }
        subset.clear();
        for (j, ast) in initial.iter().enumerate() {
            if j != i && active[j] {
                subset.push(ast.clone());
            }
        }
        if solver.check_assumptions(&subset) == SatResult::Unsat {
            active[i] = false;
        }
    }
    initial
        .into_iter()
        .zip(active)
        .filter_map(|(ast, keep)| keep.then_some(ast))
        .collect()
}

fn eval_with_unsat_core(
    parsed: &ParsedSmt2<'_>,
    checks: &Checks<'_>,
    extract_counterexample: bool,
) -> Z3EvalOutput {
    let solver = Solver::new();
    let mut params = build_solver_params(&parsed.options);
    params.set_bool("unsat_core", true);
    let limits = QueryLimits {
        rlimit: if parsed.rlimit > 0 {
            u32::try_from(parsed.rlimit).unwrap_or(u32::MAX)
        } else {
            u32::try_from(WHOLE_RLIMIT).unwrap_or(u32::MAX)
        },
        timeout_ms: (parsed.timeout_ms > 0)
            .then(|| u32::try_from(parsed.timeout_ms).unwrap_or(u32::MAX)),
    };
    set_limits(&mut params, limits);
    if let Err(err) = solver.set_params(&params) {
        return Z3EvalOutput {
            status: Z3Status::Unknown,
            failing_flags: Vec::new(),
            resource_count: 0,
            error_detail: Some(format!("z3 param error: {err}")),
            counterexample: None,
            uncertain: false,
            unsat_core: Vec::new(),
        };
    }
    if let Err(err) = solver.load_smtlib2(parsed.body.as_bytes()) {
        return Z3EvalOutput {
            status: Z3Status::Unknown,
            failing_flags: Vec::new(),
            resource_count: 0,
            error_detail: Some(format!("(error \"{err}\")")),
            counterexample: None,
            uncertain: false,
            unsat_core: Vec::new(),
        };
    }
    let assumptions: Vec<Bool> = parsed
        .assumptions
        .iter()
        .map(|id| Bool::new_const(*id))
        .collect();
    let sat = if is_cancelled() {
        SatResult::Unknown
    } else {
        solver.check_assumptions(&assumptions)
    };
    let resource_count = read_rlimit_count(&solver);
    match sat {
        SatResult::Unsat => {
            let unsat_core = minimize_unsat_core(&solver, solver.get_unsat_core())
                .into_iter()
                .map(|b| b.to_string().trim_matches('|').to_owned())
                .collect();
            Z3EvalOutput {
                status: Z3Status::Unsat,
                failing_flags: Vec::new(),
                resource_count,
                error_detail: None,
                counterexample: None,
                uncertain: false,
                unsat_core,
            }
        }
        SatResult::Sat => {
            let failing_raw = eval_model_failing_flags(&solver, checks.flag_names());
            let counterexample = extract_counterexample
                .then(|| extract_model_counterexample(&solver))
                .flatten();
            Z3EvalOutput {
                status: Z3Status::Sat,
                failing_flags: checks.positions(&failing_raw),
                resource_count,
                error_detail: None,
                counterexample,
                uncertain: false,
                unsat_core: Vec::new(),
            }
        }
        SatResult::Unknown => {
            let reason = solver.get_reason_unknown().unwrap_or_default();
            let status = match Answer::from_unknown_reason(&reason) {
                Answer::Cut if reason.contains("resource") || reason.contains("rlimit") => {
                    Z3Status::OutOfResource
                }
                Answer::Cut => Z3Status::TimedOut,
                _ => Z3Status::Unknown,
            };
            Z3EvalOutput {
                status,
                failing_flags: Vec::new(),
                resource_count,
                error_detail: (!reason.is_empty()).then_some(reason),
                counterexample: None,
                uncertain: true,
                unsat_core: Vec::new(),
            }
        }
    }
}

/// One VC, solved in the current Z3 context.
struct InProcVc<'a> {
    parsed: &'a ParsedSmt2<'a>,
    /// The body without the final goal assertion.
    base: Option<&'a str>,
    checks: &'a Checks<'a>,
    /// The VC with the parts of its assertions and without a goal, after the first use.
    parts: Option<String>,
    started: Instant,
    solver: Solver,
    /// `solver` is incremental and holds exactly this text.
    loaded: Option<Text>,
    /// Failing flags evaluated from a partial model on an `Incomplete` whole-VC check.
    candidate_flags: Vec<usize>,
}

/// What a solver starts with.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Text {
    Whole,
    /// The VC without its goal.
    Base,
    /// `Base` with a flag for each part of an assertion.
    Parts,
}

impl InProcVc<'_> {
    /// Load the VC into a new solver.
    fn load(&mut self, text: Text, incremental: bool, limits: QueryLimits) -> Result<(), String> {
        self.loaded = None;
        self.solver = Solver::new();
        self.set_limits(limits)?;
        if incremental {
            self.solver.push();
        }
        self.make_parts(text);
        self.solver
            .load_smtlib2(self.text(text)?.as_bytes())
            .map_err(|err| format!("(error \"{err}\")"))
    }

    fn make_parts(&mut self, text: Text) {
        if text == Text::Parts && self.parts.is_none() {
            let script = self.checks.parts_script();
            self.parts = script.map(|text| split_smt2_for_inproc(&text).body.into_owned());
        }
    }

    fn text(&self, text: Text) -> Result<&str, String> {
        match text {
            Text::Whole => Some(self.parsed.body.as_ref()),
            Text::Base => self.base,
            Text::Parts => self.parts.as_deref(),
        }
        .ok_or_else(|| "missing goal assertion".to_owned())
    }

    /// The text that defines the flag of the assertion or part `idx`.
    fn text_with(&self, idx: usize) -> Text {
        if self.checks.is_part(idx) {
            Text::Parts
        } else {
            Text::Base
        }
    }

    fn set_limits(&self, limits: QueryLimits) -> Result<(), String> {
        let mut params = build_solver_params(&self.parsed.options);
        set_limits(&mut params, limits);
        self.solver
            .set_params(&params)
            .map_err(|err| format!("z3 param error: {err}"))
    }

    fn try_check(&mut self, query: Query, limits: QueryLimits) -> Result<(Answer, u64), String> {
        let checks = self.checks;
        match query {
            Query::Whole => self.load(Text::Whole, false, limits)?,
            Query::WholeIncremental => self.load(Text::Whole, true, limits)?,
            Query::Again => self.set_limits(limits)?,
            Query::AllParts => {
                self.load(Text::Parts, true, limits)?;
                self.solver.push();
                self.solver
                    .assert(make_flag_or_expr(checks.all_part_flags()));
            }
            Query::WholeAfterLoad => {
                self.candidate_flags.clear();
                self.load(Text::Base, true, limits)?;
                self.solver.push();
                self.solver.assert(make_flag_or_expr(checks.flag_names()));
                let checked = check_counted(&self.solver);
                if checked.0 == Answer::Incomplete {
                    self.candidate_flags =
                        eval_model_failing_flags(&self.solver, checks.flag_names());
                    self.loaded = self.solver.pop(1).is_ok().then_some(Text::Base);
                } else if checked.0 == Answer::Cut {
                    self.loaded = None;
                }
                return Ok(checked);
            }
            Query::Single(idx) => {
                self.load(self.text_with(idx), false, limits)?;
                self.solver
                    .assert(make_flag_or_expr(checks.flags(idx, idx + 1)));
            }
            Query::Range(lo, hi) => {
                let text = self.text_with(lo);
                if self.loaded == Some(text) {
                    self.set_limits(limits)?;
                } else {
                    self.load(text, true, limits)?;
                }
                self.solver.push();
                self.solver.assert(make_flag_or_expr(checks.flags(lo, hi)));
                let checked = check_counted(&self.solver);
                // A cut search can leave a large state behind, so start again after one.
                let is_clean = self.solver.pop(1).is_ok() && checked.0 != Answer::Cut;
                self.loaded = is_clean.then_some(text);
                return Ok(checked);
            }
            Query::OtherArith(flag) => {
                let text = flag.map_or(Text::Whole, |idx| self.text_with(idx));
                self.make_parts(text);
                let body = self.text(text)?;
                let rlimit = limits.rlimit.to_string();
                let mut options = self.parsed.options.clone();
                options.push(("rlimit", rlimit.as_str()));
                let cap_ms = limits.timeout_ms.map_or(0, u64::from);
                let flag_name = flag.map(|idx| checks.flags(idx, idx + 1)[0].as_str());
                let proved = check_smt2_with_arith_solver_6(body, &options, cap_ms, flag_name);
                // That context is gone, so its resource use is not known.
                return Ok(if proved {
                    (Answer::Unsat, 0)
                } else {
                    (Answer::Cut, u64::from(limits.rlimit))
                });
            }
        }
        Ok(check_counted(&self.solver))
    }

    fn counterexample(&mut self, outcome: &Outcome) -> Option<String> {
        let is_one_check = self.checks.flag_names().len() <= 1 && self.checks.parts(0).is_empty();
        if (outcome.whole_model || is_one_check)
            && let Some(ce) = extract_model_counterexample(&self.solver)
        {
            return Some(ce);
        }
        let first = *outcome.failing.first()?;
        let flag = self.checks.flags(first, first + 1).first()?;
        let limits = QueryLimits {
            rlimit: u32::try_from(WHOLE_RLIMIT).unwrap_or(u32::MAX),
            timeout_ms: None,
        };
        self.load(self.text_with(first), true, limits).ok()?;
        self.solver.push();
        self.solver.assert(Bool::new_const(flag.as_str()));
        let _ = checked(&self.solver);
        extract_model_counterexample(&self.solver)
    }
}

impl Backend for InProcVc<'_> {
    fn model_limit(&self) -> usize {
        self.checks.model_limit
    }

    fn check(&mut self, query: Query, limits: QueryLimits) -> (Answer, u64) {
        self.try_check(query, limits)
            .unwrap_or_else(|detail| (Answer::Failed(detail), 0))
    }

    fn model_flags(&mut self, asked: Range<usize>) -> Vec<usize> {
        let flags = self.checks.flags(asked.start, asked.end);
        let failing = eval_model_failing_flags(&self.solver, flags).into_iter();
        failing.map(|idx| asked.start + idx).collect()
    }

    fn candidate_model_flags(&mut self, asked: Range<usize>) -> Vec<usize> {
        self.candidate_flags
            .iter()
            .copied()
            .filter(|idx| asked.contains(idx))
            .collect()
    }

    fn check_subset(&mut self, indices: &[usize], limits: QueryLimits) -> (Answer, u64) {
        if indices.is_empty() {
            return (Answer::Unsat, 0);
        }
        let text = self.text_with(indices[0]);
        if indices.iter().any(|&i| self.text_with(i) != text) {
            return (Answer::Cut, 0);
        }
        let ready = if self.loaded == Some(text) {
            self.set_limits(limits)
        } else {
            self.load(text, true, limits)
        };
        if ready.is_err() {
            return (Answer::Cut, 0);
        }
        let flags: Vec<String> = indices
            .iter()
            .map(|&i| self.checks.flags(i, i + 1)[0].clone())
            .collect();
        self.solver.push();
        self.solver.assert(make_flag_or_expr(&flags));
        let checked = check_counted(&self.solver);
        let is_clean = self.solver.pop(1).is_ok() && checked.0 != Answer::Cut;
        self.loaded = is_clean.then_some(text);
        checked
    }

    fn exclude(&mut self, failed: &[usize]) {
        for &idx in failed {
            let flag = make_flag_or_expr(self.checks.flags(idx, idx + 1));
            self.solver.assert(flag.not());
        }
    }

    fn parts(&self, idx: usize) -> Range<usize> {
        self.checks.parts(idx)
    }

    fn has_other_arith(&self) -> bool {
        // Boogie sets the implementation's solver even in an unannotated
        // module. Only scripts that leave the choice open can try another.
        !self.parsed.arithmetic_solver_set && body_uses_real(&self.parsed.body)
    }

    fn elapsed_ms(&self) -> u64 {
        u64::try_from(self.started.elapsed().as_millis()).unwrap_or(u64::MAX)
    }
}

impl Default for InProcZ3Worker {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cached_solver_params_contains_core_keys() {
        with_dafny_z3_context(|| {
            let solver = Solver::new();
            let valid = valid_solver_params();
            for expected in [
                "timeout",
                "rlimit",
                "solver2_unknown",
                "qi.eager_threshold",
                "random_seed",
            ] {
                assert!(
                    valid.contains(expected),
                    "missing solver param '{expected}' in cached set ({} entries); sample:\n{}",
                    valid.len(),
                    solver
                        .get_param_descrs()
                        .map_or_default(|d| d.to_string())
                        .lines()
                        .take(15)
                        .collect::<Vec<_>>()
                        .join("\n")
                );
            }
        });
    }

    #[test]
    fn build_solver_params_strips_smt_prefix_and_preserves_options_with_timeout() {
        with_dafny_z3_context(|| {
            let params = build_solver_params_with_timeout(
                &[("smt.arith.solver", "6"), ("smt.random_seed", "42")],
                Some(2_000),
            );
            let rendered = params.to_string();
            assert!(rendered.contains("arith.solver 6"), "params={rendered}");
            assert!(rendered.contains("random_seed 42"), "params={rendered}");
            assert!(rendered.contains("solver2_unknown 0"), "params={rendered}");
            assert!(rendered.contains("timeout 2000"), "params={rendered}");
        });
    }

    #[test]
    fn alternate_real_arithmetic_checks_the_selected_goal_and_both_signs() {
        // Squaring a nonzero real gives a positive value, but a square
        // without that restriction can be zero. Each flag names a violation.
        let base = r"(declare-const x Real)
(declare-const negative Bool)
(declare-const zero Bool)
(assert (= negative (< (* x x) 0.0)))
(assert (= zero (= (* x x) 0.0)))
";
        let check = |text: &str, flag| check_smt2_with_arith_solver_6(text, &[], 0, flag);
        assert!(check(base, Some("negative")));
        assert!(!check(base, Some("zero")));
        assert!(check(
            &format!("{base}(assert (distinct x 0.0))"),
            Some("zero")
        ));
        assert!(!check(&format!("{base}(assert (or negative zero))"), None));
        assert!(check(&format!("{base}(assert negative)"), None));
        assert!(!check_smt2_with_arith_solver_6(
            base,
            &[("rlimit", "1")],
            0,
            Some("negative"),
        ));
    }

    #[test]
    fn explicit_arithmetic_solver_wins_even_when_restoring_the_global_default() {
        use std::fmt::Write;

        with_dafny_z3_context(|| {
            // The header sets the global solver first. The following
            // settings come from the caller and are applied in order.
            let header = "(set-option :smt.arith.solver 2)\n(set-option :timeout 30000)\n";
            for settings in ["", "2", "6", "62", "26", "626"] {
                let mut script = header.to_string();
                for solver in settings.chars() {
                    writeln!(script, "(set-option :smt.arith.solver {solver})")
                        .expect("write to string");
                }
                script.push_str("(declare-const x Real)\n(assert (> x 0))\n(check-sat)\n");
                // A comment before the header uses the owned-body parser.
                for prefix in ["", "; logged script\n"] {
                    let text = format!("{prefix}{script}");
                    let parsed = split_smt2_for_inproc(&text);
                    let params = build_solver_params(&parsed.options).to_string();
                    assert_eq!(parsed.timeout_ms, 30_000);
                    assert!(parsed.arithmetic_solver_set, "{settings}: {params}");
                    if let Some(last) = settings.chars().next_back() {
                        assert!(
                            parsed.options.iter().any(|(k, _)| *k == "smt.arith.solver"),
                            "{settings}: {params}"
                        );
                        assert!(
                            params.contains(&format!("arith.solver {last}")),
                            "{settings}: {params}"
                        );
                        assert_eq!(
                            params.matches("arith.solver ").count(),
                            1,
                            "{settings}: {params}"
                        );
                    } else {
                        assert_eq!(parsed.options, [] as [(&str, &str); 0]);
                    }
                }
            }
        });
    }

    #[test]
    fn split_smt2_fast_path_borrows_body_and_skips_defaults() {
        let smt2 = "(set-option :print-success false)\n\
                    (set-info :smt-lib-version 2.6)\n\
                    (set-option :smt.qi.eager_threshold 44)\n\
                    (set-option :timeout 5000)\n\
                    (declare-const x Int)\n\
                    (assert (> x 0))\n\
                    (check-sat)\n";
        let parsed = split_smt2_for_inproc(smt2);
        assert!(matches!(parsed.body, Cow::Borrowed(_)));
        assert_eq!(parsed.timeout_ms, 5000);
        assert!(!parsed.arithmetic_solver_set);
        assert_eq!(parsed.options, [] as [(&str, &str); 0]);
        assert!(!parsed.body.contains("(check-sat)"));
    }
}
