use std::borrow::Cow;
use std::collections::HashSet;
use std::sync::{Once, OnceLock};
use std::time::Instant;

use bayleaf_boogie::BoogieDecl;
use bayleaf_core::DafnyOptions;
use bayleaf_vc::smt2::emit_smt2;
use bayleaf_vc::{PrunedDecls, VcPlan};
use z3::ast::Bool;
use z3::{Config, Params, SatResult, Solver, StatisticsValue};

use crate::ast_bridge::{AstBridgeFallback, AstEnv};
use crate::cancel::{interruptible, is_cancelled};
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

fn valid_solver_params(solver: &Solver) -> &'static HashSet<String> {
    VALID_SOLVER_PARAMS.get_or_init(|| {
        solver
            .get_param_descrs()
            .map_or_default(|d| parse_param_names(&d.to_string()))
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
    z3::with_z3_config(&cfg, || interruptible(f))
}

#[derive(Debug)]
struct ParsedSmt2<'a> {
    options: Vec<(&'a str, &'a str)>,
    body: Cow<'a, str>,
    timeout_ms: u64,
    rlimit: u64,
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
) {
    if key == "timeout"
        && let Ok(ms) = val.parse::<u64>()
    {
        *timeout_ms = ms;
    } else if key == "rlimit"
        && let Ok(rl) = val.parse::<u64>()
    {
        *rlimit = rl;
    }
    if !matches!(
        key,
        "print-success" | "produce-models" | "type_check" | "model.v2"
    ) && !is_global_default(key, val)
    {
        options.push((key, val));
    }
}

fn split_smt2_for_inproc(smt2: &str) -> ParsedSmt2<'_> {
    let mut options = Vec::new();
    let mut timeout_ms = 0_u64;
    let mut rlimit = 0_u64;

    // Fast path: consume leading set-option/set-info/blank lines and borrow the body zero-copy.
    let mut body_start = 0_usize;
    for chunk in smt2.split_inclusive('\n') {
        let trimmed = chunk.trim();
        if trimmed.is_empty() || trimmed.starts_with("(set-info ") {
            body_start += chunk.len();
            continue;
        }
        if let Some((key, val)) = parse_option_line(trimmed) {
            record_option(key, val, &mut options, &mut timeout_ms, &mut rlimit);
            body_start += chunk.len();
            continue;
        }
        break;
    }
    let tail = smt2.get(body_start..).unwrap_or("");
    let trimmed_tail = tail.trim_end();
    let borrowed_body = trimmed_tail.strip_suffix("(check-sat)").unwrap_or(tail);
    if !borrowed_body.contains("(set-option :") && !borrowed_body.contains("(check-sat)") {
        return ParsedSmt2 {
            options,
            body: Cow::Borrowed(borrowed_body),
            timeout_ms,
            rlimit,
        };
    }

    // Fallback when set-option or check-sat directives appear mid-stream.
    options.clear();
    timeout_ms = 0;
    rlimit = 0;
    let mut body = String::with_capacity(smt2.len());
    for line in smt2.lines() {
        let trimmed = line.trim();
        if let Some((key, val)) = parse_option_line(trimmed) {
            record_option(key, val, &mut options, &mut timeout_ms, &mut rlimit);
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
        body: Cow::Owned(body),
        timeout_ms,
        rlimit,
    }
}

fn build_ast_params(
    limits: QueryLimits,
    disable_nonlinear: bool,
    random_seed: Option<u64>,
) -> Params {
    let mut params = Params::new();
    params.set_u32("solver2_unknown", 0);
    if disable_nonlinear {
        params.set_bool("arith.nl", false);
    }
    if let Some(seed) = random_seed {
        params.set_u32("random_seed", u32::try_from(seed).unwrap_or(u32::MAX));
    }
    set_limits(&mut params, limits);
    params
}

/// Set both limits each time, because a solver keeps the parameters of its previous check.
fn set_limits(params: &mut Params, limits: QueryLimits) {
    params.set_u32("timeout", limits.timeout_ms.unwrap_or(u32::MAX));
    params.set_u32("rlimit", limits.rlimit);
}

fn build_solver_params(solver: &Solver, options: &[(&str, &str)]) -> Params {
    let mut params = Params::new();
    params.set_u32("solver2_unknown", 0);
    if options.is_empty() {
        return params;
    }
    let valid = valid_solver_params(solver);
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

/// Apply [`build_ast_params`] for `opts` to `solver`; `false` if Z3 rejects them.
pub(crate) fn set_ast_params(solver: &Solver, limits: QueryLimits, opts: &DafnyOptions) -> bool {
    let params = build_ast_params(limits, opts.disable_nonlinear_arithmetic, opts.random_seed);
    solver.set_params(&params).is_ok()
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

pub(crate) fn check_status(solver: &Solver) -> Z3Status {
    match checked(solver) {
        SatResult::Unsat => Z3Status::Unsat,
        SatResult::Sat => Z3Status::Sat,
        SatResult::Unknown => Z3Status::Unknown,
    }
}

pub(crate) fn read_rlimit_count(solver: &Solver) -> u64 {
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
fn check_counted(solver: &Solver) -> (Answer, u64) {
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

fn has_explicit_arith_solver(options: &[(&str, &str)]) -> bool {
    options
        .iter()
        .any(|(k, _)| matches!(*k, "smt.arith.solver" | "arith.solver"))
}

fn check_smt2_with_arith_solver_6(
    body: &str,
    options: &[(&str, &str)],
    cap_ms: u64,
    extra_flag: Option<&str>,
) -> bool {
    with_batch_z3_context(|| {
        let solver = Solver::new();
        let mut params =
            build_solver_params_with_timeout(&solver, options, (cap_ms > 0).then_some(cap_ms));
        params.set_u32("arith.solver", 6);
        if solver.set_params(&params).is_err() {
            return false;
        }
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
    solver: &Solver,
    options: &[(&str, &str)],
    timeout_override_ms: Option<u64>,
) -> Params {
    let mut params = build_solver_params(solver, options);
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

/// In-process Z3 worker backed by the vendored `z3` crate.
pub struct InProcZ3Worker;

impl InProcZ3Worker {
    /// Create a new lightweight in-process Z3 worker handle.
    #[must_use]
    pub const fn new() -> Self {
        Self
    }

    /// Load a shared SMT-LIB2 preamble into a reusable Z3 solver at assertion depth 0.
    #[must_use]
    pub fn load_shared_preamble(preamble: &str) -> Option<Solver> {
        if preamble.is_empty() {
            return None;
        }
        let parsed = split_smt2_for_inproc(preamble);
        let solver = Solver::new();
        let params = build_solver_params(&solver, &parsed.options);
        solver.set_params(&params).ok()?;
        solver.load_smtlib2(parsed.body.as_bytes()).ok()?;
        Some(solver)
    }

    /// Check a disjunctive batch delta on a solver pre-loaded with its shared preamble.
    ///
    /// Returns `None` if `push`, `load_smtlib2`, or `pop` fails so callers can respawn.
    #[must_use]
    pub(crate) fn check_batch_on_solver(
        solver: &Solver,
        delta: &str,
        limits: QueryLimits,
    ) -> Option<(Z3Status, u64)> {
        let mut params = build_solver_params(solver, &[]);
        set_limits(&mut params, limits);
        if solver.set_params(&params).is_err() {
            return None;
        }
        solver.push();
        let load_ok = solver.load_smtlib2(delta.as_bytes()).is_ok();
        let out = load_ok.then(|| (check_status(solver), read_rlimit_count(solver)));
        if solver.pop(1).is_err() {
            return None;
        }
        out
    }

    /// Check a disjunctive VC batch once, within `limits` unless the batch sets a nonzero `:rlimit`.
    ///
    /// Returns the raw status and the resource count. Callers treat anything
    /// other than `Unsat` as "solve the members one by one".
    pub(crate) fn check_batch(smt2: &str, limits: QueryLimits) -> (Z3Status, u64) {
        let parsed = split_smt2_for_inproc(smt2);
        let solver = Solver::new();
        let mut params = build_solver_params(&solver, &parsed.options);
        if parsed.rlimit == 0 {
            set_limits(&mut params, limits);
        }
        if solver.set_params(&params).is_err() {
            return (Z3Status::Unknown, 0);
        }
        if !vc_tail_has_exists(&parsed.body) {
            solver.push();
        }
        if solver.load_smtlib2(parsed.body.as_bytes()).is_err() {
            return (Z3Status::Unknown, 0);
        }
        (check_status(&solver), read_rlimit_count(&solver))
    }

    /// Evaluate a single verification condition in-process.
    pub fn eval_vc(
        &mut self,
        smt2: &str,
        flag_names: &[String],
        extract_counterexample: bool,
    ) -> Z3EvalOutput {
        let unproved: Vec<usize> = (0..flag_names.len()).collect();
        eval_text_vc(
            smt2,
            flag_names,
            &unproved,
            extract_counterexample,
            Instant::now(),
        )
    }

    /// Evaluate a single verification condition via native Z3 AST construction.
    ///
    /// The native form gets one capped attempt, and cheap ones for a proof when that is incomplete. What
    /// has no proof then goes to the SMT-LIB2 form of the same VC, which decides: it is the form
    /// that Boogie gives to Z3, and Z3 can be incomplete on one form and find the proof on the
    /// other.
    ///
    /// # Errors
    /// Returns [`AstBridgeFallback`] if solver parameter setup fails or the VC uses an unsupported
    /// construct.
    pub fn eval_vc_ast(
        &mut self,
        all_decls: &[BoogieDecl],
        plan: &VcPlan,
        pruned: &PrunedDecls<'_>,
        flag_names: &[String],
        opts: &DafnyOptions,
    ) -> Result<Z3EvalOutput, AstBridgeFallback> {
        let started = Instant::now();
        let limits = QueryLimits {
            rlimit: u32::try_from(WHOLE_RLIMIT).unwrap_or(u32::MAX),
            timeout_ms: plan
                .time_limit
                .or(opts.verification_time_limit)
                .filter(|&secs| secs > 0)
                .map(|secs| u32::try_from(secs.saturating_mul(1000)).unwrap_or(u32::MAX)),
        };
        let solver = Solver::new();
        if !set_ast_params(&solver, limits, opts) {
            return Err(AstBridgeFallback);
        }
        AstEnv::load_standalone_vc(all_decls, plan, pruned, &solver)?;
        let (answer, _) = check_counted(&solver);
        let resource_count = read_rlimit_count(&solver);
        let failing_flags = match answer {
            Answer::Unsat => return Ok(Z3EvalOutput::proved(resource_count)),
            Answer::Sat if flag_names.len() == 1 => vec![0],
            Answer::Sat => eval_model_failing_flags(&solver, flag_names),
            Answer::Incomplete | Answer::Cut | Answer::Failed(_) => {
                let mut unproved: Vec<usize> = (0..flag_names.len()).collect();
                let mut resource_count = resource_count;
                if answer == Answer::Incomplete {
                    let form = Form::Ast {
                        all_decls,
                        plan,
                        pruned,
                        opts,
                    };
                    let mut vc = InProcVc::new(form, flag_names, started);
                    let timeout_ms = vc.user_timeout_ms();
                    unproved = strategy::unproved_flags(&mut vc, flag_names.len(), timeout_ms);
                    resource_count = resource_count.max(read_rlimit_count(&vc.solver));
                    if unproved.is_empty() {
                        return Ok(Z3EvalOutput::proved(resource_count));
                    }
                }
                let smt2 = emit_smt2(plan, pruned, opts);
                let extract_ce = opts.extract_counterexample;
                let mut out = with_dafny_z3_context(|| {
                    eval_text_vc(&smt2, flag_names, &unproved, extract_ce, started)
                });
                if out.status == Z3Status::Unknown && answer == Answer::Incomplete {
                    // Z3 cannot read the SMT-LIB2 form, so the native answer is the only one.
                    out.status = Z3Status::Sat;
                    out.failing_flags = unproved;
                    out.from_incomplete = true;
                }
                out.resource_count = out.resource_count.saturating_add(resource_count);
                return Ok(out);
            }
        };
        Ok(Z3EvalOutput {
            status: Z3Status::Sat,
            failing_flags,
            resource_count,
            error_detail: None,
            counterexample: opts
                .extract_counterexample
                .then(|| extract_model_counterexample(&solver))
                .flatten(),
            from_incomplete: false,
        })
    }
}

/// Decide the VC in `smt2` with the time that is left since `started`.
fn eval_text_vc(
    smt2: &str,
    flag_names: &[String],
    unproved: &[usize],
    extract_counterexample: bool,
    started: Instant,
) -> Z3EvalOutput {
    let parsed = split_smt2_for_inproc(smt2);
    let user = UserLimits {
        timeout_ms: parsed.timeout_ms,
        rlimit: parsed.rlimit,
    };
    let form = Form::Text {
        parsed: &parsed,
        base: strip_trailing_goal_assert(&parsed.body),
    };
    let mut vc = InProcVc::new(form, flag_names, started);
    let outcome = strategy::solve(&mut vc, flag_names.len(), unproved, user);
    let resource_count = read_rlimit_count(&vc.solver);
    let counterexample = (outcome.status == Z3Status::Sat && extract_counterexample)
        .then(|| vc.counterexample(&outcome))
        .flatten();
    Z3EvalOutput {
        status: outcome.status,
        failing_flags: outcome.failing,
        resource_count,
        error_detail: outcome.detail,
        counterexample,
        from_incomplete: outcome.from_incomplete,
    }
}

/// The two ways to give one VC to Z3.
#[derive(Clone, Copy)]
enum Form<'a> {
    Text {
        parsed: &'a ParsedSmt2<'a>,
        /// The body without the final goal assertion.
        base: Option<&'a str>,
    },
    Ast {
        all_decls: &'a [BoogieDecl],
        plan: &'a VcPlan,
        pruned: &'a PrunedDecls<'a>,
        opts: &'a DafnyOptions,
    },
}

/// One VC, solved in the current Z3 context.
struct InProcVc<'a> {
    form: Form<'a>,
    flag_names: &'a [String],
    started: Instant,
    solver: Solver,
    /// `solver` is incremental and holds exactly the VC without its goal.
    base_loaded: bool,
}

impl<'a> InProcVc<'a> {
    fn new(form: Form<'a>, flag_names: &'a [String], started: Instant) -> Self {
        Self {
            form,
            flag_names,
            started,
            solver: Solver::new(),
            base_loaded: false,
        }
    }

    fn user_timeout_ms(&self) -> u64 {
        match self.form {
            Form::Text { parsed, .. } => parsed.timeout_ms,
            Form::Ast { plan, opts, .. } => plan
                .time_limit
                .or(opts.verification_time_limit)
                .map_or(0, |secs| secs.saturating_mul(1000)),
        }
    }

    /// Load the VC, with or without its goal, into a new solver.
    fn load(
        &mut self,
        with_goal: bool,
        incremental: bool,
        limits: QueryLimits,
    ) -> Result<(), String> {
        self.base_loaded = false;
        self.solver = Solver::new();
        self.set_limits(limits)?;
        if incremental {
            self.solver.push();
        }
        match self.form {
            Form::Text { parsed, base } => {
                let body = if with_goal {
                    parsed.body.as_ref()
                } else {
                    base.ok_or_else(|| "missing goal assertion".to_owned())?
                };
                self.solver
                    .load_smtlib2(body.as_bytes())
                    .map_err(|err| format!("(error \"{err}\")"))
            }
            Form::Ast {
                all_decls,
                plan,
                pruned,
                ..
            } => {
                let loaded = if with_goal {
                    AstEnv::load_standalone_vc(all_decls, plan, pruned, &self.solver).is_ok()
                } else {
                    AstEnv::load_vc_base(all_decls, plan, pruned, &self.solver).is_ok()
                };
                loaded
                    .then_some(())
                    .ok_or_else(|| "no native form".to_owned())
            }
        }
    }

    fn set_limits(&self, limits: QueryLimits) -> Result<(), String> {
        let params = match self.form {
            Form::Text { parsed, .. } => {
                let mut params = build_solver_params(&self.solver, &parsed.options);
                set_limits(&mut params, limits);
                params
            }
            Form::Ast { opts, .. } => {
                build_ast_params(limits, opts.disable_nonlinear_arithmetic, opts.random_seed)
            }
        };
        self.solver
            .set_params(&params)
            .map_err(|err| format!("z3 param error: {err}"))
    }

    fn try_check(&mut self, query: Query, limits: QueryLimits) -> Result<(Answer, u64), String> {
        let flag_names = self.flag_names;
        match query {
            Query::Whole => self.load(true, false, limits)?,
            Query::WholeIncremental => self.load(true, true, limits)?,
            Query::Single(idx) => {
                self.load(false, false, limits)?;
                self.solver
                    .assert(make_flag_or_expr(&flag_names[idx..=idx]));
            }
            Query::Range(lo, hi) => {
                if self.base_loaded {
                    self.set_limits(limits)?;
                } else {
                    self.load(false, true, limits)?;
                }
                self.solver.push();
                self.solver.assert(make_flag_or_expr(&flag_names[lo..hi]));
                let checked = check_counted(&self.solver);
                // A cut search can leave a large state behind, so start again after one.
                self.base_loaded = self.solver.pop(1).is_ok() && checked.0 != Answer::Cut;
                return Ok(checked);
            }
            Query::OtherArith(flag) => {
                let Form::Text { parsed, base } = self.form else {
                    return Ok((Answer::Cut, 0));
                };
                let body = if flag.is_some() {
                    base.ok_or_else(|| "missing goal assertion".to_owned())?
                } else {
                    parsed.body.as_ref()
                };
                let rlimit = limits.rlimit.to_string();
                let mut options = parsed.options.clone();
                options.push(("rlimit", rlimit.as_str()));
                let cap_ms = limits.timeout_ms.map_or(0, u64::from);
                let flag_name = flag.map(|idx| flag_names[idx].as_str());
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
        if (outcome.whole_model || self.flag_names.len() <= 1)
            && let Some(ce) = extract_model_counterexample(&self.solver)
        {
            return Some(ce);
        }
        let flag = self.flag_names.get(*outcome.failing.first()?)?;
        let limits = QueryLimits {
            rlimit: u32::try_from(WHOLE_RLIMIT).unwrap_or(u32::MAX),
            timeout_ms: None,
        };
        self.load(false, true, limits).ok()?;
        self.solver.push();
        self.solver.assert(Bool::new_const(flag.as_str()));
        let _ = checked(&self.solver);
        extract_model_counterexample(&self.solver)
    }
}

impl Backend for InProcVc<'_> {
    fn check(&mut self, query: Query, limits: QueryLimits) -> (Answer, u64) {
        self.try_check(query, limits)
            .unwrap_or_else(|detail| (Answer::Failed(detail), 0))
    }

    fn model_flags(&mut self) -> Vec<usize> {
        eval_model_failing_flags(&self.solver, self.flag_names)
    }

    fn has_other_arith(&self) -> bool {
        matches!(self.form, Form::Text { parsed, .. }
            if parsed.body.contains("Real") && !has_explicit_arith_solver(&parsed.options))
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
            let valid = valid_solver_params(&solver);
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
            let solver = Solver::new();
            let params = build_solver_params_with_timeout(
                &solver,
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
        assert_eq!(parsed.options, vec![("timeout", "5000")]);
        assert!(!parsed.body.contains("(check-sat)"));
    }
}
