use std::borrow::Cow;
use std::collections::HashSet;
use std::sync::{Once, OnceLock};
use std::time::{Duration, Instant};

use bayleaf_boogie::{BBinOp, BoogieDecl, BoogieExpr, BoogieSort};
use bayleaf_core::DafnyOptions;
use bayleaf_vc::{PrunedDecls, VcPlan, plan_has_exists};
use z3::ast::Bool;
use z3::{Config, Params, SatResult, Solver, StatisticsValue};

use crate::ast_bridge::{AstBridgeFallback, AstEnv};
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
    z3::with_z3_config(&cfg, f)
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

const fn initial_ast_timeout_ms(fast_capped: bool, timeout_ms: u64) -> Option<u64> {
    if fast_capped {
        Some(2_000)
    } else if timeout_ms > 0 {
        Some(timeout_ms)
    } else {
        None
    }
}

pub(crate) fn build_ast_params(
    timeout_ms: Option<u64>,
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
    if let Some(ms) = timeout_ms {
        params.set_u32("timeout", u32::try_from(ms).unwrap_or(u32::MAX));
    }
    params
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
        if val == "true" {
            params.set_bool(candidate.as_ref(), true);
        } else if val == "false" {
            params.set_bool(candidate.as_ref(), false);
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

fn expr_uses_real(expr: &BoogieExpr) -> bool {
    match expr {
        BoogieExpr::RealLit(_) => true,
        BoogieExpr::App(name, args) => {
            matches!(name.as_str(), "Real#FromInt" | "Real#Floor")
                || args.iter().any(expr_uses_real)
        }
        BoogieExpr::Binary(op, l, r) => {
            *op == BBinOp::RealDiv || expr_uses_real(l) || expr_uses_real(r)
        }
        BoogieExpr::Select(l, r) => expr_uses_real(l) || expr_uses_real(r),
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e) => expr_uses_real(e),
        BoogieExpr::ConstArray(idx_s, val_s, e) => {
            *idx_s == BoogieSort::Real || *val_s == BoogieSort::Real || expr_uses_real(e)
        }
        BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
            expr_uses_real(c) || expr_uses_real(t) || expr_uses_real(e)
        }
        BoogieExpr::Let(binds, body) => {
            binds.iter().any(|(_, v)| expr_uses_real(v)) || expr_uses_real(body)
        }
        BoogieExpr::Quant {
            vars,
            triggers,
            body,
            ..
        } => {
            vars.iter().any(|(_, s)| *s == BoogieSort::Real)
                || triggers.iter().flatten().any(expr_uses_real)
                || expr_uses_real(body)
        }
        BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::BvLit(_, _)
        | BoogieExpr::Var(_) => false,
    }
}

fn plan_uses_real(plan: &VcPlan, pruned: &PrunedDecls<'_>) -> bool {
    plan.dsa_vars.iter().any(|(_, s)| *s == BoogieSort::Real)
        || plan.bool_defs.iter().any(|(_, e)| expr_uses_real(e))
        || expr_uses_real(&plan.goal_formula)
        || pruned.decls.iter().any(|d| match d {
            BoogieDecl::Const { sort, .. } => *sort == BoogieSort::Real,
            BoogieDecl::Function {
                params, ret, body, ..
            } => {
                *ret == BoogieSort::Real
                    || params.iter().any(|(_, s)| *s == BoogieSort::Real)
                    || body.as_ref().is_some_and(expr_uses_real)
            }
            BoogieDecl::Axiom { expr, .. } | BoogieDecl::GatedAxiom { expr, .. } => {
                expr_uses_real(expr)
            }
            BoogieDecl::Sort(_) => false,
        })
}

fn check_ast_with_arith_solver_6(
    all_decls: &[BoogieDecl],
    plan: &VcPlan,
    pruned: &PrunedDecls<'_>,
    opts: &DafnyOptions,
    cap_ms: u64,
    extra_flag: Option<&str>,
) -> bool {
    with_batch_z3_context(|| {
        let solver = Solver::new();
        let mut params = build_ast_params(
            (cap_ms > 0).then_some(cap_ms),
            opts.disable_nonlinear_arithmetic,
            opts.random_seed,
        );
        params.set_u32("arith.solver", 6);
        if solver.set_params(&params).is_err() {
            return false;
        }
        let ok = extra_flag.map_or_else(
            || AstEnv::load_standalone_vc(all_decls, plan, pruned, &solver).is_ok(),
            |flag| {
                AstEnv::load_vc_base(all_decls, plan, pruned, &solver).is_ok() && {
                    solver.assert(Bool::new_const(flag));
                    true
                }
            },
        );
        ok && matches!(solver.check(), SatResult::Unsat)
    })
}

fn check_smt2_with_arith_solver_6(
    body: &str,
    options: &[(&str, &str)],
    cap_ms: u64,
    extra_flag: Option<&str>,
) -> bool {
    let mut cfg = Config::new();
    cfg.set_model_generation(false);
    cfg.set_bool_param_value("auto_config", false);
    z3::with_z3_config(&cfg, || {
        let solver = make_smt_solver();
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
        matches!(solver.check(), SatResult::Unsat)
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
    first_ce: Option<String>,
}

struct RangeEvalOutcome {
    failing: Vec<usize>,
    err: Option<Z3Status>,
    first_ce: Option<String>,
}

impl RangeEvalOutcome {
    const fn ok(failing: Vec<usize>, first_ce: Option<String>) -> Self {
        Self {
            failing,
            err: None,
            first_ce,
        }
    }

    const fn err(err: Z3Status) -> Self {
        Self {
            failing: Vec::new(),
            err: Some(err),
            first_ce: None,
        }
    }
}

/// In-process Z3 worker backed by the vendored `z3` crate.
pub struct InProcZ3Worker;

fn make_smt_solver() -> Solver {
    Solver::new()
}

struct VcSolver {
    solver: Solver,
}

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
        let solver = make_smt_solver();
        let params = build_solver_params(&solver, &parsed.options);
        if solver.set_params(&params).is_err() {
            return None;
        }
        if solver.load_smtlib2(parsed.body.as_bytes()).is_err() {
            return None;
        }
        Some(solver)
    }

    /// Check a disjunctive batch delta on a solver pre-loaded with its shared preamble.
    ///
    /// Returns `None` if `push`, `load_smtlib2`, or `pop` fails so callers can respawn.
    #[must_use]
    pub fn check_batch_on_solver(
        solver: &Solver,
        delta: &str,
        cap_ms: u64,
    ) -> Option<(Z3Status, u64)> {
        let params = build_solver_params_with_timeout(solver, &[], Some(cap_ms));
        if solver.set_params(&params).is_err() {
            return None;
        }
        solver.push();
        let load_ok = solver.load_smtlib2(delta.as_bytes()).is_ok();
        let out = if load_ok {
            let status = match solver.check() {
                SatResult::Unsat => Z3Status::Unsat,
                SatResult::Sat => Z3Status::Sat,
                SatResult::Unknown => Z3Status::Unknown,
            };
            Some((status, read_rlimit_count(solver)))
        } else {
            None
        };
        if solver.pop(1).is_err() {
            return None;
        }
        out
    }

    /// Check a disjunctive VC batch once, capped at `cap_ms` unless the batch sets a nonzero `:rlimit`.
    ///
    /// Returns the raw status and the resource count. Callers treat anything
    /// other than `Unsat` as "solve the members one by one".
    pub fn check_batch(&mut self, smt2: &str, cap_ms: u64) -> (Z3Status, u64) {
        let parsed = split_smt2_for_inproc(smt2);
        let solver = make_smt_solver();
        let timeout_override = (parsed.rlimit == 0).then(|| {
            if parsed.timeout_ms == 0 {
                cap_ms
            } else {
                parsed.timeout_ms.min(cap_ms)
            }
        });
        let params = build_solver_params_with_timeout(&solver, &parsed.options, timeout_override);
        if solver.set_params(&params).is_err() {
            return (Z3Status::Unknown, 0);
        }
        if !vc_tail_has_exists(&parsed.body) {
            solver.push();
        }
        if solver.load_smtlib2(parsed.body.as_bytes()).is_err() {
            return (Z3Status::Unknown, 0);
        }
        let status = match solver.check() {
            SatResult::Unsat => Z3Status::Unsat,
            SatResult::Sat => Z3Status::Sat,
            SatResult::Unknown => Z3Status::Unknown,
        };
        (status, read_rlimit_count(&solver))
    }

    /// Evaluate a single verification condition in-process.
    #[allow(clippy::too_many_lines)]
    pub fn eval_vc(
        &mut self,
        smt2: &str,
        flag_names: &[String],
        extract_counterexample: bool,
    ) -> Z3EvalOutput {
        let parsed = split_smt2_for_inproc(smt2);
        let vc_start = Instant::now();
        let rem_budget_ms = |limit: u64| -> Option<u64> {
            if limit == 0 {
                return None;
            }
            let elapsed = u64::try_from(vc_start.elapsed().as_millis()).unwrap_or(u64::MAX);
            Some(limit.saturating_sub(elapsed))
        };
        let mut session = VcSolver {
            solver: make_smt_solver(),
        };
        let fast_capped =
            parsed.rlimit == 0 && (parsed.timeout_ms == 0 || parsed.timeout_ms >= 10_000);
        let params = build_solver_params_with_timeout(
            &session.solver,
            &parsed.options,
            fast_capped.then_some(2_000),
        );
        if let Err(err) = session.solver.set_params(&params) {
            return Z3EvalOutput {
                status: Z3Status::Unknown,
                failing_flags: Vec::new(),
                resource_count: 0,
                error_detail: Some(format!("z3 param error: {err}")),
                counterexample: None,
                from_incomplete: false,
            };
        }
        if let Err(err) = session.solver.load_smtlib2(parsed.body.as_bytes()) {
            return Z3EvalOutput {
                status: Z3Status::Unknown,
                failing_flags: Vec::new(),
                resource_count: 0,
                error_detail: Some(format!("(error \"{err}\")")),
                counterexample: None,
                from_incomplete: false,
            };
        }
        let status = match session.solver.check() {
            SatResult::Unsat => Z3Status::Unsat,
            SatResult::Sat => Z3Status::Sat,
            SatResult::Unknown => Z3Status::Unknown,
        };
        let fast_elapsed_ms = u64::try_from(vc_start.elapsed().as_millis()).unwrap_or(u64::MAX);
        let mut error_detail = None;
        let mut used_split = false;
        let (mut status, mut incomplete_single) = if status == Z3Status::Unknown {
            map_unknown_reason(&session.solver, flag_names.len(), parsed.rlimit)
        } else {
            (status, false)
        };
        let fast_unknown_multi =
            flag_names.len() > 1 && matches!(status, Z3Status::Unknown) && fast_elapsed_ms < 500;
        let large_multi_timeout = flag_names.len() > 8
            && matches!(status, Z3Status::TimedOut | Z3Status::Unknown)
            && !fast_unknown_multi;
        if fast_capped && !large_multi_timeout {
            if (matches!(status, Z3Status::Unknown | Z3Status::TimedOut) || incomplete_single)
                && !vc_tail_has_exists(&parsed.body)
                && rem_budget_ms(parsed.timeout_ms).is_none_or(|r| r >= 200)
                && let Some((inc_status, inc_single)) = session.retry_whole_vc_incremental(
                    &parsed,
                    flag_names.len(),
                    Some(rem_budget_ms(parsed.timeout_ms).map_or(2_000, |r| r.min(2_000))),
                )
            {
                status = inc_status;
                incomplete_single = inc_single;
            }
            if !fast_unknown_multi
                && (matches!(status, Z3Status::Unknown | Z3Status::TimedOut) || incomplete_single)
                && (parsed.timeout_ms > 0 || flag_names.len() <= 1)
            {
                let split_reserve = if flag_names.len() > 1 && parsed.timeout_ms > 0 {
                    (parsed.timeout_ms / 4)
                        .clamp(1_500, 4_000)
                        .min(parsed.timeout_ms / 2)
                } else {
                    0
                };
                let ni_cap = if incomplete_single && fast_elapsed_ms < 500 {
                    Some(rem_budget_ms(parsed.timeout_ms).map_or(1_500, |r| r.min(1_500)))
                } else if flag_names.len() > 1 {
                    Some(
                        rem_budget_ms(parsed.timeout_ms)
                            .map_or(2_000, |r| r.saturating_sub(split_reserve).min(2_000)),
                    )
                } else {
                    rem_budget_ms(parsed.timeout_ms).map(|r| r.saturating_sub(split_reserve))
                };
                let skip_duplicate_ni = status != Z3Status::TimedOut && fast_elapsed_ms < 1_800;
                if !skip_duplicate_ni
                    && ni_cap.is_none_or(|c| c >= 200)
                    && let Some((ni_status, ni_single)) =
                        session.retry_whole_vc_non_incremental(&parsed, flag_names.len(), ni_cap)
                {
                    status = ni_status;
                    incomplete_single = ni_single;
                }
                let inc_cap =
                    rem_budget_ms(parsed.timeout_ms).map(|r| r.saturating_sub(split_reserve));
                if (status == Z3Status::Unknown || incomplete_single)
                    && !(incomplete_single && fast_elapsed_ms < 500)
                    && inc_cap.is_none_or(|c| c >= 200)
                    && let Some((inc_status, inc_single)) =
                        session.retry_whole_vc_incremental(&parsed, flag_names.len(), inc_cap)
                {
                    status = inc_status;
                    incomplete_single = inc_single;
                }
            }
        } else if !fast_capped
            && (status == Z3Status::Unknown || incomplete_single)
            && rem_budget_ms(parsed.timeout_ms).is_none_or(|r| r >= 200)
            && let Some((inc_status, inc_single)) = session.retry_whole_vc_incremental(
                &parsed,
                flag_names.len(),
                rem_budget_ms(parsed.timeout_ms),
            )
        {
            status = inc_status;
            incomplete_single = inc_single;
        }
        if (status == Z3Status::Unknown || incomplete_single)
            && parsed.rlimit == 0
            && !has_explicit_arith_solver(&parsed.options)
            && parsed.body.contains("Real")
            && rem_budget_ms(parsed.timeout_ms).is_none_or(|r| r >= 200)
        {
            let cap = rem_budget_ms(parsed.timeout_ms).map_or(2_000, |r| r.min(2_000));
            if check_smt2_with_arith_solver_6(&parsed.body, &parsed.options, cap, None) {
                status = Z3Status::Unsat;
                incomplete_single = false;
            }
        }

        let mut failing_flags = Vec::new();
        let mut split_rlimit = 0_u64;
        let mut split_first_ce: Option<String> = None;
        if status == Z3Status::Sat && !flag_names.is_empty() {
            failing_flags = if incomplete_single {
                vec![0]
            } else {
                eval_model_failing_flags(&session.solver, flag_names)
            };
        } else if matches!(
            status,
            Z3Status::Unknown | Z3Status::TimedOut | Z3Status::OutOfResource
        ) && flag_names.len() > 1
            && rem_budget_ms(parsed.timeout_ms).is_none_or(|r| r >= 200)
            && let Some(base_body) = strip_trailing_goal_assert(&parsed.body)
        {
            used_split = true;
            let split_cap_ms = rem_budget_ms(parsed.timeout_ms).unwrap_or(parsed.timeout_ms);
            let split_out = session.eval_split_flags(
                base_body,
                &parsed.options,
                split_cap_ms,
                flag_names,
                extract_counterexample,
            );
            split_rlimit = split_out.rlimit;
            split_first_ce = split_out.first_ce;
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
            split_first_ce.or_else(|| {
                session.extract_vc_counterexample(
                    &parsed,
                    flag_names,
                    incomplete_single,
                    used_split,
                    &failing_flags,
                )
            })
        } else {
            None
        };

        let resource_count = if used_split {
            split_rlimit
        } else {
            read_rlimit_count(&session.solver)
        };

        Z3EvalOutput {
            status,
            failing_flags,
            resource_count,
            error_detail,
            counterexample,
            from_incomplete: incomplete_single,
        }
    }

    /// Evaluate a single verification condition directly via native Z3 AST construction.
    ///
    /// Mirrors [`Self::eval_vc`] semantics inside a fresh thread-local Z3 context.
    ///
    /// # Errors
    /// Returns [`AstBridgeFallback`] if solver parameter setup fails, the VC uses an unsupported
    /// construct, or the check times out.
    #[allow(clippy::too_many_lines)]
    pub fn eval_vc_ast(
        &mut self,
        all_decls: &[BoogieDecl],
        plan: &VcPlan,
        pruned: &PrunedDecls<'_>,
        flag_names: &[String],
        opts: &DafnyOptions,
    ) -> Result<Z3EvalOutput, AstBridgeFallback> {
        let timeout_ms = plan
            .time_limit
            .or(opts.verification_time_limit)
            .map_or(0, |secs| secs.saturating_mul(1000));
        let has_exists = plan_has_exists(plan);
        let vc_start = Instant::now();
        let rem_budget_ms = |limit: u64| -> Option<u64> {
            if limit == 0 {
                return None;
            }
            let elapsed = u64::try_from(vc_start.elapsed().as_millis()).unwrap_or(u64::MAX);
            Some(limit.saturating_sub(elapsed))
        };
        let mut solver = Solver::new();
        let fast_capped = timeout_ms == 0 || timeout_ms >= 10_000;
        let params = build_ast_params(
            initial_ast_timeout_ms(fast_capped, timeout_ms),
            opts.disable_nonlinear_arithmetic,
            opts.random_seed,
        );
        if solver.set_params(&params).is_err() {
            return Err(AstBridgeFallback);
        }
        AstEnv::load_standalone_vc(all_decls, plan, pruned, &solver)?;
        let raw_status = match solver.check() {
            SatResult::Unsat => Z3Status::Unsat,
            SatResult::Sat => Z3Status::Sat,
            SatResult::Unknown => Z3Status::Unknown,
        };
        let fast_elapsed_ms = u64::try_from(vc_start.elapsed().as_millis()).unwrap_or(u64::MAX);
        let mut error_detail = None;
        let mut used_split = false;
        let (mut status, mut incomplete_single) = if raw_status == Z3Status::Unknown {
            map_unknown_reason(&solver, flag_names.len(), 0)
        } else {
            (raw_status, false)
        };
        if status == Z3Status::TimedOut {
            return Err(AstBridgeFallback);
        }

        let fast_unknown_multi =
            flag_names.len() > 1 && matches!(status, Z3Status::Unknown) && fast_elapsed_ms < 500;
        let large_multi_timeout = flag_names.len() > 8
            && matches!(status, Z3Status::TimedOut | Z3Status::Unknown)
            && !fast_unknown_multi;

        let retry_ast = |incremental: bool, cap_ms: Option<u64>, s: &mut Solver| {
            *s = Solver::new();
            let p = build_ast_params(cap_ms, opts.disable_nonlinear_arithmetic, opts.random_seed);
            if s.set_params(&p).is_err() {
                return None;
            }
            if incremental {
                s.push();
            }
            if AstEnv::load_standalone_vc(all_decls, plan, pruned, s).is_err() {
                return None;
            }
            Some(match s.check() {
                SatResult::Unsat => (Z3Status::Unsat, false),
                SatResult::Sat => (Z3Status::Sat, false),
                SatResult::Unknown => map_unknown_reason(s, flag_names.len(), 0),
            })
        };

        if fast_capped && !large_multi_timeout {
            if (matches!(status, Z3Status::Unknown | Z3Status::TimedOut) || incomplete_single)
                && !has_exists
                && rem_budget_ms(timeout_ms).is_none_or(|r| r >= 200)
                && let Some((inc_status, inc_single)) = retry_ast(
                    true,
                    Some(rem_budget_ms(timeout_ms).map_or(2_000, |r| r.min(2_000))),
                    &mut solver,
                )
            {
                status = inc_status;
                incomplete_single = inc_single;
            }
            if !fast_unknown_multi
                && (matches!(status, Z3Status::Unknown | Z3Status::TimedOut) || incomplete_single)
                && (timeout_ms > 0 || flag_names.len() <= 1)
            {
                let split_reserve = if flag_names.len() > 1 && timeout_ms > 0 {
                    (timeout_ms / 4).clamp(1_500, 4_000).min(timeout_ms / 2)
                } else {
                    0
                };
                let ni_cap = if incomplete_single && fast_elapsed_ms < 500 {
                    Some(rem_budget_ms(timeout_ms).map_or(1_500, |r| r.min(1_500)))
                } else if flag_names.len() > 1 {
                    Some(
                        rem_budget_ms(timeout_ms)
                            .map_or(2_000, |r| r.saturating_sub(split_reserve).min(2_000)),
                    )
                } else {
                    rem_budget_ms(timeout_ms).map(|r| r.saturating_sub(split_reserve))
                };
                let skip_duplicate_ni = status != Z3Status::TimedOut && fast_elapsed_ms < 1_800;
                if !skip_duplicate_ni
                    && ni_cap.is_none_or(|c| c >= 200)
                    && let Some((ni_status, ni_single)) = retry_ast(false, ni_cap, &mut solver)
                {
                    status = ni_status;
                    incomplete_single = ni_single;
                }
                let inc_cap = rem_budget_ms(timeout_ms).map(|r| r.saturating_sub(split_reserve));
                if (status == Z3Status::Unknown || incomplete_single)
                    && !(incomplete_single && fast_elapsed_ms < 500)
                    && inc_cap.is_none_or(|c| c >= 200)
                    && let Some((inc_status, inc_single)) = retry_ast(true, inc_cap, &mut solver)
                {
                    status = inc_status;
                    incomplete_single = inc_single;
                }
            }
        } else if !fast_capped
            && (status == Z3Status::Unknown || incomplete_single)
            && rem_budget_ms(timeout_ms).is_none_or(|r| r >= 200)
            && let Some((inc_status, inc_single)) =
                retry_ast(true, rem_budget_ms(timeout_ms), &mut solver)
        {
            status = inc_status;
            incomplete_single = inc_single;
        }

        if (status == Z3Status::Unknown || incomplete_single)
            && plan_uses_real(plan, pruned)
            && rem_budget_ms(timeout_ms).is_none_or(|r| r >= 200)
        {
            let cap = rem_budget_ms(timeout_ms).map_or(2_000, |r| r.min(2_000));
            if check_ast_with_arith_solver_6(all_decls, plan, pruned, opts, cap, None) {
                status = Z3Status::Unsat;
                incomplete_single = false;
            }
        }

        let mut failing_flags = Vec::new();
        let mut split_rlimit = 0_u64;
        let mut split_first_ce: Option<String> = None;
        if status == Z3Status::Sat && !flag_names.is_empty() {
            failing_flags =
                if incomplete_single || (flag_names.len() == 1 && !opts.extract_counterexample) {
                    vec![0]
                } else {
                    eval_model_failing_flags(&solver, flag_names)
                };
        } else if matches!(
            status,
            Z3Status::Unknown | Z3Status::TimedOut | Z3Status::OutOfResource
        ) && flag_names.len() > 1
            && rem_budget_ms(timeout_ms).is_none_or(|r| r >= 200)
        {
            used_split = true;
            let split_cap_ms = rem_budget_ms(timeout_ms).unwrap_or(timeout_ms);
            let mut session = VcSolver { solver };
            let split_out = session.eval_split_flags_ast(
                all_decls,
                plan,
                pruned,
                opts,
                split_cap_ms,
                flag_names,
                opts.extract_counterexample,
            )?;
            solver = session.solver;
            split_rlimit = split_out.rlimit;
            split_first_ce = split_out.first_ce;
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

        let counterexample = if status == Z3Status::Sat && opts.extract_counterexample {
            split_first_ce.or_else(|| {
                if incomplete_single {
                    if let Some(ce) = extract_model_counterexample(&solver) {
                        return Some(ce);
                    }
                    let fresh = Solver::new();
                    let ce_cap = Some(if timeout_ms > 0 {
                        timeout_ms.min(2_000)
                    } else {
                        2_000
                    });
                    let p = build_ast_params(
                        ce_cap,
                        opts.disable_nonlinear_arithmetic,
                        opts.random_seed,
                    );
                    if fresh.set_params(&p).is_ok()
                        && AstEnv::load_standalone_vc(all_decls, plan, pruned, &fresh).is_ok()
                    {
                        fresh.push();
                        let _ = fresh.check();
                        return extract_model_counterexample(&fresh);
                    }
                    return None;
                }
                if used_split
                    && let Some(&fidx) = failing_flags.first()
                    && let Some(flag_name) = flag_names.get(fidx)
                {
                    let fresh = Solver::new();
                    let ce_cap = Some(if timeout_ms > 0 {
                        timeout_ms.min(2_000)
                    } else {
                        2_000
                    });
                    let p = build_ast_params(
                        ce_cap,
                        opts.disable_nonlinear_arithmetic,
                        opts.random_seed,
                    );
                    if fresh.set_params(&p).is_ok()
                        && AstEnv::load_vc_base(all_decls, plan, pruned, &fresh).is_ok()
                    {
                        fresh.push();
                        fresh.assert(Bool::new_const(flag_name.as_str()));
                        let _ = fresh.check();
                        return extract_model_counterexample(&fresh);
                    }
                }
                extract_model_counterexample(&solver)
            })
        } else {
            None
        };

        let resource_count = if used_split {
            split_rlimit
        } else {
            read_rlimit_count(&solver)
        };

        if status == Z3Status::TimedOut {
            return Err(AstBridgeFallback);
        }

        Ok(Z3EvalOutput {
            status,
            failing_flags,
            resource_count,
            error_detail,
            counterexample,
            from_incomplete: incomplete_single,
        })
    }
}

impl VcSolver {
    fn extract_vc_counterexample(
        &mut self,
        parsed: &ParsedSmt2<'_>,
        flag_names: &[String],
        incomplete_single: bool,
        used_split: bool,
        failing_flags: &[usize],
    ) -> Option<String> {
        if incomplete_single {
            if let Some(ce) = extract_model_counterexample(&self.solver) {
                return Some(ce);
            }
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

    fn load_base(&mut self, base_body: &str, options: &[(&str, &str)]) -> bool {
        self.solver = make_smt_solver();
        let params = build_solver_params(&self.solver, options);
        if self.solver.set_params(&params).is_err() {
            return false;
        }
        self.solver.push();
        self.solver.load_smtlib2(base_body.as_bytes()).is_ok()
    }

    fn retry_whole_vc_non_incremental(
        &mut self,
        parsed: &ParsedSmt2<'_>,
        flag_count: usize,
        cap_ms: Option<u64>,
    ) -> Option<(Z3Status, bool)> {
        self.solver = make_smt_solver();
        let params = build_solver_params_with_timeout(&self.solver, &parsed.options, cap_ms);
        if self.solver.set_params(&params).is_err() {
            return None;
        }
        if self.solver.load_smtlib2(parsed.body.as_bytes()).is_err() {
            return None;
        }
        Some(match self.solver.check() {
            SatResult::Unsat => (Z3Status::Unsat, false),
            SatResult::Sat => (Z3Status::Sat, false),
            SatResult::Unknown => map_unknown_reason(&self.solver, flag_count, parsed.rlimit),
        })
    }

    fn retry_whole_vc_incremental(
        &mut self,
        parsed: &ParsedSmt2<'_>,
        flag_count: usize,
        cap_ms: Option<u64>,
    ) -> Option<(Z3Status, bool)> {
        self.solver = make_smt_solver();
        let params = build_solver_params_with_timeout(&self.solver, &parsed.options, cap_ms);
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

    #[allow(clippy::too_many_arguments)]
    fn eval_split_flags_ast(
        &mut self,
        all_decls: &[BoogieDecl],
        plan: &VcPlan,
        pruned: &PrunedDecls<'_>,
        opts: &DafnyOptions,
        timeout_ms: u64,
        flag_names: &[String],
        extract_ce: bool,
    ) -> Result<SplitEvalOutcome, AstBridgeFallback> {
        let mut rlimit = read_rlimit_count(&self.solver);
        let load_ast_base = |s: &mut Solver| -> bool {
            *s = Solver::new();
            let p = build_ast_params(None, opts.disable_nonlinear_arithmetic, opts.random_seed);
            if s.set_params(&p).is_err() {
                return false;
            }
            s.push();
            AstEnv::load_vc_base(all_decls, plan, pruned, s).is_ok()
        };
        let mut base_loaded = load_ast_base(&mut self.solver);
        if !base_loaded {
            return Err(AstBridgeFallback);
        }
        let per_vc_ms = if timeout_ms > 0 { timeout_ms } else { 5000 };
        let split_budget_ms = if flag_names.len() > 64 {
            per_vc_ms.saturating_mul(3).min(30_000)
        } else {
            per_vc_ms.saturating_mul(2).min(30_000)
        };
        let budget = SplitBudget {
            start: Instant::now(),
            limit: Duration::from_millis(split_budget_ms),
            per_vc_ms,
        };
        let mut failing = Vec::new();
        let mut first_err: Option<Z3Status> = None;
        let mut first_ce: Option<String> = None;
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
            let mut sub = self.eval_flag_range_ast(
                all_decls,
                plan,
                pruned,
                opts,
                flag_names,
                start,
                end,
                &mut base_loaded,
                budget,
                extract_ce && first_ce.is_none(),
            );
            failing.append(&mut sub.failing);
            if first_ce.is_none() {
                first_ce = sub.first_ce;
            }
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
        Ok(SplitEvalOutcome {
            result,
            rlimit,
            first_ce,
        })
    }

    #[allow(clippy::too_many_arguments, clippy::too_many_lines)]
    fn eval_flag_range_ast(
        &mut self,
        all_decls: &[BoogieDecl],
        plan: &VcPlan,
        pruned: &PrunedDecls<'_>,
        opts: &DafnyOptions,
        flag_names: &[String],
        start: usize,
        end: usize,
        base_loaded: &mut bool,
        budget: SplitBudget,
        capture_ce: bool,
    ) -> RangeEvalOutcome {
        if budget.start.elapsed() >= budget.limit {
            return RangeEvalOutcome::err(Z3Status::TimedOut);
        }
        if !*base_loaded {
            self.solver = Solver::new();
            let p = build_ast_params(None, opts.disable_nonlinear_arithmetic, opts.random_seed);
            if self.solver.set_params(&p).is_err() {
                return RangeEvalOutcome::err(Z3Status::Unknown);
            }
            self.solver.push();
            *base_loaded = AstEnv::load_vc_base(all_decls, plan, pruned, &self.solver).is_ok();
            if !*base_loaded {
                return RangeEvalOutcome::err(Z3Status::Unknown);
            }
        }
        let slice = flag_names.get(start..end).unwrap_or(&[]);
        if slice.is_empty() {
            return RangeEvalOutcome::ok(Vec::new(), None);
        }
        let rem_ms = budget.rem_ms();
        let large_vc = flag_names.len() > 64;
        let q_ms = if slice.len() > 1 {
            rem_ms.min(if large_vc { 350 } else { 1000 })
        } else {
            rem_ms.min(if large_vc { 400 } else { 1500 })
        };
        let params = build_ast_params(
            Some(q_ms),
            opts.disable_nonlinear_arithmetic,
            opts.random_seed,
        );
        let _ = self.solver.set_params(&params);
        self.solver.push();
        self.solver.assert(make_flag_or_expr(slice));
        let sub_status = match self.solver.check() {
            SatResult::Unsat => Z3Status::Unsat,
            SatResult::Sat => Z3Status::Sat,
            SatResult::Unknown => {
                let eff_len = if plan_uses_real(plan, pruned) {
                    slice.len().max(2)
                } else {
                    slice.len()
                };
                map_unknown_reason(&self.solver, eff_len, 0).0
            }
        };
        let model_ce = if capture_ce && sub_status == Z3Status::Sat && slice.len() == 1 {
            extract_model_counterexample(&self.solver)
        } else {
            None
        };
        if self.solver.pop(1).is_err() {
            *base_loaded = false;
        }

        match sub_status {
            Z3Status::Unsat => RangeEvalOutcome::ok(Vec::new(), None),
            Z3Status::Sat if slice.len() == 1 => RangeEvalOutcome::ok(vec![start], model_ce),
            _ if slice.len() > 1 => {
                if large_vc && !matches!(sub_status, Z3Status::Sat) {
                    *base_loaded = false;
                }
                let mid = start + slice.len() / 2;
                let mut found = Vec::new();
                let mut first_err: Option<Z3Status> = None;
                let mut first_ce: Option<String> = None;
                for (lo, hi) in [(start, mid), (mid, end)] {
                    if budget.start.elapsed() >= budget.limit {
                        if first_err.is_none() {
                            first_err = Some(Z3Status::TimedOut);
                        }
                        break;
                    }
                    let mut sub = self.eval_flag_range_ast(
                        all_decls,
                        plan,
                        pruned,
                        opts,
                        flag_names,
                        lo,
                        hi,
                        base_loaded,
                        budget,
                        capture_ce && first_ce.is_none(),
                    );
                    found.append(&mut sub.failing);
                    if first_ce.is_none() {
                        first_ce = sub.first_ce;
                    }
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
                    first_ce,
                }
            }
            other => {
                *base_loaded = false;
                if budget.start.elapsed() >= budget.limit {
                    return RangeEvalOutcome::err(Z3Status::TimedOut);
                }
                let fresh_ms = budget.rem_ms();
                if other == Z3Status::TimedOut
                    && slice.len() == 1
                    && plan_uses_real(plan, pruned)
                    && check_ast_with_arith_solver_6(
                        all_decls,
                        plan,
                        pruned,
                        opts,
                        fresh_ms.min(2_000),
                        Some(slice[0].as_str()),
                    )
                {
                    return RangeEvalOutcome::ok(Vec::new(), None);
                }
                self.solver = Solver::new();
                let params = build_ast_params(
                    Some(fresh_ms),
                    opts.disable_nonlinear_arithmetic,
                    opts.random_seed,
                );
                if self.solver.set_params(&params).is_err()
                    || AstEnv::load_vc_base(all_decls, plan, pruned, &self.solver).is_err()
                {
                    return RangeEvalOutcome::err(other);
                }
                self.solver.assert(make_flag_or_expr(slice));
                match self.solver.check() {
                    SatResult::Unsat => RangeEvalOutcome::ok(Vec::new(), None),
                    SatResult::Sat => {
                        let ce = if capture_ce {
                            extract_model_counterexample(&self.solver)
                        } else {
                            None
                        };
                        RangeEvalOutcome::ok(vec![start], ce)
                    }
                    SatResult::Unknown => {
                        let reason = self.solver.get_reason_unknown().unwrap_or_default();
                        if reason.contains("incomplete") {
                            if slice.len() == 1
                                && plan_uses_real(plan, pruned)
                                && check_ast_with_arith_solver_6(
                                    all_decls,
                                    plan,
                                    pruned,
                                    opts,
                                    fresh_ms.min(2_000),
                                    Some(slice[0].as_str()),
                                )
                            {
                                return RangeEvalOutcome::ok(Vec::new(), None);
                            }
                            let ce = if capture_ce {
                                extract_model_counterexample(&self.solver)
                            } else {
                                None
                            };
                            RangeEvalOutcome::ok(vec![start], ce)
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
    }

    fn eval_split_flags(
        &mut self,
        base_body: &str,
        options: &[(&str, &str)],
        timeout_ms: u64,
        flag_names: &[String],
        extract_ce: bool,
    ) -> SplitEvalOutcome {
        let mut rlimit = read_rlimit_count(&self.solver);
        let mut base_loaded = self.load_base(base_body, options);
        if !base_loaded {
            return SplitEvalOutcome {
                result: Err((Z3Status::Unknown, Vec::new())),
                rlimit,
                first_ce: None,
            };
        }
        let per_vc_ms = if timeout_ms > 0 { timeout_ms } else { 5000 };
        let split_budget_ms = if flag_names.len() > 64 {
            per_vc_ms.saturating_mul(3).min(30_000)
        } else {
            per_vc_ms.saturating_mul(2).min(30_000)
        };
        let budget = SplitBudget {
            start: Instant::now(),
            limit: Duration::from_millis(split_budget_ms),
            per_vc_ms,
        };
        let mut failing = Vec::new();
        let mut first_err: Option<Z3Status> = None;
        let mut first_ce: Option<String> = None;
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
                extract_ce && first_ce.is_none(),
            );
            failing.append(&mut sub.failing);
            if first_ce.is_none() {
                first_ce = sub.first_ce;
            }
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
        SplitEvalOutcome {
            result,
            rlimit,
            first_ce,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_flag_range(
        &mut self,
        base_body: &str,
        options: &[(&str, &str)],
        flag_names: &[String],
        start: usize,
        end: usize,
        base_loaded: &mut bool,
        budget: SplitBudget,
        capture_ce: bool,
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
            return RangeEvalOutcome::ok(Vec::new(), None);
        }
        let rem_ms = budget.rem_ms();
        let large_vc = flag_names.len() > 64;
        let q_ms = if slice.len() > 1 {
            rem_ms.min(if large_vc { 350 } else { 1000 })
        } else {
            rem_ms.min(if large_vc { 400 } else { 1500 })
        };
        let params = build_solver_params_with_timeout(&self.solver, options, Some(q_ms));
        let _ = self.solver.set_params(&params);
        self.solver.push();
        self.solver.assert(make_flag_or_expr(slice));
        let sub_status = match self.solver.check() {
            SatResult::Unsat => Z3Status::Unsat,
            SatResult::Sat => Z3Status::Sat,
            SatResult::Unknown => {
                let eff_len = if base_body.contains("Real") {
                    slice.len().max(2)
                } else {
                    slice.len()
                };
                map_unknown_reason(&self.solver, eff_len, 0).0
            }
        };
        let model_ce = if capture_ce && sub_status == Z3Status::Sat && slice.len() == 1 {
            extract_model_counterexample(&self.solver)
        } else {
            None
        };
        if self.solver.pop(1).is_err() {
            *base_loaded = false;
        }

        match sub_status {
            Z3Status::Unsat => RangeEvalOutcome::ok(Vec::new(), None),
            Z3Status::Sat if slice.len() == 1 => RangeEvalOutcome::ok(vec![start], model_ce),
            _ if slice.len() > 1 => {
                if large_vc && !matches!(sub_status, Z3Status::Sat) {
                    *base_loaded = false;
                }
                let mid = start + slice.len() / 2;
                let mut found = Vec::new();
                let mut first_err: Option<Z3Status> = None;
                let mut first_ce: Option<String> = None;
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
                        capture_ce && first_ce.is_none(),
                    );
                    found.append(&mut sub.failing);
                    if first_ce.is_none() {
                        first_ce = sub.first_ce;
                    }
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
                    first_ce,
                }
            }
            other => {
                *base_loaded = false;
                self.eval_single_flag_fresh(
                    base_body, options, slice, start, other, budget, capture_ce,
                )
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_single_flag_fresh(
        &mut self,
        base_body: &str,
        options: &[(&str, &str)],
        slice: &[String],
        flag_idx: usize,
        warm_status: Z3Status,
        budget: SplitBudget,
        capture_ce: bool,
    ) -> RangeEvalOutcome {
        if budget.start.elapsed() >= budget.limit {
            return RangeEvalOutcome::err(Z3Status::TimedOut);
        }
        let fresh_ms = budget.rem_ms();
        if warm_status == Z3Status::TimedOut
            && slice.len() == 1
            && !has_explicit_arith_solver(options)
            && base_body.contains("Real")
            && check_smt2_with_arith_solver_6(
                base_body,
                options,
                fresh_ms.min(2_000),
                Some(slice[0].as_str()),
            )
        {
            return RangeEvalOutcome::ok(Vec::new(), None);
        }
        self.solver = make_smt_solver();
        let params = build_solver_params_with_timeout(&self.solver, options, Some(fresh_ms));
        if self.solver.set_params(&params).is_err() {
            return RangeEvalOutcome::err(warm_status);
        }
        if self.solver.load_smtlib2(base_body.as_bytes()).is_err() {
            return RangeEvalOutcome::err(warm_status);
        }
        self.solver.assert(make_flag_or_expr(slice));
        match self.solver.check() {
            SatResult::Unsat => RangeEvalOutcome::ok(Vec::new(), None),
            SatResult::Sat => {
                let ce = if capture_ce {
                    extract_model_counterexample(&self.solver)
                } else {
                    None
                };
                RangeEvalOutcome::ok(vec![flag_idx], ce)
            }
            SatResult::Unknown => {
                let reason = self.solver.get_reason_unknown().unwrap_or_default();
                if reason.contains("incomplete") {
                    if slice.len() == 1
                        && !has_explicit_arith_solver(options)
                        && base_body.contains("Real")
                        && check_smt2_with_arith_solver_6(
                            base_body,
                            options,
                            fresh_ms.min(2_000),
                            Some(slice[0].as_str()),
                        )
                    {
                        return RangeEvalOutcome::ok(Vec::new(), None);
                    }
                    let ce = if capture_ce {
                        extract_model_counterexample(&self.solver)
                    } else {
                        None
                    };
                    RangeEvalOutcome::ok(vec![flag_idx], ce)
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cached_solver_params_contains_core_keys() {
        with_dafny_z3_context(|| {
            let solver = make_smt_solver();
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
            let solver = make_smt_solver();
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
    fn initial_ast_timeout_preserves_short_time_limit() {
        assert_eq!(initial_ast_timeout_ms(true, 0), Some(2_000));
        assert_eq!(initial_ast_timeout_ms(true, 30_000), Some(2_000));
        assert_eq!(initial_ast_timeout_ms(false, 5_000), Some(5_000));
        assert_eq!(initial_ast_timeout_ms(false, 0), None);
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
