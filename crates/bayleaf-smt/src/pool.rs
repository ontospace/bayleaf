use std::borrow::Cow;
use std::cmp::Reverse;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use bayleaf_core::DafnyOptions;
use bayleaf_vc::VerificationCondition;

use crate::cache::{CachedVcVerdict, DeclHashCache, UnsatCache};
use crate::cancel::{current_token, is_cancelled, with_inherited_token};
use crate::checks::Checks;
use crate::inproc::{
    InProcZ3Worker, SharedPreambleSession, inproc_z3_version, with_batch_z3_context,
    with_dafny_z3_context,
};

/// Resource cap for one disjunctive batch check. A batch that needs more is
/// cheaper to split into its members than to keep searching.
const BATCH_RLIMIT: u32 = 2_000_000;
/// Resource cap for one shared-preamble `(push) <delta> (check-sat) (pop)` fast check.
const SHARED_FAST_RLIMIT: u32 = 150_000;
/// Wall-clock cap (ms) for one shared-preamble fast check so hard/failing VCs bail immediately.
const SHARED_FAST_TIMEOUT_MS: u32 = 150;
/// Resource cap for one polarity-pure backward WP fast check.
const WP_FAST_RLIMIT: u32 = 10_000_000;
/// Wall-clock cap (ms) for one polarity-pure backward WP fast check.
const WP_FAST_TIMEOUT_MS: u32 = 2_500;

use crate::strategy::QueryLimits;
use crate::z3::{Z3EvalOutput, Z3Status, Z3Worker, query_z3_version};
use crate::{SolverVerdict, VcSolveResult};

#[derive(Debug, Clone)]
pub struct SolveReport {
    pub verdict: SolverVerdict,
    pub results: Vec<VcSolveResult>,
    pub parameter_errors: Vec<crate::prover_options::ParameterError>,
}

#[derive(Debug, Clone, Copy)]
pub struct BatchSolveResult {
    pub status: Z3Status,
    pub duration_micros: u64,
    pub resource_count: u64,
}

impl BatchSolveResult {
    /// Placeholder for a batch no solver answered.
    const UNSOLVED: Self = Self {
        status: Z3Status::Unknown,
        duration_micros: 0,
        resource_count: 0,
    };
}

impl VcSolveResult {
    const fn unsolved(vc_index: usize, error_detail: String, duration_micros: u64) -> Self {
        Self {
            vc_index,
            status: Z3Status::Unknown,
            failing_assertions: Vec::new(),
            duration_micros,
            resource_count: 0,
            error_detail: Some(error_detail),
            counterexample: None,
            unsat_core: Vec::new(),
        }
    }

    fn from_eval(vc_index: usize, eval: Z3EvalOutput, duration_micros: u64) -> Self {
        Self {
            vc_index,
            status: eval.status,
            failing_assertions: eval.failing_flags,
            duration_micros,
            resource_count: eval.resource_count,
            error_detail: eval.error_detail,
            counterexample: eval.counterexample,
            unsat_core: eval.unsat_core,
        }
    }

    fn from_cached(vc_index: usize, cached: CachedVcVerdict, duration_micros: u64) -> Self {
        let (status, failing_assertions, resource_count) = match cached {
            CachedVcVerdict::Unsat { resource_count } => {
                (Z3Status::Unsat, Vec::new(), resource_count)
            }
            CachedVcVerdict::Sat {
                failing_assertions,
                resource_count,
            } => (Z3Status::Sat, failing_assertions, resource_count),
        };
        Self {
            vc_index,
            status,
            failing_assertions,
            duration_micros,
            resource_count,
            error_detail: None,
            counterexample: None,
            unsat_core: Vec::new(),
        }
    }
}

fn elapsed_micros(started: Instant) -> u64 {
    u64::try_from(started.elapsed().as_micros()).unwrap_or(u64::MAX)
}

/// Stack size for threads that lower or prove expressions, which recurse on expression depth.
/// This is the usual size for a main thread; the default for other threads is only 2 MiB.
pub const WORKER_STACK_BYTES: usize = 8 * 1024 * 1024;

/// Run `worker` on `count` threads, inline when only one is needed.
fn run_workers(count: usize, worker: impl Fn() + Sync) {
    if count == 1 {
        worker();
    } else {
        let token = current_token();
        std::thread::scope(|scope| {
            let mut started = 0_usize;
            for _ in 0..count {
                let thread = std::thread::Builder::new()
                    .stack_size(WORKER_STACK_BYTES)
                    .spawn_scoped(scope, || with_inherited_token(token.as_ref(), &worker));
                started += usize::from(thread.is_ok());
            }
            // The workers share one queue, so any one of them can do all of the work.
            if started == 0 {
                worker();
            }
        });
    }
}

/// Run `job` for every index below `count` on the threads that `--cores` allows, returning
/// results in index order. Each thread builds its own `state` with `init`.
pub fn parallel_map_with<S, T: Send + Sync>(
    opts: &DafnyOptions,
    count: usize,
    init: impl Fn() -> S + Sync,
    job: impl Fn(&mut S, usize) -> T + Sync,
) -> Vec<T> {
    map_on_workers(choose_worker_count(opts, count), count, init, job)
}

/// [`parallel_map_with`] on at most `worker_count` threads.
fn map_on_workers<S, T: Send + Sync>(
    worker_count: usize,
    count: usize,
    init: impl Fn() -> S + Sync,
    job: impl Fn(&mut S, usize) -> T + Sync,
) -> Vec<T> {
    if count == 0 {
        return Vec::new();
    }
    let next_pos = AtomicUsize::new(0);
    let slots: Vec<OnceLock<T>> = (0..count).map(|_| OnceLock::new()).collect();
    run_workers(worker_count, || {
        let mut state = init();
        loop {
            let idx = next_pos.fetch_add(1, Ordering::Relaxed);
            let Some(slot) = slots.get(idx) else {
                break;
            };
            let _ = slot.set(job(&mut state, idx));
        }
    });
    slots.into_iter().filter_map(OnceLock::into_inner).collect()
}

fn explicit_external_z3(opts: &DafnyOptions) -> Option<PathBuf> {
    opts.solver_path
        .clone()
        .or_else(|| std::env::var_os("BAYLEAF_Z3_PATH").map(PathBuf::from))
}

/// Return the Z3 version string matching the solver selected by `opts`.
#[must_use]
pub fn active_z3_version(opts: &DafnyOptions) -> String {
    explicit_external_z3(opts)
        .as_deref()
        .filter(|p| p.exists())
        .map_or_else(inproc_z3_version, query_z3_version)
}

/// Solve verification conditions in parallel (LPT longest-VC-first) using a warm Z3 worker pool
/// and sound `unsat`-only disk cache.
#[must_use]
pub fn solve_vcs_detailed(vcs: &[VerificationCondition], opts: &DafnyOptions) -> SolveReport {
    solve_queries(vcs, &[], opts)
}

pub(crate) struct Projections {
    order: Option<String>,
    control: Option<bayleaf_vc::smt2_control::Query>,
}

/// Use the same diagnostic query with and without a solver log. Keep the
/// order-only proof attempt and the complete replay query separate.
pub(super) fn solve_prepared_queries(
    prepared: &bayleaf_vc::PreparedVerification<'_>,
    opts: &DafnyOptions,
) -> SolveReport {
    if !can_use_cast_control(opts) {
        return solve_vcs_detailed(&prepared.vcs, opts);
    }
    let use_order = opts.solver_log.is_some() && can_use_inproc_wp(opts);
    let projections: Vec<_> = (0..prepared.vcs.len())
        .map(|idx| Projections {
            order: use_order
                .then(|| prepared.vc_fp_order_smt2(idx, opts))
                .flatten(),
            control: prepared.cast_control_query(idx, opts),
        })
        .collect();
    solve_queries(&prepared.vcs, &projections, opts)
}

fn log_queries(vcs: &[VerificationCondition], projections: &[Projections], opts: &DafnyOptions) {
    if let Some(log_path) = &opts.solver_log {
        let mut combined = String::new();
        for (idx, vc) in vcs.iter().enumerate() {
            combined.push_str("; --- ");
            combined.push_str(&vc.name);
            combined.push_str(" ---\n");
            if let Some(query) = projections.get(idx).and_then(|p| p.control.as_ref()) {
                combined.push_str("; Labelled IEEE condition for unresolved assertions\n");
                combined.push_str(&query.script);
                combined.push_str("(reset)\n; Complete IEEE query\n");
            }
            if let Some(order) = projections.get(idx).and_then(|p| p.order.as_ref()) {
                combined
                    .push_str("; Floating-point order projection, only unsat proves the goal\n");
                combined.push_str(order);
                combined.push_str("(reset)\n; Complete IEEE query\n");
            }
            combined.push_str(&vc.smt2);
            combined.push('\n');
        }
        if let Err(err) = write_solver_log(log_path, &combined) {
            eprintln!(
                "Warning: failed writing --solver-log to '{}': {err}",
                log_path.display()
            );
        }
    }
}

fn solve_queries(
    vcs: &[VerificationCondition],
    projections: &[Projections],
    opts: &DafnyOptions,
) -> SolveReport {
    log_queries(vcs, projections, opts);
    if vcs.is_empty() {
        return SolveReport {
            verdict: SolverVerdict::Unsat,
            results: Vec::new(),
            parameter_errors: Vec::new(),
        };
    }

    let external_z3 = explicit_external_z3(opts);
    if let Some(error) = &opts.solver_option_error {
        return SolveReport {
            verdict: SolverVerdict::Unknown,
            parameter_errors: Vec::new(),
            results: (0..vcs.len())
                .map(|idx| VcSolveResult::unsolved(idx, error.clone(), 0))
                .collect(),
        };
    }
    if let Some(ref p) = external_z3
        && !p.exists()
    {
        let results = vcs
            .iter()
            .enumerate()
            .map(|(idx, _)| {
                let detail = format!("Z3 executable not found: '{}'", p.display());
                VcSolveResult::unsolved(idx, detail, 0)
            })
            .collect();
        return SolveReport {
            verdict: SolverVerdict::Unknown,
            results,
            parameter_errors: Vec::new(),
        };
    }

    if external_z3.is_none() {
        let parameter_errors = crate::prover_options::validate(opts);
        if let Some(error) = parameter_errors.first() {
            return SolveReport {
                verdict: SolverVerdict::Unknown,
                results: (0..vcs.len())
                    .map(|idx| VcSolveResult::unsolved(idx, error.detail.clone(), 0))
                    .collect(),
                parameter_errors,
            };
        }
    }
    let z3_version = external_z3
        .as_deref()
        .map_or_else(inproc_z3_version, query_z3_version);
    let cache = UnsatCache::new(&z3_version, opts);

    // LPT order: longest SMT2 first so long tails start immediately.
    let mut order: Vec<usize> = (0..vcs.len()).collect();
    order.sort_by_key(|&i| Reverse(vcs[i].smt2.len()));

    let worker_count = choose_worker_count(opts, vcs.len());
    let next_pos = AtomicUsize::new(0);
    let slots = vec![OnceLock::new(); vcs.len()];
    let ext_path = external_z3.as_deref();
    run_workers(worker_count, || {
        run_vc_worker(
            (vcs, projections),
            &order,
            &next_pos,
            &slots,
            &cache,
            ext_path,
            opts,
        );
    });

    let mut results = Vec::with_capacity(vcs.len());
    let mut overall = SolverVerdict::Unsat;
    for (idx, slot) in slots.into_iter().enumerate() {
        let item = slot
            .into_inner()
            .unwrap_or_else(|| VcSolveResult::unsolved(idx, "missing VC result".to_owned(), 0));
        match item.status {
            Z3Status::Unsat => {}
            Z3Status::Sat => overall = SolverVerdict::Sat,
            Z3Status::TimedOut | Z3Status::OutOfResource | Z3Status::Unknown => {
                if overall == SolverVerdict::Unsat {
                    overall = SolverVerdict::Unknown;
                }
            }
        }
        results.push(item);
    }

    SolveReport {
        verdict: overall,
        results,
        parameter_errors: Vec::new(),
    }
}

/// Check one proof-only query without constructing a model. A failed attempt
/// leaves the exact solver the remainder of this VC's original time budget.
fn check_wp(
    script: &str,
    opts: &DafnyOptions,
    time_limit: Option<u64>,
    vc_index: usize,
    started: Instant,
) -> Option<VcSolveResult> {
    let rlimit = opts
        .resource_limit
        .and_then(|r| (r > 0).then(|| u32::try_from(r).unwrap_or(u32::MAX)))
        .unwrap_or(WP_FAST_RLIMIT);
    // A diagnostic attempt on this same VC may already have spent
    // part of the user's deadline.
    let elapsed_ms = u64::try_from(started.elapsed().as_millis()).unwrap_or(u64::MAX);
    let cap = opts
        .effective_verification_time_limit(time_limit)
        .map_or(WP_FAST_TIMEOUT_MS, |s| {
            u32::try_from(s.saturating_mul(1000).saturating_sub(elapsed_ms))
                .unwrap_or(u32::MAX)
                .min(WP_FAST_TIMEOUT_MS)
        });
    if cap == 0 {
        return None;
    }
    let limits = QueryLimits {
        rlimit,
        timeout_ms: Some(cap),
    };
    let (status, resource_count) =
        with_batch_z3_context(|| InProcZ3Worker::check_batch(script, limits));
    (status == Z3Status::Unsat && !is_cancelled()).then(|| VcSolveResult {
        vc_index,
        status,
        failing_assertions: Vec::new(),
        duration_micros: elapsed_micros(started),
        resource_count,
        error_detail: None,
        counterexample: None,
        unsat_core: Vec::new(),
    })
}

/// Drain `order`, answering each VC from the cache, external Z3, or in-process Z3.
pub(crate) fn run_vc_worker(
    (vcs, projections): (&[VerificationCondition], &[Projections]),
    order: &[usize],
    next_pos: &AtomicUsize,
    slots: &[OnceLock<VcSolveResult>],
    cache: &UnsatCache,
    ext_path: Option<&Path>,
    opts: &DafnyOptions,
) {
    let mut worker: Option<Z3Worker> = None;
    while !is_cancelled() {
        let pos = next_pos.fetch_add(1, Ordering::Relaxed);
        let Some(&vc_idx) = order.get(pos) else {
            break;
        };
        let vc = &vcs[vc_idx];
        let started = Instant::now();
        let cache_key = cache.is_enabled().then(|| cache.key_for(&vc.smt2));
        if let Some(resource_count) = cache_key.as_deref().and_then(|k| cache.lookup_unsat(k)) {
            let cached = CachedVcVerdict::Unsat { resource_count };
            let res = VcSolveResult::from_cached(vc_idx, cached, elapsed_micros(started));
            let _ = slots[vc_idx].set(res);
            continue;
        }
        let control = projections.get(vc_idx).and_then(|p| p.control.as_ref());
        if let Some(query) = control
            && let Some(result) = crate::inproc_control::unresolved(query, vc_idx, started)
        {
            let _ = slots[vc_idx].set(result);
            continue;
        }
        let projection = projections.get(vc_idx).and_then(|p| p.order.as_deref());
        if let Some(script) = projection
            && let Some(result) = check_wp(script, opts, vc.time_limit, vc_idx, started)
        {
            let _ = slots[vc_idx].set(result);
            continue;
        }
        let parts_smt2 = || (!vc.parts.smt2.is_empty()).then(|| vc.parts.smt2.clone());
        let checks = Checks::with_parts(&vc.flag_names, &vc.parts, &parts_smt2);
        let eval = ext_path.map_or_else(
            || {
                // Fresh context per VC keeps Z3 search deterministic regardless of
                // worker scheduling and avoids re-running non-Unsat VCs twice.
                Ok(with_dafny_z3_context(|| {
                    InProcZ3Worker::new().eval_checks_with_started(
                        &vc.smt2,
                        &checks,
                        opts.extract_counterexample,
                        if projection.is_some() || control.is_some() {
                            started
                        } else {
                            Instant::now()
                        },
                    )
                }))
            },
            |z3_path| {
                worker
                    .take()
                    .map_or_else(|| Z3Worker::spawn(z3_path, opts.strict_fresh_solver), Ok)
                    .map(|warm| {
                        worker.insert(warm).eval_checks(
                            &vc.smt2,
                            &checks,
                            opts.extract_counterexample,
                        )
                    })
            },
        );
        let res = match eval {
            Ok(eval) => {
                if let Some(ref k) = cache_key
                    && eval.status == Z3Status::Unsat
                    && eval.error_detail.is_none()
                    && !is_cancelled()
                {
                    cache.store_unsat(k, eval.resource_count);
                }
                VcSolveResult::from_eval(vc_idx, eval, elapsed_micros(started))
            }
            Err(err) => {
                let detail = format!("failed to spawn z3: {err}");
                VcSolveResult::unsolved(vc_idx, detail, elapsed_micros(started))
            }
        };
        let _ = slots[vc_idx].set(res);
    }
}

/// Batches are few and roughly even in cost, so run them all in one wave.
fn choose_batch_worker_count(opts: &DafnyOptions, total_batches: usize) -> usize {
    if opts.cores.is_some() {
        return choose_worker_count(opts, total_batches);
    }
    available_cpus().min(8).min(total_batches).max(1)
}

fn available_cpus() -> usize {
    std::thread::available_parallelism().map_or(4, std::num::NonZeroUsize::get)
}

fn choose_worker_count(opts: &DafnyOptions, total_vcs: usize) -> usize {
    let default_cpus = available_cpus();
    let requested = opts.cores.as_deref().map_or_else(
        || {
            let cap = if total_vcs <= 8 { 4 } else { 6 };
            default_cpus.min(cap)
        },
        |spec| {
            if let Some(pct_s) = spec.strip_suffix('%')
                && let Ok(pct) = pct_s.parse::<usize>()
            {
                return (default_cpus.saturating_mul(pct) / 100).max(1);
            }
            spec.parse::<usize>().unwrap_or(default_cpus).max(1)
        },
    );
    requested.min(total_vcs).max(1)
}

fn write_solver_log(path: &Path, content: &str) -> std::io::Result<()> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    fs::write(path, content)
}

/// Summary returned by [`solve_vcs_cached`].
#[derive(Debug, Clone)]
pub struct CachedSolveOutcome {
    /// `None` for a VC that needs [`solve_vcs_detailed`] (it has its own resource limit).
    pub results: Vec<Option<VcSolveResult>>,
    pub ast_ok: usize,
    pub ast_fallback: usize,
    pub cache_hits: usize,
    pub cache_misses: usize,
}

/// Context holding a single shared [`UnsatCache`] and [`DeclHashCache`] for one solve call.
pub struct StructuralCacheCtx<'a> {
    cache: UnsatCache,
    decl_hashes: Option<DeclHashCache<'a>>,
    allow_sat: bool,
    keys: Vec<OnceLock<Option<String>>>,
}

impl<'a> StructuralCacheCtx<'a> {
    /// Build a shared cache context for `decls` and `vc_count` VCs.
    #[must_use]
    pub fn new(
        decls: &'a [bayleaf_boogie::BoogieDecl],
        vc_count: usize,
        opts: &DafnyOptions,
    ) -> Self {
        let cache = UnsatCache::new(&inproc_z3_version(), opts);
        let decl_hashes = cache.is_enabled().then(|| DeclHashCache::new(decls));
        Self {
            cache,
            decl_hashes,
            allow_sat: !opts.extract_counterexample,
            keys: (0..vc_count).map(|_| OnceLock::new()).collect(),
        }
    }

    fn key_for(
        &self,
        prepared: &bayleaf_vc::PreparedVerification<'_>,
        vc_idx: usize,
    ) -> Option<&str> {
        let decl_hashes = self.decl_hashes.as_ref()?;
        self.keys
            .get(vc_idx)?
            .get_or_init(|| {
                let (plan, pruned) = prepared.plan_and_pruned(vc_idx)?;
                (plan.resource_limit.is_none())
                    .then(|| self.cache.structural_key_for(plan, pruned, decl_hashes))
            })
            .as_deref()
    }

    /// Look up cached verdicts for `vc_indices` in parallel using the shared cache context.
    #[must_use]
    pub fn lookup(
        &self,
        prepared: &bayleaf_vc::PreparedVerification<'_>,
        vc_indices: &[usize],
        opts: &DafnyOptions,
    ) -> Vec<Option<VcSolveResult>> {
        if self.decl_hashes.is_none() {
            return vec![None; vc_indices.len()];
        }
        map_on_workers(
            choose_worker_count(opts, vc_indices.len()),
            vc_indices.len(),
            || (),
            |(), pos| {
                let vc_idx = vc_indices[pos];
                let key = self.key_for(prepared, vc_idx)?;
                let cached = self.cache.lookup_cached(key, self.allow_sat)?;
                Some(VcSolveResult::from_cached(vc_idx, cached, 0))
            },
        )
    }

    /// Persist `Unsat` entries in parallel using the shared cache context and memoized keys.
    pub fn store_unsat(
        &self,
        prepared: &bayleaf_vc::PreparedVerification<'_>,
        entries: &[(usize, u64)],
        opts: &DafnyOptions,
    ) {
        if entries.is_empty()
            || self.decl_hashes.is_none()
            || !can_use_ast_path(opts)
            || is_cancelled()
        {
            return;
        }
        let _ = map_on_workers(
            choose_worker_count(opts, entries.len()),
            entries.len(),
            || (),
            |(), pos| {
                let (vc_idx, rlimit) = entries[pos];
                if let Some(key) = self.key_for(prepared, vc_idx) {
                    self.cache.store_unsat(key, rlimit);
                }
            },
        );
    }
}

/// Look up Tier 3 structural cache entries for `vc_indices` without invoking Z3.
#[must_use]
pub fn lookup_structural_vc_cache(
    prepared: &bayleaf_vc::PreparedVerification<'_>,
    vc_indices: &[usize],
    opts: &DafnyOptions,
) -> Vec<Option<VcSolveResult>> {
    let cache = UnsatCache::new(&inproc_z3_version(), opts);
    if !cache.is_enabled() {
        return vec![None; vc_indices.len()];
    }
    let decl_hashes = DeclHashCache::new(prepared.boogie_decls());
    let allow_sat = !opts.extract_counterexample;
    map_on_workers(
        choose_worker_count(opts, vc_indices.len()),
        vc_indices.len(),
        || (),
        |(), pos| {
            let vc_idx = vc_indices[pos];
            let (plan, pruned) = prepared.plan_and_pruned(vc_idx)?;
            let key = cache.structural_key_for(plan, pruned, &decl_hashes);
            let cached = cache.lookup_cached(&key, allow_sat)?;
            Some(VcSolveResult::from_cached(vc_idx, cached, 0))
        },
    )
}

/// Persist `Unsat` results discovered via disjunctive batching into the Tier 3 structural cache.
///
/// Like every cache write, this stores nothing once the solve was cancelled.
pub fn store_structural_vc_unsat(
    prepared: &bayleaf_vc::PreparedVerification<'_>,
    entries: &[(usize, u64)],
    opts: &DafnyOptions,
) {
    if entries.is_empty() || !can_use_ast_path(opts) || is_cancelled() {
        return;
    }
    let cache = UnsatCache::new(&inproc_z3_version(), opts);
    if !cache.is_enabled() {
        return;
    }
    let decl_hashes = DeclHashCache::new(prepared.boogie_decls());
    let _ = map_on_workers(
        choose_worker_count(opts, entries.len()),
        entries.len(),
        || (),
        |(), pos| {
            let (vc_idx, rlimit) = entries[pos];
            if let Some((plan, pruned)) = prepared.plan_and_pruned(vc_idx)
                && plan.resource_limit.is_none()
            {
                let key = cache.structural_key_for(plan, pruned, &decl_hashes);
                cache.store_unsat(&key, rlimit);
            }
        },
    );
}

/// Whether the options allow the default path: in-process Z3 and the structural cache.
#[must_use]
pub fn can_use_ast_path(opts: &DafnyOptions) -> bool {
    opts.solver_log.is_none() && can_use_inproc_wp(opts)
}

fn can_use_inproc_wp(opts: &DafnyOptions) -> bool {
    can_project(opts)
        // The WP, batch and complete scripts all emit this setting. CLI
        // parsing strips O:, while API callers may supply it directly.
        // Check every option, including earlier overridden settings.
        && opts.solver_options.iter().all(|option| {
            matches!(option.as_str(), "smt.arith.solver=6" | "O:smt.arith.solver=6")
        })
}

fn can_use_cast_control(opts: &DafnyOptions) -> bool {
    can_project(opts)
        && opts.solver_options.iter().all(|option| {
            matches!(
                option.as_str(),
                "smt.arith.solver=2"
                    | "O:smt.arith.solver=2"
                    | "smt.arith.solver=6"
                    | "O:smt.arith.solver=6"
            )
        })
}

fn can_project(opts: &DafnyOptions) -> bool {
    explicit_external_z3(opts).is_none()
        && opts.solver_option_error.is_none()
        && !opts.strict_fresh_solver
        && !opts.needs_unsat_cores()
        && opts.boogie_options.is_empty()
        && opts.resource_limit.is_none()
}

/// Try to prove each disjunctive batch of `prepared` with one capped check.
///
/// Every status except `Unsat` only means that the caller must solve the members one by one.
#[must_use]
pub fn solve_vc_batches(
    prepared: &bayleaf_vc::PreparedVerification<'_>,
    opts: &DafnyOptions,
) -> Vec<BatchSolveResult> {
    let batches = prepared.batches.as_slice();
    let external_z3 = explicit_external_z3(opts);
    if external_z3.as_ref().is_some_and(|path| !path.exists())
        || opts.solver_option_error.is_some()
        || (external_z3.is_none() && !crate::prover_options::validate(opts).is_empty())
    {
        return vec![BatchSolveResult::UNSOLVED; batches.len()];
    }
    map_on_workers(
        choose_batch_worker_count(opts, batches.len()),
        batches.len(),
        || None::<Z3Worker>,
        |worker, idx| {
            let batch = &batches[idx];
            let started = Instant::now();
            let plans = || {
                let plan_of = |&vc_idx| prepared.plan_and_pruned(vc_idx).map(|(plan, _)| plan);
                batch.vc_indices.iter().filter_map(plan_of)
            };
            let smt2 = if !batch.smt2.is_empty() {
                Cow::Borrowed(batch.smt2.as_str())
            } else if plans().any(|plan| plan.resource_limit.is_some()) {
                return BatchSolveResult::UNSOLVED;
            } else if let Some(smt2) = prepared.batch_smt2(batch, opts) {
                Cow::Owned(smt2)
            } else {
                return BatchSolveResult::UNSOLVED;
            };
            let (status, resource_count) = if let Some(z3_path) = external_z3.as_deref() {
                if worker.is_none() {
                    *worker = Z3Worker::spawn(z3_path, opts.strict_fresh_solver).ok();
                }
                let Some(worker) = worker else {
                    return BatchSolveResult::UNSOLVED;
                };
                worker.check_batch(&smt2, BATCH_RLIMIT)
            } else {
                let limits = QueryLimits {
                    rlimit: BATCH_RLIMIT,
                    timeout_ms: opts
                        .effective_verification_time_limit(
                            plans().next().and_then(|p| p.time_limit),
                        )
                        .map(|secs| u32::try_from(secs.saturating_mul(1000)).unwrap_or(u32::MAX)),
                };
                with_batch_z3_context(|| InProcZ3Worker::check_batch(&smt2, limits))
            };
            BatchSolveResult {
                status,
                duration_micros: elapsed_micros(started),
                resource_count,
            }
        },
    )
}

/// Solve single VCs in process, reusing a shared [`StructuralCacheCtx`].
#[must_use]
#[allow(clippy::too_many_lines)]
pub fn solve_vcs_cached_with(
    prepared: &bayleaf_vc::PreparedVerification<'_>,
    vc_indices: &[usize],
    opts: &DafnyOptions,
    cache_ctx: &StructuralCacheCtx,
    already_looked_up: bool,
) -> CachedSolveOutcome {
    if vc_indices.is_empty() || !can_use_ast_path(opts) {
        return CachedSolveOutcome {
            results: vec![None; vc_indices.len()],
            ast_ok: 0,
            ast_fallback: vc_indices.len(),
            cache_hits: 0,
            cache_misses: 0,
        };
    }
    let mut order: Vec<usize> = (0..vc_indices.len()).collect();
    order.sort_by_key(|&i| {
        Reverse(
            prepared
                .plan_and_pruned(vc_indices[i])
                .map_or(0, |(p, _)| p.bool_defs.len() + p.assertions.len()),
        )
    });

    let worker_count = choose_worker_count(opts, vc_indices.len());
    let next_pos = AtomicUsize::new(0);
    let ok_cnt = AtomicUsize::new(0);
    let fb_cnt = AtomicUsize::new(0);
    let hit_cnt = AtomicUsize::new(0);
    let miss_cnt = AtomicUsize::new(0);
    let slots = vec![OnceLock::new(); vc_indices.len()];

    // Sound Unsat-only fast path: share one parsed preamble per worker thread across >= 3 eligible VCs.
    let shared_eligible: Vec<usize> = vc_indices
        .iter()
        .enumerate()
        .filter_map(|(local_idx, &vc_idx)| {
            let (plan, _) = prepared.plan_and_pruned(vc_idx)?;
            (plan.resource_limit.is_none() && prepared.is_eligible_shared(vc_idx))
                .then_some(local_idx)
        })
        .collect();
    if opts.random_seed.is_none() && shared_eligible.len() >= 4 {
        let preamble = prepared.ensure_shared_preamble(opts);
        if !preamble.is_empty() {
            let shared_pos = AtomicUsize::new(0);
            let shared_workers = choose_worker_count(opts, shared_eligible.len());
            run_workers(shared_workers, || {
                with_batch_z3_context(|| {
                    let Some(mut session) = SharedPreambleSession::new(preamble) else {
                        return;
                    };
                    while !is_cancelled() {
                        let p = shared_pos.fetch_add(1, Ordering::Relaxed);
                        let Some(&local_idx) = shared_eligible.get(p) else {
                            break;
                        };
                        let vc_idx = vc_indices[local_idx];
                        let started = Instant::now();
                        let Some((plan, _)) = prepared.plan_and_pruned(vc_idx) else {
                            continue;
                        };
                        let cache_key = cache_ctx.key_for(prepared, vc_idx);
                        if !already_looked_up
                            && let Some(k) = cache_key
                            && let Some(cached) = cache_ctx.cache.lookup_cached(k, false)
                        {
                            hit_cnt.fetch_add(1, Ordering::Relaxed);
                            let res =
                                VcSolveResult::from_cached(vc_idx, cached, elapsed_micros(started));
                            let _ = slots[local_idx].set(res);
                            continue;
                        }
                        let Some(delta) = prepared.vc_delta_smt2(vc_idx) else {
                            continue;
                        };
                        let timeout_ms = Some(
                            opts.effective_verification_time_limit(plan.time_limit)
                                .map_or(SHARED_FAST_TIMEOUT_MS, |s| {
                                    u32::try_from(s.saturating_mul(1000))
                                        .unwrap_or(u32::MAX)
                                        .min(SHARED_FAST_TIMEOUT_MS)
                                }),
                        );
                        let limits = QueryLimits {
                            rlimit: SHARED_FAST_RLIMIT,
                            timeout_ms,
                        };
                        if let Some(rlimit) = session.try_unsat(&delta, limits) {
                            ok_cnt.fetch_add(1, Ordering::Relaxed);
                            if !already_looked_up && cache_key.is_some() {
                                miss_cnt.fetch_add(1, Ordering::Relaxed);
                            }
                            if let Some(k) = cache_key
                                && !is_cancelled()
                            {
                                cache_ctx.cache.store_unsat(k, rlimit);
                            }
                            let _ = slots[local_idx].set(VcSolveResult {
                                vc_index: vc_idx,
                                status: Z3Status::Unsat,
                                failing_assertions: Vec::new(),
                                duration_micros: elapsed_micros(started),
                                resource_count: rlimit,
                                error_detail: None,
                                counterexample: None,
                                unsat_core: Vec::new(),
                            });
                        }
                    }
                });
            });
        }
    }

    let run_worker = || {
        while !is_cancelled() {
            let pos = next_pos.fetch_add(1, Ordering::Relaxed);
            let Some(&local_idx) = order.get(pos) else {
                break;
            };
            if slots[local_idx].get().is_some() {
                continue;
            }
            let vc_idx = vc_indices[local_idx];
            let started = Instant::now();
            let Some((plan, _)) = prepared.plan_and_pruned(vc_idx) else {
                fb_cnt.fetch_add(1, Ordering::Relaxed);
                continue;
            };
            if plan.resource_limit.is_some() {
                fb_cnt.fetch_add(1, Ordering::Relaxed);
                continue;
            }
            let cache_key = cache_ctx.key_for(prepared, vc_idx);
            // A failed check is stored by its number, so the key must also have the parts.
            let sat_key = || {
                let base = cache_key?;
                let decl_hashes = cache_ctx.decl_hashes.as_ref()?;
                let Some((parts, pruned)) = prepared.parts_and_pruned(vc_idx) else {
                    return Some(base.to_owned());
                };
                let parts_key = cache_ctx
                    .cache
                    .structural_key_for(parts, &pruned, decl_hashes);
                Some(cache_ctx.cache.key_for(&format!("{base} {parts_key}")))
            };
            if let Some(k) = cache_key {
                let has_parts = plan.parts.is_some();
                let cached = (!already_looked_up)
                    .then(|| {
                        cache_ctx
                            .cache
                            .lookup_cached(k, cache_ctx.allow_sat && !has_parts)
                            .or_else(|| {
                                let key = (cache_ctx.allow_sat && has_parts).then(sat_key)??;
                                cache_ctx.cache.lookup_cached(&key, true)
                            })
                    })
                    .flatten();
                if let Some(cached) = cached {
                    hit_cnt.fetch_add(1, Ordering::Relaxed);
                    let res = VcSolveResult::from_cached(vc_idx, cached, elapsed_micros(started));
                    let _ = slots[local_idx].set(res);
                    continue;
                }
                miss_cnt.fetch_add(1, Ordering::Relaxed);
            }
            let vc = &prepared.vcs[vc_idx];
            if let Some(query) = prepared.cast_control_query(vc_idx, opts)
                && let Some(result) = crate::inproc_control::unresolved(&query, vc_idx, started)
            {
                ok_cnt.fetch_add(1, Ordering::Relaxed);
                let _ = slots[local_idx].set(result);
                continue;
            }
            // Fast path: try the polarity-pure backward WP query first with a bounded cap and
            // no model generation. Only `Unsat` short-circuits; anything else falls back to
            // `strategy::solve` so assertion splitting and user limits keep exact Dafny semantics.
            let wp = prepared
                .vc_fp_order_smt2(vc_idx, opts)
                .or_else(|| prepared.vc_wp_smt2(vc_idx, opts));
            if let Some(result) = wp
                .as_deref()
                .and_then(|script| check_wp(script, opts, plan.time_limit, vc_idx, started))
            {
                ok_cnt.fetch_add(1, Ordering::Relaxed);
                if let Some(k) = cache_key
                    && !is_cancelled()
                {
                    cache_ctx.cache.store_unsat(k, result.resource_count);
                }
                let _ = slots[local_idx].set(result);
                continue;
            }
            let parts_smt2 = || prepared.parts_smt2(vc_idx, opts);
            let checks = Checks::with_parts(&vc.flag_names, &vc.parts, &parts_smt2);
            let Some(smt2) = prepared.vc_smt2(vc_idx, opts) else {
                fb_cnt.fetch_add(1, Ordering::Relaxed);
                continue;
            };
            let extract_ce = opts.extract_counterexample;
            let eval = with_dafny_z3_context(|| {
                InProcZ3Worker::new().eval_checks_with_started(&smt2, &checks, extract_ce, started)
            });
            ok_cnt.fetch_add(1, Ordering::Relaxed);
            if let Some(k) = cache_key
                && eval.error_detail.is_none()
                && !is_cancelled()
            {
                if eval.status == Z3Status::Unsat {
                    cache_ctx.cache.store_unsat(k, eval.resource_count);
                } else if eval.status == Z3Status::Sat && cache_ctx.allow_sat && !eval.uncertain {
                    let key = sat_key().unwrap_or_else(|| k.to_owned());
                    cache_ctx
                        .cache
                        .store_sat(&key, &eval.failing_flags, eval.resource_count);
                }
            }
            let res = VcSolveResult::from_eval(vc_idx, eval, elapsed_micros(started));
            let _ = slots[local_idx].set(res);
        }
    };
    run_workers(worker_count, run_worker);

    let results = slots.into_iter().map(OnceLock::into_inner).collect();
    CachedSolveOutcome {
        results,
        ast_ok: ok_cnt.load(Ordering::Relaxed),
        ast_fallback: fb_cnt.load(Ordering::Relaxed),
        cache_hits: hit_cnt.load(Ordering::Relaxed),
        cache_misses: miss_cnt.load(Ordering::Relaxed),
    }
}

/// Solve single VCs in process, with the structural cache.
///
/// Each VC runs on the first solver of a new Z3 context, as in a new Z3 process.
#[must_use]
pub fn solve_vcs_cached(
    prepared: &bayleaf_vc::PreparedVerification<'_>,
    vc_indices: &[usize],
    opts: &DafnyOptions,
) -> CachedSolveOutcome {
    let cache_ctx = StructuralCacheCtx::new(prepared.boogie_decls(), prepared.vcs.len(), opts);
    solve_vcs_cached_with(prepared, vc_indices, opts, &cache_ctx, false)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn explicit_solver_six_preserves_the_wp_gate_and_user_options() {
        let mut opts = bayleaf_core::parse_cli_args([
            "verify",
            "--unicode-char:false",
            "--allow-deprecation",
            "--solver-option=O:smt.arith.solver=6",
            "sample.dfy",
        ])
        .expect("ordinary verification flags");
        let inproc = explicit_external_z3(&opts).is_none();
        assert_eq!(can_use_ast_path(&opts), inproc);
        assert_eq!(opts.solver_options, ["smt.arith.solver=6"]);
        opts.solver_options.push("O:smt.arith.solver=6".into());
        assert_eq!(can_use_ast_path(&opts), inproc);
        opts.solver_log = Some("queries.smt2".into());
        assert_eq!(can_use_inproc_wp(&opts), inproc);
        assert!(!can_use_ast_path(&opts));

        for other in [
            "smt.arith.solver=2",
            "O:smt.arith.solver=3",
            "arith.solver=6",
            "smt.arith.solver=60",
            "smt.random_seed=7",
            "rlimit=3",
            "timeout=1",
            "unknown",
            "",
        ] {
            opts.solver_options = vec![other.into()];
            assert!(!can_use_inproc_wp(&opts), "{other}");
            opts.solver_options.push("smt.arith.solver=6".into());
            assert!(!can_use_inproc_wp(&opts), "{other} before solver 6");
            opts.solver_options.reverse();
            assert!(!can_use_inproc_wp(&opts), "{other} after solver 6");
        }
    }

    #[test]
    fn explicit_solver_six_cannot_bypass_other_verification_modes() {
        let mut opts = DafnyOptions {
            solver_options: vec!["smt.arith.solver=6".into()],
            ..DafnyOptions::default()
        };
        opts.strict_fresh_solver = true;
        assert!(!can_use_inproc_wp(&opts));
        opts.strict_fresh_solver = false;
        opts.warn_contradictory_assumptions = true;
        assert!(!can_use_inproc_wp(&opts));
        opts.warn_contradictory_assumptions = false;
        opts.resource_limit = Some(1);
        assert!(!can_use_inproc_wp(&opts));
        opts.resource_limit = None;
        opts.boogie_options.push("/randomSeed:5".into());
        assert!(!can_use_inproc_wp(&opts));
        opts.boogie_options.clear();
        opts.solver_path = Some("explicit-z3".into());
        assert!(!can_use_inproc_wp(&opts));
    }

    #[test]
    fn parallel_map_keeps_index_order_and_honors_cores() {
        for (cores, max_states) in [("1", 1), ("4", 4)] {
            let opts = DafnyOptions {
                cores: Some(cores.to_owned()),
                ..DafnyOptions::default()
            };
            let states = AtomicUsize::new(0);
            let out = parallel_map_with(
                &opts,
                100,
                || states.fetch_add(1, Ordering::Relaxed),
                |_, idx| idx * 2,
            );
            assert_eq!(out, (0..100).map(|i| i * 2).collect::<Vec<_>>());
            assert!(states.into_inner() <= max_states, "cores={cores}");
        }
        let none: Vec<usize> = parallel_map_with(&DafnyOptions::default(), 0, || (), |(), idx| idx);
        assert_eq!(none, Vec::<usize>::new());
    }
}
