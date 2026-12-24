use std::cmp::Reverse;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use bayleaf_core::DafnyOptions;
use bayleaf_vc::{PrunedDecls, VcPlan, VerificationCondition};

use crate::ast_bridge::AstEnv;
use crate::cache::{CachedVcVerdict, DeclHashCache, UnsatCache};
use crate::cancel::{current_token, is_cancelled, with_inherited_token};
use crate::inproc::{
    InProcZ3Worker, check_status, inproc_z3_version, read_rlimit_count, set_ast_params,
    with_batch_z3_context, with_dafny_z3_context,
};
use z3::Solver;

/// Resource cap for one disjunctive batch check. A batch that needs more is
/// cheaper to split into its members than to keep searching.
const BATCH_RLIMIT: u32 = 2_000_000;

fn batch_limits(time_limit: Option<u64>) -> QueryLimits {
    QueryLimits {
        rlimit: BATCH_RLIMIT,
        timeout_ms: time_limit
            .filter(|&secs| secs > 0)
            .map(|secs| u32::try_from(secs.saturating_mul(1000)).unwrap_or(u32::MAX)),
    }
}
use crate::strategy::QueryLimits;
use crate::z3::{Z3EvalOutput, Z3Status, Z3Worker, query_z3_version};
use crate::{SolverVerdict, VcSolveResult};

#[derive(Debug, Clone)]
pub struct SolveReport {
    pub verdict: SolverVerdict,
    pub results: Vec<VcSolveResult>,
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
    if count == 0 {
        return Vec::new();
    }
    let next_pos = AtomicUsize::new(0);
    let slots: Vec<OnceLock<T>> = (0..count).map(|_| OnceLock::new()).collect();
    run_workers(choose_worker_count(opts, count), || {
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

/// The batches of the calling worker, with their indices.
///
/// A worker keeps one solver for its batches, and a solver remembers earlier work. Each batch
/// therefore has a fixed worker and position, which do not depend on thread timing.
fn own_batches<'a>(
    batches: &'a [bayleaf_vc::VcBatch],
    next_worker: &AtomicUsize,
    worker_count: usize,
) -> impl Iterator<Item = (usize, &'a bayleaf_vc::VcBatch)> {
    let first = next_worker.fetch_add(1, Ordering::Relaxed);
    batches.iter().enumerate().skip(first).step_by(worker_count)
}

/// Check one batch on the warm preamble solver when possible, else standalone.
fn check_batch_smt2(
    shared_solver: &mut Option<Solver>,
    shared_preamble: &str,
    batch: &bayleaf_vc::VcBatch,
    limits: QueryLimits,
) -> (Z3Status, u64) {
    let standalone = || InProcZ3Worker::check_batch(&batch.smt2, limits);
    if batch.uses_shared
        && !batch.smt2_delta.is_empty()
        && let Some(solver) = shared_solver.as_ref()
    {
        InProcZ3Worker::check_batch_on_solver(solver, &batch.smt2_delta, limits).unwrap_or_else(
            || {
                *shared_solver = InProcZ3Worker::load_shared_preamble(shared_preamble);
                standalone()
            },
        )
    } else {
        standalone()
    }
}

/// Solve disjunctive VC batches in parallel, reusing a pre-loaded `shared_preamble`
/// solver per worker thread via `push`/`pop` for every batch with `uses_shared`.
#[must_use]
#[allow(clippy::too_many_lines)]
pub fn solve_vc_batches_with_preamble(
    batches: &[bayleaf_vc::VcBatch],
    shared_preamble: &str,
    opts: &DafnyOptions,
) -> Vec<BatchSolveResult> {
    if batches.is_empty() {
        return Vec::new();
    }
    let external_z3 = explicit_external_z3(opts);
    if let Some(ref p) = external_z3
        && !p.exists()
    {
        return vec![BatchSolveResult::UNSOLVED; batches.len()];
    }
    let worker_count = choose_batch_worker_count(opts, batches.len());
    let next_worker = AtomicUsize::new(0);
    let slots = vec![OnceLock::new(); batches.len()];
    let ext_path = external_z3.as_deref();
    let limits = batch_limits(opts.verification_time_limit);

    let run_worker = || {
        if let Some(z3_path) = ext_path {
            let mut worker: Option<Z3Worker> = None;
            for (idx, batch) in own_batches(batches, &next_worker, worker_count) {
                let started = Instant::now();
                if worker.is_none() {
                    worker = Z3Worker::spawn(z3_path, opts.strict_fresh_solver).ok();
                }
                let res = worker.as_mut().map_or(BatchSolveResult::UNSOLVED, |w| {
                    let (status, resource_count) = w.check_batch(&batch.smt2, BATCH_RLIMIT);
                    BatchSolveResult {
                        status,
                        duration_micros: elapsed_micros(started),
                        resource_count,
                    }
                });
                let _ = slots[idx].set(res);
            }
        } else {
            with_batch_z3_context(|| {
                let mut shared_solver = InProcZ3Worker::load_shared_preamble(shared_preamble);
                for (idx, batch) in own_batches(batches, &next_worker, worker_count) {
                    let started = Instant::now();
                    let (status, resource_count) =
                        check_batch_smt2(&mut shared_solver, shared_preamble, batch, limits);
                    let _ = slots[idx].set(BatchSolveResult {
                        status,
                        duration_micros: elapsed_micros(started),
                        resource_count,
                    });
                }
            });
        }
    };
    run_workers(worker_count, run_worker);

    slots
        .into_iter()
        .map(|s| s.into_inner().unwrap_or(BatchSolveResult::UNSOLVED))
        .collect()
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
#[allow(clippy::too_many_lines)]
pub fn solve_vcs_detailed(vcs: &[VerificationCondition], opts: &DafnyOptions) -> SolveReport {
    if let Some(log_path) = &opts.solver_log {
        let mut combined = String::new();
        for vc in vcs {
            combined.push_str("; --- ");
            combined.push_str(&vc.name);
            combined.push_str(" ---\n");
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

    if vcs.is_empty() {
        return SolveReport {
            verdict: SolverVerdict::Unsat,
            results: Vec::new(),
        };
    }

    let external_z3 = explicit_external_z3(opts);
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
        };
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
        run_vc_worker(vcs, &order, &next_pos, &slots, &cache, ext_path, opts);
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
    }
}

/// Drain `order`, answering each VC from the cache, external Z3, or in-process Z3.
pub(crate) fn run_vc_worker(
    vcs: &[VerificationCondition],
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
        let eval = ext_path.map_or_else(
            || {
                // Fresh context per VC keeps Z3 search deterministic regardless of
                // worker scheduling and avoids re-running non-Unsat VCs twice.
                Ok(with_dafny_z3_context(|| {
                    InProcZ3Worker::new().eval_vc(
                        &vc.smt2,
                        &vc.flag_names,
                        opts.extract_counterexample,
                    )
                }))
            },
            |z3_path| {
                worker
                    .take()
                    .map_or_else(|| Z3Worker::spawn(z3_path, opts.strict_fresh_solver), Ok)
                    .map(|warm| {
                        worker.insert(warm).eval_vc(
                            &vc.smt2,
                            &vc.flag_names,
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

/// Summary returned by [`solve_vc_batches_ast`].
#[derive(Debug, Clone)]
pub struct AstBatchOutcome {
    pub results: Vec<BatchSolveResult>,
    pub ast_ok: usize,
    pub ast_fallback: usize,
}

/// Summary returned by [`solve_vcs_detailed_ast`].
#[derive(Debug, Clone)]
pub struct AstVcDetailedOutcome {
    /// `Some(res)` for VCs solved natively via Z3 AST (or structural cache); `None` for VCs requiring SMT-LIB2 fallback.
    pub results: Vec<Option<VcSolveResult>>,
    pub ast_ok: usize,
    pub ast_fallback: usize,
    pub cache_hits: usize,
    pub cache_misses: usize,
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
    vc_indices
        .iter()
        .map(|&vc_idx| {
            let (plan, pruned) = prepared.plan_and_pruned(vc_idx)?;
            let key = cache.structural_key_for(plan, pruned, &decl_hashes);
            let cached = cache.lookup_cached(&key, allow_sat)?;
            Some(VcSolveResult::from_cached(vc_idx, cached, 0))
        })
        .collect()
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
    for &(vc_idx, rlimit) in entries {
        if let Some((plan, pruned)) = prepared.plan_and_pruned(vc_idx)
            && plan.resource_limit.is_none()
        {
            let key = cache.structural_key_for(plan, pruned, &decl_hashes);
            cache.store_unsat(&key, rlimit);
        }
    }
}

/// Returns `true` when the options allow authoritative native Z3 AST solving.
#[must_use]
pub fn can_use_ast_path(opts: &DafnyOptions) -> bool {
    explicit_external_z3(opts).is_none()
        && !opts.strict_fresh_solver
        && opts.solver_log.is_none()
        && opts.solver_options.is_empty()
        && opts.boogie_options.is_empty()
        && opts.resource_limit.is_none()
}

/// Solve disjunctive VC batches directly via native Z3 AST construction with persistent
/// per-worker shared-preamble solvers, falling back to SMT-LIB2 on unsupported constructs.
#[must_use]
#[allow(clippy::too_many_lines)]
pub fn solve_vc_batches_ast(
    prepared: &bayleaf_vc::PreparedVerification<'_>,
    opts: &DafnyOptions,
) -> AstBatchOutcome {
    let batches = &prepared.batches;
    if batches.is_empty() {
        return AstBatchOutcome {
            results: Vec::new(),
            ast_ok: 0,
            ast_fallback: 0,
        };
    }
    if !can_use_ast_path(opts) {
        let results = solve_vc_batches_with_preamble(batches, &prepared.shared_preamble, opts);
        return AstBatchOutcome {
            results,
            ast_ok: 0,
            ast_fallback: batches.len(),
        };
    }
    let all_decls = prepared.boogie_decls();
    let core_decl_count = prepared.core_decl_count();
    let shared_indices = prepared.shared_indices();
    let worker_count = choose_batch_worker_count(opts, batches.len());
    let next_worker = AtomicUsize::new(0);
    let ast_ok_count = AtomicUsize::new(0);
    let ast_fb_count = AtomicUsize::new(0);
    let slots = vec![OnceLock::new(); batches.len()];

    let run_worker = || {
        with_batch_z3_context(|| {
            let mut shared_ctx: Option<(Solver, AstEnv<'_>)> = if shared_indices.is_empty() {
                None
            } else {
                let s = Solver::new();
                if set_ast_params(&s, batch_limits(None), opts) {
                    AstEnv::build_shared(all_decls, shared_indices, &s)
                        .ok()
                        .map(|env| (s, env))
                } else {
                    None
                }
            };
            let mut smt_fallback_solver: Option<Solver> = None;

            for (idx, batch) in own_batches(batches, &next_worker, worker_count) {
                let started = Instant::now();
                let items_opt: Option<Vec<(&VcPlan, &PrunedDecls<'_>)>> = batch
                    .vc_indices
                    .iter()
                    .map(|&vi| prepared.plan_and_pruned(vi))
                    .collect();
                let all_eligible = !shared_indices.is_empty()
                    && batch
                        .vc_indices
                        .iter()
                        .all(|&vi| prepared.is_eligible_shared(vi));
                let any_custom_rlimit = items_opt
                    .as_ref()
                    .is_some_and(|items| items.iter().any(|(p, _)| p.resource_limit.is_some()));
                let limits = batch_limits(
                    items_opt
                        .as_ref()
                        .and_then(|items| items.first())
                        .and_then(|(p, _)| p.time_limit)
                        .or(opts.verification_time_limit),
                );

                let mut solved: Option<(Z3Status, u64)> = None;
                if let Some(ref items) = items_opt
                    && !any_custom_rlimit
                {
                    if all_eligible && let Some((ref solver, ref mut env)) = shared_ctx {
                        if set_ast_params(solver, limits, opts) {
                            solver.push();
                            let asserted = env
                                .assert_delta_batch(all_decls, items, core_decl_count, solver)
                                .is_ok();
                            if asserted {
                                solved = Some((check_status(solver), read_rlimit_count(solver)));
                            }
                            let pop_ok = solver.pop(1).is_ok();
                            env.end_delta_frame();
                            if !pop_ok {
                                shared_ctx = None;
                            }
                        }
                    } else {
                        let fresh = Solver::new();
                        if set_ast_params(&fresh, limits, opts)
                            && let Ok(mut env) = AstEnv::build_shared(all_decls, &[], &fresh)
                            && env
                                .assert_delta_batch(all_decls, items, core_decl_count, &fresh)
                                .is_ok()
                        {
                            solved = Some((check_status(&fresh), read_rlimit_count(&fresh)));
                        }
                    }
                }

                let (status, resource_count) = solved.map_or_else(
                    || {
                        ast_fb_count.fetch_add(1, Ordering::Relaxed);
                        if batch.smt2.is_empty() {
                            return (Z3Status::Unknown, 0);
                        }
                        if batch.uses_shared
                            && !batch.smt2_delta.is_empty()
                            && smt_fallback_solver.is_none()
                        {
                            smt_fallback_solver =
                                InProcZ3Worker::load_shared_preamble(&prepared.shared_preamble);
                        }
                        check_batch_smt2(
                            &mut smt_fallback_solver,
                            &prepared.shared_preamble,
                            batch,
                            limits,
                        )
                    },
                    |pair| {
                        ast_ok_count.fetch_add(1, Ordering::Relaxed);
                        pair
                    },
                );

                let _ = slots[idx].set(BatchSolveResult {
                    status,
                    duration_micros: elapsed_micros(started),
                    resource_count,
                });
            }
        });
    };
    run_workers(worker_count, run_worker);

    let results = slots
        .into_iter()
        .map(|s| s.into_inner().unwrap_or(BatchSolveResult::UNSOLVED))
        .collect();
    AstBatchOutcome {
        results,
        ast_ok: ast_ok_count.load(Ordering::Relaxed),
        ast_fallback: ast_fb_count.load(Ordering::Relaxed),
    }
}

/// Authoritative single-pass native Z3 AST solving for individual VCs.
///
/// Each VC runs in a fresh thread-local Z3 context (using `models=false` when
/// `flag_names.len() <= 1 && !opts.extract_counterexample`, else `models=true`).
/// Returns `None` for any VC that requires SMT-LIB2 fallback.
#[must_use]
#[allow(clippy::too_many_lines)]
pub fn solve_vcs_detailed_ast(
    prepared: &bayleaf_vc::PreparedVerification<'_>,
    vc_indices: &[usize],
    opts: &DafnyOptions,
) -> AstVcDetailedOutcome {
    if vc_indices.is_empty() || !can_use_ast_path(opts) {
        return AstVcDetailedOutcome {
            results: vec![None; vc_indices.len()],
            ast_ok: 0,
            ast_fallback: vc_indices.len(),
            cache_hits: 0,
            cache_misses: 0,
        };
    }
    let all_decls = prepared.boogie_decls();
    let cache = UnsatCache::new(&inproc_z3_version(), opts);
    let decl_hashes = DeclHashCache::new(all_decls);
    let allow_sat = !opts.extract_counterexample;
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

    let run_worker = || {
        while !is_cancelled() {
            let pos = next_pos.fetch_add(1, Ordering::Relaxed);
            let Some(&local_idx) = order.get(pos) else {
                break;
            };
            let vc_idx = vc_indices[local_idx];
            let started = Instant::now();
            let Some((plan, pruned)) = prepared.plan_and_pruned(vc_idx) else {
                fb_cnt.fetch_add(1, Ordering::Relaxed);
                continue;
            };
            if plan.resource_limit.is_some() {
                fb_cnt.fetch_add(1, Ordering::Relaxed);
                continue;
            }
            let cache_key = cache
                .is_enabled()
                .then(|| cache.structural_key_for(plan, pruned, &decl_hashes));
            if let Some(ref k) = cache_key {
                if let Some(cached) = cache.lookup_cached(k, allow_sat) {
                    hit_cnt.fetch_add(1, Ordering::Relaxed);
                    let res = VcSolveResult::from_cached(vc_idx, cached, elapsed_micros(started));
                    let _ = slots[local_idx].set(res);
                    continue;
                }
                miss_cnt.fetch_add(1, Ordering::Relaxed);
            }
            let flag_names = &prepared.vcs[vc_idx].flag_names;
            let need_models = flag_names.len() > 1 || opts.extract_counterexample;
            let eval_res = if need_models {
                with_dafny_z3_context(|| {
                    InProcZ3Worker::new().eval_vc_ast(all_decls, plan, pruned, flag_names, opts)
                })
            } else {
                with_batch_z3_context(|| {
                    InProcZ3Worker::new().eval_vc_ast(all_decls, plan, pruned, flag_names, opts)
                })
            };
            match eval_res {
                Ok(eval) => {
                    ok_cnt.fetch_add(1, Ordering::Relaxed);
                    if let Some(ref k) = cache_key
                        && eval.error_detail.is_none()
                        && !is_cancelled()
                    {
                        if eval.status == Z3Status::Unsat {
                            cache.store_unsat(k, eval.resource_count);
                        } else if eval.status == Z3Status::Sat && allow_sat && !eval.from_incomplete
                        {
                            cache.store_sat(k, &eval.failing_flags, eval.resource_count);
                        }
                    }
                    let res = VcSolveResult::from_eval(vc_idx, eval, elapsed_micros(started));
                    let _ = slots[local_idx].set(res);
                }
                Err(_) => {
                    fb_cnt.fetch_add(1, Ordering::Relaxed);
                }
            }
        }
    };
    run_workers(worker_count, run_worker);

    let results = slots.into_iter().map(OnceLock::into_inner).collect();
    AstVcDetailedOutcome {
        results,
        ast_ok: ok_cnt.load(Ordering::Relaxed),
        ast_fallback: fb_cnt.load(Ordering::Relaxed),
        cache_hits: hit_cnt.load(Ordering::Relaxed),
        cache_misses: miss_cnt.load(Ordering::Relaxed),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
