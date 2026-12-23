use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use bayleaf_core::DafnyOptions;
use bayleaf_vc::{PrunedDecls, VcPlan, VerificationCondition};

use crate::ast_bridge::AstEnv;
use crate::cache::{CachedVcVerdict, DeclHashCache, UnsatCache};
use crate::inproc::{
    InProcZ3Worker, build_ast_params, inproc_z3_version, read_rlimit_count, with_batch_z3_context,
    with_dafny_z3_context,
};
use z3::{SatResult, Solver};

/// Time cap for one disjunctive batch check. A batch that needs longer is
/// cheaper to split into its members than to keep searching.
const BATCH_CHECK_CAP_MS: u64 = 400;
use crate::z3::{Z3Status, Z3Worker, query_z3_version};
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

/// Solve disjunctive VC batches in parallel across the worker pool.
#[must_use]
pub fn solve_vc_batches(
    batches: &[bayleaf_vc::VcBatch],
    opts: &DafnyOptions,
) -> Vec<BatchSolveResult> {
    solve_vc_batches_with_preamble(batches, "", opts)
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
        return batches
            .iter()
            .map(|_| BatchSolveResult {
                status: Z3Status::Unknown,
                duration_micros: 0,
                resource_count: 0,
            })
            .collect();
    }
    let worker_count = choose_batch_worker_count(opts, batches.len());
    let next_pos = AtomicUsize::new(0);
    let slots: Vec<Mutex<Option<BatchSolveResult>>> =
        (0..batches.len()).map(|_| Mutex::new(None)).collect();
    let ext_path = external_z3.as_deref();
    let next_ref = &next_pos;
    let slots_ref = &slots;

    let run_worker = || {
        if let Some(z3_path) = ext_path {
            let mut worker: Option<Z3Worker> = None;
            loop {
                let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                let Some(batch) = batches.get(idx) else {
                    break;
                };
                let started = Instant::now();
                if worker.is_none() {
                    worker = Z3Worker::spawn(z3_path, opts.strict_fresh_solver).ok();
                }
                let res = worker.as_mut().map_or(
                    BatchSolveResult {
                        status: Z3Status::Unknown,
                        duration_micros: 0,
                        resource_count: 0,
                    },
                    |w| {
                        let eval = w.eval_vc(&batch.smt2, &[], false);
                        BatchSolveResult {
                            status: eval.status,
                            duration_micros: u64::try_from(started.elapsed().as_micros())
                                .unwrap_or(u64::MAX),
                            resource_count: eval.resource_count,
                        }
                    },
                );
                if let Ok(mut guard) = slots_ref[idx].lock() {
                    *guard = Some(res);
                }
            }
        } else {
            with_batch_z3_context(|| {
                let mut shared_solver = InProcZ3Worker::load_shared_preamble(shared_preamble);
                loop {
                    let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                    let Some(batch) = batches.get(idx) else {
                        break;
                    };
                    let started = Instant::now();
                    let (status, resource_count) = if batch.uses_shared
                        && !batch.smt2_delta.is_empty()
                        && let Some(ref solver) = shared_solver
                    {
                        InProcZ3Worker::check_batch_on_solver(
                            solver,
                            &batch.smt2_delta,
                            BATCH_CHECK_CAP_MS,
                        )
                        .unwrap_or_else(|| {
                            shared_solver = InProcZ3Worker::load_shared_preamble(shared_preamble);
                            InProcZ3Worker::new().check_batch(&batch.smt2, BATCH_CHECK_CAP_MS)
                        })
                    } else {
                        InProcZ3Worker::new().check_batch(&batch.smt2, BATCH_CHECK_CAP_MS)
                    };
                    let res = BatchSolveResult {
                        status,
                        duration_micros: u64::try_from(started.elapsed().as_micros())
                            .unwrap_or(u64::MAX),
                        resource_count,
                    };
                    if let Ok(mut guard) = slots_ref[idx].lock() {
                        *guard = Some(res);
                    }
                }
            });
        }
    };

    if worker_count == 1 {
        run_worker();
    } else {
        std::thread::scope(|scope| {
            for _ in 0..worker_count {
                scope.spawn(run_worker);
            }
        });
    }

    slots
        .into_iter()
        .map(|s| {
            s.into_inner().ok().flatten().unwrap_or(BatchSolveResult {
                status: Z3Status::Unknown,
                duration_micros: 0,
                resource_count: 0,
            })
        })
        .collect()
}

fn explicit_external_z3(opts: &DafnyOptions) -> Option<PathBuf> {
    if let Some(p) = &opts.solver_path {
        return Some(p.clone());
    }
    std::env::var_os("BAYLEAF_Z3_PATH").map(PathBuf::from)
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
            .map(|(idx, _)| VcSolveResult {
                vc_index: idx,
                status: Z3Status::Unknown,
                failing_assertions: Vec::new(),
                duration_micros: 0,
                resource_count: 0,
                error_detail: Some(format!("Z3 executable not found: '{}'", p.display())),
                counterexample: None,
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
    order.sort_by(|&a, &b| vcs[b].smt2.len().cmp(&vcs[a].smt2.len()));

    let worker_count = choose_worker_count(opts, vcs.len());
    let next_pos = AtomicUsize::new(0);
    let slots: Vec<Mutex<Option<VcSolveResult>>> =
        (0..vcs.len()).map(|_| Mutex::new(None)).collect();

    let ext_path = external_z3.as_deref();
    let order_ref = &order;
    let next_pos_ref = &next_pos;
    let slots_ref = &slots;
    let cache_ref = &cache;

    if worker_count == 1 {
        if let Some(z3_path) = ext_path {
            run_external_worker(
                z3_path,
                vcs,
                order_ref,
                next_pos_ref,
                slots_ref,
                cache_ref,
                opts,
            );
        } else {
            run_inproc_worker(vcs, order_ref, next_pos_ref, slots_ref, cache_ref, opts);
        }
    } else {
        std::thread::scope(|scope| {
            for _ in 0..worker_count {
                scope.spawn(move || {
                    if let Some(z3_path) = ext_path {
                        run_external_worker(
                            z3_path,
                            vcs,
                            order_ref,
                            next_pos_ref,
                            slots_ref,
                            cache_ref,
                            opts,
                        );
                    } else {
                        run_inproc_worker(vcs, order_ref, next_pos_ref, slots_ref, cache_ref, opts);
                    }
                });
            }
        });
    }

    let mut results = Vec::with_capacity(vcs.len());
    let mut overall = SolverVerdict::Unsat;
    for (idx, slot) in slots.into_iter().enumerate() {
        let item = slot
            .into_inner()
            .ok()
            .flatten()
            .unwrap_or_else(|| VcSolveResult {
                vc_index: idx,
                status: Z3Status::Unknown,
                failing_assertions: Vec::new(),
                duration_micros: 0,
                resource_count: 0,
                error_detail: Some("missing VC result".to_owned()),
                counterexample: None,
            });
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

fn run_inproc_worker(
    vcs: &[VerificationCondition],
    order: &[usize],
    next_pos: &AtomicUsize,
    slots: &[Mutex<Option<VcSolveResult>>],
    cache: &UnsatCache,
    opts: &DafnyOptions,
) {
    loop {
        let pos = next_pos.fetch_add(1, Ordering::Relaxed);
        let Some(&vc_idx) = order.get(pos) else {
            break;
        };
        let vc = &vcs[vc_idx];
        let started = Instant::now();
        let cache_key = cache.is_enabled().then(|| cache.key_for(&vc.smt2));
        let res = cache_key
            .as_deref()
            .and_then(|k| cache.lookup_unsat(k))
            .map_or_else(
                || {
                    // Fresh context per VC keeps Z3 search deterministic regardless of
                    // worker scheduling and avoids re-running non-Unsat VCs twice.
                    let eval = with_dafny_z3_context(|| {
                        InProcZ3Worker::new().eval_vc(
                            &vc.smt2,
                            &vc.flag_names,
                            opts.extract_counterexample,
                        )
                    });
                    if let Some(ref k) = cache_key
                        && eval.status == Z3Status::Unsat
                        && eval.error_detail.is_none()
                    {
                        cache.store_unsat(k, eval.resource_count);
                    }
                    VcSolveResult {
                        vc_index: vc_idx,
                        status: eval.status,
                        failing_assertions: eval.failing_flags,
                        duration_micros: u64::try_from(started.elapsed().as_micros())
                            .unwrap_or(u64::MAX),
                        resource_count: eval.resource_count,
                        error_detail: eval.error_detail,
                        counterexample: eval.counterexample,
                    }
                },
                |rlimit| VcSolveResult {
                    vc_index: vc_idx,
                    status: Z3Status::Unsat,
                    failing_assertions: Vec::new(),
                    duration_micros: u64::try_from(started.elapsed().as_micros())
                        .unwrap_or(u64::MAX),
                    resource_count: rlimit,
                    error_detail: None,
                    counterexample: None,
                },
            );
        if let Ok(mut guard) = slots[vc_idx].lock() {
            *guard = Some(res);
        }
    }
}

fn run_external_worker(
    z3_path: &Path,
    vcs: &[VerificationCondition],
    order: &[usize],
    next_pos: &AtomicUsize,
    slots: &[Mutex<Option<VcSolveResult>>],
    cache: &UnsatCache,
    opts: &DafnyOptions,
) {
    let mut worker: Option<Z3Worker> = None;
    loop {
        let pos = next_pos.fetch_add(1, Ordering::Relaxed);
        let Some(&vc_idx) = order.get(pos) else {
            break;
        };
        let vc = &vcs[vc_idx];
        let started = Instant::now();
        let cache_key = cache.is_enabled().then(|| cache.key_for(&vc.smt2));
        let res = if let Some(rlimit) = cache_key.as_deref().and_then(|k| cache.lookup_unsat(k)) {
            VcSolveResult {
                vc_index: vc_idx,
                status: Z3Status::Unsat,
                failing_assertions: Vec::new(),
                duration_micros: u64::try_from(started.elapsed().as_micros()).unwrap_or(u64::MAX),
                resource_count: rlimit,
                error_detail: None,
                counterexample: None,
            }
        } else {
            if worker.is_none() {
                match Z3Worker::spawn(z3_path, opts.strict_fresh_solver) {
                    Ok(w) => worker = Some(w),
                    Err(err) => {
                        let fail_res = VcSolveResult {
                            vc_index: vc_idx,
                            status: Z3Status::Unknown,
                            failing_assertions: Vec::new(),
                            duration_micros: u64::try_from(started.elapsed().as_micros())
                                .unwrap_or(u64::MAX),
                            resource_count: 0,
                            error_detail: Some(format!("failed to spawn z3: {err}")),
                            counterexample: None,
                        };
                        if let Ok(mut guard) = slots[vc_idx].lock() {
                            *guard = Some(fail_res);
                        }
                        continue;
                    }
                }
            }
            worker.as_mut().map_or_else(
                || VcSolveResult {
                    vc_index: vc_idx,
                    status: Z3Status::Unknown,
                    failing_assertions: Vec::new(),
                    duration_micros: 0,
                    resource_count: 0,
                    error_detail: Some("missing Z3 worker".to_owned()),
                    counterexample: None,
                },
                |w| {
                    let eval = w.eval_vc(&vc.smt2, &vc.flag_names, opts.extract_counterexample);
                    if let Some(ref k) = cache_key
                        && eval.status == Z3Status::Unsat
                        && eval.error_detail.is_none()
                    {
                        cache.store_unsat(k, eval.resource_count);
                    }
                    VcSolveResult {
                        vc_index: vc_idx,
                        status: eval.status,
                        failing_assertions: eval.failing_flags,
                        duration_micros: u64::try_from(started.elapsed().as_micros())
                            .unwrap_or(u64::MAX),
                        resource_count: eval.resource_count,
                        error_detail: eval.error_detail,
                        counterexample: eval.counterexample,
                    }
                },
            )
        };
        if let Ok(mut guard) = slots[vc_idx].lock() {
            *guard = Some(res);
        }
    }
}

/// Batches are few and roughly even in cost, so run them all in one wave.
fn choose_batch_worker_count(opts: &DafnyOptions, total_batches: usize) -> usize {
    if opts.cores.is_some() {
        return choose_worker_count(opts, total_batches);
    }
    let default_cpus = std::thread::available_parallelism().map_or(4, std::num::NonZeroUsize::get);
    default_cpus.min(8).min(total_batches).max(1)
}

fn choose_worker_count(opts: &DafnyOptions, total_vcs: usize) -> usize {
    let default_cpus = std::thread::available_parallelism().map_or(4, std::num::NonZeroUsize::get);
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
            match cache.lookup_cached(&key, allow_sat)? {
                CachedVcVerdict::Unsat { resource_count } => Some(VcSolveResult {
                    vc_index: vc_idx,
                    status: Z3Status::Unsat,
                    failing_assertions: Vec::new(),
                    duration_micros: 0,
                    resource_count,
                    error_detail: None,
                    counterexample: None,
                }),
                CachedVcVerdict::Sat {
                    failing_assertions,
                    resource_count,
                } => Some(VcSolveResult {
                    vc_index: vc_idx,
                    status: Z3Status::Sat,
                    failing_assertions,
                    duration_micros: 0,
                    resource_count,
                    error_detail: None,
                    counterexample: None,
                }),
            }
        })
        .collect()
}

/// Persist `Unsat` results discovered via disjunctive batching into the Tier 3 structural cache.
pub fn store_structural_vc_unsat(
    prepared: &bayleaf_vc::PreparedVerification<'_>,
    entries: &[(usize, u64)],
    opts: &DafnyOptions,
) {
    if entries.is_empty() || !can_use_ast_path(opts) {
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
    let next_pos = AtomicUsize::new(0);
    let ast_ok_count = AtomicUsize::new(0);
    let ast_fb_count = AtomicUsize::new(0);
    let slots: Vec<Mutex<Option<BatchSolveResult>>> =
        (0..batches.len()).map(|_| Mutex::new(None)).collect();
    let next_ref = &next_pos;
    let slots_ref = &slots;
    let ok_ref = &ast_ok_count;
    let fb_ref = &ast_fb_count;

    let run_worker = || {
        with_batch_z3_context(|| {
            let mut shared_ctx: Option<(Solver, AstEnv<'_>)> = if shared_indices.is_empty() {
                None
            } else {
                let s = Solver::new();
                let params =
                    build_ast_params(None, opts.disable_nonlinear_arithmetic, opts.random_seed);
                if s.set_params(&params).is_ok() {
                    AstEnv::build_shared(all_decls, shared_indices, &s)
                        .ok()
                        .map(|env| (s, env))
                } else {
                    None
                }
            };
            let mut smt_fallback_solver: Option<Solver> = None;

            loop {
                let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                let Some(batch) = batches.get(idx) else {
                    break;
                };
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
                let timeout_cap = items_opt
                    .as_ref()
                    .and_then(|items| items.first())
                    .and_then(|(p, _)| p.time_limit.or(opts.verification_time_limit))
                    .map_or(BATCH_CHECK_CAP_MS, |secs| {
                        secs.saturating_mul(1000).min(BATCH_CHECK_CAP_MS)
                    });

                let mut solved: Option<(Z3Status, u64)> = None;
                if let Some(ref items) = items_opt
                    && !any_custom_rlimit
                {
                    if all_eligible && let Some((ref solver, ref mut env)) = shared_ctx {
                        let params = build_ast_params(
                            Some(timeout_cap),
                            opts.disable_nonlinear_arithmetic,
                            opts.random_seed,
                        );
                        if solver.set_params(&params).is_ok() {
                            solver.push();
                            let asserted = env
                                .assert_delta_batch(all_decls, items, core_decl_count, solver)
                                .is_ok();
                            if asserted {
                                let status = match solver.check() {
                                    SatResult::Unsat => Z3Status::Unsat,
                                    SatResult::Sat => Z3Status::Sat,
                                    SatResult::Unknown => Z3Status::Unknown,
                                };
                                solved = Some((status, read_rlimit_count(solver)));
                            }
                            let pop_ok = solver.pop(1).is_ok();
                            env.end_delta_frame();
                            if !pop_ok {
                                shared_ctx = None;
                            }
                        }
                    } else {
                        let fresh = Solver::new();
                        let params = build_ast_params(
                            Some(timeout_cap),
                            opts.disable_nonlinear_arithmetic,
                            opts.random_seed,
                        );
                        if fresh.set_params(&params).is_ok()
                            && let Ok(mut env) = AstEnv::build_shared(all_decls, &[], &fresh)
                            && env
                                .assert_delta_batch(all_decls, items, core_decl_count, &fresh)
                                .is_ok()
                        {
                            let status = match fresh.check() {
                                SatResult::Unsat => Z3Status::Unsat,
                                SatResult::Sat => Z3Status::Sat,
                                SatResult::Unknown => Z3Status::Unknown,
                            };
                            solved = Some((status, read_rlimit_count(&fresh)));
                        }
                    }
                }

                let (status, resource_count) = solved.map_or_else(
                    || {
                        fb_ref.fetch_add(1, Ordering::Relaxed);
                        if batch.smt2.is_empty() {
                            (Z3Status::Unknown, 0)
                        } else if batch.uses_shared && !batch.smt2_delta.is_empty() {
                            if smt_fallback_solver.is_none() {
                                smt_fallback_solver =
                                    InProcZ3Worker::load_shared_preamble(&prepared.shared_preamble);
                            }
                            if let Some(ref s) = smt_fallback_solver {
                                InProcZ3Worker::check_batch_on_solver(
                                    s,
                                    &batch.smt2_delta,
                                    BATCH_CHECK_CAP_MS,
                                )
                                .unwrap_or_else(|| {
                                    smt_fallback_solver = InProcZ3Worker::load_shared_preamble(
                                        &prepared.shared_preamble,
                                    );
                                    InProcZ3Worker::new()
                                        .check_batch(&batch.smt2, BATCH_CHECK_CAP_MS)
                                })
                            } else {
                                InProcZ3Worker::new().check_batch(&batch.smt2, BATCH_CHECK_CAP_MS)
                            }
                        } else {
                            InProcZ3Worker::new().check_batch(&batch.smt2, BATCH_CHECK_CAP_MS)
                        }
                    },
                    |pair| {
                        ok_ref.fetch_add(1, Ordering::Relaxed);
                        pair
                    },
                );

                let res = BatchSolveResult {
                    status,
                    duration_micros: u64::try_from(started.elapsed().as_micros())
                        .unwrap_or(u64::MAX),
                    resource_count,
                };
                if let Ok(mut guard) = slots_ref[idx].lock() {
                    *guard = Some(res);
                }
            }
        });
    };

    if worker_count == 1 {
        run_worker();
    } else {
        std::thread::scope(|scope| {
            for _ in 0..worker_count {
                scope.spawn(run_worker);
            }
        });
    }

    let results = slots
        .into_iter()
        .map(|s| {
            s.into_inner().ok().flatten().unwrap_or(BatchSolveResult {
                status: Z3Status::Unknown,
                duration_micros: 0,
                resource_count: 0,
            })
        })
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
    order.sort_by(|&a, &b| {
        let wa = prepared
            .plan_and_pruned(vc_indices[a])
            .map_or(0, |(p, _)| p.bool_defs.len() + p.assertions.len());
        let wb = prepared
            .plan_and_pruned(vc_indices[b])
            .map_or(0, |(p, _)| p.bool_defs.len() + p.assertions.len());
        wb.cmp(&wa)
    });

    let worker_count = choose_worker_count(opts, vc_indices.len());
    let next_pos = AtomicUsize::new(0);
    let ok_cnt = AtomicUsize::new(0);
    let fb_cnt = AtomicUsize::new(0);
    let hit_cnt = AtomicUsize::new(0);
    let miss_cnt = AtomicUsize::new(0);
    let slots: Vec<Mutex<Option<VcSolveResult>>> =
        (0..vc_indices.len()).map(|_| Mutex::new(None)).collect();
    let order_ref = &order;
    let next_ref = &next_pos;
    let slots_ref = &slots;
    let ok_ref = &ok_cnt;
    let fb_ref = &fb_cnt;
    let hit_ref = &hit_cnt;
    let miss_ref = &miss_cnt;
    let cache_ref = &cache;
    let decl_hashes_ref = &decl_hashes;

    let run_worker = || loop {
        let pos = next_ref.fetch_add(1, Ordering::Relaxed);
        let Some(&local_idx) = order_ref.get(pos) else {
            break;
        };
        let vc_idx = vc_indices[local_idx];
        let started = Instant::now();
        let Some((plan, pruned)) = prepared.plan_and_pruned(vc_idx) else {
            fb_ref.fetch_add(1, Ordering::Relaxed);
            continue;
        };
        if plan.resource_limit.is_some() {
            fb_ref.fetch_add(1, Ordering::Relaxed);
            continue;
        }
        let cache_key = cache_ref
            .is_enabled()
            .then(|| cache_ref.structural_key_for(plan, pruned, decl_hashes_ref));
        if let Some(ref k) = cache_key {
            if let Some(cached) = cache_ref.lookup_cached(k, allow_sat) {
                hit_ref.fetch_add(1, Ordering::Relaxed);
                let res = match cached {
                    CachedVcVerdict::Unsat { resource_count } => VcSolveResult {
                        vc_index: vc_idx,
                        status: Z3Status::Unsat,
                        failing_assertions: Vec::new(),
                        duration_micros: u64::try_from(started.elapsed().as_micros())
                            .unwrap_or(u64::MAX),
                        resource_count,
                        error_detail: None,
                        counterexample: None,
                    },
                    CachedVcVerdict::Sat {
                        failing_assertions,
                        resource_count,
                    } => VcSolveResult {
                        vc_index: vc_idx,
                        status: Z3Status::Sat,
                        failing_assertions,
                        duration_micros: u64::try_from(started.elapsed().as_micros())
                            .unwrap_or(u64::MAX),
                        resource_count,
                        error_detail: None,
                        counterexample: None,
                    },
                };
                if let Ok(mut guard) = slots_ref[local_idx].lock() {
                    *guard = Some(res);
                }
                continue;
            }
            miss_ref.fetch_add(1, Ordering::Relaxed);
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
                ok_ref.fetch_add(1, Ordering::Relaxed);
                if let Some(ref k) = cache_key
                    && eval.error_detail.is_none()
                {
                    if eval.status == Z3Status::Unsat {
                        cache_ref.store_unsat(k, eval.resource_count);
                    } else if eval.status == Z3Status::Sat && allow_sat && !eval.from_incomplete {
                        cache_ref.store_sat(k, &eval.failing_flags, eval.resource_count);
                    }
                }
                let res = VcSolveResult {
                    vc_index: vc_idx,
                    status: eval.status,
                    failing_assertions: eval.failing_flags,
                    duration_micros: u64::try_from(started.elapsed().as_micros())
                        .unwrap_or(u64::MAX),
                    resource_count: eval.resource_count,
                    error_detail: eval.error_detail,
                    counterexample: eval.counterexample,
                };
                if let Ok(mut guard) = slots_ref[local_idx].lock() {
                    *guard = Some(res);
                }
            }
            Err(_) => {
                fb_ref.fetch_add(1, Ordering::Relaxed);
            }
        }
    };

    if worker_count == 1 {
        run_worker();
    } else {
        std::thread::scope(|scope| {
            for _ in 0..worker_count {
                scope.spawn(run_worker);
            }
        });
    }

    let results = slots
        .into_iter()
        .map(|s| s.into_inner().ok().flatten())
        .collect();
    AstVcDetailedOutcome {
        results,
        ast_ok: ok_cnt.load(Ordering::Relaxed),
        ast_fallback: fb_cnt.load(Ordering::Relaxed),
        cache_hits: hit_cnt.load(Ordering::Relaxed),
        cache_misses: miss_cnt.load(Ordering::Relaxed),
    }
}
