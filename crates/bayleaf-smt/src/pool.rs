use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use bayleaf_core::DafnyOptions;
use bayleaf_vc::VerificationCondition;

use crate::cache::UnsatCache;
use crate::inproc::{
    InProcZ3Worker, inproc_z3_version, with_batch_z3_context, with_dafny_z3_context,
};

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
