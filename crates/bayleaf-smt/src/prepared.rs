//! The cached solve path for a [`PreparedVerification`]: structural VC cache, optional fast
//! prover, disjunctive batches, then single VCs.

use std::time::Instant;

use bayleaf_boogie::BoogieDecl;
use bayleaf_core::DafnyOptions;
use bayleaf_vc::{PreparedVerification, PrunedDecls, VcPlan, VerificationCondition};

use crate::pool::{
    CachedSolveOutcome, SolveReport, StructuralCacheCtx, can_use_ast_path, parallel_map_with,
    solve_prepared_queries, solve_vc_batches, solve_vcs_cached_with, solve_vcs_detailed,
};
use crate::{SolverVerdict, VcSolveResult, Z3Status};

/// Counters and wall-clock times of one [`solve_prepared_vcs`] call, for profiling.
#[derive(Debug, Clone, Copy, Default)]
pub struct PreparedSolveStats {
    pub batch_unsat: usize,
    pub ast_batch_ok: usize,
    pub ast_batch_fallback: usize,
    pub ast_vc_ok: usize,
    pub ast_vc_fallback: usize,
    pub cache_hits: usize,
    pub cache_misses: usize,
    pub prover_unsat: usize,
    pub prover_us: u128,
    pub fallback_vcs: usize,
    pub batch_solve_us: u128,
    pub fallback_solve_us: u128,
}

impl PreparedSolveStats {
    const fn add_ast_outcome(&mut self, ast: &CachedSolveOutcome) {
        self.ast_vc_ok = ast.ast_ok;
        self.ast_vc_fallback = ast.ast_fallback;
        self.cache_hits += ast.cache_hits;
        self.cache_misses += ast.cache_misses;
    }
}

/// Outcome of a pure-Rust fast-path proof attempt on one VC.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProverOutcome {
    /// Every assertion in the VC was discharged with a verified proof certificate.
    AllProved,
    /// A subset of assertions (aligned with `plan.assertions`) was discharged.
    Partial(Vec<bool>),
    /// Nothing could be proved without the SMT solver.
    None,
}

/// Solve every VC in `prepared`, returning results in VC order. Takes `prepared.batches`.
///
/// `fast_prove` is a sound check that can discharge a VC without Z3. It runs in parallel and
/// only on VCs that miss the cache; pass `|_, _, _| false` to skip it.
#[must_use]
pub fn solve_prepared_vcs(
    prepared: &mut PreparedVerification<'_>,
    opts: &DafnyOptions,
    fast_prove: impl Fn(&[BoogieDecl], &VcPlan, &PrunedDecls<'_>) -> bool + Sync,
) -> (SolveReport, PreparedSolveStats) {
    solve_prepared_vcs_partial(prepared, opts, |decls, plan, pruned| {
        if fast_prove(decls, plan, pruned) {
            ProverOutcome::AllProved
        } else {
            ProverOutcome::None
        }
    })
}

/// Like [`solve_prepared_vcs`], but also accepts partial per-assertion discharge masks
/// from `fast_prove`, narrowing `plan.goal_formula` before invoking Z3.
#[must_use]
pub fn solve_prepared_vcs_partial(
    prepared: &mut PreparedVerification<'_>,
    opts: &DafnyOptions,
    fast_prove: impl Fn(&[BoogieDecl], &VcPlan, &PrunedDecls<'_>) -> ProverOutcome + Sync,
) -> (SolveReport, PreparedSolveStats) {
    let mut stats = PreparedSolveStats::default();
    let use_ast = can_use_ast_path(opts);
    let cache_ctx =
        use_ast.then(|| StructuralCacheCtx::new(prepared.boogie_decls(), prepared.vcs.len(), opts));
    if prepared.batches.is_empty() {
        let started = Instant::now();
        stats.fallback_vcs = prepared.vcs.len();
        let report = if let Some(ref cctx) = cache_ctx
            && !prepared.vcs.is_empty()
        {
            let mut results = solve_without_z3(prepared, opts, cctx, fast_prove, &mut stats);
            let remaining = unsolved_indices(&results);
            if !remaining.is_empty() {
                let ast = solve_with_smt_fallback(prepared, remaining, opts, cctx, &mut results);
                stats.add_ast_outcome(&ast);
            }
            finalize_solve_report(results)
        } else {
            solve_prepared_queries(prepared, opts)
        };
        stats.fallback_solve_us = started.elapsed().as_micros();
        return (report, stats);
    }

    let mut results = if let Some(ref cctx) = cache_ctx {
        solve_without_z3(prepared, opts, cctx, fast_prove, &mut stats)
    } else {
        vec![None; prepared.vcs.len()]
    };

    // Partition out solo batches and batches containing solved VCs.
    let (multi_batches, mut fallback_indices) =
        partition_batches(std::mem::take(&mut prepared.batches), &results);
    prepared.batches = multi_batches;
    if !prepared.batches.is_empty() {
        let started = Instant::now();
        let batch_results = solve_vc_batches(prepared, opts);
        stats.batch_solve_us = started.elapsed().as_micros();
        stats.ast_batch_ok = batch_results.len();
        let batches = std::mem::take(&mut prepared.batches);
        let mut batch_unsat_entries: Vec<(usize, u64)> = Vec::new();
        for (batch, bres) in batches.iter().zip(batch_results) {
            if bres.status == Z3Status::Unsat {
                stats.batch_unsat += 1;
                let n = u64::try_from(batch.vc_indices.len().max(1)).unwrap_or(1);
                let per_rlim = bres.resource_count / n;
                for &vc_idx in &batch.vc_indices {
                    stats.cache_misses += 1;
                    batch_unsat_entries.push((vc_idx, per_rlim));
                    results[vc_idx] =
                        Some(unsat_result(vc_idx, bres.duration_micros / n, per_rlim));
                }
            } else {
                fallback_indices.extend_from_slice(&batch.vc_indices);
            }
        }
        if let Some(ref cctx) = cache_ctx {
            cctx.store_unsat(prepared, &batch_unsat_entries, opts);
        }
    }
    stats.fallback_vcs = fallback_indices.len();
    if !fallback_indices.is_empty() {
        let started = Instant::now();
        if let Some(ref cctx) = cache_ctx {
            let ast = solve_with_smt_fallback(prepared, fallback_indices, opts, cctx, &mut results);
            stats.add_ast_outcome(&ast);
        } else {
            for idx in &fallback_indices {
                prepared.materialize_vc_smt2(*idx, opts);
            }
            let fallback_vcs: Vec<VerificationCondition> = fallback_indices
                .iter()
                .map(|&idx| prepared.vcs[idx].clone())
                .collect();
            let fb_report = solve_vcs_detailed(&fallback_vcs, opts);
            for (orig_idx, mut res) in fallback_indices.into_iter().zip(fb_report.results) {
                res.vc_index = orig_idx;
                results[orig_idx] = Some(res);
            }
        }
        stats.fallback_solve_us = started.elapsed().as_micros();
    }
    (finalize_solve_report(results), stats)
}

fn partition_batches(
    batches: Vec<bayleaf_vc::VcBatch>,
    results: &[Option<VcSolveResult>],
) -> (Vec<bayleaf_vc::VcBatch>, Vec<usize>) {
    let mut multi_batches = Vec::new();
    let mut fallback_indices = Vec::new();
    for batch in batches {
        let unsolved: Vec<usize> = batch
            .vc_indices
            .iter()
            .copied()
            .filter(|&vi| results[vi].is_none())
            .collect();
        if unsolved.is_empty() {
            continue;
        }
        if unsolved.len() == 1
            || (unsolved.len() != batch.vc_indices.len() && !batch.smt2.is_empty())
        {
            fallback_indices.extend(unsolved);
        } else if unsolved.len() != batch.vc_indices.len() {
            multi_batches.push(bayleaf_vc::VcBatch {
                vc_indices: unsolved,
                smt2: String::new(),
                uses_shared: batch.uses_shared,
                smt2_delta: String::new(),
            });
        } else {
            multi_batches.push(batch);
        }
    }
    (multi_batches, fallback_indices)
}

fn unsolved_indices(results: &[Option<VcSolveResult>]) -> Vec<usize> {
    results
        .iter()
        .enumerate()
        .filter_map(|(idx, res)| res.is_none().then_some(idx))
        .collect()
}

/// Answer VCs from the structural cache, then run `fast_prove` on the misses.
fn solve_without_z3(
    prepared: &mut PreparedVerification<'_>,
    opts: &DafnyOptions,
    cache_ctx: &StructuralCacheCtx,
    fast_prove: impl Fn(&[BoogieDecl], &VcPlan, &PrunedDecls<'_>) -> ProverOutcome + Sync,
    stats: &mut PreparedSolveStats,
) -> Vec<Option<VcSolveResult>> {
    let all_idxs: Vec<usize> = (0..prepared.vcs.len()).collect();
    let mut results = cache_ctx.lookup(prepared, &all_idxs, opts);
    let misses = unsolved_indices(&results);
    stats.cache_hits += results.len() - misses.len();

    let started = Instant::now();
    let outcomes = parallel_map_with(
        opts,
        misses.len(),
        || (),
        |(), i| {
            prepared
                .plan_and_pruned(misses[i])
                .map_or(ProverOutcome::None, |(plan, pruned)| {
                    fast_prove(prepared.boogie_decls(), plan, pruned)
                })
        },
    );
    stats.prover_us = started.elapsed().as_micros();

    let mut proved_entries: Vec<(usize, u64)> = Vec::new();
    for (vc_idx, outcome) in misses.into_iter().zip(outcomes) {
        match outcome {
            ProverOutcome::AllProved => {
                proved_entries.push((vc_idx, 0));
                results[vc_idx] = Some(unsat_result(vc_idx, 0, 0));
            }
            ProverOutcome::Partial(mask) => {
                if !mask.is_empty()
                    && mask.iter().all(|&ok| ok)
                    && prepared
                        .plan_and_pruned(vc_idx)
                        .is_some_and(|(plan, _)| mask.len() == plan.assertions.len())
                {
                    proved_entries.push((vc_idx, 0));
                    results[vc_idx] = Some(unsat_result(vc_idx, 0, 0));
                } else if mask.iter().any(|&ok| ok)
                    // The labelled check needs every guard, including any
                    // repeated ones already discharged by the prover. Removing
                    // one would change the assertion edges and the terms used
                    // to instantiate the real-literal identity.
                    && prepared.cast_control_query(vc_idx, opts).is_none()
                {
                    prepared.narrow_proved_assertions(vc_idx, &mask);
                }
            }
            ProverOutcome::None => {}
        }
    }
    stats.prover_unsat = proved_entries.len();
    cache_ctx.store_unsat(prepared, &proved_entries, opts);
    results
}

/// Solve `indices` with the structural cache, and the VCs that it cannot key without it.
fn solve_with_smt_fallback(
    prepared: &mut PreparedVerification<'_>,
    indices: Vec<usize>,
    opts: &DafnyOptions,
    cache_ctx: &StructuralCacheCtx,
    results: &mut [Option<VcSolveResult>],
) -> CachedSolveOutcome {
    let mut ast = solve_vcs_cached_with(prepared, &indices, opts, cache_ctx, true);
    let mut smt_indices: Vec<usize> = Vec::new();
    for (orig_idx, solved) in indices.into_iter().zip(std::mem::take(&mut ast.results)) {
        if let Some(res) = solved {
            results[orig_idx] = Some(res);
        } else {
            prepared.materialize_vc_smt2(orig_idx, opts);
            smt_indices.push(orig_idx);
        }
    }
    if !smt_indices.is_empty() {
        let fallback_vcs: Vec<VerificationCondition> = smt_indices
            .iter()
            .map(|&idx| prepared.vcs[idx].clone())
            .collect();
        let fb_report = solve_vcs_detailed(&fallback_vcs, opts);
        for (orig_idx, mut res) in smt_indices.into_iter().zip(fb_report.results) {
            res.vc_index = orig_idx;
            results[orig_idx] = Some(res);
        }
    }
    ast
}

const fn unsat_result(vc_index: usize, duration_micros: u64, resource_count: u64) -> VcSolveResult {
    VcSolveResult {
        vc_index,
        status: Z3Status::Unsat,
        failing_assertions: Vec::new(),
        duration_micros,
        resource_count,
        error_detail: None,
        counterexample: None,
        unsat_core: Vec::new(),
    }
}

fn finalize_solve_report(results: Vec<Option<VcSolveResult>>) -> SolveReport {
    let results: Vec<VcSolveResult> = results
        .into_iter()
        .enumerate()
        .map(|(idx, opt)| {
            opt.unwrap_or_else(|| VcSolveResult {
                vc_index: idx,
                status: Z3Status::Unknown,
                failing_assertions: Vec::new(),
                duration_micros: 0,
                resource_count: 0,
                error_detail: Some("missing VC result".to_owned()),
                counterexample: None,
                unsat_core: Vec::new(),
            })
        })
        .collect();
    let verdict = if results.iter().any(|r| r.status == Z3Status::Sat) {
        SolverVerdict::Sat
    } else if results.iter().all(|r| r.status == Z3Status::Unsat) {
        SolverVerdict::Unsat
    } else {
        SolverVerdict::Unknown
    };
    SolveReport {
        verdict,
        results,
        parameter_errors: Vec::new(),
    }
}
