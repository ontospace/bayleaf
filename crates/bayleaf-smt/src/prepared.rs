//! The cached solve path for a [`PreparedVerification`]: structural VC cache, optional fast
//! prover, disjunctive batches, then single VCs.

use std::time::Instant;

use bayleaf_boogie::BoogieDecl;
use bayleaf_core::DafnyOptions;
use bayleaf_vc::{PreparedVerification, PrunedDecls, VcPlan, VerificationCondition};

use crate::pool::{
    AstVcDetailedOutcome, SolveReport, can_use_ast_path, lookup_structural_vc_cache,
    parallel_map_with, solve_vc_batches_ast, solve_vcs_detailed, solve_vcs_detailed_ast,
    store_structural_vc_unsat,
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
    const fn add_ast_outcome(&mut self, ast: &AstVcDetailedOutcome) {
        self.ast_vc_ok = ast.ast_ok;
        self.ast_vc_fallback = ast.ast_fallback;
        self.cache_hits += ast.cache_hits;
        self.cache_misses += ast.cache_misses;
    }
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
    let mut stats = PreparedSolveStats::default();
    let use_ast = can_use_ast_path(opts);
    if prepared.batches.is_empty() {
        let started = Instant::now();
        stats.fallback_vcs = prepared.vcs.len();
        let report = if use_ast && !prepared.vcs.is_empty() {
            let mut results = solve_without_z3(prepared, opts, fast_prove, &mut stats);
            let remaining = unsolved_indices(&results);
            if !remaining.is_empty() {
                let ast = solve_with_smt_fallback(prepared, remaining, opts, &mut results);
                stats.add_ast_outcome(&ast);
            }
            finalize_solve_report(results)
        } else {
            solve_vcs_detailed(&prepared.vcs, opts)
        };
        stats.fallback_solve_us = started.elapsed().as_micros();
        return (report, stats);
    }

    let mut results = if use_ast {
        solve_without_z3(prepared, opts, fast_prove, &mut stats)
    } else {
        vec![None; prepared.vcs.len()]
    };

    // Partition out solo batches and batches containing solved VCs.
    let mut multi_batches = Vec::new();
    let mut fallback_indices: Vec<usize> = Vec::new();
    for batch in std::mem::take(&mut prepared.batches) {
        let unsolved: Vec<usize> = batch
            .vc_indices
            .iter()
            .copied()
            .filter(|&vi| results[vi].is_none())
            .collect();
        if unsolved.is_empty() {
            continue;
        }
        if unsolved.len() == 1 || unsolved.len() != batch.vc_indices.len() {
            fallback_indices.extend(unsolved);
        } else {
            multi_batches.push(batch);
        }
    }
    prepared.batches = multi_batches;
    if !prepared.batches.is_empty() {
        let started = Instant::now();
        let ast_batch = solve_vc_batches_ast(prepared, opts);
        stats.batch_solve_us = started.elapsed().as_micros();
        stats.ast_batch_ok = ast_batch.ast_ok;
        stats.ast_batch_fallback = ast_batch.ast_fallback;
        let batches = std::mem::take(&mut prepared.batches);
        let mut batch_unsat_entries: Vec<(usize, u64)> = Vec::new();
        for (batch, bres) in batches.iter().zip(ast_batch.results) {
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
        store_structural_vc_unsat(prepared, &batch_unsat_entries, opts);
    }
    stats.fallback_vcs = fallback_indices.len();
    if !fallback_indices.is_empty() {
        let started = Instant::now();
        let ast = solve_with_smt_fallback(prepared, fallback_indices, opts, &mut results);
        stats.add_ast_outcome(&ast);
        stats.fallback_solve_us = started.elapsed().as_micros();
    }
    (finalize_solve_report(results), stats)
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
    prepared: &PreparedVerification<'_>,
    opts: &DafnyOptions,
    fast_prove: impl Fn(&[BoogieDecl], &VcPlan, &PrunedDecls<'_>) -> bool + Sync,
    stats: &mut PreparedSolveStats,
) -> Vec<Option<VcSolveResult>> {
    let all_idxs: Vec<usize> = (0..prepared.vcs.len()).collect();
    let mut results = lookup_structural_vc_cache(prepared, &all_idxs, opts);
    let misses = unsolved_indices(&results);
    stats.cache_hits += results.len() - misses.len();

    let started = Instant::now();
    let proved = parallel_map_with(
        opts,
        misses.len(),
        || (),
        |(), i| {
            prepared
                .plan_and_pruned(misses[i])
                .is_some_and(|(plan, pruned)| fast_prove(prepared.boogie_decls(), plan, pruned))
        },
    );
    stats.prover_us = started.elapsed().as_micros();

    let mut proved_entries: Vec<(usize, u64)> = Vec::new();
    for (vc_idx, proved) in misses.into_iter().zip(proved) {
        if proved {
            proved_entries.push((vc_idx, 0));
            results[vc_idx] = Some(unsat_result(vc_idx, 0, 0));
        }
    }
    stats.prover_unsat = proved_entries.len();
    store_structural_vc_unsat(prepared, &proved_entries, opts);
    results
}

/// Solve `indices` on the AST path, sending VCs it cannot handle to the SMT-LIB pipe.
fn solve_with_smt_fallback(
    prepared: &mut PreparedVerification<'_>,
    indices: Vec<usize>,
    opts: &DafnyOptions,
    results: &mut [Option<VcSolveResult>],
) -> AstVcDetailedOutcome {
    let mut ast = solve_vcs_detailed_ast(prepared, &indices, opts);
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
    SolveReport { verdict, results }
}
