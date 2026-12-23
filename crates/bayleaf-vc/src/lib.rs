pub mod cfg;
pub mod dsa;
pub mod prune;
pub mod smt2;
pub mod wp;

use std::collections::{BTreeMap, HashSet};
use std::sync::Mutex;
use std::sync::atomic::AtomicUsize;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::atomic::Ordering;

pub use bayleaf_boogie::AssertMeta;
use bayleaf_boogie::{BoogieCmd, BoogieDecl, BoogieProc, BoogieProgram};
use bayleaf_core::{DafnyOptions, SourceMap, Span};

use crate::cfg::build_cfg;
use crate::dsa::passify_cfg;
pub use crate::prune::PrunedDecls;
use crate::prune::{TriggerIndex, prune_decls_with_index};
use crate::smt2::{
    DeclSmtCache, emit_batched_smt2, emit_batched_smt2_delta, emit_shared_preamble,
    emit_smt2_cached, emit_vc_delta_smt2,
};
use crate::wp::generate_vc_plans;
pub use crate::wp::{VcPlan, plan_has_exists};

#[derive(Debug, Clone)]
pub struct VerificationCondition {
    pub name: String,
    pub verbose_name: String,
    pub member_name: String,
    pub kind: &'static str,
    pub span: Span,
    pub time_limit: Option<u64>,
    pub smt2: String,
    pub uses_shared: bool,
    pub smt2_delta: String,
    pub assertions: Vec<AssertMeta>,
    pub flag_names: Vec<String>,
}

fn lower_proc_to_vcs<'a>(
    boogie: &'a BoogieProgram,
    trigger_index: &TriggerIndex<'a>,
    decl_cache: &DeclSmtCache<'a>,
    proc_decl: &BoogieProc,
    opts: &DafnyOptions,
    split_every_assert: bool,
    out: &mut Vec<VerificationCondition>,
) {
    let cfg = build_cfg(&proc_decl.body);
    let dsa = passify_cfg(&cfg, &proc_decl.params, &proc_decl.locals);
    let plans = generate_vc_plans(&dsa, split_every_assert);
    for (idx, mut plan) in plans.into_iter().enumerate() {
        plan.resource_limit = proc_decl.resource_limit;
        plan.time_limit = proc_decl.time_limit;
        let pruned = prune_decls_with_index(&boogie.decls, trigger_index, &plan);
        let smt2 = emit_smt2_cached(&plan, &pruned, decl_cache, opts);
        let vc_name = if idx == 0 {
            proc_decl.name.clone()
        } else {
            format!("{}#split{idx}", proc_decl.name)
        };
        let (assertions, flag_names): (Vec<_>, Vec<_>) = plan.assertions.into_iter().unzip();
        out.push(VerificationCondition {
            name: vc_name,
            verbose_name: proc_decl.verbose_name.clone(),
            member_name: proc_decl.member_name.clone(),
            kind: proc_decl.kind,
            span: proc_decl.span,
            time_limit: plan.time_limit,
            smt2,
            uses_shared: false,
            smt2_delta: String::new(),
            assertions,
            flag_names,
        });
    }
}

struct BuiltBatch {
    smt2: String,
    smt2_delta: String,
    uses_shared: bool,
    is_solo: bool,
}

#[derive(Debug, Clone)]
pub struct VcBatch {
    pub vc_indices: Vec<usize>,
    pub smt2: String,
    pub uses_shared: bool,
    pub smt2_delta: String,
}

pub struct PreparedVerification<'a> {
    pub vcs: Vec<VerificationCondition>,
    pub batches: Vec<VcBatch>,
    pub shared_preamble: String,
    boogie_decls: &'a [BoogieDecl],
    core_decl_count: usize,
    shared_indices: Vec<usize>,
    shared_set: HashSet<usize>,
    eligible_shared: Vec<bool>,
    plans: Vec<(VcPlan, PrunedDecls<'a>)>,
    decl_cache: DeclSmtCache<'a>,
}

impl<'a> PreparedVerification<'a> {
    /// All declarations from the source [`BoogieProgram`].
    #[must_use]
    pub const fn boogie_decls(&self) -> &'a [BoogieDecl] {
        self.boogie_decls
    }

    /// Number of leading core prelude declarations shared unconditionally.
    #[must_use]
    pub const fn core_decl_count(&self) -> usize {
        self.core_decl_count
    }

    /// Sorted declaration indices present in `shared_preamble`.
    #[must_use]
    pub fn shared_indices(&self) -> &[usize] {
        &self.shared_indices
    }

    /// Set of declaration indices present in `shared_preamble`.
    #[must_use]
    pub const fn shared_set(&self) -> &HashSet<usize> {
        &self.shared_set
    }

    /// Whether `vc_idx` pruned in every declaration in `shared_set`.
    #[must_use]
    pub fn is_eligible_shared(&self, vc_idx: usize) -> bool {
        self.eligible_shared.get(vc_idx).copied().unwrap_or(false)
    }

    /// Borrow the `(VcPlan, PrunedDecls)` pair for `vc_idx` when retained.
    #[must_use]
    pub fn plan_and_pruned(&self, vc_idx: usize) -> Option<(&VcPlan, &PrunedDecls<'a>)> {
        self.plans.get(vc_idx).map(|(p, pr)| (p, pr))
    }

    /// Materialize individual SMT-LIB2 for `vc_idx` if it was deferred during batching.
    pub fn materialize_vc_smt2(&mut self, vc_idx: usize, opts: &DafnyOptions) {
        if let Some(vc) = self.vcs.get_mut(vc_idx)
            && vc.smt2.is_empty()
            && let Some((plan, pruned)) = self.plans.get(vc_idx)
        {
            vc.smt2 = emit_smt2_cached(plan, pruned, &self.decl_cache, opts);
        }
    }

    /// Materialize a delta SMT-LIB2 query against `shared_preamble` when eligible,
    /// falling back to full standalone `smt2` otherwise.
    pub fn materialize_vc_delta(&mut self, vc_idx: usize, opts: &DafnyOptions) {
        let Some(vc) = self.vcs.get_mut(vc_idx) else {
            return;
        };
        let eligible = !self.shared_preamble.is_empty()
            && self.eligible_shared.get(vc_idx).copied().unwrap_or(false);
        if eligible && let Some((plan, pruned)) = self.plans.get(vc_idx) {
            if vc.smt2_delta.is_empty() {
                vc.smt2_delta = emit_vc_delta_smt2(
                    plan,
                    pruned,
                    &self.shared_set,
                    &self.shared_indices,
                    &self.decl_cache,
                );
            }
            vc.uses_shared = true;
            return;
        }
        vc.uses_shared = false;
        if vc.smt2.is_empty()
            && let Some((plan, pruned)) = self.plans.get(vc_idx)
        {
            vc.smt2 = emit_smt2_cached(plan, pruned, &self.decl_cache, opts);
        }
    }
}

fn compute_shared_decls(
    plans: &[(VcPlan, PrunedDecls<'_>)],
    opts: &DafnyOptions,
) -> (Vec<usize>, HashSet<usize>, Vec<bool>) {
    let custom_opts = !opts.solver_options.is_empty()
        || !opts.boogie_options.is_empty()
        || opts.resource_limit.is_some();
    if custom_opts || plans.len() < 2 {
        return (Vec::new(), HashSet::new(), vec![false; plans.len()]);
    }
    let candidate_idxs: Vec<usize> = plans
        .iter()
        .enumerate()
        .filter_map(|(i, (p, pruned))| {
            (p.resource_limit.is_none() && pruned.indices.len() >= 16 && !plan_has_exists(p))
                .then_some(i)
        })
        .collect();
    if candidate_idxs.len() < 2 {
        return (Vec::new(), HashSet::new(), vec![false; plans.len()]);
    }

    // Count how many candidate VCs include each declaration index.
    let mut freq: BTreeMap<usize, usize> = BTreeMap::new();
    for &i in &candidate_idxs {
        for &decl_idx in &plans[i].1.indices {
            *freq.entry(decl_idx).or_insert(0) += 1;
        }
    }

    // Fast path: exact intersection of all candidates when large enough.
    let all_n = candidate_idxs.len();
    let exact: Vec<usize> = freq
        .iter()
        .filter_map(|(&d, &c)| (c == all_n).then_some(d))
        .collect();
    let shared_vec = if exact.len() >= 16 {
        exact
    } else {
        // Clustered path: keep decls present in at least 60% of candidate VCs.
        let threshold = (all_n * 3).div_ceil(5).max(2);
        let clustered: Vec<usize> = freq
            .iter()
            .filter_map(|(&d, &c)| (c >= threshold).then_some(d))
            .collect();
        if clustered.len() < 16 {
            return (Vec::new(), HashSet::new(), vec![false; plans.len()]);
        }
        clustered
    };

    let shared_set: HashSet<usize> = shared_vec.iter().copied().collect();
    // Soundness guard: a VC is eligible ONLY when its pruned set is a superset of shared_set
    // and it contains no existential quantifiers (which can behave differently under push/pop).
    let eligible: Vec<bool> = plans
        .iter()
        .map(|(p, pruned)| {
            if p.resource_limit.is_some()
                || pruned.indices.len() < shared_set.len()
                || plan_has_exists(p)
            {
                return false;
            }
            let have: HashSet<usize> = pruned.indices.iter().copied().collect();
            shared_vec.iter().all(|d| have.contains(d))
        })
        .collect();
    let eligible_count = eligible.iter().filter(|&&ok| ok).count();
    if eligible_count < 2 {
        return (Vec::new(), HashSet::new(), vec![false; plans.len()]);
    }
    (shared_vec, shared_set, eligible)
}

/// Prepare verification conditions and optional sound disjunctive batches for cold solving.
#[must_use]
pub fn prepare_vcs_batched<'a>(
    boogie: &'a BoogieProgram,
    opts: &DafnyOptions,
    sources: &SourceMap,
) -> PreparedVerification<'a> {
    prepare_vcs_batched_inner::<std::collections::hash_map::RandomState>(
        boogie,
        opts,
        sources,
        &[],
        false,
        None,
    )
}

/// Prepare verification conditions and batches for native AST solving, deferring SMT-LIB2
/// string formatting until a VC or batch falls back to SMT-LIB2.
#[must_use]
pub fn prepare_vcs_batched_for_ast<'a>(
    boogie: &'a BoogieProgram,
    opts: &DafnyOptions,
    sources: &SourceMap,
) -> PreparedVerification<'a> {
    prepare_vcs_batched_inner::<std::collections::hash_map::RandomState>(
        boogie,
        opts,
        sources,
        &[],
        true,
        None,
    )
}

/// Prepare verification conditions and batches for native AST solving while skipping
/// procedures satisfied by an incremental member cache.
///
/// Always retains `(VcPlan, PrunedDecls)` and defers SMT-LIB2 formatting even when
/// caching is enabled.
#[must_use]
pub fn prepare_vcs_for_ast_subset<'a, S: std::hash::BuildHasher>(
    boogie: &'a BoogieProgram,
    opts: &DafnyOptions,
    sources: &SourceMap,
    skip_proc_names: &HashSet<String, S>,
) -> PreparedVerification<'a> {
    prepare_vcs_batched_inner(boogie, opts, sources, &[], true, Some(skip_proc_names))
}

/// Prepare verification conditions and batches for cold solving, filtered by member prefix.
///
/// Restricts lowering, pruning, and SMT-LIB2 emission to procedures whose `member_name`
/// starts with one of `member_prefixes` (empty slice includes all procedures).
#[must_use]
pub fn prepare_vcs_batched_filtered<'a>(
    boogie: &'a BoogieProgram,
    opts: &DafnyOptions,
    sources: &SourceMap,
    member_prefixes: &[&str],
) -> PreparedVerification<'a> {
    prepare_vcs_batched_inner::<std::collections::hash_map::RandomState>(
        boogie,
        opts,
        sources,
        member_prefixes,
        false,
        None,
    )
}

#[allow(clippy::too_many_lines)]
fn prepare_vcs_batched_inner<'a, S: std::hash::BuildHasher>(
    boogie: &'a BoogieProgram,
    opts: &DafnyOptions,
    sources: &SourceMap,
    member_prefixes: &[&str],
    skip_eager_smt2: bool,
    skip_proc_names: Option<&HashSet<String, S>>,
) -> PreparedVerification<'a> {
    let split_every_assert = opts.isolate_assertions
        || opts
            .boogie_options
            .iter()
            .any(|b| b == "/vcsSplitOnEveryAssert" || b == "-vcsSplitOnEveryAssert");
    let retain_ast_plans = skip_proc_names.is_some();
    let allow_batching = !opts.strict_fresh_solver
        && opts.solver_log.is_none()
        && !split_every_assert
        && (opts.no_cache || retain_ast_plans);

    let procs: Vec<&BoogieProc> = boogie
        .procs
        .iter()
        .filter(|p| {
            should_verify_proc(p, opts, sources)
                && skip_proc_names.is_none_or(|skip| !skip.contains(&p.name))
                && (member_prefixes.is_empty()
                    || member_prefixes
                        .iter()
                        .any(|pref| p.member_name.starts_with(pref)))
        })
        .collect();
    let decl_cache = DeclSmtCache::new(&boogie.decls);
    if procs.is_empty() {
        return PreparedVerification {
            vcs: Vec::new(),
            batches: Vec::new(),
            shared_preamble: String::new(),
            boogie_decls: &boogie.decls,
            core_decl_count: boogie.core_decl_count,
            shared_indices: Vec::new(),
            shared_set: HashSet::new(),
            eligible_shared: Vec::new(),
            plans: Vec::new(),
            decl_cache,
        };
    }
    if !allow_batching && !retain_ast_plans {
        let vcs = generate_vcs(boogie, opts, sources);
        return PreparedVerification {
            vcs,
            batches: Vec::new(),
            shared_preamble: String::new(),
            boogie_decls: &boogie.decls,
            core_decl_count: boogie.core_decl_count,
            shared_indices: Vec::new(),
            shared_set: HashSet::new(),
            eligible_shared: Vec::new(),
            plans: Vec::new(),
            decl_cache,
        };
    }

    let trigger_index = TriggerIndex::build(&boogie.decls);
    let lowered: Vec<(VerificationCondition, VcPlan, PrunedDecls<'a>)> =
        lower_procs_plans(boogie, &trigger_index, &procs, split_every_assert);
    let mut vcs = Vec::with_capacity(lowered.len());
    let mut plans = Vec::with_capacity(lowered.len());
    for (vc, plan, pruned) in lowered {
        vcs.push(vc);
        plans.push((plan, pruned));
    }

    if vcs.len() < 2 || !allow_batching {
        if !skip_eager_smt2 {
            for idx in 0..vcs.len() {
                vcs[idx].smt2 = emit_smt2_cached(&plans[idx].0, &plans[idx].1, &decl_cache, opts);
            }
        }
        return PreparedVerification {
            vcs,
            batches: Vec::new(),
            shared_preamble: String::new(),
            boogie_decls: &boogie.decls,
            core_decl_count: boogie.core_decl_count,
            shared_indices: Vec::new(),
            shared_set: HashSet::new(),
            eligible_shared: Vec::new(),
            plans,
            decl_cache,
        };
    }

    let (shared_indices, shared_set, eligible_shared) = compute_shared_decls(&plans, opts);
    let shared_preamble = if skip_eager_smt2 || shared_indices.is_empty() {
        String::new()
    } else {
        emit_shared_preamble(&shared_indices, &decl_cache, opts)
    };

    let mut groups: BTreeMap<(Option<u64>, Option<u64>, u8), Vec<usize>> = BTreeMap::new();
    let mut batch_groups: Vec<Vec<usize>> = Vec::new();
    for (idx, (plan, _)) in plans.iter().enumerate() {
        let vc = &vcs[idx];
        if vc.member_name.starts_with("Vacuity_") || plan_has_exists(plan) {
            batch_groups.push(vec![idx]);
            continue;
        }
        let kind_bucket = u8::from(vc.kind != "well-formedness");
        groups
            .entry((plan.time_limit, plan.resource_limit, kind_bucket))
            .or_default()
            .push(idx);
    }

    let core_decl_count = boogie.core_decl_count;
    let wf_targets: Vec<Option<&str>> = vcs
        .iter()
        .map(|vc| {
            vc.name
                .strip_prefix("CheckWellformed$$")
                .map(|s| s.split('#').next().unwrap_or(s))
        })
        .collect();
    let referenced_fns: Vec<HashSet<&str>> = plans
        .iter()
        .map(|(_, pruned)| {
            pruned
                .indices
                .iter()
                .zip(&pruned.decls)
                .filter(|&(&decl_idx, _)| decl_idx >= core_decl_count)
                .filter_map(|(_, decl)| match decl {
                    BoogieDecl::Function { name, .. } | BoogieDecl::Const { name, .. } => {
                        Some(name.as_str())
                    }
                    _ => None,
                })
                .collect()
        })
        .collect();
    let vc_conflicts = |i: usize, j: usize| -> bool {
        wf_targets[i].is_some_and(|f| referenced_fns[j].contains(f))
            || wf_targets[j].is_some_and(|f| referenced_fns[i].contains(f))
    };

    #[cfg(not(target_arch = "wasm32"))]
    let max_batches = std::thread::available_parallelism()
        .map_or(4, std::num::NonZeroUsize::get)
        .clamp(1, 8);
    #[cfg(target_arch = "wasm32")]
    let max_batches = 4_usize;
    for ((_, _, kind_bucket), mut idxs) in groups {
        idxs.sort_by_key(|&i| {
            let p = &plans[i].0;
            std::cmp::Reverse(p.bool_defs.len() + p.assertions.len())
        });
        let mut bins: Vec<(usize, Vec<usize>)> = Vec::new();
        for idx in idxs {
            let p = &plans[idx].0;
            let weight = (p.bool_defs.len() + p.assertions.len()).max(1);
            if p.bool_defs.len() >= 24 || p.assertions.len() >= 8 {
                batch_groups.push(vec![idx]);
                continue;
            }
            let max_per_batch =
                if kind_bucket == 0 && p.bool_defs.len() <= 6 && p.assertions.len() <= 3 {
                    12_usize
                } else {
                    6_usize
                };
            let bins_len = bins.len();
            if (bins_len >= max_batches || bins_len * max_per_batch >= plans.len())
                && let Some(bin) = bins
                    .iter_mut()
                    .filter(|(_, members)| {
                        members.len() < max_per_batch
                            && members.iter().all(|&m| !vc_conflicts(idx, m))
                    })
                    .min_by_key(|(w, _)| *w)
            {
                bin.0 += weight;
                bin.1.push(idx);
            } else {
                bins.push((weight, vec![idx]));
            }
        }
        for (_, members) in bins {
            batch_groups.push(members);
        }
    }

    let mut batches: Vec<VcBatch> = Vec::with_capacity(batch_groups.len());
    let plans_ref = &plans;
    let cache_ref = &decl_cache;
    let shared_indices_ref = &shared_indices;
    let shared_set_ref = &shared_set;
    let eligible_ref = &eligible_shared;
    let has_shared = !shared_preamble.is_empty();
    let slots: Vec<Mutex<Option<BuiltBatch>>> =
        (0..batch_groups.len()).map(|_| Mutex::new(None)).collect();
    let slots_ref = &slots;
    let groups_ref = &batch_groups;
    let next_idx = AtomicUsize::new(0);
    let next_ref = &next_idx;
    let workers = batch_groups.len().min(max_batches).max(1);

    let build_one = |bi: usize| {
        let members = &groups_ref[bi];
        let all_shared = has_shared && members.iter().all(|&i| eligible_ref[i]);
        if skip_eager_smt2 {
            if let Ok(mut g) = slots_ref[bi].lock() {
                *g = Some(BuiltBatch {
                    smt2: String::new(),
                    smt2_delta: String::new(),
                    uses_shared: all_shared,
                    is_solo: members.len() == 1,
                });
            }
            return;
        }
        if members.len() == 1 {
            let i = members[0];
            let s = emit_smt2_cached(&plans_ref[i].0, &plans_ref[i].1, cache_ref, opts);
            let delta = if all_shared {
                emit_vc_delta_smt2(
                    &plans_ref[i].0,
                    &plans_ref[i].1,
                    shared_set_ref,
                    shared_indices_ref,
                    cache_ref,
                )
            } else {
                String::new()
            };
            if let Ok(mut g) = slots_ref[bi].lock() {
                *g = Some(BuiltBatch {
                    smt2: s,
                    smt2_delta: delta,
                    uses_shared: all_shared,
                    is_solo: true,
                });
            }
        } else {
            let items: Vec<(&VcPlan, &PrunedDecls<'a>)> = members
                .iter()
                .map(|&i| (&plans_ref[i].0, &plans_ref[i].1))
                .collect();
            let s = emit_batched_smt2(&items, cache_ref, core_decl_count, opts);
            let delta = if all_shared {
                emit_batched_smt2_delta(
                    &items,
                    shared_set_ref,
                    shared_indices_ref,
                    cache_ref,
                    core_decl_count,
                )
            } else {
                String::new()
            };
            if let Ok(mut g) = slots_ref[bi].lock() {
                *g = Some(BuiltBatch {
                    smt2: s,
                    smt2_delta: delta,
                    uses_shared: all_shared,
                    is_solo: false,
                });
            }
        }
    };

    #[cfg(not(target_arch = "wasm32"))]
    {
        if workers == 1 {
            for bi in 0..batch_groups.len() {
                build_one(bi);
            }
        } else {
            std::thread::scope(|scope| {
                for _ in 0..workers {
                    scope.spawn(move || {
                        loop {
                            let bi = next_ref.fetch_add(1, Ordering::Relaxed);
                            if bi >= groups_ref.len() {
                                break;
                            }
                            build_one(bi);
                        }
                    });
                }
            });
        }
    }
    #[cfg(target_arch = "wasm32")]
    {
        let _ = (workers, next_ref, groups_ref);
        for bi in 0..batch_groups.len() {
            build_one(bi);
        }
    }

    for (members, slot) in batch_groups.into_iter().zip(slots) {
        if let Some(BuiltBatch {
            smt2,
            smt2_delta,
            uses_shared,
            is_solo,
        }) = slot.into_inner().ok().flatten()
        {
            if is_solo && members.len() == 1 {
                let vc = &mut vcs[members[0]];
                vc.smt2.clone_from(&smt2);
                if uses_shared {
                    vc.uses_shared = true;
                    vc.smt2_delta.clone_from(&smt2_delta);
                }
            }
            batches.push(VcBatch {
                vc_indices: members,
                smt2,
                uses_shared,
                smt2_delta,
            });
        }
    }

    PreparedVerification {
        vcs,
        batches,
        shared_preamble,
        boogie_decls: &boogie.decls,
        core_decl_count: boogie.core_decl_count,
        shared_indices,
        shared_set,
        eligible_shared,
        plans,
        decl_cache,
    }
}

fn lower_procs_plans<'a>(
    boogie: &'a BoogieProgram,
    trigger_index: &TriggerIndex<'a>,
    procs: &[&BoogieProc],
    split_every_assert: bool,
) -> Vec<(VerificationCondition, VcPlan, PrunedDecls<'a>)> {
    let lower_one = |proc_decl: &BoogieProc| {
        let mut local = Vec::new();
        let cfg = build_cfg(&proc_decl.body);
        let dsa = passify_cfg(&cfg, &proc_decl.params, &proc_decl.locals);
        let plans = generate_vc_plans(&dsa, split_every_assert);
        for (idx, mut plan) in plans.into_iter().enumerate() {
            plan.resource_limit = proc_decl.resource_limit;
            plan.time_limit = proc_decl.time_limit;
            let pruned = prune_decls_with_index(&boogie.decls, trigger_index, &plan);
            let vc_name = if idx == 0 {
                proc_decl.name.clone()
            } else {
                format!("{}#split{idx}", proc_decl.name)
            };
            let (assertions, flag_names): (Vec<_>, Vec<_>) =
                plan.assertions.iter().cloned().unzip();
            let vc = VerificationCondition {
                name: vc_name,
                verbose_name: proc_decl.verbose_name.clone(),
                member_name: proc_decl.member_name.clone(),
                kind: proc_decl.kind,
                span: proc_decl.span,
                time_limit: plan.time_limit,
                smt2: String::new(),
                uses_shared: false,
                smt2_delta: String::new(),
                assertions,
                flag_names,
            };
            local.push((vc, plan, pruned));
        }
        local
    };

    if procs.len() <= 3 {
        let mut out = Vec::new();
        for proc_decl in procs {
            out.append(&mut lower_one(proc_decl));
        }
        return out;
    }

    #[cfg(target_arch = "wasm32")]
    {
        let mut out = Vec::new();
        for proc_decl in procs {
            out.append(&mut lower_one(proc_decl));
        }
        return out;
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let workers = std::thread::available_parallelism()
            .map_or(4, std::num::NonZeroUsize::get)
            .min(6)
            .min(procs.len())
            .max(1);
        let next_idx = AtomicUsize::new(0);
        let slots: Vec<Mutex<Vec<(VerificationCondition, VcPlan, PrunedDecls<'a>)>>> =
            (0..procs.len()).map(|_| Mutex::new(Vec::new())).collect();
        let next_ref = &next_idx;
        let slots_ref = &slots;

        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(move || {
                    loop {
                        let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                        let Some(&proc_decl) = procs.get(idx) else {
                            break;
                        };
                        let local = lower_one(proc_decl);
                        if let Ok(mut guard) = slots_ref[idx].lock() {
                            *guard = local;
                        }
                    }
                });
            }
        });

        let mut out = Vec::with_capacity(procs.len());
        for slot in slots {
            if let Ok(mut vec) = slot.into_inner() {
                out.append(&mut vec);
            }
        }
        out
    }
}

/// Generate SMT-LIB2 verification conditions from a [`BoogieProgram`].
#[must_use]
pub fn generate_vcs(
    boogie: &BoogieProgram,
    opts: &DafnyOptions,
    sources: &SourceMap,
) -> Vec<VerificationCondition> {
    let split_every_assert = opts.isolate_assertions
        || opts
            .boogie_options
            .iter()
            .any(|b| b == "/vcsSplitOnEveryAssert" || b == "-vcsSplitOnEveryAssert");
    let procs: Vec<&BoogieProc> = boogie
        .procs
        .iter()
        .filter(|p| should_verify_proc(p, opts, sources))
        .collect();
    if procs.is_empty() {
        return Vec::new();
    }
    let trigger_index = TriggerIndex::build(&boogie.decls);
    let decl_cache = DeclSmtCache::new(&boogie.decls);
    if procs.len() <= 3 {
        let mut out = Vec::new();
        for proc_decl in procs {
            lower_proc_to_vcs(
                boogie,
                &trigger_index,
                &decl_cache,
                proc_decl,
                opts,
                split_every_assert,
                &mut out,
            );
        }
        return out;
    }

    #[cfg(target_arch = "wasm32")]
    {
        let mut out = Vec::new();
        for proc_decl in procs {
            lower_proc_to_vcs(
                boogie,
                &trigger_index,
                &decl_cache,
                proc_decl,
                opts,
                split_every_assert,
                &mut out,
            );
        }
        return out;
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        let workers = std::thread::available_parallelism()
            .map_or(4, std::num::NonZeroUsize::get)
            .min(6)
            .min(procs.len())
            .max(1);
        let next_idx = AtomicUsize::new(0);
        let slots: Vec<Mutex<Vec<VerificationCondition>>> =
            (0..procs.len()).map(|_| Mutex::new(Vec::new())).collect();
        let procs_ref = &procs;
        let index_ref = &trigger_index;
        let cache_ref = &decl_cache;
        let next_ref = &next_idx;
        let slots_ref = &slots;

        std::thread::scope(|scope| {
            for _ in 0..workers {
                scope.spawn(move || {
                    loop {
                        let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                        let Some(&proc_decl) = procs_ref.get(idx) else {
                            break;
                        };
                        let mut local_out = Vec::new();
                        lower_proc_to_vcs(
                            boogie,
                            index_ref,
                            cache_ref,
                            proc_decl,
                            opts,
                            split_every_assert,
                            &mut local_out,
                        );
                        if let Ok(mut guard) = slots_ref[idx].lock() {
                            *guard = local_out;
                        }
                    }
                });
            }
        });

        let mut out = Vec::with_capacity(procs.len());
        for slot in slots {
            if let Ok(mut vec) = slot.into_inner() {
                out.append(&mut vec);
            }
        }
        out
    }
}

/// Generate isolated per-assertion SMT-LIB2 verification conditions for a single Boogie procedure.
#[must_use]
pub fn generate_isolated_vcs_for_proc(
    program: &BoogieProgram,
    proc_name: &str,
    opts: &DafnyOptions,
) -> Vec<VerificationCondition> {
    let mut out = Vec::new();
    if let Some(proc_decl) = program.procs.iter().find(|p| p.name == proc_name) {
        let trigger_index = TriggerIndex::build(&program.decls);
        let decl_cache = DeclSmtCache::new(&program.decls);
        lower_proc_to_vcs(
            program,
            &trigger_index,
            &decl_cache,
            proc_decl,
            opts,
            true,
            &mut out,
        );
    }
    out
}

/// Check whether `proc_decl` passes the current include/symbol/position filters.
#[must_use]
pub fn proc_matches_filters(
    proc_decl: &BoogieProc,
    opts: &DafnyOptions,
    sources: &SourceMap,
) -> bool {
    should_verify_proc(proc_decl, opts, sources)
}

/// Check whether `body` contains any `split_here` or `focus` assertion marker.
#[must_use]
pub fn proc_has_split_or_focus(body: &[BoogieCmd]) -> bool {
    body.iter().any(|cmd| match cmd {
        BoogieCmd::Assert(meta, _) => meta.is_split_here || meta.is_focus,
        BoogieCmd::If {
            then_cmds,
            else_cmds,
            ..
        } => proc_has_split_or_focus(then_cmds) || proc_has_split_or_focus(else_cmds),
        BoogieCmd::Block(cmds) | BoogieCmd::LoopScope { body: cmds, .. } => {
            proc_has_split_or_focus(cmds)
        }
        BoogieCmd::Label(_, inner) => proc_has_split_or_focus(std::slice::from_ref(inner.as_ref())),
        BoogieCmd::Assume(_)
        | BoogieCmd::Assign(_)
        | BoogieCmd::Havoc(_)
        | BoogieCmd::Return
        | BoogieCmd::Break(_)
        | BoogieCmd::Continue(_)
        | BoogieCmd::ContinueTarget => false,
    })
}

fn should_verify_proc(proc_decl: &BoogieProc, opts: &DafnyOptions, sources: &SourceMap) -> bool {
    if proc_decl.is_included && !opts.verify_included_files {
        return false;
    }
    let boogie_procs: Vec<&str> = opts
        .boogie_options
        .iter()
        .filter_map(|b| {
            b.strip_prefix("/proc:")
                .or_else(|| b.strip_prefix("-proc:"))
        })
        .collect();
    let matches_symbol =
        |pat: &str| proc_decl.member_name.contains(pat) || proc_decl.name.contains(pat);
    if (!opts.filter_symbol.is_empty() && !opts.filter_symbol.iter().any(|p| matches_symbol(p)))
        || (!boogie_procs.is_empty() && !boogie_procs.iter().any(|p| matches_symbol(p)))
    {
        return false;
    }
    if !opts.filter_position.is_empty() {
        let Some(file) = sources.get(proc_decl.span.file) else {
            return false;
        };
        let start_lc = file.line_col(proc_decl.span.start);
        let end_lc = file.line_col(proc_decl.span.end.max(proc_decl.span.start));
        let matches_pos = opts
            .filter_position
            .iter()
            .any(|fp| matches_filter_position(fp, file, start_lc.line, end_lc.line));
        if !matches_pos {
            return false;
        }
    }
    true
}

fn matches_filter_position(
    fp: &str,
    file: &bayleaf_core::SourceFile,
    start_line: u32,
    end_line: u32,
) -> bool {
    if let Ok(line) = fp.parse::<u32>() {
        return start_line <= line && line <= end_line;
    }
    let path_matches = |fpart: &str| {
        let path_str = file.path.to_string_lossy();
        let norm_fp = fpart.replace('\\', "/");
        let norm_path = path_str.replace('\\', "/");
        norm_path == norm_fp
            || norm_path.ends_with(&format!("/{norm_fp}"))
            || file.basename() == fpart
    };
    // Strip optional trailing `:col` if preceded by `:line`, then parse `:line` or `:start-end`.
    if let Some((left, right)) = fp.rsplit_once(':') {
        if let Ok(col_or_line) = right.parse::<u32>() {
            if let Some((file_part, line_part)) = left.rsplit_once(':')
                && let Ok(line) = line_part.parse::<u32>()
            {
                let _ = col_or_line;
                return path_matches(file_part) && start_line <= line && line <= end_line;
            }
            return path_matches(left) && start_line <= col_or_line && col_or_line <= end_line;
        }
        if let Some((s_str, e_str)) = right.split_once('-')
            && let (Ok(s), Ok(e)) = (s_str.parse::<u32>(), e_str.parse::<u32>())
        {
            return path_matches(left) && start_line <= e && s <= end_line;
        }
        return false;
    }
    path_matches(fp)
}

#[cfg(test)]
mod tests {
    use bayleaf_boogie::{BoogieCmd, BoogieExpr, BoogieSort};
    use bayleaf_core::{FileId, SourceMap};

    use super::*;

    #[test]
    fn generates_smt2_vcs_for_proc() {
        let opts = DafnyOptions::default();
        let sm = SourceMap::new();
        let mut bpl = BoogieProgram {
            decls: bayleaf_boogie::build_core_theory(true),
            ..BoogieProgram::default()
        };
        bpl.procs.push(BoogieProc {
            name: "Impl$$Test".to_owned(),
            verbose_name: "Test (correctness)".to_owned(),
            member_name: "Test".to_owned(),
            kind: "correctness",
            file_id: FileId(0),
            is_included: false,
            resource_limit: None,
            time_limit: None,
            span: Span::dummy(),
            params: vec![("x".to_owned(), BoogieSort::Int)],
            locals: Vec::new(),
            body: vec![
                BoogieCmd::Assume(BoogieExpr::bin(
                    bayleaf_boogie::BBinOp::Le,
                    BoogieExpr::int(0),
                    BoogieExpr::var("x"),
                )),
                BoogieCmd::Assert(
                    AssertMeta {
                        id: 0,
                        span: Span::dummy(),
                        related: None,
                        related_message: None,
                        message: "x nonneg".to_owned(),
                        kind: "assertion violation",
                        is_split_here: false,
                        is_focus: false,
                    },
                    BoogieExpr::bin(
                        bayleaf_boogie::BBinOp::Le,
                        BoogieExpr::int(0),
                        BoogieExpr::var("x"),
                    ),
                ),
            ],
        });
        let vcs = generate_vcs(&bpl, &opts, &sm);
        assert_eq!(vcs.len(), 1);
        assert!(vcs[0].smt2.contains("(check-sat)"));
        assert!(vcs[0].smt2.contains("bayleaf_fail_0"));
    }

    #[test]
    fn split_here_and_focus_partition_vcs() {
        let mut opts = DafnyOptions::default();
        let mut sm = SourceMap::new();
        let fid = sm.add_file("test.dfy", false, "a\nb\nc\nd\n".to_owned());
        let mut bpl = BoogieProgram {
            decls: bayleaf_boogie::build_core_theory(true),
            ..BoogieProgram::default()
        };
        let make_assert = |id: usize, split: bool, focus: bool| {
            BoogieCmd::Assert(
                AssertMeta {
                    id,
                    span: Span::new(fid, 2, 3),
                    related: None,
                    related_message: None,
                    message: format!("a{id}"),
                    kind: "assertion violation",
                    is_split_here: split,
                    is_focus: focus,
                },
                BoogieExpr::bin(
                    bayleaf_boogie::BBinOp::Le,
                    BoogieExpr::int(0),
                    BoogieExpr::var("x"),
                ),
            )
        };
        bpl.procs.push(BoogieProc {
            name: "Impl$$SplitFocus".to_owned(),
            verbose_name: "SplitFocus (correctness)".to_owned(),
            member_name: "SplitFocus".to_owned(),
            kind: "correctness",
            file_id: fid,
            is_included: false,
            resource_limit: None,
            time_limit: None,
            span: Span::new(fid, 2, 3), // line 2
            params: vec![("x".to_owned(), BoogieSort::Int)],
            locals: Vec::new(),
            body: vec![
                make_assert(0, false, false),
                make_assert(1, true, false),
                make_assert(2, false, false),
            ],
        });

        let vcs_split = generate_vcs(&bpl, &opts, &sm);
        assert_eq!(vcs_split.len(), 2);

        bpl.procs[0].body = vec![make_assert(0, false, false), make_assert(1, false, true)];
        let vcs_focus = generate_vcs(&bpl, &opts, &sm);
        assert_eq!(vcs_focus.len(), 1);
        assert_eq!(vcs_focus[0].assertions.len(), 1);
        assert_eq!(vcs_focus[0].assertions[0].id, 1);

        opts.boogie_options = vec!["/vcsSplitOnEveryAssert".to_owned()];
        bpl.procs[0].body = vec![make_assert(0, false, false), make_assert(1, false, false)];
        let vcs_iso = generate_vcs(&bpl, &opts, &sm);
        assert_eq!(vcs_iso.len(), 2);

        opts.filter_position = vec!["test.dfy:2".to_owned()];
        assert_eq!(generate_vcs(&bpl, &opts, &sm).len(), 2);
        opts.filter_position = vec!["test.dfy:99".to_owned()];
        assert_eq!(generate_vcs(&bpl, &opts, &sm).len(), 0);
    }
}
