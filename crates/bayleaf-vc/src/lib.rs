pub mod cfg;
pub mod dsa;
pub mod focus;
pub mod prune;
pub mod reveal;
pub mod smt2;
pub mod smt2_control;
mod smt2_fp;
mod smt2_order;
mod smt2_witness;
pub mod wp;
mod wp_guards;

use std::collections::{BTreeMap, HashMap, HashSet};
use std::ops::Range;
use std::sync::{Arc, OnceLock};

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
pub use crate::wp::{Division, VcPlan, plan_has_exists};

/// The assertions of a condition that stand for more than one check of Dafny. They are asked for
/// alone only when the assertion has no proof.
#[derive(Debug, Clone, Default)]
pub struct VcParts {
    /// For each flag of the condition, its parts in `flag_names`. Empty if there are no parts.
    pub ranges: Vec<Range<usize>>,
    pub flag_names: Vec<String>,
    /// The script that defines `flag_names`. Empty if it is not made yet.
    pub smt2: String,
}

#[derive(Debug, Clone)]
pub struct VerificationCondition {
    pub name: String,
    pub verbose_name: String,
    pub member_name: String,
    pub kind: &'static str,
    pub span: Span,
    pub time_limit: Option<u64>,
    pub isolated: bool,
    pub smt2: String,
    pub uses_shared: bool,
    pub smt2_delta: String,
    /// All checks that Dafny makes.
    pub assertions: Vec<AssertMeta>,
    /// The flags in `smt2`: one for each check, except for an assertion with parts, which has one.
    pub flag_names: Vec<String>,
    pub parts: VcParts,
    /// Unsat-core assumption IDs tracked in this VC (empty when unsat cores are off).
    pub track_ids: Vec<String>,
    /// Function-definition tracking IDs surviving pruning for this VC.
    pub visible_fn_dep_ids: Vec<String>,
    /// Definitions hidden by `hide` statements in this VC (for `--show-hints`).
    pub hidden_functions: Vec<String>,
}

/// All checks of `plan`, the flags of its assertions, and their parts.
fn checks_of_plan(plan: &VcPlan) -> (Vec<AssertMeta>, Vec<String>, VcParts) {
    let (firsts, flag_names): (Vec<_>, Vec<_>) = plan.assertions.iter().cloned().unzip();
    let Some(parts) = &plan.parts else {
        return (firsts, flag_names, VcParts::default());
    };
    let mut assertions = Vec::new();
    for (first, range) in firsts.into_iter().zip(&parts.ranges) {
        if range.len() <= 1 {
            assertions.push(first);
        } else {
            let checks = parts.checks[range.clone()].iter();
            assertions.extend(checks.map(|(meta, _)| meta.clone()));
        }
    }
    let part_flags = parts.checks.iter().map(|(_, flag)| flag.clone());
    let parts = VcParts {
        ranges: parts.ranges.clone(),
        flag_names: part_flags.collect(),
        smt2: String::new(),
    };
    (assertions, flag_names, parts)
}

/// Lower one procedure to its VC plans; `smt2` is left empty for the caller to materialize.
fn lower_proc_plans<'a>(
    decls: &'a [BoogieDecl],
    trigger_index: &TriggerIndex<'a>,
    proc_decl: &BoogieProc,
    division: Division,
    track_unsat_cores: bool,
) -> Vec<(VerificationCondition, VcPlan, PrunedDecls<'a>)> {
    let cfg = build_cfg(&proc_decl.body);
    let dsa = passify_cfg(&cfg, &proc_decl.params, &proc_decl.locals);
    let proc_div = if proc_decl.isolate_assertions {
        Division::Assertions
    } else {
        division
    };
    generate_vc_plans(&Arc::new(dsa), proc_div)
        .into_iter()
        .enumerate()
        .map(|(idx, mut plan)| {
            plan.arithmetic_solver = proc_decl.arithmetic_solver;
            if let Some(parts) = &mut plan.parts {
                parts.arithmetic_solver = proc_decl.arithmetic_solver;
            }
            plan.resource_limit = proc_decl.resource_limit;
            plan.time_limit = proc_decl.time_limit;
            let pruned = prune_decls_with_index(decls, trigger_index, &plan);
            if track_unsat_cores {
                let mut seen: HashSet<String> = plan.track_ids.iter().cloned().collect();
                let mut seen_fn = HashSet::new();
                for decl in &pruned.decls {
                    if let BoogieDecl::Definition {
                        track_id: Some(tid),
                        ..
                    } = decl
                    {
                        if seen_fn.insert(tid.as_str()) {
                            plan.visible_fn_dep_ids.push(tid.clone());
                        }
                        if seen.insert(tid.clone()) {
                            plan.track_ids.push(tid.clone());
                        }
                    }
                }
            }
            let vc_name = if idx == 0 {
                proc_decl.name.clone()
            } else {
                format!("{}#split{idx}", proc_decl.name)
            };
            let (assertions, flag_names, parts) = checks_of_plan(&plan);
            let vc = VerificationCondition {
                name: vc_name,
                verbose_name: proc_decl.verbose_name.clone(),
                member_name: proc_decl.member_name.clone(),
                kind: proc_decl.kind,
                span: proc_decl.span,
                time_limit: plan.time_limit,
                isolated: proc_div == Division::Assertions,
                smt2: String::new(),
                uses_shared: false,
                smt2_delta: String::new(),
                assertions,
                flag_names,
                parts,
                track_ids: plan.track_ids.clone(),
                visible_fn_dep_ids: plan.visible_fn_dep_ids.clone(),
                hidden_functions: plan
                    .revealed
                    .as_ref()
                    .and_then(crate::reveal::RevealedState::hidden_names)
                    .map_or_default(|set| set.iter().cloned().collect()),
            };
            (vc, plan, pruned)
        })
        .collect()
}

fn lower_proc_to_vcs<'a>(
    boogie: &'a BoogieProgram,
    trigger_index: &TriggerIndex<'a>,
    decl_cache: &DeclSmtCache<'a>,
    proc_decl: &BoogieProc,
    opts: &DafnyOptions,
    division: Division,
) -> Vec<VerificationCondition> {
    lower_proc_plans(
        &boogie.decls,
        trigger_index,
        proc_decl,
        division,
        opts.needs_unsat_cores(),
    )
    .into_iter()
    .map(|(mut vc, plan, pruned)| {
        vc.smt2 = emit_smt2_cached(&plan, &pruned, decl_cache, opts);
        if let Some(parts) = &plan.parts {
            let pruned = prune_decls_with_index(&boogie.decls, trigger_index, parts.plan());
            vc.parts.smt2 = emit_smt2_cached(parts.plan(), &pruned, decl_cache, opts);
        }
        vc
    })
    .collect()
}

/// Run `job` for every index below `count` on up to `workers` threads, returning results in index
/// order. Always sequential on `wasm32`.
fn parallel_map<T: Send>(count: usize, workers: usize, job: impl Fn(usize) -> T + Sync) -> Vec<T> {
    #[cfg(not(target_arch = "wasm32"))]
    {
        if workers > 1 {
            use std::sync::Mutex;
            use std::sync::atomic::{AtomicUsize, Ordering};

            let next_idx = AtomicUsize::new(0);
            let slots: Vec<Mutex<Option<T>>> = (0..count).map(|_| Mutex::new(None)).collect();
            std::thread::scope(|scope| {
                for _ in 0..workers {
                    scope.spawn(|| {
                        loop {
                            let idx = next_idx.fetch_add(1, Ordering::Relaxed);
                            let Some(slot) = slots.get(idx) else {
                                break;
                            };
                            let result = job(idx);
                            if let Ok(mut guard) = slot.lock() {
                                *guard = Some(result);
                            }
                        }
                    });
                }
            });
            return slots
                .into_iter()
                .filter_map(|slot| slot.into_inner().ok().flatten())
                .collect();
        }
    }
    #[cfg(target_arch = "wasm32")]
    let _ = workers;
    (0..count).map(job).collect()
}

/// Lower every procedure with `lower_one`, in parallel for more than three, keeping proc order.
fn flat_map_procs<T: Send>(
    procs: &[&BoogieProc],
    lower_one: impl Fn(&BoogieProc) -> Vec<T> + Sync,
) -> Vec<T> {
    let workers = if procs.len() <= 3 {
        1
    } else {
        std::thread::available_parallelism()
            .map_or(4, std::num::NonZeroUsize::get)
            .min(6)
            .min(procs.len())
    };
    parallel_map(procs.len(), workers, |i| lower_one(procs[i]))
        .into_iter()
        .flatten()
        .collect()
}

fn division(opts: &DafnyOptions) -> Division {
    let splits_all = opts.isolate_assertions
        || opts
            .boogie_options
            .iter()
            .any(|b| b == "/vcsSplitOnEveryAssert" || b == "-vcsSplitOnEveryAssert");
    if splits_all {
        Division::Assertions
    } else {
        Division::Parts
    }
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
    lazy_preamble: OnceLock<String>,
    boogie_decls: &'a [BoogieDecl],
    core_decl_count: usize,
    shared_indices: Vec<usize>,
    shared_set: HashSet<usize>,
    eligible_shared: Vec<bool>,
    shared_robust: bool,
    plans: Vec<(VcPlan, PrunedDecls<'a>)>,
    decl_cache: DeclSmtCache<'a>,
    /// Made only for the first condition that needs its parts.
    trigger_index: OnceLock<TriggerIndex<'a>>,
}

impl<'a> PreparedVerification<'a> {
    fn unbatched(
        boogie_decls: &'a [BoogieDecl],
        core_decl_count: usize,
        vcs: Vec<VerificationCondition>,
        plans: Vec<(VcPlan, PrunedDecls<'a>)>,
        decl_cache: DeclSmtCache<'a>,
    ) -> Self {
        Self {
            vcs,
            batches: Vec::new(),
            shared_preamble: String::new(),
            lazy_preamble: OnceLock::new(),
            boogie_decls,
            core_decl_count,
            shared_indices: Vec::new(),
            shared_set: HashSet::new(),
            eligible_shared: Vec::new(),
            shared_robust: false,
            plans,
            decl_cache,
            trigger_index: OnceLock::new(),
        }
    }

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

    /// Return the shared preamble text, emitting it lazily if `shared_indices` is non-empty
    /// and at least 3 VCs are eligible.
    #[must_use]
    pub fn ensure_shared_preamble(&self, opts: &DafnyOptions) -> &str {
        if !self.shared_preamble.is_empty() {
            return &self.shared_preamble;
        }
        if self.shared_indices.is_empty()
            || self.eligible_shared.iter().filter(|&&ok| ok).count() < 3
        {
            return "";
        }
        self.lazy_preamble
            .get_or_init(|| {
                emit_shared_preamble(
                    &self.shared_indices,
                    &self.decl_cache,
                    opts,
                    self.shared_robust,
                )
            })
            .as_str()
    }

    /// Emit the delta SMT-LIB2 script for `vc_idx` against `shared_set`, if eligible.
    #[must_use]
    pub fn vc_delta_smt2(&self, vc_idx: usize) -> Option<String> {
        if !self.is_eligible_shared(vc_idx) || self.shared_indices.is_empty() {
            return None;
        }
        let (plan, pruned) = self.plan_and_pruned(vc_idx)?;
        Some(emit_vc_delta_smt2(
            plan,
            pruned,
            &self.shared_set,
            &self.shared_indices,
            &self.decl_cache,
        ))
    }

    /// Replace assertions proven `false` (i.e. unprovable to fail) by `BoolLit(false)` in `plan`
    /// while preserving `flag_names` and `assertions` indices for exact diagnostic parity.
    ///
    /// Callers MUST only pass masks backed by independently verified refutation certificates
    /// and MUST compute any cache key before calling this method.
    pub fn narrow_proved_assertions(&mut self, vc_idx: usize, proved: &[bool]) {
        let Some((plan, _)) = self.plans.get_mut(vc_idx) else {
            return;
        };
        if plan.assertions.len() != proved.len() {
            return;
        }
        // A discharged assertion can still supply terms used by E-matching in
        // another assertion. Keep the complete, logged query for quantified
        // plans so the optimizer cannot remove their instantiation context.
        if wp::contains_quant(&plan.goal_formula, false)
            || plan
                .bool_defs
                .iter()
                .any(|(_, term)| wp::contains_quant(term, false))
        {
            return;
        }
        let proved_flags: HashSet<String> = plan
            .assertions
            .iter()
            .zip(proved.iter())
            .filter(|(_, ok)| **ok)
            .map(|((_, flag), _)| flag.clone())
            .collect();
        if proved_flags.is_empty() {
            return;
        }
        for (name, expr) in &mut plan.bool_defs {
            if proved_flags.contains(name) && !smt2_order::already_false(expr) {
                *expr = bayleaf_boogie::BoogieExpr::BoolLit(false);
            }
        }
        plan.goal_formula = plan
            .assertions
            .iter()
            .zip(proved.iter())
            .filter(|(_, ok)| !**ok)
            .map(|((_, flag), _)| bayleaf_boogie::BoogieExpr::var(flag))
            .reduce(bayleaf_boogie::BoogieExpr::or)
            .unwrap_or(bayleaf_boogie::BoogieExpr::BoolLit(false));
        // Keep `plan.wp_goal`: narrowing only replaces assertions backed by a verified
        // prover certificate, so a `Sat`/`Unknown` WP query falls back to the narrowed script.
        // Force re-emission if a pre-materialized script existed for this VC.
        if let Some(vc) = self.vcs.get_mut(vc_idx) {
            vc.smt2.clear();
            vc.smt2_delta.clear();
        }
    }

    /// Borrow the `(VcPlan, PrunedDecls)` pair for `vc_idx` when retained.
    #[must_use]
    pub fn plan_and_pruned(&self, vc_idx: usize) -> Option<(&VcPlan, &PrunedDecls<'a>)> {
        self.plans.get(vc_idx).map(|(p, pr)| (p, pr))
    }

    /// The plan with the parts of one VC, and its declarations.
    #[must_use]
    pub fn parts_and_pruned(&self, vc_idx: usize) -> Option<(&VcPlan, PrunedDecls<'a>)> {
        let parts = self.plans.get(vc_idx)?.0.parts.as_ref()?.plan();
        let index = self
            .trigger_index
            .get_or_init(|| TriggerIndex::build(self.boogie_decls));
        let pruned = prune_decls_with_index(self.boogie_decls, index, parts);
        Some((parts, pruned))
    }

    /// The script that defines the parts of one VC.
    #[must_use]
    pub fn parts_smt2(&self, vc_idx: usize, opts: &DafnyOptions) -> Option<String> {
        let (plan, pruned) = self.parts_and_pruned(vc_idx)?;
        Some(emit_smt2_cached(plan, &pruned, &self.decl_cache, opts))
    }

    /// The polarity-pure backward WP SMT-LIB2 script of one VC, when available.
    #[must_use]
    pub fn vc_wp_smt2(&self, vc_idx: usize, opts: &DafnyOptions) -> Option<String> {
        let (plan, pruned) = self.plan_and_pruned(vc_idx)?;
        smt2::emit_wp_smt2_cached(plan, pruned, &self.decl_cache, opts)
    }

    /// A proof-only order abstraction. A model of this query cannot refute a VC.
    #[must_use]
    pub fn vc_fp_order_smt2(&self, vc_idx: usize, opts: &DafnyOptions) -> Option<String> {
        let (plan, pruned) = self.plan_and_pruned(vc_idx)?;
        smt2::fp_order_wp(plan, pruned, &self.decl_cache, opts)
    }

    /// A control-flow label query for ordering errors of an already failed condition.
    #[must_use]
    pub fn diagnostic_smt2(
        &self,
        vc_idx: usize,
        opts: &DafnyOptions,
    ) -> Option<(String, Vec<i64>)> {
        let (plan, pruned) = self.plan_and_pruned(vc_idx)?;
        if plan.parts.is_some() {
            let (parts, decls) = self.parts_and_pruned(vc_idx)?;
            smt2_order::emit(parts, &decls, &self.decl_cache, opts)
        } else {
            smt2_order::emit(plan, pruned, &self.decl_cache, opts)
        }
    }

    /// Boogie's labelled check for mixed real and IEEE arithmetic. An
    /// unsatisfiable response still requires the regular robust proof.
    #[must_use]
    pub fn cast_control_query(
        &self,
        vc_idx: usize,
        opts: &DafnyOptions,
    ) -> Option<smt2_control::Query> {
        let (plan, decls) = self.plan_and_pruned(vc_idx)?;
        smt2_control::emit(plan, decls, &self.decl_cache, opts)
    }

    /// The standalone SMT-LIB2 script of one VC.
    #[must_use]
    pub fn vc_smt2(&self, vc_idx: usize, opts: &DafnyOptions) -> Option<String> {
        let (plan, pruned) = self.plan_and_pruned(vc_idx)?;
        Some(emit_smt2_cached(plan, pruned, &self.decl_cache, opts))
    }

    /// One SMT-LIB2 script that is `unsat` exactly when every VC of `batch` is proved.
    #[must_use]
    pub fn batch_smt2(&self, batch: &VcBatch, opts: &DafnyOptions) -> Option<String> {
        let items: Vec<(&VcPlan, &PrunedDecls<'_>)> = batch
            .vc_indices
            .iter()
            .map(|&idx| self.plan_and_pruned(idx))
            .collect::<Option<_>>()?;
        Some(emit_batched_smt2(
            &items,
            &self.decl_cache,
            self.core_decl_count(),
            opts,
        ))
    }

    /// The SMT-LIB2 text of one VC for a solver session: the delta against `shared_preamble`
    /// when the VC uses it, and the standalone script otherwise.
    #[must_use]
    pub fn session_vc_smt2(&self, vc_idx: usize, opts: &DafnyOptions) -> Option<String> {
        if !self.vcs.get(vc_idx)?.uses_shared {
            return self.vc_smt2(vc_idx, opts);
        }
        let (plan, pruned) = self.plan_and_pruned(vc_idx)?;
        Some(emit_vc_delta_smt2(
            plan,
            pruned,
            &self.shared_set,
            &self.shared_indices,
            &self.decl_cache,
        ))
    }

    /// The SMT-LIB2 text of one batch, as a delta against `shared_preamble` if `delta`.
    /// A batch of one VC has the text of that VC.
    #[must_use]
    pub fn session_batch_smt2(
        &self,
        batch: &VcBatch,
        delta: bool,
        opts: &DafnyOptions,
    ) -> Option<String> {
        if let [vc_idx] = batch.vc_indices[..] {
            return if delta {
                self.session_vc_smt2(vc_idx, opts)
            } else {
                self.vc_smt2(vc_idx, opts)
            };
        }
        if !delta {
            return self.batch_smt2(batch, opts);
        }
        let items: Vec<(&VcPlan, &PrunedDecls<'_>)> = batch
            .vc_indices
            .iter()
            .map(|&idx| self.plan_and_pruned(idx))
            .collect::<Option<_>>()?;
        Some(emit_batched_smt2_delta(
            &items,
            &self.shared_set,
            &self.shared_indices,
            &self.decl_cache,
            self.core_decl_count,
        ))
    }

    /// Materialize individual SMT-LIB2 for `vc_idx` if it was deferred during batching.
    pub fn materialize_vc_smt2(&mut self, vc_idx: usize, opts: &DafnyOptions) {
        let parts_smt2 = self.parts_smt2(vc_idx, opts);
        if let Some(vc) = self.vcs.get_mut(vc_idx)
            && vc.smt2.is_empty()
            && let Some((plan, pruned)) = self.plans.get(vc_idx)
        {
            vc.smt2 = emit_smt2_cached(plan, pruned, &self.decl_cache, opts);
            vc.parts.smt2 = parts_smt2.unwrap_or_default();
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
        self.materialize_vc_smt2(vc_idx, opts);
    }
}

fn compute_shared_decls(
    plans: &[(VcPlan, PrunedDecls<'_>)],
    robust: &[bool],
    opts: &DafnyOptions,
) -> (Vec<usize>, HashSet<usize>, Vec<bool>) {
    let custom_opts = !opts.solver_options.is_empty()
        || !opts.boogie_options.is_empty()
        || opts.resource_limit.is_some();
    let nothing_shared = || (Vec::new(), HashSet::new(), vec![false; plans.len()]);
    if custom_opts || plans.len() < 2 {
        return nothing_shared();
    }
    // A delta has no solver options of its own. Only the default arithmetic
    // setting can share this preamble, including for lazy session emission.
    let compatible = |p: &VcPlan| {
        p.arithmetic_solver.is_none() && p.resource_limit.is_none() && !plan_has_exists(p)
    };
    let mut candidate_idxs: Vec<usize> = plans
        .iter()
        .enumerate()
        .filter_map(|(i, (p, pruned))| (pruned.indices.len() >= 16 && compatible(p)).then_some(i))
        .collect();
    // The one reusable preamble has a fixed arithmetic solver. Share it
    // within the larger compatible group and emit the others independently.
    let robust_count = candidate_idxs.iter().filter(|&&i| robust[i]).count();
    let shared_robust = robust_count > candidate_idxs.len() / 2;
    candidate_idxs.retain(|&i| robust[i] == shared_robust);
    if candidate_idxs.len() < 2 {
        return nothing_shared();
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
            return nothing_shared();
        }
        clustered
    };

    let shared_set: HashSet<usize> = shared_vec.iter().copied().collect();
    // Soundness guard: a VC is eligible ONLY when its pruned set is a superset of shared_set
    // and it contains no existential quantifiers (which can behave differently under push/pop).
    // Both `pruned.indices` (from `BitSet::iter_ones()`) and `shared_vec` (from `BTreeMap`) are sorted.
    let is_sorted_subset = |superset: &[usize], subset: &[usize]| -> bool {
        let mut j = 0_usize;
        for &need in subset {
            while j < superset.len() && superset[j] < need {
                j += 1;
            }
            if j == superset.len() || superset[j] != need {
                return false;
            }
            j += 1;
        }
        true
    };
    let eligible: Vec<bool> = plans
        .iter()
        .enumerate()
        .map(|(i, (p, pruned))| {
            if robust[i] != shared_robust
                || pruned.indices.len() < shared_set.len()
                || !compatible(p)
            {
                return false;
            }
            is_sorted_subset(&pruned.indices, &shared_vec)
        })
        .collect();
    let eligible_count = eligible.iter().filter(|&&ok| ok).count();
    if eligible_count < 2 {
        return nothing_shared();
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

/// Prepare verification conditions and batches for in-process solving, deferring SMT-LIB2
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

/// Prepare verification conditions and batches for cold solving while skipping procedures
/// satisfied by an incremental member cache.
#[must_use]
pub fn prepare_vcs_batched_subset<'a, S: std::hash::BuildHasher>(
    boogie: &'a BoogieProgram,
    opts: &DafnyOptions,
    sources: &SourceMap,
    skip_proc_names: &HashSet<String, S>,
) -> PreparedVerification<'a> {
    prepare_vcs_batched_inner(boogie, opts, sources, &[], false, Some(skip_proc_names))
}

/// Prepare verification conditions and batches for in-process solving while skipping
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

/// Prepare the same conditions, batches and preamble as [`prepare_vcs_batched_filtered`], but
/// without script text.
///
/// The caller writes the scripts one at a time with [`PreparedVerification::session_vc_smt2`] and
/// [`PreparedVerification::session_batch_smt2`], so that they are never all in memory.
///
/// Takes the procedures out of `boogie` and drops each one after its plan is made. No script text
/// is kept. Returns `None` as soon as `has_memory`, which is called before each procedure and
/// before the batches are made, returns `false`.
#[must_use]
pub fn prepare_vcs_for_session<'a>(
    boogie: &'a mut BoogieProgram,
    opts: &DafnyOptions,
    sources: &SourceMap,
    member_prefixes: &[&str],
    has_memory: &dyn Fn() -> bool,
) -> Option<PreparedVerification<'a>> {
    let division = division(opts);
    let mut procs = std::mem::take(&mut boogie.procs);
    // The session asks one question for each condition, so it needs a flag for each check.
    for cmd in procs.iter_mut().flat_map(|p| &mut p.body) {
        cmd.split_goals();
    }
    procs.retain(|p| {
        proc_matches_filters(p, opts, sources) && proc_has_member_prefix(p, member_prefixes)
    });
    let decls: &'a [BoogieDecl] = &boogie.decls;
    let trigger_index = TriggerIndex::build(decls);
    let mut vcs = Vec::new();
    let mut plans = Vec::new();
    for proc_decl in procs {
        if !has_memory() {
            return None;
        }
        for (vc, plan, pruned) in
            lower_proc_plans(decls, &trigger_index, &proc_decl, division, false)
        {
            vcs.push(vc);
            plans.push((plan, pruned));
        }
    }
    if !has_memory() {
        return None;
    }
    let decl_cache = DeclSmtCache::new(decls);
    let core_decl_count = boogie.core_decl_count;
    if vcs.len() < 2 {
        let prepared =
            PreparedVerification::unbatched(decls, core_decl_count, vcs, plans, decl_cache);
        return Some(prepared);
    }
    let mut prepared = batch_plans(
        decls,
        core_decl_count,
        (vcs, plans),
        decl_cache,
        opts,
        ScriptText::PreambleOnly,
    );
    if !prepared.shared_preamble.is_empty() {
        for (vc, &eligible) in prepared.vcs.iter_mut().zip(&prepared.eligible_shared) {
            vc.uses_shared = eligible;
        }
    }
    Some(prepared)
}

fn proc_has_member_prefix(proc_decl: &BoogieProc, member_prefixes: &[&str]) -> bool {
    member_prefixes.is_empty()
        || member_prefixes
            .iter()
            .any(|pref| proc_decl.member_name.starts_with(pref))
}

/// The SMT-LIB2 text that [`batch_plans`] writes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ScriptText {
    All,
    PreambleOnly,
    Nothing,
}

fn prepare_vcs_batched_inner<'a, S: std::hash::BuildHasher>(
    boogie: &'a BoogieProgram,
    opts: &DafnyOptions,
    sources: &SourceMap,
    member_prefixes: &[&str],
    skip_eager_smt2: bool,
    skip_proc_names: Option<&HashSet<String, S>>,
) -> PreparedVerification<'a> {
    let division = division(opts);
    let retain_ast_plans = skip_proc_names.is_some() || opts.solver_log.is_some();
    let allow_batching = !opts.strict_fresh_solver
        && !opts.needs_unsat_cores()
        && opts.solver_log.is_none()
        && division == Division::Parts
        && (opts.no_cache || retain_ast_plans);

    let procs: Vec<&BoogieProc> = boogie
        .procs
        .iter()
        .filter(|p| {
            proc_matches_filters(p, opts, sources)
                && skip_proc_names.is_none_or(|skip| !skip.contains(&p.name))
                && proc_has_member_prefix(p, member_prefixes)
        })
        .collect();
    let decl_cache = DeclSmtCache::new(&boogie.decls);
    if procs.is_empty() {
        return PreparedVerification::unbatched(
            &boogie.decls,
            boogie.core_decl_count,
            Vec::new(),
            Vec::new(),
            decl_cache,
        );
    }
    let order_errors =
        opts.error_limit > 0 && division == Division::Parts && !opts.needs_unsat_cores();
    if !allow_batching && !retain_ast_plans && !order_errors {
        let vcs = generate_vcs(boogie, opts, sources);
        return PreparedVerification::unbatched(
            &boogie.decls,
            boogie.core_decl_count,
            vcs,
            Vec::new(),
            decl_cache,
        );
    }

    let trigger_index = TriggerIndex::build(&boogie.decls);
    let lowered = flat_map_procs(&procs, |proc_decl| {
        lower_proc_plans(
            &boogie.decls,
            &trigger_index,
            proc_decl,
            division,
            opts.needs_unsat_cores(),
        )
    });
    let mut vcs = Vec::with_capacity(lowered.len());
    let mut plans = Vec::with_capacity(lowered.len());
    for (vc, plan, pruned) in lowered {
        vcs.push(vc);
        plans.push((plan, pruned));
    }

    if vcs.len() < 2 || !allow_batching {
        if !skip_eager_smt2 {
            for idx in 0..vcs.len() {
                let (plan, pruned) = &plans[idx];
                vcs[idx].smt2 = emit_smt2_cached(plan, pruned, &decl_cache, opts);
                if let Some(parts) = &plan.parts {
                    let parts = parts.plan();
                    let pruned = prune_decls_with_index(&boogie.decls, &trigger_index, parts);
                    vcs[idx].parts.smt2 = emit_smt2_cached(parts, &pruned, &decl_cache, opts);
                }
            }
        }
        return PreparedVerification::unbatched(
            &boogie.decls,
            boogie.core_decl_count,
            vcs,
            plans,
            decl_cache,
        );
    }

    let text = if skip_eager_smt2 {
        ScriptText::Nothing
    } else {
        ScriptText::All
    };
    batch_plans(
        &boogie.decls,
        boogie.core_decl_count,
        (vcs, plans),
        decl_cache,
        opts,
        text,
    )
}

/// Find the shared declarations of at least two lowered VCs and group the VCs into batches.
#[allow(clippy::too_many_lines)]
fn batch_plans<'a>(
    decls: &'a [BoogieDecl],
    core_decl_count: usize,
    (mut vcs, plans): (Vec<VerificationCondition>, Vec<(VcPlan, PrunedDecls<'a>)>),
    decl_cache: DeclSmtCache<'a>,
    opts: &DafnyOptions,
    text: ScriptText,
) -> PreparedVerification<'a> {
    let robust = smt2::robust_plans(&plans, decls.len());
    let (shared_indices, shared_set, eligible_shared) = if plans.len() >= 3 {
        compute_shared_decls(&plans, &robust, opts)
    } else {
        (Vec::new(), HashSet::new(), Vec::new())
    };
    let shared_robust = eligible_shared
        .iter()
        .zip(&robust)
        .any(|(&ok, &wide)| ok && wide);
    let shared_preamble = if text == ScriptText::Nothing
        || shared_indices.is_empty()
        || eligible_shared.iter().filter(|&&ok| ok).count() < 3
    {
        String::new()
    } else {
        emit_shared_preamble(&shared_indices, &decl_cache, opts, shared_robust)
    };

    let has_exists: Vec<bool> = plans
        .iter()
        .map(|(plan, _)| plan_has_exists(plan))
        .collect();
    let mut groups: BTreeMap<_, Vec<usize>> = BTreeMap::new();
    let mut batch_groups: Vec<Vec<usize>> = Vec::new();
    for (idx, (plan, _)) in plans.iter().enumerate() {
        let vc = &vcs[idx];
        if vc.member_name.starts_with("Vacuity_")
            || has_exists[idx]
            || vc.isolated
            // The conditions of a batch share their declarations, also a definition that is
            // hidden in one of them.
            || plan.revealed.is_some()
        {
            batch_groups.push(vec![idx]);
            continue;
        }
        let plan = &plans[idx].0;
        let kind_bucket = u8::from(vc.kind != "well-formedness");
        groups
            .entry((
                plan.time_limit,
                plan.resource_limit,
                (plan.arithmetic_solver, robust[idx]),
                kind_bucket,
            ))
            .or_default()
            .push(idx);
    }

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
    // Recursive definitions add quantified unfolding axioms for each fuel
    // layer. A selector guards those axioms logically, but their triggers
    // still participate in search for an unrelated arithmetic obligation.
    // Keep the two classes in separate batches, retaining the same VC IDs.
    let layered: Vec<bool> = plans
        .iter()
        .map(|(_, pruned)| {
            pruned.indices.iter().zip(&pruned.decls).any(|(&idx, decl)| {
                idx >= core_decl_count
                    && matches!(decl, BoogieDecl::Function { params, .. }
                        if params.iter().any(|(_, sort)| matches!(sort, bayleaf_boogie::BoogieSort::LayerType)))
            })
        })
        .collect();
    let vc_conflicts = |i: usize, j: usize| -> bool {
        layered[i] != layered[j]
            || wf_targets[i].is_some_and(|f| referenced_fns[j].contains(f))
            || wf_targets[j].is_some_and(|f| referenced_fns[i].contains(f))
    };

    #[cfg(not(target_arch = "wasm32"))]
    let base_max_batches = std::thread::available_parallelism()
        .map_or(4, std::num::NonZeroUsize::get)
        .clamp(1, 8);
    #[cfg(target_arch = "wasm32")]
    let base_max_batches = 4_usize;
    let small_vc_count = plans
        .iter()
        .filter(|(p, _)| p.bool_defs.len() <= 16 && p.assertions.len() <= 6)
        .count();
    let max_batches = if plans.len() <= 8 && small_vc_count >= 2 {
        base_max_batches.min(small_vc_count.div_ceil(4).max(1))
    } else {
        base_max_batches
    };
    for ((_, _, _, kind_bucket), mut idxs) in groups {
        idxs.sort_by_key(|&i| {
            let p = &plans[i].0;
            std::cmp::Reverse(p.bool_defs.len() + p.assertions.len())
        });
        let mut bins: Vec<(usize, Vec<usize>)> = Vec::new();
        let mut retired_bins = 0_usize;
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
            let total_bins = bins.len() + retired_bins;
            if (total_bins >= max_batches || total_bins * max_per_batch >= plans.len())
                && let Some(bin_pos) = bins
                    .iter()
                    .enumerate()
                    .filter(|(_, (_, members))| {
                        members.len() < max_per_batch
                            && members.iter().all(|&m| !vc_conflicts(idx, m))
                    })
                    .min_by_key(|(_, (w, _))| *w)
                    .map(|(p, _)| p)
            {
                bins[bin_pos].0 += weight;
                bins[bin_pos].1.push(idx);
                if bins[bin_pos].1.len() >= max_per_batch {
                    let (_, full_members) = bins.swap_remove(bin_pos);
                    batch_groups.push(full_members);
                    retired_bins += 1;
                }
            } else {
                bins.push((weight, vec![idx]));
            }
        }
        for (_, members) in bins {
            batch_groups.push(members);
        }
    }

    let has_shared = !shared_preamble.is_empty();
    let workers = batch_groups.len().min(base_max_batches);
    let build_one = |bi: usize| {
        let members = &batch_groups[bi];
        let uses_shared = has_shared && members.iter().all(|&i| eligible_shared[i]);
        let (smt2, smt2_delta) = if text != ScriptText::All {
            (String::new(), String::new())
        } else if let [i] = members[..] {
            let (plan, pruned) = &plans[i];
            let smt2 = emit_smt2_cached(plan, pruned, &decl_cache, opts);
            let delta = if uses_shared {
                emit_vc_delta_smt2(plan, pruned, &shared_set, &shared_indices, &decl_cache)
            } else {
                String::new()
            };
            (smt2, delta)
        } else {
            let items: Vec<(&VcPlan, &PrunedDecls<'a>)> = members
                .iter()
                .map(|&i| (&plans[i].0, &plans[i].1))
                .collect();
            let smt2 = emit_batched_smt2(&items, &decl_cache, core_decl_count, opts);
            let delta = if uses_shared {
                emit_batched_smt2_delta(
                    &items,
                    &shared_set,
                    &shared_indices,
                    &decl_cache,
                    core_decl_count,
                )
            } else {
                String::new()
            };
            (smt2, delta)
        };
        VcBatch {
            vc_indices: members.clone(),
            smt2,
            uses_shared,
            smt2_delta,
        }
    };
    let batches = parallel_map(batch_groups.len(), workers, build_one);

    for batch in &batches {
        if let [i] = batch.vc_indices[..] {
            let vc = &mut vcs[i];
            vc.smt2.clone_from(&batch.smt2);
            if batch.uses_shared {
                vc.uses_shared = true;
                vc.smt2_delta.clone_from(&batch.smt2_delta);
            }
        }
    }

    PreparedVerification {
        vcs,
        batches,
        shared_preamble,
        lazy_preamble: OnceLock::new(),
        boogie_decls: decls,
        core_decl_count,
        shared_indices,
        shared_set,
        eligible_shared,
        shared_robust,
        plans,
        decl_cache,
        trigger_index: OnceLock::new(),
    }
}

/// Generate SMT-LIB2 verification conditions from a [`BoogieProgram`].
#[must_use]
pub fn generate_vcs(
    boogie: &BoogieProgram,
    opts: &DafnyOptions,
    sources: &SourceMap,
) -> Vec<VerificationCondition> {
    let division = division(opts);
    let procs: Vec<&BoogieProc> = boogie
        .procs
        .iter()
        .filter(|p| proc_matches_filters(p, opts, sources))
        .collect();
    if procs.is_empty() {
        return Vec::new();
    }
    let trigger_index = TriggerIndex::build(&boogie.decls);
    let decl_cache = DeclSmtCache::new(&boogie.decls);
    flat_map_procs(&procs, |proc_decl| {
        lower_proc_to_vcs(
            boogie,
            &trigger_index,
            &decl_cache,
            proc_decl,
            opts,
            division,
        )
    })
}

/// Generate one SMT-LIB2 verification condition for each assertion of a single Boogie procedure, to
/// find the assertions that fail.
#[must_use]
pub fn generate_isolated_vcs_for_proc(
    program: &BoogieProgram,
    proc_name: &str,
    opts: &DafnyOptions,
) -> Vec<VerificationCondition> {
    let vcs = generate_vcs_for_procs(program, &[proc_name], opts, Division::AssertionsOfParts);
    vcs.into_iter().flatten().collect()
}

/// The conditions of each procedure in `names`.
#[must_use]
pub fn generate_vcs_for_procs(
    program: &BoogieProgram,
    names: &[&str],
    opts: &DafnyOptions,
    division: Division,
) -> Vec<Vec<VerificationCondition>> {
    let trigger_index = TriggerIndex::build(&program.decls);
    let decl_cache = DeclSmtCache::new(&program.decls);
    let by_name: HashMap<&str, &BoogieProc> =
        program.procs.iter().map(|p| (p.name.as_str(), p)).collect();
    let lower = |name: &&str| {
        by_name.get(name).map_or_else(Vec::new, |proc| {
            let (index, cache) = (&trigger_index, &decl_cache);
            lower_proc_to_vcs(program, index, cache, proc, opts, division)
        })
    };
    names.iter().map(lower).collect()
}

/// Check whether `body` contains any `split_here` or `focus` assertion marker.
#[must_use]
pub fn proc_has_split_or_focus(body: &[BoogieCmd]) -> bool {
    body.iter().any(|cmd| match cmd {
        BoogieCmd::Assert(meta, _) => meta.is_split_here || meta.is_focus,
        BoogieCmd::Goal { .. } => cmd.checks().any(|m| m.is_split_here || m.is_focus),
        BoogieCmd::If {
            then_cmds,
            else_cmds,
            ..
        } => proc_has_split_or_focus(then_cmds) || proc_has_split_or_focus(else_cmds),
        BoogieCmd::Block(cmds) | BoogieCmd::LoopScope { body: cmds, .. } => {
            proc_has_split_or_focus(cmds)
        }
        BoogieCmd::Label(_, inner) => proc_has_split_or_focus(std::slice::from_ref(inner.as_ref())),
        BoogieCmd::Capture(_)
        | BoogieCmd::Inline(_)
        | BoogieCmd::Assume(_)
        | BoogieCmd::AssumeWhere(_)
        | BoogieCmd::TrackedAssume(..)
        | BoogieCmd::Reveal(_)
        | BoogieCmd::Assign(_)
        | BoogieCmd::Havoc(_)
        | BoogieCmd::Return
        | BoogieCmd::Break(_)
        | BoogieCmd::Continue(_)
        | BoogieCmd::ContinueTarget => false,
    })
}

/// Check whether `proc_decl` passes the current include/symbol/position filters.
#[must_use]
pub fn proc_matches_filters(
    proc_decl: &BoogieProc,
    opts: &DafnyOptions,
    sources: &SourceMap,
) -> bool {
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
    if !opts.matches_symbol(&proc_decl.member_name)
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

/// If the lines of a declaration agree with a value of `--filter-position`.
#[must_use]
pub fn matches_filter_position(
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
        if let Ok(last) = right.parse::<u32>() {
            if let Some((file_part, line_part)) = left.rsplit_once(':')
                && let Ok(line) = line_part.parse::<u32>()
            {
                return path_matches(file_part) && start_line <= line && line <= end_line;
            }
            return path_matches(left) && start_line <= last && last <= end_line;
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

    fn nonnegative_proc() -> BoogieProc {
        BoogieProc {
            name: "Impl$$Test".to_owned(),
            verbose_name: "Test (correctness)".to_owned(),
            member_name: "Test".to_owned(),
            kind: "correctness",
            file_id: FileId(0),
            is_included: false,
            arithmetic_solver: None,
            resource_limit: None,
            isolate_assertions: false,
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
                        error_message: None,
                        nested: Vec::new(),
                        message: "x nonneg".to_owned(),
                        kind: "assertion violation",
                        is_split_here: false,
                        is_path_split: false,
                        is_focus: false,
                        is_forced: false,
                        track_id: None,
                    },
                    BoogieExpr::bin(
                        bayleaf_boogie::BBinOp::Le,
                        BoogieExpr::int(0),
                        BoogieExpr::var("x"),
                    ),
                ),
            ],
            has_call: false,
            proof_deps: Vec::new(),
            is_method_or_ctor: false,
            body_start: Span::dummy(),
        }
    }

    #[test]
    fn generates_smt2_vcs_for_proc() {
        let opts = DafnyOptions::default();
        let sm = SourceMap::new();
        let bpl = BoogieProgram {
            decls: bayleaf_boogie::build_core_theory(true),
            procs: vec![nonnegative_proc()],
            ..BoogieProgram::default()
        };
        let vcs = generate_vcs(&bpl, &opts, &sm);
        assert_eq!(vcs.len(), 1);
        assert!(vcs[0].smt2.contains("(check-sat)"));
        assert!(vcs[0].smt2.contains("bayleaf_fail_0"));
    }

    #[test]
    fn module_arithmetic_solvers_partition_batches_and_default_sessions() {
        let opts = DafnyOptions::default();
        let mut sources = SourceMap::new();
        let file = sources.add_file("solver.dfy", false, "x\n".repeat(9));
        let mut bpl = BoogieProgram::default();
        let mut template = nonnegative_proc();
        template.kind = "well-formedness";
        // Make the same declarations eligible for sharing by all procedures.
        let mut facts = BoogieExpr::BoolLit(true);
        for i in 0..18 {
            let name = format!("a{i}");
            facts = BoogieExpr::and(facts, BoogieExpr::var(&name));
            bpl.decls.push(BoogieDecl::Const {
                name,
                sort: BoogieSort::Bool,
                unique: false,
                uses: Vec::new(),
            });
        }
        template.body.insert(0, BoogieCmd::Assume(facts));
        let settings = [Some(6), None, Some(2)].repeat(3);
        for (i, &setting) in (0_u32..).zip(&settings) {
            let mut proc = template.clone();
            proc.name = format!("CheckWellformed$$Check{i}");
            proc.member_name = format!("Check{i}");
            proc.file_id = file;
            proc.span = Span::new(file, i * 2, i * 2 + 1);
            proc.arithmetic_solver = setting;
            bpl.procs.push(proc);
        }
        let prepared = prepare_vcs_for_ast_subset(&bpl, &opts, &sources, &HashSet::new());
        assert_eq!(prepared.vcs.len(), settings.len());
        assert_ne!(prepared.ensure_shared_preamble(&opts), "");
        for (i, &setting) in settings.iter().enumerate() {
            let (plan, _) = prepared.plan_and_pruned(i).expect("lowered plan");
            assert_eq!(plan.arithmetic_solver, setting);
            assert_eq!(prepared.vc_delta_smt2(i).is_some(), setting.is_none());
        }
        assert_eq!(prepared.batches.len(), 3);
        for batch in &prepared.batches {
            let indices = &batch.vc_indices;
            let setting = settings[indices[0]];
            assert_eq!(indices.len(), 3);
            assert!(indices.iter().all(|&idx| settings[idx] == setting));
            let script = prepared.batch_smt2(batch, &opts).expect("batch script");
            let last = script.lines().rfind(|s| s.contains(":smt.arith.solver "));
            assert_eq!(
                last.expect("arithmetic solver"),
                format!("(set-option :smt.arith.solver {})", setting.unwrap_or(2))
            );
        }
    }

    #[test]
    fn wide_and_ordinary_conditions_use_independent_batches_and_preambles() {
        use bayleaf_boogie::BBinOp;
        let opts = DafnyOptions::default();
        let mut sources = SourceMap::new();
        let file = sources.add_file("wide.dfy", false, "x\n".repeat(8));
        let mut bpl = BoogieProgram::default();
        let mut template = nonnegative_proc();
        template.kind = "well-formedness";
        let mut facts = BoogieExpr::BoolLit(true);
        for i in 0..18 {
            let name = format!("fact{i}");
            facts = BoogieExpr::and(facts, BoogieExpr::var(&name));
            bpl.decls.push(BoogieDecl::Const {
                name,
                sort: BoogieSort::Bool,
                unique: false,
                uses: Vec::new(),
            });
        }
        template.body.insert(0, BoogieCmd::Assume(facts));
        for wide_majority in [false, true] {
            bpl.procs.clear();
            let wide = |i: usize| (i < 5) == wide_majority;
            for i in 0..8_u32 {
                let mut proc = template.clone();
                proc.name = format!("CheckWellformed$$P{i}");
                proc.member_name = format!("P{i}");
                proc.file_id = file;
                proc.span = Span::new(file, i * 2, i * 2 + 1);
                if wide(i as usize) {
                    proc.body.insert(
                        0,
                        BoogieCmd::Assume(BoogieExpr::bin(
                            BBinOp::Le,
                            BoogieExpr::var("x"),
                            BoogieExpr::IntLit("7".repeat(330)),
                        )),
                    );
                }
                bpl.procs.push(proc);
            }
            let prepared = prepare_vcs_for_ast_subset(&bpl, &opts, &sources, &HashSet::new());
            let setting = |wide: bool| {
                format!(
                    "(set-option :smt.arith.solver {})",
                    if wide { 6 } else { 2 }
                )
            };
            assert!(
                prepared
                    .ensure_shared_preamble(&opts)
                    .contains(&setting(wide_majority))
            );
            for i in 0..8 {
                assert_eq!(
                    prepared.vc_delta_smt2(i).is_some(),
                    wide(i) == wide_majority
                );
            }
            assert!(prepared.batches.iter().any(|b| b.vc_indices.len() > 1));
            for batch in &prepared.batches {
                let group = wide(batch.vc_indices[0]);
                assert!(batch.vc_indices.iter().all(|&i| wide(i) == group));
                let script = prepared.batch_smt2(batch, &opts).expect("batch script");
                assert!(script.contains(&setting(group)));
            }
        }
    }

    #[test]
    fn layered_definitions_and_independent_arithmetic_keep_distinct_batches() {
        let opts = DafnyOptions {
            no_cache: true,
            solver_options: vec!["smt.arith.solver=6".to_owned()],
            ..DafnyOptions::default()
        };
        let mut sm = SourceMap::new();
        let file = sm.add_file("batch.dfy", false, "a\nb\nc\nd\n".to_owned());
        let core = bayleaf_boogie::build_core_theory(true);
        let mut bpl = BoogieProgram {
            core_decl_count: core.len(),
            decls: core,
            ..BoogieProgram::default()
        };
        bpl.decls.push(BoogieDecl::Function {
            name: "unfolded".to_owned(),
            params: vec![("fuel".to_owned(), BoogieSort::LayerType)],
            ret: BoogieSort::Bool,
            body: None,
            uses: Vec::new(),
        });
        for idx in 0..4 {
            let mut proc = nonnegative_proc();
            proc.name = format!("Impl$$Check{idx}");
            proc.member_name = format!("Check{idx}");
            proc.file_id = file;
            proc.span = Span::new(file, idx * 2, idx * 2 + 1);
            if let Some(BoogieCmd::Assert(meta, _)) = proc.body.last_mut() {
                meta.span = proc.span;
            }
            if idx % 2 == 0 {
                proc.params.push(("fuel".to_owned(), BoogieSort::LayerType));
                proc.body.insert(
                    0,
                    BoogieCmd::Assume(BoogieExpr::app("unfolded", vec![BoogieExpr::var("fuel")])),
                );
            }
            bpl.procs.push(proc);
        }
        let prepared = prepare_vcs_for_ast_subset(&bpl, &opts, &sm, &HashSet::new());
        let members: Vec<_> = prepared
            .batches
            .iter()
            .map(|b| b.vc_indices.clone())
            .collect();
        assert_eq!(members, [vec![0, 2], vec![1, 3]]);
        assert_eq!(prepared.vcs.len(), 4);
        for (idx, vc) in prepared.vcs.iter().enumerate() {
            assert_eq!(vc.member_name, format!("Check{idx}"));
            assert_eq!(vc.assertions.len(), 1);
            assert_eq!(vc.assertions[0].span, bpl.procs[idx].span);
            let script = prepared
                .vc_smt2(idx, &opts)
                .expect("each VC remains available");
            assert_eq!(script.contains("unfolded"), idx % 2 == 0);
        }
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
                    error_message: None,
                    nested: Vec::new(),
                    message: format!("a{id}"),
                    kind: "assertion violation",
                    is_split_here: split,
                    is_path_split: false,
                    is_focus: focus,
                    is_forced: false,
                    track_id: None,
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
            arithmetic_solver: None,
            resource_limit: None,
            isolate_assertions: false,
            time_limit: None,
            span: Span::new(fid, 2, 3), // line 2
            params: vec![("x".to_owned(), BoogieSort::Int)],
            locals: Vec::new(),
            body: vec![
                make_assert(0, false, false),
                make_assert(1, true, false),
                make_assert(2, false, false),
            ],
            has_call: false,
            proof_deps: Vec::new(),
            is_method_or_ctor: false,
            body_start: Span::dummy(),
        });

        let vcs_split = generate_vcs(&bpl, &opts, &sm);
        assert_eq!(vcs_split.len(), 2);

        bpl.procs[0].body = vec![make_assert(0, false, false), make_assert(1, false, true)];
        let vcs_focus = generate_vcs(&bpl, &opts, &sm);
        assert_eq!(vcs_focus.len(), 1);
        assert_eq!(vcs_focus[0].assertions.len(), 2);
        assert_eq!(vcs_focus[0].assertions[0].id, 0);
        assert_eq!(vcs_focus[0].assertions[1].id, 1);

        opts.boogie_options = vec!["/vcsSplitOnEveryAssert".to_owned()];
        bpl.procs[0].body = vec![make_assert(0, false, false), make_assert(1, false, false)];
        let vcs_iso = generate_vcs(&bpl, &opts, &sm);
        assert_eq!(vcs_iso.len(), 2);

        opts.filter_position = vec!["test.dfy:2".to_owned()];
        assert_eq!(generate_vcs(&bpl, &opts, &sm).len(), 2);
        opts.filter_position = vec!["test.dfy:99".to_owned()];
        assert_eq!(generate_vcs(&bpl, &opts, &sm).len(), 0);
    }

    fn two_assertions() -> (BoogieProgram, DafnyOptions, SourceMap) {
        let opts = DafnyOptions {
            no_cache: true,
            ..DafnyOptions::default()
        };
        let mut sm = SourceMap::new();
        let fid = sm.add_file("wp.dfy", false, "a\nb\nc\n".to_owned());
        let mut bpl = BoogieProgram {
            decls: bayleaf_boogie::build_core_theory(true),
            ..BoogieProgram::default()
        };
        let make_assert = |id: usize, expr: BoogieExpr| {
            BoogieCmd::Assert(
                AssertMeta {
                    id,
                    span: Span::new(fid, 1, 2),
                    related: None,
                    related_message: None,
                    error_message: None,
                    nested: Vec::new(),
                    message: format!("a{id}"),
                    kind: "assertion violation",
                    is_split_here: false,
                    is_path_split: false,
                    is_focus: false,
                    is_forced: false,
                    track_id: None,
                },
                expr,
            )
        };
        bpl.procs.push(BoogieProc {
            name: "Impl$$KeepWp".to_owned(),
            verbose_name: "KeepWp (correctness)".to_owned(),
            member_name: "KeepWp".to_owned(),
            kind: "correctness",
            file_id: fid,
            is_included: false,
            arithmetic_solver: None,
            resource_limit: None,
            isolate_assertions: false,
            time_limit: None,
            span: Span::new(fid, 1, 2),
            params: vec![("x".to_owned(), BoogieSort::Int)],
            locals: Vec::new(),
            body: vec![
                make_assert(0, BoogieExpr::BoolLit(true)),
                make_assert(
                    1,
                    BoogieExpr::bin(
                        bayleaf_boogie::BBinOp::Le,
                        BoogieExpr::int(0),
                        BoogieExpr::var("x"),
                    ),
                ),
            ],
            has_call: false,
            proof_deps: Vec::new(),
            is_method_or_ctor: false,
            body_start: Span::dummy(),
        });
        (bpl, opts, sm)
    }

    #[test]
    fn narrow_proved_assertions_keeps_wp_goal() {
        let (bpl, opts, sm) = two_assertions();
        let mut prepared = prepare_vcs_batched_for_ast(&bpl, &opts, &sm);
        assert_eq!(prepared.vcs.len(), 1);
        assert!(
            prepared
                .plan_and_pruned(0)
                .is_some_and(|(p, _)| p.wp_goal.is_some())
        );
        prepared.narrow_proved_assertions(0, &[true, false]);
        assert!(
            prepared
                .plan_and_pruned(0)
                .is_some_and(|(p, _)| p.wp_goal.is_some())
        );
        let wp_smt2 = prepared.vc_wp_smt2(0, &opts).expect("expected wp smt2");
        assert!(wp_smt2.contains("bayleaf_wp_ok_0"));
        assert!(wp_smt2.contains("(check-sat)"));
    }

    #[test]
    fn quantified_plans_keep_the_complete_trigger_context() {
        let (mut bpl, opts, sm) = two_assertions();
        let q = BoogieExpr::var("k");
        let lit = BoogieExpr::app("LitInt", vec![q.clone()]);
        let property = BoogieExpr::forall(
            vec![("k".to_owned(), BoogieSort::Int)],
            vec![vec![lit.clone()]],
            None,
            BoogieExpr::eq(lit, q),
        );
        let body = &mut bpl.procs.first_mut().expect("one procedure").body;
        let Some(BoogieCmd::Assert(_, condition)) = body.first_mut() else {
            panic!("missing assertion")
        };
        *condition = BoogieExpr::eq(
            BoogieExpr::app("LitInt", vec![BoogieExpr::int(2)]),
            BoogieExpr::int(2),
        );
        body.insert(0, BoogieCmd::Assume(property));
        let mut prepared = prepare_vcs_batched_for_ast(&bpl, &opts, &sm);
        let before = prepared.vc_smt2(0, &opts).expect("quantified proof");
        assert!(before.contains("forall"));
        assert_eq!(
            prepared
                .plan_and_pruned(0)
                .expect("plan")
                .0
                .assertions
                .len(),
            2
        );
        prepared.narrow_proved_assertions(0, &[true, false]);
        assert_eq!(prepared.vc_smt2(0, &opts).expect("full proof"), before);
    }
}
