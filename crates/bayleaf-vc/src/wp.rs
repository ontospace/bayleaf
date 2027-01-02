use std::collections::{HashMap, HashSet};
use std::ops::Range;
use std::sync::{Arc, OnceLock};

use bayleaf_boogie::{AssertMeta, BBinOp, BoogieExpr, BoogieSort};

use crate::dsa::{DsaCmd, DsaResult};
use crate::focus::{FocusPart, first_blocks, focus_parts};
use crate::reveal::{FirstBranch, RevealedState, revealed_at_assertions};

use crate::wp_guards as guards;

#[path = "wp_lifted.rs"]
mod lifted;

#[derive(Debug, Clone)]
pub struct VcPlan {
    pub bool_defs: Vec<(String, BoogieExpr)>,
    pub dsa_vars: Vec<(String, BoogieSort)>,
    pub assertions: Vec<(AssertMeta, String)>,
    /// The same condition with one flag for each check of the assertions that have more than one.
    pub parts: Option<Box<PartsPlan>>,
    pub goal_formula: BoogieExpr,
    /// Polarity-pure backward WP refutation formula (`not (let ((ok_...)) ... ok_0)`).
    /// When `Some`, `bayleaf-smt` tries this first: `unsat` finishes immediately without
    /// bi-implication trigger blowup, while `sat` falls back to `bool_defs` + `goal_formula`
    /// to localize exact failing assertions and counterexamples.
    pub wp_goal: Option<BoogieExpr>,
    /// The solver requested by the enclosing module, before embedding overrides.
    pub arithmetic_solver: Option<u32>,
    pub resource_limit: Option<u64>,
    pub time_limit: Option<u64>,
    /// The definitions that the plan can use. `None` if it can use all.
    pub revealed: Option<RevealedState>,
    /// Unsat-core assumption IDs referenced by this plan (empty when unsat cores are off).
    pub track_ids: Vec<String>,
    /// Function-definition tracking IDs visible in this plan after pruning.
    pub visible_fn_dep_ids: Vec<String>,
}

/// How the assertions of a procedure are divided over plans.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Division {
    /// One plan for each part of the procedure.
    Parts,
    /// One plan for each assertion, which is a part of its own.
    Assertions,
    /// One plan for each assertion, to find the assertions of a part that fail. Each plan can use
    /// the definitions that the part can use.
    AssertionsOfParts,
}

/// Returns `true` when `plan`'s goal or any boolean definition contains an existential quantifier.
#[must_use]
pub fn plan_has_exists(plan: &VcPlan) -> bool {
    contains_quant(&plan.goal_formula, true)
        || plan.bool_defs.iter().any(|(_, e)| contains_quant(e, true))
}

/// Whether `e` contains a quantifier, or with `exists_only` specifically an existential one.
pub(crate) fn contains_quant(e: &BoogieExpr, exists_only: bool) -> bool {
    any_term(
        e,
        &|term| matches!(term, BoogieExpr::Quant { is_forall, .. } if !exists_only || !is_forall),
    )
}

fn contains_fp_bound(e: &BoogieExpr) -> bool {
    any_term(e, &|term| {
        matches!(term, BoogieExpr::App(name, _) if matches!(name.as_str(),
            "fp32_lt" | "fp32_le" | "fp32_gt" | "fp32_ge" |
            "fp64_lt" | "fp64_le" | "fp64_gt" | "fp64_ge"))
    })
}

fn any_term(e: &BoogieExpr, test: &impl Fn(&BoogieExpr) -> bool) -> bool {
    if test(e) {
        return true;
    }
    let has = |sub: &BoogieExpr| any_term(sub, test);
    match e {
        BoogieExpr::Quant { triggers, body, .. } => has(body) || triggers.iter().flatten().any(has),
        BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::Fp32Lit(_)
        | BoogieExpr::Fp64Lit(_)
        | BoogieExpr::BvLit(..)
        | BoogieExpr::Var(_) => false,
        BoogieExpr::BvZeroExtend(_, inner)
        | BoogieExpr::BvExtract(_, _, inner)
        | BoogieExpr::BvToInt(inner)
        | BoogieExpr::IntToBv(_, inner)
        | BoogieExpr::Unary(_, inner)
        | BoogieExpr::ConstArray(_, _, inner) => has(inner),
        BoogieExpr::Binary(_, lhs, rhs) | BoogieExpr::Select(lhs, rhs) => has(lhs) || has(rhs),
        BoogieExpr::Ite(a, b, c) | BoogieExpr::Store(a, b, c) => has(a) || has(b) || has(c),
        BoogieExpr::App(_, args) => args.iter().any(has),
        BoogieExpr::Let(bindings, body) => bindings.iter().any(|(_, v)| has(v)) || has(body),
    }
}

/// The checks that Dafny makes for the assertions of a [`VcPlan`].
#[derive(Debug, Clone)]
pub struct PartsPlan {
    /// The checks of all assertions, in order, with their flags.
    pub checks: Vec<(AssertMeta, String)>,
    /// For each assertion of the outer plan, its checks in `checks`.
    pub ranges: Vec<Range<usize>>,
    dsa: Arc<DsaResult>,
    focus: Option<FocusPart>,
    revealed: Option<RevealedState>,
    pub(crate) arithmetic_solver: Option<u32>,
    plan: OnceLock<VcPlan>,
}

impl PartsPlan {
    fn new(
        dsa: Arc<DsaResult>,
        focus: Option<FocusPart>,
        revealed: Option<RevealedState>,
        group: &[Goal],
    ) -> Self {
        let mut checks = Vec::new();
        let mut ranges = Vec::with_capacity(group.len());
        for goal in group {
            let start = checks.len();
            let with_flag = |meta: &AssertMeta| (meta.clone(), format!("bayleaf_fail_{}", meta.id));
            checks.extend(goal.checks.iter().map(with_flag));
            ranges.push(start..checks.len());
        }
        Self {
            checks,
            ranges,
            dsa,
            focus,
            revealed,
            arithmetic_solver: None,
            plan: OnceLock::new(),
        }
    }

    /// The plan that defines the flags of the checks. Most conditions have a proof and do not need
    /// it, so it is made only now.
    pub fn plan(&self) -> &VcPlan {
        self.plan.get_or_init(|| {
            let defs = definitions(&self.dsa, self.focus.as_ref(), true, &HashSet::new());
            VcPlan {
                revealed: self.revealed.clone(),
                arithmetic_solver: self.arithmetic_solver,
                ..plan_of_flags(
                    &defs.bool_defs,
                    &self.dsa.vars,
                    self.checks.clone(),
                    &defs.all_track_ids,
                )
            }
        })
    }
}

/// An assertion of a condition with the checks that Dafny makes for it.
struct Goal {
    block: usize,
    quantified_invariant: bool,
    quantified_fp_postcondition: bool,
    fp_bound: bool,
    checks: Vec<AssertMeta>,
    /// `None` for a check that is the literal `true` and is not kept as a dummy goal.
    flag: Option<String>,
}

/// The definitions of a condition: whether each point can be reached, and whether each assertion
/// fails.
struct Definitions {
    bool_defs: Vec<(String, BoogieExpr)>,
    goals: Vec<Goal>,
    has_open_check: bool,
    all_track_ids: Vec<String>,
}

/// If `split_goals`, each check of a goal is an assertion.
#[allow(clippy::too_many_lines)]
fn definitions(
    dsa: &DsaResult,
    focus: Option<&FocusPart>,
    split_goals: bool,
    kept: &HashSet<usize>,
) -> Definitions {
    let mut bool_defs: Vec<(String, BoogieExpr)> = Vec::new();
    let mut block_exit_reach: Vec<Option<String>> = vec![None; dsa.blocks.len()];
    let mut goals: Vec<Goal> = Vec::new();
    let mut all_track_ids: Vec<String> = Vec::new();
    let mut step_counter = 0_usize;
    // Checks that hold by their form are in the logs, but they need no query of their own.
    let mut has_open_check = false;

    for &bb_id in &dsa.topo_order {
        if focus.is_some_and(|part| !part.blocks.contains(&bb_id)) {
            continue;
        }
        let is_assumed = focus.is_some_and(|part| part.assumed.contains(&bb_id));
        let blk = &dsa.blocks[bb_id];
        let reach_in = if bb_id == 0 {
            BoogieExpr::BoolLit(true)
        } else {
            let combined = blk
                .incoming
                .iter()
                .filter_map(|edge| {
                    let pred_out = block_exit_reach[edge.pred].as_ref()?;
                    Some(
                        edge.guard
                            .iter()
                            .chain(&edge.phi_eqs)
                            .fold(BoogieExpr::var(pred_out), |term, cond| {
                                BoogieExpr::and(term, cond.clone())
                            }),
                    )
                })
                .reduce(BoogieExpr::or);
            let Some(combined) = combined else {
                continue;
            };
            combined
        };
        let mut cur_reach = format!("bb_in_{bb_id}");
        bool_defs.push((cur_reach.clone(), reach_in));

        let cmds = blk.cmds.iter().flat_map(|cmd| match cmd {
            DsaCmd::Goal(_, parts) if split_goals => parts.as_slice(),
            cmd => std::slice::from_ref(cmd),
        });
        for cmd in cmds {
            let mut tracked_assume_id: Option<&str> = None;
            let (checks, assumed) = match cmd {
                DsaCmd::Assume(e) => (Vec::new(), e),
                DsaCmd::TrackedAssume(id, e) => {
                    tracked_assume_id = Some(id.as_str());
                    (Vec::new(), e)
                }
                DsaCmd::Assert(meta, e) => (vec![meta.clone()], e),
                DsaCmd::Goal(whole, parts) => {
                    let check = |part: &DsaCmd| match part {
                        DsaCmd::Assert(meta, _) | DsaCmd::Holds(meta) => Some(meta.clone()),
                        _ => None,
                    };
                    (parts.iter().filter_map(check).collect(), whole)
                }
                DsaCmd::Holds(meta) => {
                    if !is_assumed {
                        let flag = kept.contains(&bb_id).then(|| {
                            let flag = format!("bayleaf_fail_{}", meta.id);
                            bool_defs.push((flag.clone(), BoogieExpr::BoolLit(false)));
                            flag
                        });
                        goals.push(Goal {
                            block: bb_id,
                            quantified_invariant: false,
                            quantified_fp_postcondition: false,
                            fp_bound: false,
                            checks: vec![meta.clone()],
                            flag,
                        });
                    }
                    continue;
                }
                DsaCmd::Reveal(_) => continue,
            };
            // Retain original flags, locations, and procedure accounting even
            // when conjunction elimination proves the check.
            let lowered = guards::for_solver(assumed);
            let condition = lowered.as_ref();
            if let Some(first) = checks.first() {
                let is_wf = first.kind == "well-formedness";
                let is_non_subsuming = AssertMeta::is_non_subsuming(first.kind);
                if !is_assumed {
                    let flag = format!("bayleaf_fail_{}", first.id);
                    let negated = if let Some(tid) = &first.track_id {
                        all_track_ids.push(tid.clone());
                        has_open_check = true;
                        BoogieExpr::implies(
                            BoogieExpr::var(tid),
                            BoogieExpr::not(condition.clone()),
                        )
                    } else {
                        has_open_check |= *assumed != BoogieExpr::BoolLit(true);
                        BoogieExpr::not(condition.clone())
                    };
                    bool_defs.push((
                        flag.clone(),
                        BoogieExpr::and(BoogieExpr::var(&cur_reach), negated),
                    ));
                    goals.push(Goal {
                        block: bb_id,
                        quantified_invariant: first.kind == AssertMeta::INVARIANT
                            && contains_quant(assumed, false),
                        quantified_fp_postcondition: first.is_at_exit()
                            && matches!(condition, BoogieExpr::Quant { vars, .. }
                                if vars.iter().any(|(_, s)| matches!(s, BoogieSort::Fp32 | BoogieSort::Fp64))),
                        fp_bound: first.is_at_exit() && contains_fp_bound(condition),
                        checks,
                        flag: Some(flag),
                    });
                }
                if is_non_subsuming || (is_wf && contains_quant(assumed, false)) {
                    continue;
                }
            }
            if tracked_assume_id.is_none() && *condition == BoogieExpr::BoolLit(true) {
                continue;
            }
            let next_r = format!("step_{step_counter}");
            step_counter += 1;
            let step_fact = tracked_assume_id.map_or_else(
                || condition.clone(),
                |tid| {
                    all_track_ids.push(tid.to_owned());
                    BoogieExpr::implies(BoogieExpr::var(tid), condition.clone())
                },
            );
            let flattened = flatten_step_fact(&step_fact, &next_r, &mut bool_defs);
            bool_defs.push((
                next_r.clone(),
                BoogieExpr::and(BoogieExpr::var(&cur_reach), flattened),
            ));
            cur_reach = next_r;
        }
        block_exit_reach[bb_id] = Some(cur_reach);
    }

    Definitions {
        bool_defs,
        goals,
        has_open_check,
        all_track_ids,
    }
}

/// The plans for the solver, divided according to `division`.
#[must_use]
pub fn generate_vc_plans(dsa: &Arc<DsaResult>, division: Division) -> Vec<VcPlan> {
    let Some(parts) = focus_parts(dsa) else {
        return plans_of_part(dsa, None, division);
    };
    parts
        .iter()
        .flat_map(|part| plans_of_part(dsa, Some(part), division))
        .collect()
}

fn plans_of_part(
    dsa: &Arc<DsaResult>,
    focus: Option<&FocusPart>,
    division: Division,
) -> Vec<VcPlan> {
    // Boogie removes a block that has only checks which are the literal `true`, but never the first
    // block. Without a focus, the first block has no checks.
    let kept = match focus {
        Some(part) if division == Division::Assertions => first_blocks(dsa, part),
        _ => HashSet::new(),
    };
    let split_goals = division == Division::Assertions || has_tracked_assert(dsa);
    let Definitions {
        bool_defs,
        goals,
        has_open_check,
        all_track_ids,
    } = definitions(dsa, focus, split_goals, &kept);
    // Without an open check the driver can report the whole procedure as
    // one success. Isolated assertions still need their individual plans
    // even when every condition is the literal true.
    if !has_open_check && division != Division::Assertions {
        return Vec::new();
    }

    let mut groups: Vec<Vec<Goal>> = Vec::new();
    for mut goal in goals {
        if division == Division::Assertions {
            for meta in &mut goal.checks {
                meta.is_path_split = false;
            }
        }
        let starts_group = division == Division::Assertions
            || (goal.checks.iter()).any(|m| m.is_split_here || m.is_path_split);
        match groups.last_mut() {
            Some(last) if !starts_group => last.push(goal),
            _ => groups.push(vec![goal]),
        }
    }
    let revealed = revealed_in_parts(dsa, focus, &groups, division);
    let mut plans = Vec::with_capacity(groups.len());
    for (group, revealed) in groups.into_iter().zip(revealed) {
        let group: Vec<Goal> = group.into_iter().filter(|g| g.flag.is_some()).collect();
        if group.is_empty() {
            continue;
        }
        let batches: Vec<Vec<Goal>> = match division {
            Division::Parts
                if focus.is_none()
                    && all_track_ids.is_empty()
                    && group.iter().any(|goal| goal.quantified_invariant) =>
            {
                loop_blocks(dsa, group)
            }
            Division::Parts
                if focus.is_none()
                    && all_track_ids.is_empty()
                    && group.iter().any(|g| g.quantified_fp_postcondition)
                    && group
                        .iter()
                        .any(|g| !g.quantified_fp_postcondition && g.fp_bound) =>
            {
                separate_postconditions(group)
            }
            Division::Parts | Division::Assertions => vec![group],
            Division::AssertionsOfParts => group.into_iter().map(|g| vec![g]).collect(),
        };
        for (index, mut batch) in batches.into_iter().enumerate() {
            if index != 0 && division == Division::Parts {
                // Several path queries still constitute one verification task.
                if let Some(first) = batch.first_mut().and_then(|goal| goal.checks.first_mut()) {
                    first.is_path_split = true;
                }
            }
            let parts = (batch.iter().any(|goal| goal.checks.len() > 1)).then(|| {
                Box::new(PartsPlan::new(
                    Arc::clone(dsa),
                    focus.cloned(),
                    revealed.clone(),
                    &batch,
                ))
            });
            let first_checks: Vec<(AssertMeta, String)> = batch
                .into_iter()
                .filter_map(|goal| Some((goal.checks.into_iter().next()?, goal.flag?)))
                .collect();
            let wp_goal = if all_track_ids.is_empty() {
                let target_ids: HashSet<usize> =
                    first_checks.iter().map(|(meta, _)| meta.id).collect();
                build_backward_wp(dsa, focus, split_goals, &target_ids)
            } else {
                None
            };
            let mut plan = plan_of_flags(&bool_defs, &dsa.vars, first_checks, &all_track_ids);
            if let Some(wp) = &wp_goal {
                ensure_vars_declared(wp, &dsa.vars, &mut plan.dsa_vars);
            }
            plan.parts = parts;
            plan.revealed.clone_from(&revealed);
            plan.wp_goal = wp_goal;
            plans.push(plan);
        }
    }
    plans
}

impl Goal {
    fn at_exit(&self) -> bool {
        self.checks.first().is_some_and(AssertMeta::is_at_exit)
    }
}

/// When one postcondition quantifies over floats, the native solver may
/// otherwise try to instantiate it for every alternative failing bound.
/// Give each exit obligation its own backward slice while preserving earlier
/// facts, source order and the original group of visible definitions.
fn separate_postconditions(group: Vec<Goal>) -> Vec<Vec<Goal>> {
    let mut batches: Vec<Vec<Goal>> = Vec::new();
    for goal in group {
        if !goal.at_exit()
            && let Some(last) = batches.last_mut()
            && !last.last().is_some_and(Goal::at_exit)
        {
            last.push(goal);
        } else {
            batches.push(vec![goal]);
        }
    }
    batches
}

/// Separate entry, loop-body blocks leading to an induction check, and exit.
/// Keep unrelated blocks together. The dependency slicer preserves every
/// incoming path to each check, including earlier assertion assumptions.
fn loop_blocks(dsa: &DsaResult, group: Vec<Goal>) -> Vec<Vec<Goal>> {
    let mut invariant = vec![false; dsa.blocks.len()];
    for goal in &group {
        invariant[goal.block] |= goal.quantified_invariant;
    }
    let mut reaches = invariant.clone();
    for &id in dsa.topo_order.iter().rev() {
        if dsa.blocks[id].outgoing.iter().any(|&to| reaches[to]) {
            reaches[id] = true;
        }
    }
    let mut entered = false;
    let mut previous = None;
    let mut batches: Vec<Vec<Goal>> = Vec::new();
    for goal in group {
        entered |= invariant[goal.block];
        let block = (entered && reaches[goal.block]).then_some(goal.block);
        if let Some(last) = batches.last_mut()
            && previous == block
        {
            last.push(goal);
        } else {
            batches.push(vec![goal]);
        }
        previous = block;
    }
    batches
}

/// The plan that asks if one of `assertions` can fail.
fn plan_of_flags(
    bool_defs: &[(String, BoogieExpr)],
    vars: &[(String, BoogieSort)],
    assertions: Vec<(AssertMeta, String)>,
    all_track_ids: &[String],
) -> VcPlan {
    let goal = assertions
        .iter()
        .map(|(_, flag)| BoogieExpr::var(flag))
        .reduce(BoogieExpr::or)
        .unwrap_or(BoogieExpr::BoolLit(false));
    build_sliced_plan(bool_defs, vars, assertions, goal, all_track_ids)
}

/// The definitions that each part can use: those that are visible at one of its assertions.
fn revealed_in_parts(
    dsa: &DsaResult,
    focus: Option<&FocusPart>,
    parts: &[Vec<Goal>],
    division: Division,
) -> Vec<Option<RevealedState>> {
    let first = if focus.is_none() && parts.len() == 1 && division != Division::Assertions {
        FirstBranch::Then
    } else {
        FirstBranch::Else
    };
    let Some(mut revealed) = revealed_at_assertions(dsa, focus, first) else {
        return vec![None; parts.len()];
    };
    // Boogie has one check of a postcondition, after all the `return` statements.
    let at_exit: Vec<usize> = (parts.iter().flatten())
        .flat_map(|goal| &goal.checks)
        .filter(|meta| meta.is_at_exit())
        .map(|meta| meta.id)
        .collect();
    let merged = (at_exit.iter())
        .filter_map(|id| revealed.get(id).cloned())
        .reduce(|a, b| a.merge(&b));
    if let Some(merged) = merged {
        revealed.extend(at_exit.into_iter().map(|id| (id, merged.clone())));
    }
    parts
        .iter()
        .map(|part| {
            let state = (part.iter())
                .flat_map(|goal| &goal.checks)
                .filter_map(|meta| revealed.get(&meta.id))
                .fold(RevealedState::all_hidden(), |a, b| a.merge(b));
            (!state.hides_nothing()).then_some(state)
        })
        .collect()
}

fn has_tracked_assert(dsa: &DsaResult) -> bool {
    dsa.blocks.iter().any(|b| {
        b.cmds.iter().any(|c| match c {
            DsaCmd::TrackedAssume(..) => true,
            DsaCmd::Assert(meta, _) => meta.track_id.is_some(),
            DsaCmd::Goal(_, parts) => parts.iter().any(|p| match p {
                DsaCmd::TrackedAssume(..) => true,
                DsaCmd::Assert(meta, _) => meta.track_id.is_some(),
                _ => false,
            }),
            _ => false,
        })
    })
}

fn build_sliced_plan(
    all_bool_defs: &[(String, BoogieExpr)],
    all_dsa_vars: &[(String, BoogieSort)],
    assertions: Vec<(AssertMeta, String)>,
    goal_formula: BoogieExpr,
    all_track_ids: &[String],
) -> VcPlan {
    let def_idx: HashMap<&str, usize> = all_bool_defs
        .iter()
        .enumerate()
        .map(|(i, (name, _))| (name.as_str(), i))
        .collect();
    let mut needed_defs = vec![false; all_bool_defs.len()];
    let mut referenced_vars: HashSet<&str> = HashSet::new();
    let mut bound: Vec<&str> = Vec::new();
    let mut worklist: Vec<&BoogieExpr> = vec![&goal_formula];

    while let Some(expr) = worklist.pop() {
        let mut seen = HashSet::new();
        collect_expr_vars(expr, &mut bound, &mut seen);
        for var in seen {
            if let Some(&idx) = def_idx.get(var)
                && !needed_defs[idx]
            {
                needed_defs[idx] = true;
                worklist.push(&all_bool_defs[idx].1);
            }
            referenced_vars.insert(var);
        }
    }

    let mut bool_defs: Vec<(String, BoogieExpr)> = all_bool_defs
        .iter()
        .enumerate()
        .filter(|&(i, _)| needed_defs[i])
        .map(|(_, def)| def.clone())
        .collect();
    if all_track_ids.is_empty() {
        lifted::instantiate(&mut bool_defs);
    }
    let dsa_vars: Vec<(String, BoogieSort)> = all_dsa_vars
        .iter()
        .filter(|(name, _)| referenced_vars.contains(name.as_str()))
        .cloned()
        .collect();
    let mut track_ids = Vec::new();
    if !all_track_ids.is_empty() {
        let mut seen = HashSet::new();
        for id in all_track_ids {
            if referenced_vars.contains(id.as_str()) && seen.insert(id.as_str()) {
                track_ids.push(id.clone());
            }
        }
    }

    VcPlan {
        bool_defs,
        dsa_vars,
        assertions,
        parts: None,
        goal_formula,
        wp_goal: None,
        arithmetic_solver: None,
        resource_limit: None,
        time_limit: None,
        revealed: None,
        track_ids,
        visible_fn_dep_ids: Vec::new(),
    }
}

fn ensure_vars_declared(
    expr: &BoogieExpr,
    all_dsa_vars: &[(String, BoogieSort)],
    dsa_vars: &mut Vec<(String, BoogieSort)>,
) {
    let mut bound = Vec::new();
    let mut seen = HashSet::new();
    collect_expr_vars(expr, &mut bound, &mut seen);
    if seen.is_empty() {
        return;
    }
    let existing: HashSet<&str> = dsa_vars.iter().map(|(n, _)| n.as_str()).collect();
    let mut missing = Vec::new();
    for (name, sort) in all_dsa_vars {
        if seen.contains(name.as_str()) && !existing.contains(name.as_str()) {
            missing.push((name.clone(), sort.clone()));
        }
    }
    dsa_vars.extend(missing);
}

fn wp_and(a: BoogieExpr, b: BoogieExpr) -> BoogieExpr {
    match (&a, &b) {
        (BoogieExpr::BoolLit(true), _) => b,
        (_, BoogieExpr::BoolLit(true)) => a,
        (BoogieExpr::BoolLit(false), _) | (_, BoogieExpr::BoolLit(false)) => {
            BoogieExpr::BoolLit(false)
        }
        _ => BoogieExpr::and(a, b),
    }
}

fn wp_implies(ant: BoogieExpr, cons: BoogieExpr) -> BoogieExpr {
    match (&ant, &cons) {
        (BoogieExpr::BoolLit(true), _) => cons,
        (BoogieExpr::BoolLit(false), _) | (_, BoogieExpr::BoolLit(true)) => {
            BoogieExpr::BoolLit(true)
        }
        _ => BoogieExpr::implies(ant, cons),
    }
}

/// Builds a polarity-pure backward WP refutation formula `not (let ... ok_0)`.
///
/// Every assumed quantifier stays in strictly positive polarity (universal in the
/// negated VC) and every asserted quantifier stays in strictly negative polarity
/// (Skolemized), avoiding the bi-implication trigger blowup of `(= step_k ...)`.
#[allow(clippy::too_many_lines)]
fn build_backward_wp(
    dsa: &DsaResult,
    focus: Option<&FocusPart>,
    split_goals: bool,
    target_ids: &HashSet<usize>,
) -> Option<BoogieExpr> {
    type WpEdge<'a> = (usize, &'a [BoogieExpr], &'a [BoogieExpr]);
    if target_ids.is_empty() {
        return None;
    }
    let in_scope = |bb_id: usize| focus.is_none_or(|part| part.blocks.contains(&bb_id));
    let mut outgoing: Vec<Vec<WpEdge<'_>>> = vec![Vec::new(); dsa.blocks.len()];
    for &bb_id in &dsa.topo_order {
        if !in_scope(bb_id) {
            continue;
        }
        for edge in &dsa.blocks[bb_id].incoming {
            if in_scope(edge.pred) {
                outgoing[edge.pred].push((bb_id, edge.guard.as_slice(), edge.phi_eqs.as_slice()));
            }
        }
    }

    let mut block_is_true = vec![true; dsa.blocks.len()];
    let mut has_binding = vec![false; dsa.blocks.len()];
    let mut bindings: Vec<(String, BoogieExpr)> = Vec::new();
    let mut saw_target = false;

    for &bb_id in dsa.topo_order.iter().rev() {
        if !in_scope(bb_id) {
            continue;
        }
        let is_assumed = focus.is_some_and(|part| part.assumed.contains(&bb_id));
        let mut wp = BoogieExpr::BoolLit(true);
        for &(succ, guards, phis) in &outgoing[bb_id] {
            if block_is_true[succ] {
                continue;
            }
            let cond = guards
                .iter()
                .chain(phis.iter())
                .cloned()
                .reduce(wp_and)
                .unwrap_or(BoogieExpr::BoolLit(true));
            let succ_ok = BoogieExpr::var(format!("bayleaf_wp_ok_{succ}"));
            wp = wp_and(wp_implies(cond, succ_ok), wp);
        }

        let blk = &dsa.blocks[bb_id];
        let mut flat_cmds: Vec<&DsaCmd> = Vec::with_capacity(blk.cmds.len());
        for cmd in &blk.cmds {
            match cmd {
                DsaCmd::Goal(_, parts) if split_goals => flat_cmds.extend(parts.iter()),
                other => flat_cmds.push(other),
            }
        }
        for cmd in flat_cmds.into_iter().rev() {
            match cmd {
                DsaCmd::TrackedAssume(..) => return None,
                DsaCmd::Assume(e) => {
                    wp = wp_implies(guards::for_solver(e).into_owned(), wp);
                }
                DsaCmd::Assert(meta, e) => {
                    if meta.track_id.is_some() {
                        return None;
                    }
                    let is_wf = meta.kind == "well-formedness";
                    let is_non_subsuming = AssertMeta::is_non_subsuming(meta.kind);
                    let assume_after = !(is_non_subsuming || (is_wf && contains_quant(e, false)));
                    // A && (A ==> continuation) is A && continuation.
                    // Emit the assumption only for a non-target assertion.
                    if !is_assumed && target_ids.contains(&meta.id) {
                        saw_target = true;
                        wp = wp_and(guards::for_solver(e).into_owned(), wp);
                    } else if assume_after {
                        wp = wp_implies(guards::for_solver(e).into_owned(), wp);
                    }
                }
                DsaCmd::Goal(whole, parts) => {
                    let mut first_kind: Option<&str> = None;
                    let mut is_target = false;
                    for p in parts {
                        match p {
                            DsaCmd::Assert(meta, _) => {
                                if meta.track_id.is_some() {
                                    return None;
                                }
                                first_kind.get_or_insert(meta.kind);
                                is_target |= target_ids.contains(&meta.id);
                            }
                            DsaCmd::Holds(meta) => {
                                first_kind.get_or_insert(meta.kind);
                                is_target |= target_ids.contains(&meta.id);
                            }
                            DsaCmd::TrackedAssume(..) => return None,
                            _ => {}
                        }
                    }
                    let is_wf = first_kind == Some("well-formedness");
                    let is_non_subsuming = first_kind.is_some_and(AssertMeta::is_non_subsuming);
                    let assume_after =
                        !(is_non_subsuming || (is_wf && contains_quant(whole, false)));
                    if !is_assumed && is_target {
                        saw_target = true;
                        wp = wp_and(guards::for_solver(whole).into_owned(), wp);
                    } else if assume_after {
                        wp = wp_implies(guards::for_solver(whole).into_owned(), wp);
                    }
                }
                DsaCmd::Holds(_) | DsaCmd::Reveal(_) => {}
            }
        }

        if wp != BoogieExpr::BoolLit(true) {
            block_is_true[bb_id] = false;
            has_binding[bb_id] = true;
            bindings.push((format!("bayleaf_wp_ok_{bb_id}"), wp));
        }
    }

    if !saw_target || !has_binding[0] || bindings.len() > 256 {
        return None;
    }
    let mut body = BoogieExpr::not(BoogieExpr::var("bayleaf_wp_ok_0"));
    for (name, expr) in bindings.into_iter().rev() {
        body = BoogieExpr::Let(vec![(name, expr)], Box::new(body));
    }
    Some(body)
}

fn collect_expr_vars<'a>(
    expr: &'a BoogieExpr,
    bound: &mut Vec<&'a str>,
    out: &mut HashSet<&'a str>,
) {
    match expr {
        BoogieExpr::Var(name) => {
            if !bound.contains(&name.as_str()) {
                out.insert(name.as_str());
            }
        }
        BoogieExpr::App(_, args) => {
            for a in args {
                collect_expr_vars(a, bound, out);
            }
        }
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => collect_expr_vars(e, bound, out),
        BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
            collect_expr_vars(l, bound, out);
            collect_expr_vars(r, bound, out);
        }
        BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
            collect_expr_vars(c, bound, out);
            collect_expr_vars(t, bound, out);
            collect_expr_vars(e, bound, out);
        }
        BoogieExpr::Let(binds, body) => {
            for (_, v) in binds {
                collect_expr_vars(v, bound, out);
            }
            let prev = bound.len();
            for (n, _) in binds {
                bound.push(n.as_str());
            }
            collect_expr_vars(body, bound, out);
            bound.truncate(prev);
        }
        BoogieExpr::Quant {
            vars,
            triggers,
            body,
            ..
        } => {
            let prev = bound.len();
            for (n, _) in vars {
                bound.push(n.as_str());
            }
            for tg in triggers {
                for t in tg {
                    collect_expr_vars(t, bound, out);
                }
            }
            collect_expr_vars(body, bound, out);
            bound.truncate(prev);
        }
        BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::Fp32Lit(_)
        | BoogieExpr::Fp64Lit(_)
        | BoogieExpr::BvLit(_, _) => {}
    }
}

/// Minimum implication depth before flattening a right-nested `A0 && (P0 => (A1 && (P1 => ...)))`
/// chain into guard-indexed `bool_defs`.
const MIN_CHAIN_DEPTH: usize = 4;

fn chain_implies_depth(mut expr: &BoogieExpr) -> usize {
    let mut depth = 0_usize;
    loop {
        match expr {
            BoogieExpr::Binary(BBinOp::And, _, rhs) => expr = rhs,
            BoogieExpr::Binary(BBinOp::Implies, _, rhs) => {
                depth += 1;
                expr = rhs;
            }
            _ => return depth,
        }
    }
}

/// Flatten deep right-nested `And`/`Implies` chains (such as `can_call.rs` guarded assumptions)
/// into equivalent boolean definitions `g_k = g_{k-1} && P_k`, `a_k = g_{k-1} => A_k`.
///
/// This is a classical-logic tautology
/// (`A && (P => (B && (Q => C))) <=> A && (P => B) && ((P && Q) => C)`) that prevents Z3's
/// simplifier from spending millions of rlimit on deep nested implications containing quantifiers.
fn flatten_step_fact(
    expr: &BoogieExpr,
    prefix: &str,
    bool_defs: &mut Vec<(String, BoogieExpr)>,
) -> BoogieExpr {
    let mut seq = 0_usize;
    flatten_step_fact_inner(expr, prefix, &mut seq, bool_defs)
}

fn flatten_step_fact_inner(
    expr: &BoogieExpr,
    prefix: &str,
    seq: &mut usize,
    bool_defs: &mut Vec<(String, BoogieExpr)>,
) -> BoogieExpr {
    if chain_implies_depth(expr) >= MIN_CHAIN_DEPTH {
        return flatten_conj_implies_chain(expr, prefix, seq, bool_defs);
    }
    match expr {
        BoogieExpr::Binary(BBinOp::And, lhs, rhs) => {
            let new_l = flatten_step_fact_inner(lhs, prefix, seq, bool_defs);
            let new_r = flatten_step_fact_inner(rhs, prefix, seq, bool_defs);
            BoogieExpr::and(new_l, new_r)
        }
        BoogieExpr::Binary(BBinOp::Implies, lhs, rhs) => {
            let new_r = flatten_step_fact_inner(rhs, prefix, seq, bool_defs);
            BoogieExpr::implies((**lhs).clone(), new_r)
        }
        _ => expr.clone(),
    }
}

fn flatten_conj_implies_chain(
    expr: &BoogieExpr,
    prefix: &str,
    seq: &mut usize,
    bool_defs: &mut Vec<(String, BoogieExpr)>,
) -> BoogieExpr {
    let mut cur = expr;
    let mut prev_guard: Option<String> = None;
    let mut parts: Vec<BoogieExpr> = Vec::new();
    loop {
        match cur {
            BoogieExpr::Binary(BBinOp::And, lhs, rhs) => {
                let id = *seq;
                *seq += 1;
                let a_name = format!("{prefix}_a_{id}");
                let a_expr = prev_guard.as_ref().map_or_else(
                    || (**lhs).clone(),
                    |g| BoogieExpr::implies(BoogieExpr::var(g), (**lhs).clone()),
                );
                bool_defs.push((a_name.clone(), a_expr));
                parts.push(BoogieExpr::var(a_name));
                cur = rhs;
            }
            BoogieExpr::Binary(BBinOp::Implies, lhs, rhs) => {
                let id = *seq;
                *seq += 1;
                let g_name = format!("{prefix}_g_{id}");
                let g_expr = prev_guard.as_ref().map_or_else(
                    || (**lhs).clone(),
                    |g| BoogieExpr::and(BoogieExpr::var(g), (**lhs).clone()),
                );
                bool_defs.push((g_name.clone(), g_expr));
                prev_guard = Some(g_name);
                cur = rhs;
            }
            _ => {
                let id = *seq;
                *seq += 1;
                let a_name = format!("{prefix}_a_{id}");
                let a_expr = prev_guard.as_ref().map_or_else(
                    || cur.clone(),
                    |g| BoogieExpr::implies(BoogieExpr::var(g), cur.clone()),
                );
                bool_defs.push((a_name.clone(), a_expr));
                parts.push(BoogieExpr::var(a_name));
                break;
            }
        }
    }
    parts
        .into_iter()
        .reduce(BoogieExpr::and)
        .unwrap_or(BoogieExpr::BoolLit(true))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn flatten_step_fact_leaves_shallow_exprs_unchanged() {
        let mut defs = Vec::new();
        let shallow = BoogieExpr::and(
            BoogieExpr::var("a"),
            BoogieExpr::implies(BoogieExpr::var("p"), BoogieExpr::var("b")),
        );
        let out = flatten_step_fact(&shallow, "step_0", &mut defs);
        assert_eq!(out, shallow);
        assert_eq!(defs, [] as [(String, BoogieExpr); 0]);
    }

    #[test]
    fn flatten_step_fact_breaks_deep_and_implies_chain() {
        let mut defs = Vec::new();
        // Build a0 && (p0 => (a1 && (p1 => (a2 && (p2 => (a3 && (p3 => a4)))))))
        let mut expr = BoogieExpr::var("a4");
        for i in (0..4).rev() {
            expr = BoogieExpr::and(
                BoogieExpr::var(format!("a{i}")),
                BoogieExpr::implies(BoogieExpr::var(format!("p{i}")), expr),
            );
        }
        let out = flatten_step_fact(&expr, "step_7", &mut defs);
        // 5 asserted parts + 4 cumulative guard vars = 9 defs.
        assert_eq!(defs.len(), 9);
        assert!(matches!(out, BoogieExpr::Binary(BBinOp::And, ..)));
        assert!(defs.iter().any(|(n, _)| n == "step_7_g_1"));
        assert!(defs.iter().any(|(n, _)| n == "step_7_a_8"));
    }
}
