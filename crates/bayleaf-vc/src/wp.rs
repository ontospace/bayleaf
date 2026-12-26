use std::collections::{HashMap, HashSet};
use std::ops::Range;
use std::sync::{Arc, OnceLock};

use bayleaf_boogie::{AssertMeta, BoogieExpr, BoogieSort};

use crate::dsa::{DsaCmd, DsaResult};

#[derive(Debug, Clone)]
pub struct VcPlan {
    pub bool_defs: Vec<(String, BoogieExpr)>,
    pub dsa_vars: Vec<(String, BoogieSort)>,
    pub assertions: Vec<(AssertMeta, String)>,
    /// The same condition with one flag for each check of the assertions that have more than one.
    pub parts: Option<Box<PartsPlan>>,
    pub goal_formula: BoogieExpr,
    pub resource_limit: Option<u64>,
    pub time_limit: Option<u64>,
}

/// Returns `true` when `plan`'s goal or any boolean definition contains an existential quantifier.
#[must_use]
pub fn plan_has_exists(plan: &VcPlan) -> bool {
    contains_quant(&plan.goal_formula, true)
        || plan.bool_defs.iter().any(|(_, e)| contains_quant(e, true))
}

/// Whether `e` contains a quantifier, or with `exists_only` specifically an existential one.
fn contains_quant(e: &BoogieExpr, exists_only: bool) -> bool {
    let has = |sub: &BoogieExpr| contains_quant(sub, exists_only);
    match e {
        BoogieExpr::Quant {
            is_forall,
            triggers,
            body,
            ..
        } => !(exists_only && *is_forall) || has(body) || triggers.iter().flatten().any(has),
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
    plan: OnceLock<VcPlan>,
}

impl PartsPlan {
    fn new(dsa: Arc<DsaResult>, group: &[Goal]) -> Self {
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
            plan: OnceLock::new(),
        }
    }

    /// The plan that defines the flags of the checks. Most conditions have a proof and do not need
    /// it, so it is made only now.
    pub fn plan(&self) -> &VcPlan {
        self.plan.get_or_init(|| {
            let bool_defs = definitions(&self.dsa, true).bool_defs;
            plan_of_flags(&bool_defs, &self.dsa.vars, self.checks.clone())
        })
    }
}

/// An assertion of a condition with the checks that Dafny makes for it.
struct Goal {
    checks: Vec<AssertMeta>,
    flag: String,
}

/// The definitions of a condition: whether each point can be reached, and whether each assertion
/// fails.
struct Definitions {
    bool_defs: Vec<(String, BoogieExpr)>,
    goals: Vec<Goal>,
    has_open_check: bool,
}

/// If `split_goals`, each check of a goal is an assertion.
fn definitions(dsa: &DsaResult, split_goals: bool) -> Definitions {
    let mut bool_defs: Vec<(String, BoogieExpr)> = Vec::new();
    let mut block_exit_reach: Vec<Option<String>> = vec![None; dsa.blocks.len()];
    let mut goals: Vec<Goal> = Vec::new();
    let mut step_counter = 0_usize;
    // Checks that hold by their form are in the logs, but they need no query of their own.
    let mut has_open_check = false;

    for &bb_id in &dsa.topo_order {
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
            let (checks, assumed) = match cmd {
                DsaCmd::Assume(e) => (Vec::new(), e),
                DsaCmd::Assert(meta, e) => (vec![meta.clone()], e),
                DsaCmd::Goal(whole, parts) => {
                    let check = |part: &DsaCmd| match part {
                        DsaCmd::Assert(meta, _) => Some(meta.clone()),
                        _ => None,
                    };
                    (parts.iter().filter_map(check).collect(), whole)
                }
            };
            if let Some(first) = checks.first() {
                let flag = format!("bayleaf_fail_{}", first.id);
                let is_wf = first.kind == "well-formedness";
                let is_reads_only = first.kind == AssertMeta::READS_CHECK_ONLY;
                has_open_check |= *assumed != BoogieExpr::BoolLit(true);
                bool_defs.push((
                    flag.clone(),
                    BoogieExpr::and(
                        BoogieExpr::var(&cur_reach),
                        BoogieExpr::not(assumed.clone()),
                    ),
                ));
                goals.push(Goal { checks, flag });
                if is_reads_only || (is_wf && contains_quant(assumed, false)) {
                    continue;
                }
            }
            let next_r = format!("step_{step_counter}");
            step_counter += 1;
            bool_defs.push((
                next_r.clone(),
                BoogieExpr::and(BoogieExpr::var(&cur_reach), assumed.clone()),
            ));
            cur_reach = next_r;
        }
        block_exit_reach[bb_id] = Some(cur_reach);
    }

    Definitions {
        bool_defs,
        goals,
        has_open_check,
    }
}

/// The plans for the solver. If `isolate_assertions`, each check of Dafny has its own plan.
#[must_use]
pub fn generate_vc_plans(dsa: &Arc<DsaResult>, isolate_assertions: bool) -> Vec<VcPlan> {
    let Definitions {
        bool_defs,
        mut goals,
        has_open_check,
    } = definitions(dsa, isolate_assertions);
    if !has_open_check {
        return Vec::new();
    }
    if goals.iter().flat_map(|g| &g.checks).any(|m| m.is_focus) {
        goals.retain(|g| g.checks.iter().any(|m| m.is_focus));
    }

    let mut groups: Vec<Vec<Goal>> = Vec::new();
    for mut goal in goals {
        if isolate_assertions {
            for meta in &mut goal.checks {
                meta.is_path_split = false;
            }
        }
        let starts_group =
            isolate_assertions || (goal.checks.iter()).any(|m| m.is_split_here || m.is_path_split);
        match groups.last_mut() {
            Some(last) if !starts_group => last.push(goal),
            _ => groups.push(vec![goal]),
        }
    }
    groups
        .into_iter()
        .map(|group| {
            let parts = (group.iter().any(|goal| goal.checks.len() > 1))
                .then(|| Box::new(PartsPlan::new(Arc::clone(dsa), &group)));
            let first_checks = group
                .into_iter()
                .filter_map(|goal| Some((goal.checks.into_iter().next()?, goal.flag)))
                .collect();
            VcPlan {
                parts,
                ..plan_of_flags(&bool_defs, &dsa.vars, first_checks)
            }
        })
        .collect()
}

/// The plan that asks if one of `assertions` can fail.
fn plan_of_flags(
    bool_defs: &[(String, BoogieExpr)],
    vars: &[(String, BoogieSort)],
    assertions: Vec<(AssertMeta, String)>,
) -> VcPlan {
    let goal = assertions
        .iter()
        .map(|(_, flag)| BoogieExpr::var(flag))
        .reduce(BoogieExpr::or)
        .unwrap_or(BoogieExpr::BoolLit(false));
    build_sliced_plan(bool_defs, vars, assertions, goal)
}

fn build_sliced_plan(
    all_bool_defs: &[(String, BoogieExpr)],
    all_dsa_vars: &[(String, BoogieSort)],
    assertions: Vec<(AssertMeta, String)>,
    goal_formula: BoogieExpr,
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

    let bool_defs: Vec<(String, BoogieExpr)> = all_bool_defs
        .iter()
        .enumerate()
        .filter(|&(i, _)| needed_defs[i])
        .map(|(_, def)| def.clone())
        .collect();
    let dsa_vars: Vec<(String, BoogieSort)> = all_dsa_vars
        .iter()
        .filter(|(name, _)| referenced_vars.contains(name.as_str()))
        .cloned()
        .collect();

    VcPlan {
        bool_defs,
        dsa_vars,
        assertions,
        parts: None,
        goal_formula,
        resource_limit: None,
        time_limit: None,
    }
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
