use std::collections::{HashMap, HashSet};

use bayleaf_boogie::{AssertMeta, BoogieExpr, BoogieSort};

use crate::dsa::{DsaCmd, DsaResult};

#[derive(Debug, Clone)]
pub struct VcPlan {
    pub bool_defs: Vec<(String, BoogieExpr)>,
    pub dsa_vars: Vec<(String, BoogieSort)>,
    pub assertions: Vec<(AssertMeta, String)>,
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

#[must_use]
#[allow(clippy::too_many_lines)]
pub fn generate_vc_plans(dsa: &DsaResult, isolate_assertions: bool) -> Vec<VcPlan> {
    let mut bool_defs: Vec<(String, BoogieExpr)> = Vec::new();
    let mut block_exit_reach: Vec<Option<String>> = vec![None; dsa.blocks.len()];
    let mut assertions: Vec<(AssertMeta, String)> = Vec::new();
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

        for cmd in &blk.cmds {
            let assumed = match cmd {
                DsaCmd::Assume(e) => e,
                DsaCmd::Assert(meta, e) => {
                    let fail_flag = format!("bayleaf_fail_{}", meta.id);
                    has_open_check |= *e != BoogieExpr::BoolLit(true);
                    bool_defs.push((
                        fail_flag.clone(),
                        BoogieExpr::and(BoogieExpr::var(&cur_reach), BoogieExpr::not(e.clone())),
                    ));
                    assertions.push((meta.clone(), fail_flag));
                    if meta.kind == AssertMeta::READS_CHECK_ONLY
                        || meta.kind == "well-formedness" && contains_quant(e, false)
                    {
                        continue;
                    }
                    e
                }
            };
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

    if !has_open_check {
        return Vec::new();
    }

    if assertions.iter().any(|(m, _)| m.is_focus) {
        assertions.retain(|(m, _)| m.is_focus);
    }

    if isolate_assertions {
        assertions
            .into_iter()
            .map(|(mut meta, flag)| {
                meta.is_path_split = false;
                let goal = BoogieExpr::var(&flag);
                build_sliced_plan(&bool_defs, &dsa.vars, vec![(meta, flag)], goal)
            })
            .collect()
    } else {
        let mut groups: Vec<Vec<(AssertMeta, String)>> = Vec::new();
        for item in assertions {
            match groups.last_mut() {
                Some(last) if !item.0.is_split_here && !item.0.is_path_split => last.push(item),
                _ => groups.push(vec![item]),
            }
        }
        groups
            .into_iter()
            .map(|group| {
                let goal = group
                    .iter()
                    .map(|(_, flag)| BoogieExpr::var(flag))
                    .reduce(BoogieExpr::or)
                    .unwrap_or(BoogieExpr::BoolLit(false));
                build_sliced_plan(&bool_defs, &dsa.vars, group, goal)
            })
            .collect()
    }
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
