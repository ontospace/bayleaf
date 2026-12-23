use std::collections::{HashMap, HashSet, VecDeque};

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
    expr_contains_exists(&plan.goal_formula)
        || plan.bool_defs.iter().any(|(_, e)| expr_contains_exists(e))
}

fn expr_contains_exists(e: &BoogieExpr) -> bool {
    match e {
        BoogieExpr::Quant {
            is_forall: false, ..
        } => true,
        BoogieExpr::Quant { triggers, body, .. } => {
            expr_contains_exists(body) || triggers.iter().flatten().any(expr_contains_exists)
        }
        BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::BvLit(..)
        | BoogieExpr::Var(_) => false,
        BoogieExpr::BvZeroExtend(_, inner)
        | BoogieExpr::BvExtract(_, _, inner)
        | BoogieExpr::BvToInt(inner)
        | BoogieExpr::IntToBv(_, inner)
        | BoogieExpr::Unary(_, inner)
        | BoogieExpr::ConstArray(_, _, inner) => expr_contains_exists(inner),
        BoogieExpr::Binary(_, lhs, rhs) | BoogieExpr::Select(lhs, rhs) => {
            expr_contains_exists(lhs) || expr_contains_exists(rhs)
        }
        BoogieExpr::Ite(a, b, c) | BoogieExpr::Store(a, b, c) => {
            expr_contains_exists(a) || expr_contains_exists(b) || expr_contains_exists(c)
        }
        BoogieExpr::App(_, args) => args.iter().any(expr_contains_exists),
        BoogieExpr::Let(bindings, body) => {
            bindings.iter().any(|(_, v)| expr_contains_exists(v)) || expr_contains_exists(body)
        }
    }
}

fn expr_contains_quant(e: &BoogieExpr) -> bool {
    match e {
        BoogieExpr::Quant { .. } => true,
        BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::BvLit(..)
        | BoogieExpr::Var(_) => false,
        BoogieExpr::BvZeroExtend(_, inner)
        | BoogieExpr::BvExtract(_, _, inner)
        | BoogieExpr::BvToInt(inner)
        | BoogieExpr::IntToBv(_, inner)
        | BoogieExpr::Unary(_, inner)
        | BoogieExpr::ConstArray(_, _, inner) => expr_contains_quant(inner),
        BoogieExpr::Binary(_, lhs, rhs) | BoogieExpr::Select(lhs, rhs) => {
            expr_contains_quant(lhs) || expr_contains_quant(rhs)
        }
        BoogieExpr::Ite(a, b, c) | BoogieExpr::Store(a, b, c) => {
            expr_contains_quant(a) || expr_contains_quant(b) || expr_contains_quant(c)
        }
        BoogieExpr::App(_, args) => args.iter().any(expr_contains_quant),
        BoogieExpr::Let(bindings, body) => {
            bindings.iter().any(|(_, v)| expr_contains_quant(v)) || expr_contains_quant(body)
        }
    }
}

#[must_use]
#[allow(clippy::too_many_lines)]
pub fn generate_vc_plans(dsa: &DsaResult, isolate_assertions: bool) -> Vec<VcPlan> {
    let mut bool_defs: Vec<(String, BoogieExpr)> = Vec::new();
    let mut block_exit_reach: Vec<Option<String>> = vec![None; dsa.blocks.len()];
    let mut assertions: Vec<(AssertMeta, String)> = Vec::new();
    let mut step_counter = 0_usize;

    for &bb_id in &dsa.topo_order {
        let blk = &dsa.blocks[bb_id];
        let mut cur_reach = if bb_id == 0 {
            let r = format!("bb_in_{bb_id}");
            bool_defs.push((r.clone(), BoogieExpr::BoolLit(true)));
            r
        } else {
            let mut incoming_terms = Vec::new();
            for edge in &blk.incoming {
                let Some(pred_out) = &block_exit_reach[edge.pred] else {
                    continue;
                };
                let mut term = BoogieExpr::var(pred_out);
                if let Some(g) = &edge.guard {
                    term = BoogieExpr::and(term, g.clone());
                }
                for eq in &edge.phi_eqs {
                    term = BoogieExpr::and(term, eq.clone());
                }
                incoming_terms.push(term);
            }
            if incoming_terms.is_empty() {
                continue;
            }
            let combined = incoming_terms
                .into_iter()
                .reduce(BoogieExpr::or)
                .unwrap_or(BoogieExpr::BoolLit(false));
            let r = format!("bb_in_{bb_id}");
            bool_defs.push((r.clone(), combined));
            r
        };

        for cmd in &blk.cmds {
            match cmd {
                DsaCmd::Assume(e) => {
                    let next_r = format!("step_{step_counter}");
                    step_counter += 1;
                    bool_defs.push((
                        next_r.clone(),
                        BoogieExpr::and(BoogieExpr::var(&cur_reach), e.clone()),
                    ));
                    cur_reach = next_r;
                }
                DsaCmd::Assert(meta, e) => {
                    let fail_flag = format!("bayleaf_fail_{}", meta.id);
                    bool_defs.push((
                        fail_flag.clone(),
                        BoogieExpr::and(BoogieExpr::var(&cur_reach), BoogieExpr::not(e.clone())),
                    ));
                    assertions.push((meta.clone(), fail_flag));
                    if !(meta.kind == "well-formedness" && expr_contains_quant(e)) {
                        let next_r = format!("step_{step_counter}");
                        step_counter += 1;
                        bool_defs.push((
                            next_r.clone(),
                            BoogieExpr::and(BoogieExpr::var(&cur_reach), e.clone()),
                        ));
                        cur_reach = next_r;
                    }
                }
            }
        }
        block_exit_reach[bb_id] = Some(cur_reach);
    }

    if assertions.is_empty() {
        return Vec::new();
    }

    if assertions.iter().any(|(m, _)| m.is_focus) {
        assertions.retain(|(m, _)| m.is_focus);
    }

    if isolate_assertions {
        assertions
            .into_iter()
            .map(|(meta, flag)| {
                let goal = BoogieExpr::var(&flag);
                build_sliced_plan(&bool_defs, &dsa.vars, vec![(meta, flag)], goal)
            })
            .collect()
    } else {
        let mut groups: Vec<Vec<(AssertMeta, String)>> = Vec::new();
        for item in assertions {
            if item.0.is_split_here && !groups.is_empty() {
                groups.push(vec![item]);
            } else if let Some(last) = groups.last_mut() {
                last.push(item);
            } else {
                groups.push(vec![item]);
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
    let mut worklist: VecDeque<usize> = VecDeque::new();
    let mut bound: Vec<&str> = Vec::new();

    collect_expr_vars(&goal_formula, &mut bound, &mut referenced_vars);
    for &var in &referenced_vars {
        if let Some(&idx) = def_idx.get(var)
            && !needed_defs[idx]
        {
            needed_defs[idx] = true;
            worklist.push_back(idx);
        }
    }

    while let Some(idx) = worklist.pop_front() {
        let mut newly_seen = HashSet::new();
        collect_expr_vars(&all_bool_defs[idx].1, &mut bound, &mut newly_seen);
        for var in newly_seen {
            if let Some(&next_idx) = def_idx.get(var)
                && !needed_defs[next_idx]
            {
                needed_defs[next_idx] = true;
                worklist.push_back(next_idx);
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
        | BoogieExpr::BvLit(_, _) => {}
    }
}
