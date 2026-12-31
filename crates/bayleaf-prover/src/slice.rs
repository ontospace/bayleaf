//! Cone-of-influence backward slicing over `VcPlan::bool_defs` for a single target flag.
//!
//! Because every `bool_def` is an equality definition `bname == expr`, keeping only
//! the transitively referenced subset produces a strictly weaker (yet sound) VC plan:
//! any verified refutation of the sliced plan is a valid refutation of the original plan.

use bayleaf_boogie::BoogieExpr;
use bayleaf_core::{FastHashMap as HashMap, FastHashSet as HashSet};
use bayleaf_vc::VcPlan;

/// Slice `plan` down to the `bool_defs` transitively reachable from `flag_name`,
/// setting `goal_formula = BoogieExpr::Var(flag_name)`.
#[must_use]
pub fn slice_plan_for_flag(plan: &VcPlan, flag_name: &str) -> VcPlan {
    let def_index: HashMap<&str, usize> = plan
        .bool_defs
        .iter()
        .enumerate()
        .map(|(i, (name, _))| (name.as_str(), i))
        .collect();

    let mut needed = vec![false; plan.bool_defs.len()];
    let mut stack: Vec<usize> = Vec::new();
    if let Some(&root_idx) = def_index.get(flag_name) {
        needed[root_idx] = true;
        stack.push(root_idx);
    }

    let mut bound: Vec<&str> = Vec::new();
    while let Some(idx) = stack.pop() {
        let expr = &plan.bool_defs[idx].1;
        collect_free_refs(expr, &def_index, &mut needed, &mut stack, &mut bound);
    }

    let bool_defs: Vec<(String, BoogieExpr)> = plan
        .bool_defs
        .iter()
        .zip(needed.iter())
        .filter(|(_, keep)| **keep)
        .map(|(entry, _)| entry.clone())
        .collect();

    // Collect only DSA vars referenced in the sliced bool_defs (keeps the slice compact).
    let mut var_names: HashSet<&str> = HashSet::default();
    for (_, expr) in &bool_defs {
        collect_var_names(expr, &mut var_names, &mut bound);
    }
    let dsa_vars = plan
        .dsa_vars
        .iter()
        .filter(|(name, _)| var_names.contains(name.as_str()))
        .cloned()
        .collect();

    VcPlan {
        bool_defs,
        dsa_vars,
        assertions: Vec::new(),
        parts: None,
        goal_formula: BoogieExpr::Var(flag_name.to_owned()),
        resource_limit: plan.resource_limit,
        time_limit: plan.time_limit,
        revealed: plan.revealed.clone(),
        track_ids: Vec::new(),
        visible_fn_dep_ids: Vec::new(),
    }
}

fn mark_ref(
    name: &str,
    def_index: &HashMap<&str, usize>,
    needed: &mut [bool],
    stack: &mut Vec<usize>,
) {
    if let Some(&idx) = def_index.get(name)
        && !needed[idx]
    {
        needed[idx] = true;
        stack.push(idx);
    }
}

fn collect_free_refs<'a>(
    expr: &'a BoogieExpr,
    def_index: &HashMap<&str, usize>,
    needed: &mut [bool],
    stack: &mut Vec<usize>,
    bound: &mut Vec<&'a str>,
) {
    match expr {
        BoogieExpr::Var(name) => {
            if !bound.contains(&name.as_str()) {
                mark_ref(name.as_str(), def_index, needed, stack);
            }
        }
        BoogieExpr::App(name, args) => {
            if args.is_empty() && !bound.contains(&name.as_str()) {
                mark_ref(name.as_str(), def_index, needed, stack);
            }
            for a in args {
                collect_free_refs(a, def_index, needed, stack, bound);
            }
        }
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => {
            collect_free_refs(e, def_index, needed, stack, bound);
        }
        BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
            collect_free_refs(l, def_index, needed, stack, bound);
            collect_free_refs(r, def_index, needed, stack, bound);
        }
        BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
            collect_free_refs(c, def_index, needed, stack, bound);
            collect_free_refs(t, def_index, needed, stack, bound);
            collect_free_refs(e, def_index, needed, stack, bound);
        }
        BoogieExpr::Let(binds, body) => {
            for (_, v) in binds {
                collect_free_refs(v, def_index, needed, stack, bound);
            }
            let prev = bound.len();
            for (n, _) in binds {
                bound.push(n.as_str());
            }
            collect_free_refs(body, def_index, needed, stack, bound);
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
                    collect_free_refs(t, def_index, needed, stack, bound);
                }
            }
            collect_free_refs(body, def_index, needed, stack, bound);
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

fn collect_var_names<'a>(
    expr: &'a BoogieExpr,
    out: &mut HashSet<&'a str>,
    bound: &mut Vec<&'a str>,
) {
    match expr {
        BoogieExpr::Var(name) => {
            if !bound.contains(&name.as_str()) {
                out.insert(name.as_str());
            }
        }
        BoogieExpr::App(name, args) => {
            if args.is_empty() && !bound.contains(&name.as_str()) {
                out.insert(name.as_str());
            }
            for a in args {
                collect_var_names(a, out, bound);
            }
        }
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => collect_var_names(e, out, bound),
        BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
            collect_var_names(l, out, bound);
            collect_var_names(r, out, bound);
        }
        BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
            collect_var_names(c, out, bound);
            collect_var_names(t, out, bound);
            collect_var_names(e, out, bound);
        }
        BoogieExpr::Let(binds, body) => {
            for (_, v) in binds {
                collect_var_names(v, out, bound);
            }
            let prev = bound.len();
            for (n, _) in binds {
                bound.push(n.as_str());
            }
            collect_var_names(body, out, bound);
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
                    collect_var_names(t, out, bound);
                }
            }
            collect_var_names(body, out, bound);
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
