use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;

use bayleaf_boogie::{AssertMeta, BBinOp, BoogieExpr, BoogieSort, RevealCmd};

use crate::cfg::{BasicBlock, FlatCmd, Terminator};

#[path = "dsa_multiset.rs"]
mod multiset;

#[derive(Debug, Clone)]
pub enum DsaCmd {
    Assume(BoogieExpr),
    TrackedAssume(String, BoogieExpr),
    Assert(AssertMeta, BoogieExpr),
    /// A condition and the checks (`Assert` and `Assume`) that Dafny makes for it.
    Goal(BoogieExpr, Vec<Self>),
    /// A check that is the literal `true`.
    Holds(AssertMeta),
    Reveal(RevealCmd),
}

#[derive(Debug, Clone)]
pub struct DsaIncomingEdge {
    pub pred: usize,
    pub guard: Option<BoogieExpr>,
    pub phi_eqs: Vec<BoogieExpr>,
}

#[derive(Debug, Clone)]
pub struct DsaBlock {
    pub id: usize,
    pub incoming: Vec<DsaIncomingEdge>,
    /// The next blocks. For a branch, the block of the condition comes before the other one.
    pub outgoing: Vec<usize>,
    pub cmds: Vec<DsaCmd>,
}

#[derive(Debug, Clone)]
pub struct DsaResult {
    pub topo_order: Vec<usize>,
    pub blocks: Vec<DsaBlock>,
    pub vars: Vec<(String, BoogieSort)>,
}

#[must_use]
#[allow(clippy::too_many_lines)]
pub fn passify_cfg(
    cfg: &[BasicBlock],
    params: &[(String, BoogieSort)],
    locals: &[(String, BoogieSort)],
) -> DsaResult {
    let n = cfg.len();
    // Ordered by name so join blocks number their phi variables deterministically.
    let mut base_sorts: BTreeMap<String, BoogieSort> = BTreeMap::new();
    let mut declared_vars: Vec<(String, BoogieSort)> = Vec::new();
    let mut init_map: HashMap<String, String> = HashMap::new();

    for (name, sort) in params.iter().chain(locals.iter()) {
        if !init_map.contains_key(name) {
            let inc0 = format!("{name}__0");
            base_sorts.insert(name.clone(), sort.clone());
            init_map.insert(name.clone(), inc0.clone());
            declared_vars.push((inc0, sort.clone()));
        }
    }

    let mut preds: Vec<Vec<(usize, Option<BoogieExpr>)>> = vec![Vec::new(); n];
    for bb in cfg {
        match &bb.term {
            Terminator::Jump(next) => preds[*next].push((bb.id, None)),
            Terminator::Branch {
                cond,
                then_bb,
                else_bb,
            } => {
                preds[*then_bb].push((bb.id, cond.clone()));
                preds[*else_bb].push((bb.id, cond.as_ref().map(|c| BoogieExpr::not(c.clone()))));
            }
            Terminator::Exit => {}
        }
    }

    let topo = topo_sort(cfg);
    // Next incarnation per variable; `__0` is reserved for the initial value.
    let mut versions: HashMap<String, usize> = HashMap::new();
    // Variable -> incarnation at each block exit. Blocks share a map until one of them writes,
    // and a map is dropped once its last successor has read it. `None` reads as empty.
    let mut exit_maps: Vec<Option<Rc<HashMap<String, String>>>> = vec![None; n];
    let mut pending_uses = vec![0_usize; n];
    for (p, _) in preds.iter().flatten() {
        pending_uses[*p] += 1;
    }
    // The incarnations that are the literal `true`.
    let mut known_true: HashSet<String> = HashSet::new();
    // Boogie propagates assigned literals. Keep the exact bits of a float so
    // Z3 can fold concrete IEEE operations before bit-blasting. Key by the
    // fresh version, never by the variable, to keep joins and havocs distinct.
    let mut fp_literals = HashMap::new();
    let mut bags = multiset::Literals::default();
    let mut has_check = false;
    let mut left_out: Vec<(usize, usize, DsaCmd)> = Vec::new();
    let mut dsa_blocks: Vec<DsaBlock> = (0..n)
        .map(|id| DsaBlock {
            id,
            incoming: Vec::new(),
            outgoing: match cfg[id].term {
                Terminator::Jump(next) => vec![next],
                Terminator::Branch {
                    then_bb, else_bb, ..
                } => vec![then_bb, else_bb],
                Terminator::Exit => Vec::new(),
            },
            cmds: Vec::new(),
        })
        .collect();

    for &bb_id in &topo {
        let mut cur_map = if bb_id == 0 {
            Rc::new(init_map.clone())
        } else {
            let pred_list = &preds[bb_id];
            let mut edge_eqs: Vec<Vec<BoogieExpr>> = vec![Vec::new(); pred_list.len()];
            let mut guards = Vec::with_capacity(pred_list.len());
            let mut pred_maps = Vec::with_capacity(pred_list.len());
            for (p, guard) in pred_list {
                pending_uses[*p] -= 1;
                let map = if pending_uses[*p] == 0 {
                    exit_maps[*p].take()
                } else {
                    exit_maps[*p].clone()
                }
                .unwrap_or_default();
                guards.push(guard.as_ref().map(|e| subst_vars(e, &map, &fp_literals)));
                pred_maps.push(map);
            }

            // Start from the first predecessor's map and replace only the variables that
            // differ. Every key of an exit map is in `base_sorts`, so none is missed.
            let mut pred_maps = pred_maps.into_iter();
            let mut merged = pred_maps.next().unwrap_or_default();
            let rest: Vec<_> = pred_maps.collect();
            if rest.iter().any(|m| !Rc::ptr_eq(m, &merged)) {
                for (key, sort) in &base_sorts {
                    let first_inc = merged.get(key);
                    if rest.iter().all(|m| m.get(key) == first_inc) {
                        continue;
                    }
                    let join_inc = next_incarnation(&mut versions, key);
                    declared_vars.push((join_inc.clone(), sort.clone()));
                    let mut all_true = true;
                    let incs = std::iter::once(first_inc).chain(rest.iter().map(|m| m.get(key)));
                    for (eqs, inc) in edge_eqs.iter_mut().zip(incs) {
                        if let Some(p_inc) = inc {
                            all_true &= known_true.contains(p_inc);
                            eqs.push(BoogieExpr::eq(
                                BoogieExpr::var(&join_inc),
                                BoogieExpr::var(p_inc),
                            ));
                        } else {
                            all_true = false;
                        }
                    }
                    if all_true {
                        known_true.insert(join_inc.clone());
                    }
                    Rc::make_mut(&mut merged).insert(key.clone(), join_inc);
                }
            }

            for (((p, _), guard), phi_eqs) in pred_list.iter().zip(guards).zip(edge_eqs) {
                dsa_blocks[bb_id].incoming.push(DsaIncomingEdge {
                    pred: *p,
                    guard,
                    phi_eqs,
                });
            }
            merged
        };

        for cmd in &cfg[bb_id].cmds {
            match cmd {
                FlatCmd::Assume(e) => {
                    dsa_blocks[bb_id].cmds.push(DsaCmd::Assume(subst_vars(
                        e,
                        &cur_map,
                        &fp_literals,
                    )));
                }
                FlatCmd::TrackedAssume(id, e) => {
                    dsa_blocks[bb_id].cmds.push(DsaCmd::TrackedAssume(
                        id.clone(),
                        subst_vars(e, &cur_map, &fp_literals),
                    ));
                }
                FlatCmd::Assert(meta, e) => {
                    let check = subst_vars(e, &cur_map, &fp_literals);
                    let needs_tracking = meta.track_id.is_some() && !meta.is_definite_assignment();
                    let is_known = !needs_tracking && follows_from_literals(&check, &known_true);
                    let cmds = &mut dsa_blocks[bb_id].cmds;
                    let assertion = DsaCmd::Assert(meta.clone(), check);
                    if is_known {
                        left_out.push((bb_id, cmds.len(), assertion));
                    } else {
                        has_check = true;
                        cmds.push(assertion);
                    }
                }
                FlatCmd::Goal(whole, parts) => {
                    let whole = subst_vars(whole, &cur_map, &fp_literals);
                    let mut parts = passify_parts(parts, &cur_map, &fp_literals);
                    let needs_tracking = |meta: &AssertMeta| {
                        meta.track_id.is_some() && !meta.is_definite_assignment()
                    };
                    let has_tracked = parts.iter().any(|part| match part {
                        DsaCmd::Assert(meta, _) => needs_tracking(meta),
                        _ => false,
                    });
                    let is_open = |part: &DsaCmd| match part {
                        DsaCmd::Assert(meta, check) => {
                            needs_tracking(meta) || !follows_from_literals(check, &known_true)
                        }
                        _ => false,
                    };
                    let is_known = !has_tracked
                        && (follows_from_literals(&whole, &known_true)
                            || !parts.iter().any(is_open));
                    let cmds = &mut dsa_blocks[bb_id].cmds;
                    if is_known {
                        left_out.push((bb_id, cmds.len(), DsaCmd::Goal(whole, parts)));
                    } else {
                        has_check = true;
                        parts.retain(|part| {
                            matches!(part, DsaCmd::Assume(_) | DsaCmd::TrackedAssume(..))
                                || is_open(part)
                        });
                        cmds.push(DsaCmd::Goal(whole, parts));
                    }
                }
                FlatCmd::Assign(pairs) => {
                    let evaluated: Vec<(String, BoogieExpr)> = pairs
                        .iter()
                        .map(|(lhs, rhs)| (lhs.clone(), subst_vars(rhs, &cur_map, &fp_literals)))
                        .collect();
                    for (lhs, rhs_val) in evaluated {
                        let next_inc = next_incarnation(&mut versions, &lhs);
                        let sort = base_sorts
                            .entry(lhs.clone())
                            .or_insert_with(|| infer_fallback_sort(&rhs_val))
                            .clone();
                        if sort == BoogieSort::MultiSet {
                            bags.assign(&next_inc, &rhs_val);
                        }
                        declared_vars.push((next_inc.clone(), sort));
                        Rc::make_mut(&mut cur_map).insert(lhs, next_inc.clone());
                        if rhs_val == BoogieExpr::BoolLit(true) {
                            known_true.insert(next_inc.clone());
                        } else if matches!(
                            &rhs_val,
                            BoogieExpr::Fp32Lit(_) | BoogieExpr::Fp64Lit(_)
                        ) {
                            fp_literals.insert(next_inc.clone(), rhs_val.clone());
                        }
                        dsa_blocks[bb_id].cmds.push(DsaCmd::Assume(BoogieExpr::eq(
                            BoogieExpr::var(next_inc),
                            rhs_val,
                        )));
                    }
                }
                FlatCmd::Reveal(reveal) => {
                    dsa_blocks[bb_id].cmds.push(DsaCmd::Reveal(reveal.clone()));
                }
                FlatCmd::Havoc(vars) => {
                    for v in vars {
                        let next_inc = next_incarnation(&mut versions, v);
                        let sort = base_sorts
                            .entry(v.clone())
                            .or_insert(BoogieSort::Box)
                            .clone();
                        declared_vars.push((next_inc.clone(), sort));
                        Rc::make_mut(&mut cur_map).insert(v.clone(), next_inc);
                    }
                }
            }
        }
        if pending_uses[bb_id] > 0 {
            exit_maps[bb_id] = Some(cur_map);
        }
    }

    // Dafny also counts and lists a procedure that has only such checks.
    if !has_check {
        for (bb_id, at, assertion) in left_out.into_iter().rev() {
            dsa_blocks[bb_id].cmds.insert(at, assertion);
        }
    }

    for block in &mut dsa_blocks {
        bags.lower_commands(&mut block.cmds);
    }

    DsaResult {
        topo_order: topo,
        blocks: dsa_blocks,
        vars: declared_vars,
    }
}

fn passify_parts(
    parts: &[FlatCmd],
    incarnations: &HashMap<String, String>,
    fp_literals: &HashMap<String, BoogieExpr>,
) -> Vec<DsaCmd> {
    let passify = |part: &FlatCmd| match part {
        FlatCmd::Assert(meta, e) => Some(DsaCmd::Assert(
            meta.clone(),
            subst_vars(e, incarnations, fp_literals),
        )),
        FlatCmd::Assume(e) => Some(DsaCmd::Assume(subst_vars(e, incarnations, fp_literals))),
        FlatCmd::TrackedAssume(id, e) => Some(DsaCmd::TrackedAssume(
            id.clone(),
            subst_vars(e, incarnations, fp_literals),
        )),
        _ => None,
    };
    parts.iter().filter_map(passify).collect()
}

/// Boogie replaces a variable by the literal that was assigned to it, and makes no proof
/// obligation of a check that is then `true`.
fn follows_from_literals(check: &BoogieExpr, known_true: &HashSet<String>) -> bool {
    match check {
        BoogieExpr::Var(name) => known_true.contains(name),
        BoogieExpr::Binary(BBinOp::Implies, _, conclusion) => {
            follows_from_literals(conclusion, known_true)
        }
        BoogieExpr::Quant {
            is_forall: true,
            body,
            ..
        } => follows_from_literals(body, known_true),
        _ => false,
    }
}

fn next_incarnation(versions: &mut HashMap<String, usize>, var: &str) -> String {
    let ver = versions.entry(var.to_owned()).or_insert(1);
    let name = format!("{var}__{ver}");
    *ver += 1;
    name
}

fn topo_sort(cfg: &[BasicBlock]) -> Vec<usize> {
    let mut visited = vec![false; cfg.len()];
    let mut post = Vec::with_capacity(cfg.len());
    dfs_post(cfg, 0, &mut visited, &mut post);
    post.reverse();
    post
}

fn dfs_post(cfg: &[BasicBlock], bb: usize, visited: &mut [bool], out: &mut Vec<usize>) {
    if visited[bb] {
        return;
    }
    visited[bb] = true;
    match &cfg[bb].term {
        Terminator::Jump(next) => dfs_post(cfg, *next, visited, out),
        Terminator::Branch {
            then_bb, else_bb, ..
        } => {
            dfs_post(cfg, *else_bb, visited, out);
            dfs_post(cfg, *then_bb, visited, out);
        }
        Terminator::Exit => {}
    }
    out.push(bb);
}

fn infer_fallback_sort(expr: &BoogieExpr) -> BoogieSort {
    match expr {
        BoogieExpr::BoolLit(_) => BoogieSort::Bool,
        BoogieExpr::RealLit(_) => BoogieSort::Real,
        BoogieExpr::Fp32Lit(_) => BoogieSort::Fp32,
        BoogieExpr::Fp64Lit(_) => BoogieSort::Fp64,
        BoogieExpr::BvLit(_, w) | BoogieExpr::IntToBv(w, _) => BoogieSort::BitVec(*w),
        _ => BoogieSort::Int,
    }
}

fn subst_vars(
    expr: &BoogieExpr,
    incarnations: &HashMap<String, String>,
    fp_literals: &HashMap<String, BoogieExpr>,
) -> BoogieExpr {
    let replace = |name: &str| {
        let version = incarnations.get(name)?;
        Some(
            fp_literals
                .get(version)
                .cloned()
                .unwrap_or_else(|| BoogieExpr::Var(version.clone())),
        )
    };
    subst_vars_inner(expr, &replace, &mut Vec::new())
}

fn subst_vars_inner<'a>(
    expr: &'a BoogieExpr,
    map: &impl Fn(&str) -> Option<BoogieExpr>,
    shadowed: &mut Vec<&'a str>,
) -> BoogieExpr {
    match expr {
        BoogieExpr::Var(name) if shadowed.contains(&name.as_str()) => expr.clone(),
        BoogieExpr::Var(name) => map(name).unwrap_or_else(|| expr.clone()),
        BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::Fp32Lit(_)
        | BoogieExpr::Fp64Lit(_)
        | BoogieExpr::BvLit(_, _) => expr.clone(),
        BoogieExpr::BvZeroExtend(k, inner) => {
            BoogieExpr::BvZeroExtend(*k, Box::new(subst_vars_inner(inner, map, shadowed)))
        }
        BoogieExpr::BvExtract(hi, lo, inner) => {
            BoogieExpr::BvExtract(*hi, *lo, Box::new(subst_vars_inner(inner, map, shadowed)))
        }
        BoogieExpr::BvToInt(inner) => {
            BoogieExpr::BvToInt(Box::new(subst_vars_inner(inner, map, shadowed)))
        }
        BoogieExpr::IntToBv(w, inner) => {
            BoogieExpr::IntToBv(*w, Box::new(subst_vars_inner(inner, map, shadowed)))
        }
        BoogieExpr::App(f, args) => BoogieExpr::App(
            f.clone(),
            args.iter()
                .map(|a| subst_vars_inner(a, map, shadowed))
                .collect(),
        ),
        BoogieExpr::Unary(op, inner) => {
            BoogieExpr::Unary(*op, Box::new(subst_vars_inner(inner, map, shadowed)))
        }
        BoogieExpr::Binary(op, l, r) => BoogieExpr::Binary(
            *op,
            Box::new(subst_vars_inner(l, map, shadowed)),
            Box::new(subst_vars_inner(r, map, shadowed)),
        ),
        BoogieExpr::Ite(c, t, e) => BoogieExpr::Ite(
            Box::new(subst_vars_inner(c, map, shadowed)),
            Box::new(subst_vars_inner(t, map, shadowed)),
            Box::new(subst_vars_inner(e, map, shadowed)),
        ),
        BoogieExpr::Select(a, i) => BoogieExpr::Select(
            Box::new(subst_vars_inner(a, map, shadowed)),
            Box::new(subst_vars_inner(i, map, shadowed)),
        ),
        BoogieExpr::Store(a, i, v) => BoogieExpr::Store(
            Box::new(subst_vars_inner(a, map, shadowed)),
            Box::new(subst_vars_inner(i, map, shadowed)),
            Box::new(subst_vars_inner(v, map, shadowed)),
        ),
        BoogieExpr::ConstArray(idx_s, val_s, v) => BoogieExpr::ConstArray(
            idx_s.clone(),
            val_s.clone(),
            Box::new(subst_vars_inner(v, map, shadowed)),
        ),
        BoogieExpr::Let(binds, body) => {
            let new_binds: Vec<(String, BoogieExpr)> = binds
                .iter()
                .map(|(n, e)| (n.clone(), subst_vars_inner(e, map, shadowed)))
                .collect();
            let mark = shadowed.len();
            for (n, _) in binds {
                shadowed.push(n.as_str());
            }
            let new_body = subst_vars_inner(body, map, shadowed);
            shadowed.truncate(mark);
            BoogieExpr::Let(new_binds, Box::new(new_body))
        }
        BoogieExpr::Quant {
            is_forall,
            vars,
            triggers,
            weight,
            body,
        } => {
            let mark = shadowed.len();
            for (b, _) in vars {
                shadowed.push(b.as_str());
            }
            let new_triggers = triggers
                .iter()
                .map(|tg| {
                    tg.iter()
                        .map(|t| subst_vars_inner(t, map, shadowed))
                        .collect()
                })
                .collect();
            let new_body = subst_vars_inner(body, map, shadowed);
            shadowed.truncate(mark);
            BoogieExpr::Quant {
                is_forall: *is_forall,
                vars: vars.clone(),
                triggers: new_triggers,
                weight: *weight,
                body: Box::new(new_body),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `passify_cfg` as it was when every block kept its own copy of the variable map.
    #[allow(clippy::too_many_lines)]
    fn passify_cloning_maps(
        cfg: &[BasicBlock],
        params: &[(String, BoogieSort)],
        locals: &[(String, BoogieSort)],
    ) -> DsaResult {
        let n = cfg.len();
        let fp_literals = HashMap::new();
        // Ordered by name so join blocks number their phi variables deterministically.
        let mut base_sorts: BTreeMap<String, BoogieSort> = BTreeMap::new();
        let mut declared_vars: Vec<(String, BoogieSort)> = Vec::new();
        let mut init_map: HashMap<String, String> = HashMap::new();

        for (name, sort) in params.iter().chain(locals.iter()) {
            if !init_map.contains_key(name) {
                let inc0 = format!("{name}__0");
                base_sorts.insert(name.clone(), sort.clone());
                init_map.insert(name.clone(), inc0.clone());
                declared_vars.push((inc0, sort.clone()));
            }
        }

        let mut preds: Vec<Vec<(usize, Option<BoogieExpr>)>> = vec![Vec::new(); n];
        for bb in cfg {
            match &bb.term {
                Terminator::Jump(next) => preds[*next].push((bb.id, None)),
                Terminator::Branch {
                    cond,
                    then_bb,
                    else_bb,
                } => {
                    preds[*then_bb].push((bb.id, cond.clone()));
                    preds[*else_bb]
                        .push((bb.id, cond.as_ref().map(|c| BoogieExpr::not(c.clone()))));
                }
                Terminator::Exit => {}
            }
        }

        let topo = topo_sort(cfg);
        // Next incarnation per variable; `__0` is reserved for the initial value.
        let mut versions: HashMap<String, usize> = HashMap::new();
        let mut block_exit_maps: Vec<HashMap<String, String>> = vec![HashMap::new(); n];
        let mut dsa_blocks: Vec<DsaBlock> = (0..n)
            .map(|id| DsaBlock {
                id,
                incoming: Vec::new(),
                outgoing: match cfg[id].term {
                    Terminator::Jump(next) => vec![next],
                    Terminator::Branch {
                        then_bb, else_bb, ..
                    } => vec![then_bb, else_bb],
                    Terminator::Exit => Vec::new(),
                },
                cmds: Vec::new(),
            })
            .collect();

        for &bb_id in &topo {
            let mut cur_map = if bb_id == 0 {
                init_map.clone()
            } else {
                let pred_list = &preds[bb_id];
                let mut edge_eqs: Vec<Vec<BoogieExpr>> = vec![Vec::new(); pred_list.len()];
                let merged = if let [(p, _)] = pred_list.as_slice() {
                    block_exit_maps[*p].clone()
                } else {
                    // Collect keys and detect conflicts across predecessors.
                    let mut merged = HashMap::new();
                    for (key, sort) in &base_sorts {
                        let first_inc = pred_list
                            .first()
                            .and_then(|(p, _)| block_exit_maps[*p].get(key));
                        let differs = pred_list
                            .iter()
                            .any(|(p, _)| block_exit_maps[*p].get(key) != first_inc);
                        if !differs {
                            if let Some(inc) = first_inc {
                                merged.insert(key.clone(), inc.clone());
                            }
                            continue;
                        }
                        let join_inc = next_incarnation(&mut versions, key);
                        declared_vars.push((join_inc.clone(), sort.clone()));
                        for (e_idx, (p, _)) in pred_list.iter().enumerate() {
                            if let Some(p_inc) = block_exit_maps[*p].get(key) {
                                edge_eqs[e_idx].push(BoogieExpr::eq(
                                    BoogieExpr::var(&join_inc),
                                    BoogieExpr::var(p_inc),
                                ));
                            }
                        }
                        merged.insert(key.clone(), join_inc);
                    }
                    merged
                };

                for ((p, guard), phi_eqs) in pred_list.iter().zip(edge_eqs) {
                    let g_subst = guard
                        .as_ref()
                        .map(|e| subst_vars(e, &block_exit_maps[*p], &fp_literals));
                    dsa_blocks[bb_id].incoming.push(DsaIncomingEdge {
                        pred: *p,
                        guard: g_subst,
                        phi_eqs,
                    });
                }
                merged
            };

            for cmd in &cfg[bb_id].cmds {
                match cmd {
                    FlatCmd::Assume(e) => {
                        dsa_blocks[bb_id].cmds.push(DsaCmd::Assume(subst_vars(
                            e,
                            &cur_map,
                            &fp_literals,
                        )));
                    }
                    FlatCmd::TrackedAssume(id, e) => {
                        dsa_blocks[bb_id].cmds.push(DsaCmd::TrackedAssume(
                            id.clone(),
                            subst_vars(e, &cur_map, &fp_literals),
                        ));
                    }
                    FlatCmd::Assert(meta, e) => {
                        dsa_blocks[bb_id].cmds.push(DsaCmd::Assert(
                            meta.clone(),
                            subst_vars(e, &cur_map, &fp_literals),
                        ));
                    }
                    FlatCmd::Goal(whole, parts) => {
                        let parts = passify_parts(parts, &cur_map, &fp_literals);
                        dsa_blocks[bb_id].cmds.push(DsaCmd::Goal(
                            subst_vars(whole, &cur_map, &fp_literals),
                            parts,
                        ));
                    }
                    FlatCmd::Assign(pairs) => {
                        let evaluated: Vec<(String, BoogieExpr)> = pairs
                            .iter()
                            .map(|(lhs, rhs)| {
                                (lhs.clone(), subst_vars(rhs, &cur_map, &fp_literals))
                            })
                            .collect();
                        for (lhs, rhs_val) in evaluated {
                            let next_inc = next_incarnation(&mut versions, &lhs);
                            let sort = base_sorts
                                .entry(lhs.clone())
                                .or_insert_with(|| infer_fallback_sort(&rhs_val))
                                .clone();
                            declared_vars.push((next_inc.clone(), sort));
                            cur_map.insert(lhs, next_inc.clone());
                            dsa_blocks[bb_id].cmds.push(DsaCmd::Assume(BoogieExpr::eq(
                                BoogieExpr::var(next_inc),
                                rhs_val,
                            )));
                        }
                    }
                    FlatCmd::Reveal(reveal) => {
                        dsa_blocks[bb_id].cmds.push(DsaCmd::Reveal(reveal.clone()));
                    }
                    FlatCmd::Havoc(vars) => {
                        for v in vars {
                            let next_inc = next_incarnation(&mut versions, v);
                            let sort = base_sorts
                                .entry(v.clone())
                                .or_insert(BoogieSort::Box)
                                .clone();
                            declared_vars.push((next_inc.clone(), sort));
                            cur_map.insert(v.clone(), next_inc);
                        }
                    }
                }
            }
            block_exit_maps[bb_id] = cur_map;
        }

        DsaResult {
            topo_order: topo,
            blocks: dsa_blocks,
            vars: declared_vars,
        }
    }

    fn assign(pairs: &[(&str, &str)]) -> FlatCmd {
        FlatCmd::Assign(
            pairs
                .iter()
                .map(|(l, r)| ((*l).to_owned(), BoogieExpr::var(*r)))
                .collect(),
        )
    }

    fn assume(var: &str) -> FlatCmd {
        FlatCmd::Assume(BoogieExpr::var(var))
    }

    fn havoc(var: &str) -> FlatCmd {
        FlatCmd::Havoc(vec![var.to_owned()])
    }

    fn jump(next: usize) -> Terminator {
        Terminator::Jump(next)
    }

    fn branch(cond: &str, then_bb: usize, else_bb: usize) -> Terminator {
        Terminator::Branch {
            cond: Some(BoogieExpr::var(cond)),
            then_bb,
            else_bb,
        }
    }

    fn cfg_of(blocks: Vec<(Vec<FlatCmd>, Terminator)>) -> Vec<BasicBlock> {
        blocks
            .into_iter()
            .enumerate()
            .map(|(id, (cmds, term))| BasicBlock { id, cmds, term })
            .collect()
    }

    #[test]
    fn shared_exit_maps_match_per_block_copies() {
        let vars: Vec<(String, BoogieSort)> = ["z", "c", "b", "a"]
            .iter()
            .map(|v| ((*v).to_owned(), BoogieSort::Int))
            .collect();
        let nested_diamonds = cfg_of(vec![
            (vec![assign(&[("z", "a"), ("b", "z")])], branch("z", 1, 2)),
            // Only this arm assigns `a`; the other arm must keep the old incarnation.
            (vec![assign(&[("a", "b")])], branch("a", 3, 4)),
            (vec![assume("a"), assume("z")], jump(6)),
            // `u` is not declared and is written in one arm only.
            (vec![assign(&[("u", "a")]), havoc("c")], jump(5)),
            (vec![assume("c")], jump(5)),
            (vec![assume("c"), assume("u")], jump(6)),
            (vec![assume("a"), assign(&[("z", "u")])], branch("b", 7, 7)),
            (vec![assume("z")], Terminator::Exit),
        ]);
        // Block 0 branches straight to the join, and block 2 is unreachable.
        let unreachable_pred = cfg_of(vec![
            (vec![havoc("b")], branch("b", 1, 3)),
            (vec![assign(&[("a", "b")])], jump(3)),
            (vec![havoc("z")], jump(3)),
            (vec![assume("a"), assume("z")], Terminator::Exit),
        ]);
        // Blocks that write nothing share one map up to the join.
        let empty_arms = cfg_of(vec![
            (vec![havoc("c")], branch("c", 1, 2)),
            (Vec::new(), jump(3)),
            (Vec::new(), jump(3)),
            (vec![assume("c")], Terminator::Exit),
        ]);

        for cfg in [nested_diamonds, unreachable_pred, empty_arms] {
            let got = passify_cfg(&cfg, &vars[..1], &vars[1..]);
            let want = passify_cloning_maps(&cfg, &vars[..1], &vars[1..]);
            assert_eq!(format!("{got:?}"), format!("{want:?}"));
        }
    }
}
