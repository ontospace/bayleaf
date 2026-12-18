use std::collections::HashMap;

use bayleaf_boogie::{AssertMeta, BoogieExpr, BoogieSort};

use crate::cfg::{BasicBlock, FlatCmd, Terminator};

#[derive(Debug, Clone)]
pub enum DsaCmd {
    Assume(BoogieExpr),
    Assert(AssertMeta, BoogieExpr),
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
    let mut base_sorts: HashMap<String, BoogieSort> = HashMap::new();
    let mut declared_vars: Vec<(String, BoogieSort)> = Vec::new();
    let mut init_map: HashMap<String, String> = HashMap::new();

    for (name, sort) in params.iter().chain(locals.iter()) {
        base_sorts
            .entry(name.clone())
            .or_insert_with(|| sort.clone());
        let inc0 = format!("{name}__0");
        if !init_map.contains_key(name) {
            init_map.insert(name.clone(), inc0.clone());
            declared_vars.push((inc0, sort.clone()));
        }
    }
    let mut all_keys: Vec<String> = base_sorts.keys().cloned().collect();
    all_keys.sort();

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
    let mut versions: HashMap<String, usize> =
        init_map.keys().map(|k| (k.clone(), 1_usize)).collect();
    let mut block_exit_maps: Vec<HashMap<String, String>> = vec![HashMap::new(); n];
    let mut dsa_blocks: Vec<DsaBlock> = (0..n)
        .map(|id| DsaBlock {
            id,
            incoming: Vec::new(),
            cmds: Vec::new(),
        })
        .collect();

    for &bb_id in &topo {
        let mut cur_map = if bb_id == 0 {
            init_map.clone()
        } else {
            let mut merged = HashMap::new();
            let pred_list = &preds[bb_id];
            if pred_list.len() == 1 {
                let (p, guard) = &pred_list[0];
                merged.clone_from(&block_exit_maps[*p]);
                let g_subst = guard.as_ref().map(|e| subst_vars(e, &block_exit_maps[*p]));
                dsa_blocks[bb_id].incoming.push(DsaIncomingEdge {
                    pred: *p,
                    guard: g_subst,
                    phi_eqs: Vec::new(),
                });
            } else if pred_list.len() > 1 {
                // Collect keys and detect conflicts across predecessors.
                let mut edge_eqs: Vec<Vec<BoogieExpr>> = vec![Vec::new(); pred_list.len()];

                for key in &all_keys {
                    let first_inc = pred_list
                        .first()
                        .and_then(|(p, _)| block_exit_maps[*p].get(key))
                        .cloned();
                    let differs = pred_list
                        .iter()
                        .any(|(p, _)| block_exit_maps[*p].get(key) != first_inc.as_ref());
                    if !differs {
                        if let Some(inc) = first_inc {
                            merged.insert(key.clone(), inc);
                        }
                        continue;
                    }
                    let ver = versions.entry(key.clone()).or_insert(1);
                    let join_inc = format!("{key}__{ver}");
                    *ver += 1;
                    if let Some(sort) = base_sorts.get(key) {
                        declared_vars.push((join_inc.clone(), sort.clone()));
                    }
                    merged.insert(key.clone(), join_inc.clone());
                    for (e_idx, (p, _)) in pred_list.iter().enumerate() {
                        if let Some(p_inc) = block_exit_maps[*p].get(key) {
                            edge_eqs[e_idx].push(BoogieExpr::eq(
                                BoogieExpr::var(&join_inc),
                                BoogieExpr::var(p_inc),
                            ));
                        }
                    }
                }

                for (e_idx, (p, guard)) in pred_list.iter().enumerate() {
                    let g_subst = guard.as_ref().map(|e| subst_vars(e, &block_exit_maps[*p]));
                    dsa_blocks[bb_id].incoming.push(DsaIncomingEdge {
                        pred: *p,
                        guard: g_subst,
                        phi_eqs: std::mem::take(&mut edge_eqs[e_idx]),
                    });
                }
            }
            merged
        };

        for cmd in &cfg[bb_id].cmds {
            match cmd {
                FlatCmd::Assume(e) => {
                    dsa_blocks[bb_id]
                        .cmds
                        .push(DsaCmd::Assume(subst_vars(e, &cur_map)));
                }
                FlatCmd::Assert(meta, e) => {
                    dsa_blocks[bb_id]
                        .cmds
                        .push(DsaCmd::Assert(meta.clone(), subst_vars(e, &cur_map)));
                }
                FlatCmd::Assign(pairs) => {
                    let evaluated: Vec<(String, BoogieExpr)> = pairs
                        .iter()
                        .map(|(lhs, rhs)| (lhs.clone(), subst_vars(rhs, &cur_map)))
                        .collect();
                    for (lhs, rhs_val) in evaluated {
                        let ver = versions.entry(lhs.clone()).or_insert(1);
                        let next_inc = format!("{lhs}__{ver}");
                        *ver += 1;
                        let sort = base_sorts
                            .entry(lhs.clone())
                            .or_insert_with(|| infer_fallback_sort(&rhs_val))
                            .clone();
                        declared_vars.push((next_inc.clone(), sort));
                        if !all_keys.contains(&lhs) {
                            all_keys.push(lhs.clone());
                            all_keys.sort();
                        }
                        cur_map.insert(lhs, next_inc.clone());
                        dsa_blocks[bb_id].cmds.push(DsaCmd::Assume(BoogieExpr::eq(
                            BoogieExpr::var(next_inc),
                            rhs_val,
                        )));
                    }
                }
                FlatCmd::Havoc(vars) => {
                    for v in vars {
                        let ver = versions.entry(v.clone()).or_insert(1);
                        let next_inc = format!("{v}__{ver}");
                        *ver += 1;
                        let sort = base_sorts
                            .entry(v.clone())
                            .or_insert(BoogieSort::Box)
                            .clone();
                        declared_vars.push((next_inc.clone(), sort));
                        if !all_keys.contains(v) {
                            all_keys.push(v.clone());
                            all_keys.sort();
                        }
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
        BoogieExpr::BvLit(_, w) | BoogieExpr::IntToBv(w, _) => BoogieSort::BitVec(*w),
        _ => BoogieSort::Int,
    }
}

fn subst_vars(expr: &BoogieExpr, map: &HashMap<String, String>) -> BoogieExpr {
    match expr {
        BoogieExpr::Var(name) => map
            .get(name)
            .map_or_else(|| expr.clone(), |rep| BoogieExpr::Var(rep.clone())),
        BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::BvLit(_, _) => expr.clone(),
        BoogieExpr::BvZeroExtend(k, inner) => {
            BoogieExpr::BvZeroExtend(*k, Box::new(subst_vars(inner, map)))
        }
        BoogieExpr::BvExtract(hi, lo, inner) => {
            BoogieExpr::BvExtract(*hi, *lo, Box::new(subst_vars(inner, map)))
        }
        BoogieExpr::BvToInt(inner) => BoogieExpr::BvToInt(Box::new(subst_vars(inner, map))),
        BoogieExpr::IntToBv(w, inner) => BoogieExpr::IntToBv(*w, Box::new(subst_vars(inner, map))),
        BoogieExpr::App(f, args) => {
            BoogieExpr::App(f.clone(), args.iter().map(|a| subst_vars(a, map)).collect())
        }
        BoogieExpr::Unary(op, inner) => BoogieExpr::Unary(*op, Box::new(subst_vars(inner, map))),
        BoogieExpr::Binary(op, l, r) => BoogieExpr::Binary(
            *op,
            Box::new(subst_vars(l, map)),
            Box::new(subst_vars(r, map)),
        ),
        BoogieExpr::Ite(c, t, e) => BoogieExpr::Ite(
            Box::new(subst_vars(c, map)),
            Box::new(subst_vars(t, map)),
            Box::new(subst_vars(e, map)),
        ),
        BoogieExpr::Select(a, i) => {
            BoogieExpr::Select(Box::new(subst_vars(a, map)), Box::new(subst_vars(i, map)))
        }
        BoogieExpr::Store(a, i, v) => BoogieExpr::Store(
            Box::new(subst_vars(a, map)),
            Box::new(subst_vars(i, map)),
            Box::new(subst_vars(v, map)),
        ),
        BoogieExpr::ConstArray(idx_s, val_s, v) => {
            BoogieExpr::ConstArray(idx_s.clone(), val_s.clone(), Box::new(subst_vars(v, map)))
        }
        BoogieExpr::Let(binds, body) => {
            let new_binds: Vec<(String, BoogieExpr)> = binds
                .iter()
                .map(|(n, e)| (n.clone(), subst_vars(e, map)))
                .collect();
            let mut inner_map = map.clone();
            for (n, _) in &new_binds {
                inner_map.remove(n);
            }
            BoogieExpr::Let(new_binds, Box::new(subst_vars(body, &inner_map)))
        }
        BoogieExpr::Quant {
            is_forall,
            vars,
            triggers,
            weight,
            body,
        } => {
            let mut inner_map = map.clone();
            for (b, _) in vars {
                inner_map.remove(b.as_str());
            }
            BoogieExpr::Quant {
                is_forall: *is_forall,
                vars: vars.clone(),
                triggers: triggers
                    .iter()
                    .map(|tg| tg.iter().map(|t| subst_vars(t, &inner_map)).collect())
                    .collect(),
                weight: *weight,
                body: Box::new(subst_vars(body, &inner_map)),
            }
        }
    }
}
