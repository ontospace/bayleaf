use std::collections::{BTreeMap, HashMap};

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
                let g_subst = guard.as_ref().map(|e| subst_vars(e, &block_exit_maps[*p]));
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
