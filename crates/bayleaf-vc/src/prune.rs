use std::collections::{HashMap, HashSet, VecDeque};

use bayleaf_boogie::{BoogieDecl, BoogieExpr, BoogieSort};

use crate::wp::VcPlan;

#[derive(Debug)]
pub struct PrunedDecls<'a> {
    pub decls: Vec<&'a BoogieDecl>,
    pub indices: Vec<usize>,
}

/// Reusable index mapping trigger keys to declaration indices in a [`BoogieProgram`].
#[derive(Debug)]
pub struct TriggerIndex<'a> {
    map: HashMap<&'a str, Vec<usize>>,
}

impl<'a> TriggerIndex<'a> {
    #[must_use]
    pub fn build(all_decls: &'a [BoogieDecl]) -> Self {
        let mut map: HashMap<&'a str, Vec<usize>> = HashMap::new();
        for (idx, decl) in all_decls.iter().enumerate() {
            match decl {
                BoogieDecl::Sort(name) => {
                    map.entry(name.as_str()).or_default().push(idx);
                }
                BoogieDecl::Const { name, uses, .. } | BoogieDecl::Function { name, uses, .. } => {
                    map.entry(name.as_str()).or_default().push(idx);
                    for u in uses {
                        map.entry(u.as_str()).or_default().push(idx);
                    }
                }
                BoogieDecl::Axiom { uses, .. } => {
                    for u in uses {
                        map.entry(u.as_str()).or_default().push(idx);
                    }
                }
                BoogieDecl::GatedAxiom { gate, uses, .. } => {
                    map.entry(gate.as_str()).or_default().push(idx);
                    for u in uses {
                        map.entry(u.as_str()).or_default().push(idx);
                    }
                }
            }
        }
        Self { map }
    }
}

struct PruneState<'a> {
    seen_keys: HashSet<&'a str>,
    worklist: VecDeque<&'a str>,
    bound: Vec<&'a str>,
}

impl<'a> PruneState<'a> {
    fn new() -> Self {
        Self {
            seen_keys: HashSet::new(),
            worklist: VecDeque::new(),
            bound: Vec::new(),
        }
    }

    fn push_key(&mut self, key: &'a str) {
        if self.seen_keys.insert(key) {
            self.worklist.push_back(key);
        }
    }

    fn mark_symbol_tags(&mut self, sym: &'a str) {
        self.push_key(sym);
        if sym == "Seq#FromArray" {
            self.push_key("Seq");
            self.push_key("Heap");
        } else if sym.starts_with("Seq#") {
            self.push_key("Seq");
        } else if sym.starts_with("Set#") {
            self.push_key("Set");
        } else if sym.starts_with("MultiSet#") {
            self.push_key("MultiSet");
        } else if sym.starts_with("Map#")
            || sym == "$IsMap"
            || sym == "Box_Map"
            || sym == "Unbox_Map"
        {
            self.push_key("Map");
        } else if sym.starts_with("char#") {
            self.push_key("char");
        } else if sym.starts_with("ORD#") {
            self.push_key("ORD");
        } else if matches!(
            sym,
            "null"
                | "alloc"
                | "read"
                | "update"
                | "$HeapSucc"
                | "$IsGoodHeap"
                | "IndexField"
                | "IndexField_Inverse"
                | "Box_Ref"
                | "Unbox_Ref"
        ) || sym.starts_with("_System.array")
        {
            self.push_key("Heap");
        } else if sym == "$LZ" || sym == "$LS" || sym == "AsFuelBottom" {
            self.push_key("LayerType");
        } else if sym == "$Alloc#SetRef" {
            self.push_key("Heap");
            self.push_key("Set");
        } else if sym == "$Alloc#SeqRef" {
            self.push_key("Heap");
            self.push_key("Seq");
        } else if let Some(dt_name) = sym.strip_prefix("$Alloc#") {
            self.push_key(dt_name);
            self.push_key("Heap");
        } else if let Some(dt_name) = sym.strip_prefix("is#") {
            self.push_key(dt_name);
        } else if matches!(sym, "DtRank" | "BoxRank" | "Seq#Rank") {
            self.push_key("$RankUsed");
        }
    }

    fn collect_sort(&mut self, sort: &'a BoogieSort) {
        match sort {
            BoogieSort::Seq => self.push_key("Seq"),
            BoogieSort::Set => self.push_key("Set"),
            BoogieSort::MultiSet => self.push_key("MultiSet"),
            BoogieSort::Map => self.push_key("Map"),
            BoogieSort::LayerType => self.push_key("LayerType"),
            BoogieSort::Char => self.push_key("char"),
            BoogieSort::Heap | BoogieSort::Field | BoogieSort::Ref => self.push_key("Heap"),
            BoogieSort::Named(s) => self.push_key(s.as_str()),
            _ => {}
        }
    }

    fn collect_expr(&mut self, expr: &'a BoogieExpr) {
        match expr {
            BoogieExpr::Var(name) => {
                if !self.bound.contains(&name.as_str()) {
                    self.mark_symbol_tags(name.as_str());
                }
            }
            BoogieExpr::App(name, args) => {
                self.mark_symbol_tags(name.as_str());
                for a in args {
                    self.collect_expr(a);
                }
            }
            BoogieExpr::Unary(_, e)
            | BoogieExpr::BvZeroExtend(_, e)
            | BoogieExpr::BvExtract(_, _, e)
            | BoogieExpr::BvToInt(e)
            | BoogieExpr::IntToBv(_, e) => self.collect_expr(e),
            BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
                self.collect_expr(l);
                self.collect_expr(r);
            }
            BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
                self.collect_expr(c);
                self.collect_expr(t);
                self.collect_expr(e);
            }
            BoogieExpr::ConstArray(idx_sort, val_sort, val) => {
                self.collect_sort(idx_sort);
                self.collect_sort(val_sort);
                self.collect_expr(val);
            }
            BoogieExpr::Let(binds, body) => {
                for (_, v) in binds {
                    self.collect_expr(v);
                }
                let prev = self.bound.len();
                for (n, _) in binds {
                    self.bound.push(n.as_str());
                }
                self.collect_expr(body);
                self.bound.truncate(prev);
            }
            BoogieExpr::Quant {
                vars,
                triggers,
                body,
                ..
            } => {
                let prev = self.bound.len();
                for (n, s) in vars {
                    self.collect_sort(s);
                    self.bound.push(n.as_str());
                }
                for tg in triggers {
                    for t in tg {
                        self.collect_expr(t);
                    }
                }
                self.collect_expr(body);
                self.bound.truncate(prev);
            }
            BoogieExpr::BoolLit(_)
            | BoogieExpr::IntLit(_)
            | BoogieExpr::RealLit(_)
            | BoogieExpr::BvLit(_, _) => {}
        }
    }
}

#[must_use]
pub fn prune_decls_with_index<'a>(
    all_decls: &'a [BoogieDecl],
    index: &TriggerIndex<'a>,
    plan: &VcPlan,
) -> PrunedDecls<'a> {
    let mut state = PruneState::new();
    for (_, sort) in &plan.dsa_vars {
        state.collect_sort(sort);
    }
    for (_, def_expr) in &plan.bool_defs {
        state.collect_expr(def_expr);
    }
    state.collect_expr(&plan.goal_formula);

    let mut included = vec![false; all_decls.len()];
    while let Some(key) = state.worklist.pop_front() {
        let Some(indices) = index.map.get(key) else {
            continue;
        };
        for &idx in indices {
            if included[idx] {
                continue;
            }
            if let BoogieDecl::GatedAxiom { gate, uses, .. } = &all_decls[idx]
                && (!state.seen_keys.contains(gate.as_str())
                    || !uses.iter().any(|u| state.seen_keys.contains(u.as_str())))
            {
                continue;
            }
            included[idx] = true;
            match &all_decls[idx] {
                BoogieDecl::Sort(name) => state.push_key(name.as_str()),
                BoogieDecl::Const {
                    name, sort, uses, ..
                } => {
                    state.push_key(name.as_str());
                    for u in uses {
                        state.push_key(u.as_str());
                    }
                    state.collect_sort(sort);
                }
                BoogieDecl::Function {
                    name,
                    params,
                    ret,
                    body,
                    uses,
                } => {
                    state.push_key(name.as_str());
                    for u in uses {
                        state.push_key(u.as_str());
                    }
                    for (_, s) in params {
                        state.collect_sort(s);
                    }
                    state.collect_sort(ret);
                    if let Some(b) = body {
                        state.collect_expr(b);
                    }
                }
                BoogieDecl::Axiom { expr, uses } | BoogieDecl::GatedAxiom { expr, uses, .. } => {
                    for u in uses {
                        state.push_key(u.as_str());
                    }
                    state.collect_expr(expr);
                }
            }
        }
    }

    let mut decls = Vec::new();
    let mut indices = Vec::new();
    for (i, d) in all_decls.iter().enumerate() {
        if included[i] {
            decls.push(d);
            indices.push(i);
        }
    }
    PrunedDecls { decls, indices }
}

#[must_use]
pub fn prune_decls<'a>(all_decls: &'a [BoogieDecl], plan: &'a VcPlan) -> PrunedDecls<'a> {
    let index = TriggerIndex::build(all_decls);
    prune_decls_with_index(all_decls, &index, plan)
}

#[cfg(test)]
mod tests {
    use super::*;
    use bayleaf_boogie::BBinOp;

    fn plan_referencing(sym: &str) -> VcPlan {
        VcPlan {
            dsa_vars: Vec::new(),
            bool_defs: Vec::new(),
            goal_formula: BoogieExpr::app(sym, vec![BoogieExpr::int(0)]),
            assertions: Vec::new(),
            time_limit: None,
            resource_limit: None,
        }
    }

    #[test]
    fn gated_axiom_requires_both_gate_and_uses_in_either_order() {
        let decls = vec![
            BoogieDecl::Function {
                name: "dt_ctor".to_owned(),
                params: vec![("x".to_owned(), BoogieSort::Int)],
                ret: BoogieSort::Bool,
                body: None,
                uses: vec!["dt_ctor".to_owned()],
            },
            BoogieDecl::Function {
                name: "DtRank".to_owned(),
                params: vec![("x".to_owned(), BoogieSort::Int)],
                ret: BoogieSort::Int,
                body: None,
                uses: vec!["DtRank".to_owned()],
            },
            BoogieDecl::GatedAxiom {
                expr: BoogieExpr::bin(
                    BBinOp::Le,
                    BoogieExpr::int(0),
                    BoogieExpr::app("DtRank", vec![BoogieExpr::int(0)]),
                ),
                gate: "$RankUsed".to_owned(),
                uses: vec!["dt_ctor".to_owned()],
            },
        ];

        let only_uses_plan = plan_referencing("dt_ctor");
        let only_uses = prune_decls(&decls, &only_uses_plan);
        assert!(!only_uses.indices.contains(&2));

        let only_gate_plan = plan_referencing("DtRank");
        let only_gate = prune_decls(&decls, &only_gate_plan);
        assert!(!only_gate.indices.contains(&2));

        let mut both_uses_first = plan_referencing("dt_ctor");
        both_uses_first.goal_formula = BoogieExpr::and(
            BoogieExpr::app("dt_ctor", vec![BoogieExpr::int(0)]),
            BoogieExpr::bin(
                BBinOp::Le,
                BoogieExpr::int(0),
                BoogieExpr::app("DtRank", vec![BoogieExpr::int(0)]),
            ),
        );
        assert!(prune_decls(&decls, &both_uses_first).indices.contains(&2));

        let mut both_gate_first = plan_referencing("DtRank");
        both_gate_first.goal_formula = BoogieExpr::and(
            BoogieExpr::bin(
                BBinOp::Le,
                BoogieExpr::int(0),
                BoogieExpr::app("DtRank", vec![BoogieExpr::int(0)]),
            ),
            BoogieExpr::app("dt_ctor", vec![BoogieExpr::int(0)]),
        );
        assert!(prune_decls(&decls, &both_gate_first).indices.contains(&2));
    }
}
