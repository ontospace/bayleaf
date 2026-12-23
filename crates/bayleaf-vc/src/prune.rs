use std::collections::{HashMap, VecDeque};

use bayleaf_boogie::{BoogieDecl, BoogieExpr, BoogieSort};

use crate::wp::VcPlan;

#[derive(Debug)]
pub struct PrunedDecls<'a> {
    pub decls: Vec<&'a BoogieDecl>,
    pub indices: Vec<usize>,
}

/// Compact bitset backed by `Vec<u64>`.
struct BitSet {
    words: Vec<u64>,
}

impl BitSet {
    fn new(len: usize) -> Self {
        let num_words = len.div_ceil(64);
        Self {
            words: vec![0; num_words],
        }
    }

    #[inline]
    fn contains(&self, idx: usize) -> bool {
        let word = idx >> 6;
        let bit = idx & 63;
        self.words
            .get(word)
            .is_some_and(|w| (w & (1_u64 << bit)) != 0)
    }

    #[inline]
    fn insert(&mut self, idx: usize) -> bool {
        let word = idx >> 6;
        let bit = idx & 63;
        let mask = 1_u64 << bit;
        self.words.get_mut(word).is_some_and(|w| {
            let was_set = (*w & mask) != 0;
            *w |= mask;
            !was_set
        })
    }
}

/// Interned symbol table mapping trigger/declaration names to dense `u32` IDs.
#[derive(Debug)]
struct SymInterner<'a> {
    map: HashMap<&'a str, u32>,
    count: usize,
}

impl<'a> SymInterner<'a> {
    fn new() -> Self {
        Self {
            map: HashMap::new(),
            count: 0,
        }
    }

    fn intern(&mut self, s: &'a str) -> u32 {
        if let Some(&id) = self.map.get(s) {
            return id;
        }
        let id = u32::try_from(self.count).unwrap_or(u32::MAX);
        self.count += 1;
        self.map.insert(s, id);
        id
    }

    #[inline]
    fn get(&self, s: &str) -> Option<u32> {
        self.map.get(s).copied()
    }
}

/// Pre-interned tag IDs used by `mark_symbol_tags` and `collect_sort`.
#[derive(Debug, Clone, Copy)]
struct WellKnownSyms {
    seq: Option<u32>,
    set: Option<u32>,
    multiset: Option<u32>,
    map: Option<u32>,
    char_sym: Option<u32>,
    ord: Option<u32>,
    heap: Option<u32>,
    layer_type: Option<u32>,
    rank_used: Option<u32>,
}

/// Reusable index mapping interned trigger keys to declaration indices in a [`BoogieProgram`].
#[derive(Debug)]
pub struct TriggerIndex<'a> {
    interner: SymInterner<'a>,
    by_sym: Vec<Vec<usize>>,
    decl_uses: Vec<Vec<u32>>,
    decl_gate: Vec<Option<u32>>,
    decl_name: Vec<Option<u32>>,
    well_known: WellKnownSyms,
}

impl<'a> TriggerIndex<'a> {
    #[must_use]
    pub fn build(all_decls: &'a [BoogieDecl]) -> Self {
        let mut interner = SymInterner::new();
        let mut by_sym: Vec<Vec<usize>> = Vec::new();
        let mut decl_uses: Vec<Vec<u32>> = Vec::with_capacity(all_decls.len());
        let mut decl_gate: Vec<Option<u32>> = Vec::with_capacity(all_decls.len());
        let mut decl_name: Vec<Option<u32>> = Vec::with_capacity(all_decls.len());

        let record = |interner: &mut SymInterner<'a>,
                      by_sym: &mut Vec<Vec<usize>>,
                      sym: &'a str,
                      decl_idx: usize|
         -> u32 {
            let id = interner.intern(sym);
            let id_usize = id as usize;
            if id_usize >= by_sym.len() {
                by_sym.resize_with(id_usize + 1, Vec::new);
            }
            by_sym[id_usize].push(decl_idx);
            id
        };

        for (idx, decl) in all_decls.iter().enumerate() {
            match decl {
                BoogieDecl::Sort(name) => {
                    let nid = record(&mut interner, &mut by_sym, name.as_str(), idx);
                    decl_name.push(Some(nid));
                    decl_gate.push(None);
                    decl_uses.push(Vec::new());
                }
                BoogieDecl::Const { name, uses, .. } | BoogieDecl::Function { name, uses, .. } => {
                    let nid = record(&mut interner, &mut by_sym, name.as_str(), idx);
                    let mut u_ids = Vec::with_capacity(uses.len());
                    for u in uses {
                        u_ids.push(record(&mut interner, &mut by_sym, u.as_str(), idx));
                    }
                    decl_name.push(Some(nid));
                    decl_gate.push(None);
                    decl_uses.push(u_ids);
                }
                BoogieDecl::Axiom { uses, .. } => {
                    let mut u_ids = Vec::with_capacity(uses.len());
                    for u in uses {
                        u_ids.push(record(&mut interner, &mut by_sym, u.as_str(), idx));
                    }
                    decl_name.push(None);
                    decl_gate.push(None);
                    decl_uses.push(u_ids);
                }
                BoogieDecl::GatedAxiom { gate, uses, .. } => {
                    let gid = record(&mut interner, &mut by_sym, gate.as_str(), idx);
                    let mut u_ids = Vec::with_capacity(uses.len());
                    for u in uses {
                        u_ids.push(record(&mut interner, &mut by_sym, u.as_str(), idx));
                    }
                    decl_name.push(None);
                    decl_gate.push(Some(gid));
                    decl_uses.push(u_ids);
                }
            }
        }

        let well_known = WellKnownSyms {
            seq: interner.get("Seq"),
            set: interner.get("Set"),
            multiset: interner.get("MultiSet"),
            map: interner.get("Map"),
            char_sym: interner.get("char"),
            ord: interner.get("ORD"),
            heap: interner.get("Heap"),
            layer_type: interner.get("LayerType"),
            rank_used: interner.get("$RankUsed"),
        };

        Self {
            interner,
            by_sym,
            decl_uses,
            decl_gate,
            decl_name,
            well_known,
        }
    }
}

struct PruneState<'a, 'b> {
    index: &'b TriggerIndex<'a>,
    seen_keys: BitSet,
    worklist: VecDeque<u32>,
    bound: Vec<&'a str>,
}

impl<'a, 'b> PruneState<'a, 'b> {
    fn new(index: &'b TriggerIndex<'a>) -> Self {
        Self {
            index,
            seen_keys: BitSet::new(index.interner.count),
            worklist: VecDeque::new(),
            bound: Vec::new(),
        }
    }

    #[inline]
    fn push_id(&mut self, id: u32) {
        if self.seen_keys.insert(id as usize) {
            self.worklist.push_back(id);
        }
    }

    #[inline]
    fn push_opt(&mut self, id: Option<u32>) {
        if let Some(id) = id {
            self.push_id(id);
        }
    }

    #[inline]
    fn push_key(&mut self, key: &str) {
        if let Some(id) = self.index.interner.get(key) {
            self.push_id(id);
        }
    }

    fn mark_symbol_tags(&mut self, sym: &str) {
        self.push_key(sym);
        let wk = self.index.well_known;
        if sym == "Seq#FromArray" {
            self.push_opt(wk.seq);
            self.push_opt(wk.heap);
        } else if sym.starts_with("Seq#") {
            self.push_opt(wk.seq);
        } else if sym.starts_with("Set#") {
            self.push_opt(wk.set);
        } else if sym.starts_with("MultiSet#") {
            self.push_opt(wk.multiset);
        } else if sym.starts_with("Map#")
            || sym == "$IsMap"
            || sym == "Box_Map"
            || sym == "Unbox_Map"
        {
            self.push_opt(wk.map);
        } else if sym.starts_with("char#") {
            self.push_opt(wk.char_sym);
        } else if sym.starts_with("ORD#") {
            self.push_opt(wk.ord);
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
            self.push_opt(wk.heap);
        } else if sym == "$LZ" || sym == "$LS" || sym == "AsFuelBottom" {
            self.push_opt(wk.layer_type);
        } else if sym == "$Alloc#SetRef" {
            self.push_opt(wk.heap);
            self.push_opt(wk.set);
        } else if sym == "$Alloc#SeqRef" {
            self.push_opt(wk.heap);
            self.push_opt(wk.seq);
        } else if let Some(dt_name) = sym.strip_prefix("$Alloc#") {
            self.push_key(dt_name);
            self.push_opt(wk.heap);
        } else if let Some(dt_name) = sym.strip_prefix("is#") {
            self.push_key(dt_name);
        } else if matches!(sym, "DtRank" | "BoxRank" | "Seq#Rank") {
            self.push_opt(wk.rank_used);
        }
    }

    fn collect_sort(&mut self, sort: &BoogieSort) {
        let wk = self.index.well_known;
        match sort {
            BoogieSort::Seq => self.push_opt(wk.seq),
            BoogieSort::Set => self.push_opt(wk.set),
            BoogieSort::MultiSet => self.push_opt(wk.multiset),
            BoogieSort::Map => self.push_opt(wk.map),
            BoogieSort::LayerType => self.push_opt(wk.layer_type),
            BoogieSort::Char => self.push_opt(wk.char_sym),
            BoogieSort::Heap | BoogieSort::Field | BoogieSort::Ref => self.push_opt(wk.heap),
            BoogieSort::Named(s) => self.push_key(s.as_str()),
            _ => {}
        }
    }

    fn collect_expr<'e>(&mut self, expr: &'e BoogieExpr)
    where
        'e: 'a,
    {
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
    let mut state = PruneState::new(index);
    let mut plan_bound: Vec<&str> = Vec::new();
    for (_, sort) in &plan.dsa_vars {
        state.collect_sort(sort);
    }
    for (_, def_expr) in &plan.bool_defs {
        collect_plan_expr(&mut state, &mut plan_bound, def_expr);
    }
    collect_plan_expr(&mut state, &mut plan_bound, &plan.goal_formula);

    let mut included = BitSet::new(all_decls.len());
    while let Some(sym_id) = state.worklist.pop_front() {
        let Some(indices) = index.by_sym.get(sym_id as usize) else {
            continue;
        };
        for &idx in indices {
            if included.contains(idx) {
                continue;
            }
            if let Some(gate_id) = index.decl_gate[idx]
                && (!state.seen_keys.contains(gate_id as usize)
                    || !index.decl_uses[idx]
                        .iter()
                        .any(|&u| state.seen_keys.contains(u as usize)))
            {
                continue;
            }
            included.insert(idx);
            state.push_opt(index.decl_name[idx]);
            for &u in &index.decl_uses[idx] {
                state.push_id(u);
            }
            match &all_decls[idx] {
                BoogieDecl::Sort(_) => {}
                BoogieDecl::Const { sort, .. } => {
                    state.collect_sort(sort);
                }
                BoogieDecl::Function {
                    params, ret, body, ..
                } => {
                    for (_, s) in params {
                        state.collect_sort(s);
                    }
                    state.collect_sort(ret);
                    if let Some(b) = body {
                        state.collect_expr(b);
                    }
                }
                BoogieDecl::Axiom { expr, .. } | BoogieDecl::GatedAxiom { expr, .. } => {
                    state.collect_expr(expr);
                }
            }
        }
    }

    let mut decls = Vec::new();
    let mut indices = Vec::new();
    for (i, d) in all_decls.iter().enumerate() {
        if included.contains(i) {
            decls.push(d);
            indices.push(i);
        }
    }
    PrunedDecls { decls, indices }
}

fn collect_plan_expr<'p>(
    state: &mut PruneState<'_, '_>,
    bound: &mut Vec<&'p str>,
    expr: &'p BoogieExpr,
) {
    match expr {
        BoogieExpr::Var(name) => {
            if !bound.contains(&name.as_str()) {
                state.mark_symbol_tags(name.as_str());
            }
        }
        BoogieExpr::App(name, args) => {
            state.mark_symbol_tags(name.as_str());
            for a in args {
                collect_plan_expr(state, bound, a);
            }
        }
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e) => collect_plan_expr(state, bound, e),
        BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
            collect_plan_expr(state, bound, l);
            collect_plan_expr(state, bound, r);
        }
        BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
            collect_plan_expr(state, bound, c);
            collect_plan_expr(state, bound, t);
            collect_plan_expr(state, bound, e);
        }
        BoogieExpr::ConstArray(idx_sort, val_sort, val) => {
            state.collect_sort(idx_sort);
            state.collect_sort(val_sort);
            collect_plan_expr(state, bound, val);
        }
        BoogieExpr::Let(binds, body) => {
            for (_, v) in binds {
                collect_plan_expr(state, bound, v);
            }
            let prev = bound.len();
            for (n, _) in binds {
                bound.push(n.as_str());
            }
            collect_plan_expr(state, bound, body);
            bound.truncate(prev);
        }
        BoogieExpr::Quant {
            vars,
            triggers,
            body,
            ..
        } => {
            let prev = bound.len();
            for (n, s) in vars {
                state.collect_sort(s);
                bound.push(n.as_str());
            }
            for tg in triggers {
                for t in tg {
                    collect_plan_expr(state, bound, t);
                }
            }
            collect_plan_expr(state, bound, body);
            bound.truncate(prev);
        }
        BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::BvLit(_, _) => {}
    }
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
