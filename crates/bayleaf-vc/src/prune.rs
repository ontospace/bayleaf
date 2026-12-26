use std::collections::{HashMap, VecDeque};
use std::sync::OnceLock;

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
    /// Symbols referenced by each declaration's sorts and body, in first-reference order.
    /// Filled on first use: the set does not depend on the VC, and lowering workers share it.
    decl_syms: Vec<OnceLock<Box<[u32]>>>,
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

        let mut record = |sym: &'a str, decl_idx: usize| -> u32 {
            let id = interner.intern(sym);
            let id_usize = id as usize;
            if id_usize >= by_sym.len() {
                by_sym.resize_with(id_usize + 1, Vec::new);
            }
            by_sym[id_usize].push(decl_idx);
            id
        };

        for (idx, decl) in all_decls.iter().enumerate() {
            let (name, gate, uses): (Option<&'a str>, Option<&'a str>, &'a [String]) = match decl {
                BoogieDecl::Sort(name) => (Some(name), None, &[]),
                BoogieDecl::Const { name, uses, .. } | BoogieDecl::Function { name, uses, .. } => {
                    (Some(name), None, uses)
                }
                BoogieDecl::Axiom { uses, .. } => (None, None, uses),
                BoogieDecl::GatedAxiom { gate, uses, .. } => (None, Some(gate), uses),
            };
            decl_name.push(name.map(|sym| record(sym, idx)));
            decl_gate.push(gate.map(|sym| record(sym, idx)));
            decl_uses.push(uses.iter().map(|u| record(u, idx)).collect());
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
            decl_syms: all_decls.iter().map(|_| OnceLock::new()).collect(),
            well_known,
        }
    }

    fn decl_syms(&self, idx: usize, decl: &BoogieDecl) -> &[u32] {
        self.decl_syms[idx].get_or_init(|| {
            // A fresh state, so that the result is independent of any VC.
            let mut state = PruneState::new(self);
            state.walk_decl(decl);
            state.worklist.into_iter().collect()
        })
    }
}

struct PruneState<'a, 'b> {
    index: &'b TriggerIndex<'a>,
    seen_keys: BitSet,
    worklist: VecDeque<u32>,
}

impl<'a, 'b> PruneState<'a, 'b> {
    fn new(index: &'b TriggerIndex<'a>) -> Self {
        Self {
            index,
            seen_keys: BitSet::new(index.interner.count),
            worklist: VecDeque::new(),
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

    /// Mark every symbol and sort referenced by `expr`, skipping variables in `bound`.
    fn collect_expr<'e>(&mut self, expr: &'e BoogieExpr, bound: &mut Vec<&'e str>) {
        match expr {
            BoogieExpr::Var(name) => {
                if !bound.contains(&name.as_str()) {
                    self.mark_symbol_tags(name.as_str());
                }
            }
            BoogieExpr::App(name, args) => {
                self.mark_symbol_tags(name.as_str());
                for a in args {
                    self.collect_expr(a, bound);
                }
            }
            BoogieExpr::Unary(_, e)
            | BoogieExpr::BvZeroExtend(_, e)
            | BoogieExpr::BvExtract(_, _, e)
            | BoogieExpr::BvToInt(e)
            | BoogieExpr::IntToBv(_, e) => self.collect_expr(e, bound),
            BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
                self.collect_expr(l, bound);
                self.collect_expr(r, bound);
            }
            BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
                self.collect_expr(c, bound);
                self.collect_expr(t, bound);
                self.collect_expr(e, bound);
            }
            BoogieExpr::ConstArray(idx_sort, val_sort, val) => {
                self.collect_sort(idx_sort);
                self.collect_sort(val_sort);
                self.collect_expr(val, bound);
            }
            BoogieExpr::Let(binds, body) => {
                for (_, v) in binds {
                    self.collect_expr(v, bound);
                }
                let prev = bound.len();
                for (n, _) in binds {
                    bound.push(n.as_str());
                }
                self.collect_expr(body, bound);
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
                    self.collect_sort(s);
                    bound.push(n.as_str());
                }
                for tg in triggers {
                    for t in tg {
                        self.collect_expr(t, bound);
                    }
                }
                self.collect_expr(body, bound);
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

    /// Mark every symbol referenced by the sorts and body of `decl`.
    fn walk_decl(&mut self, decl: &BoogieDecl) {
        let mut bound = Vec::new();
        match decl {
            BoogieDecl::Sort(_) => {}
            BoogieDecl::Const { sort, .. } => self.collect_sort(sort),
            BoogieDecl::Function {
                params, ret, body, ..
            } => {
                for (_, s) in params {
                    self.collect_sort(s);
                }
                self.collect_sort(ret);
                if let Some(b) = body {
                    self.collect_expr(b, &mut bound);
                }
            }
            BoogieDecl::Axiom { expr, .. } | BoogieDecl::GatedAxiom { expr, .. } => {
                self.collect_expr(expr, &mut bound);
            }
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
    let mut bound: Vec<&str> = Vec::new();
    for (_, sort) in &plan.dsa_vars {
        state.collect_sort(sort);
    }
    for (_, def_expr) in &plan.bool_defs {
        state.collect_expr(def_expr, &mut bound);
    }
    state.collect_expr(&plan.goal_formula, &mut bound);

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
            for &id in index.decl_syms(idx, &all_decls[idx]) {
                state.push_id(id);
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
            parts: None,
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

    /// Pruning as it was before the per-declaration cache: walk each declaration when reached.
    fn prune_uncached(all_decls: &[BoogieDecl], plan: &VcPlan) -> Vec<usize> {
        let index = TriggerIndex::build(all_decls);
        let mut state = PruneState::new(&index);
        let mut bound = Vec::new();
        for (_, sort) in &plan.dsa_vars {
            state.collect_sort(sort);
        }
        for (_, def) in &plan.bool_defs {
            state.collect_expr(def, &mut bound);
        }
        state.collect_expr(&plan.goal_formula, &mut bound);

        let mut included = BitSet::new(all_decls.len());
        while let Some(sym) = state.worklist.pop_front() {
            for &idx in &index.by_sym[sym as usize] {
                let gated_out = index.decl_gate[idx].is_some_and(|gate| {
                    !state.seen_keys.contains(gate as usize)
                        || !index.decl_uses[idx]
                            .iter()
                            .any(|&u| state.seen_keys.contains(u as usize))
                });
                if included.contains(idx) || gated_out {
                    continue;
                }
                included.insert(idx);
                state.push_opt(index.decl_name[idx]);
                for &u in &index.decl_uses[idx] {
                    state.push_id(u);
                }
                state.walk_decl(&all_decls[idx]);
            }
        }
        (0..all_decls.len())
            .filter(|&i| included.contains(i))
            .collect()
    }

    #[test]
    fn cached_pruning_matches_uncached_walk_across_procedures() {
        let mut decls = bayleaf_boogie::build_core_theory(true);
        // The bound variable shadows a declared symbol, which must not be marked.
        decls.push(BoogieDecl::Function {
            name: "shadowed".to_owned(),
            params: Vec::new(),
            ret: BoogieSort::Int,
            body: None,
            uses: Vec::new(),
        });
        decls.push(BoogieDecl::Function {
            name: "binder_user".to_owned(),
            params: vec![("x".to_owned(), BoogieSort::Int)],
            ret: BoogieSort::Int,
            body: Some(BoogieExpr::Let(
                vec![("shadowed".to_owned(), BoogieExpr::int(1))],
                Box::new(BoogieExpr::var("shadowed")),
            )),
            uses: Vec::new(),
        });

        let mut plans: Vec<VcPlan> = [
            "binder_user",
            "Seq#Length",
            "Set#Union",
            "MultiSet#Card",
            "Map#Domain",
            "$IsGoodHeap",
            "DtRank",
            "shadowed",
        ]
        .iter()
        .map(|sym| plan_referencing(sym))
        .collect();
        for sort in [BoogieSort::Seq, BoogieSort::Heap, BoogieSort::Char] {
            let mut plan = plan_referencing("LitInt");
            plan.dsa_vars.push(("v".to_owned(), sort));
            plans.push(plan);
        }

        // One shared index, so later plans and the second pass read a warm cache.
        let index = TriggerIndex::build(&decls);
        for plan in plans.iter().chain(plans.iter().rev()) {
            let pruned = prune_decls_with_index(&decls, &index, plan);
            assert_eq!(pruned.indices, prune_uncached(&decls, plan));
        }
        let binder_only = prune_decls_with_index(&decls, &index, &plans[0]);
        assert!(!binder_only.indices.contains(&(decls.len() - 2)));
    }
}
