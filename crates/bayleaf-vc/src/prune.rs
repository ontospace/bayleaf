use std::collections::{HashMap, HashSet, VecDeque};

use bayleaf_boogie::{BoogieDecl, BoogieExpr, BoogieSort};

use crate::wp::VcPlan;

#[derive(Debug)]
pub struct PrunedDecls<'a> {
    pub decls: Vec<&'a BoogieDecl>,
}

struct PruneState<'a> {
    seen_keys: HashSet<String>,
    worklist: VecDeque<String>,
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

    fn push_key(&mut self, key: String) {
        if self.seen_keys.insert(key.clone()) {
            self.worklist.push_back(key);
        }
    }

    fn push_tag(&mut self, tag: &str) {
        if !self.seen_keys.contains(tag) {
            self.push_key(tag.to_owned());
        }
    }

    fn mark_symbol_tags(&mut self, sym: &str) {
        if !self.seen_keys.contains(sym) {
            self.push_key(sym.to_owned());
        }
        if sym == "Seq#FromArray" {
            self.push_tag("Seq");
            self.push_tag("Heap");
        } else if sym.starts_with("Seq#") {
            self.push_tag("Seq");
        } else if sym.starts_with("Set#") {
            self.push_tag("Set");
        } else if sym.starts_with("MultiSet#") {
            self.push_tag("MultiSet");
        } else if sym.starts_with("Map#")
            || sym == "$IsMap"
            || sym == "Box_Map"
            || sym == "Unbox_Map"
        {
            self.push_tag("Map");
        } else if sym.starts_with("char#") {
            self.push_tag("char");
        } else if sym.starts_with("ORD#") {
            self.push_tag("ORD");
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
            self.push_tag("Heap");
        } else if sym == "$LZ" || sym == "$LS" || sym == "AsFuelBottom" {
            self.push_tag("LayerType");
        } else if sym == "$Alloc#SetRef" {
            self.push_tag("Heap");
            self.push_tag("Set");
        } else if sym == "$Alloc#SeqRef" {
            self.push_tag("Heap");
            self.push_tag("Seq");
        } else if let Some(dt_name) = sym.strip_prefix("$Alloc#") {
            self.push_tag(dt_name);
            self.push_tag("Heap");
        } else if let Some(dt_name) = sym.strip_prefix("is#") {
            self.push_tag(dt_name);
        }
    }

    fn collect_sort(&mut self, sort: &'a BoogieSort) {
        match sort {
            BoogieSort::Seq => self.push_tag("Seq"),
            BoogieSort::Set => self.push_tag("Set"),
            BoogieSort::MultiSet => self.push_tag("MultiSet"),
            BoogieSort::Map => self.push_tag("Map"),
            BoogieSort::LayerType => self.push_tag("LayerType"),
            BoogieSort::Char => self.push_tag("char"),
            BoogieSort::Heap | BoogieSort::Field | BoogieSort::Ref => self.push_tag("Heap"),
            BoogieSort::Named(s) if !self.seen_keys.contains(s) => {
                self.push_key(s.clone());
            }
            _ => {}
        }
    }

    fn collect_expr(&mut self, expr: &'a BoogieExpr) {
        match expr {
            BoogieExpr::Var(name) => {
                if !self.bound.iter().any(|&b| b == name) {
                    self.mark_symbol_tags(name);
                }
            }
            BoogieExpr::App(name, args) => {
                self.mark_symbol_tags(name);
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
pub fn prune_decls<'a>(all_decls: &'a [BoogieDecl], plan: &VcPlan) -> PrunedDecls<'a> {
    let mut trigger_index: HashMap<&'a str, Vec<usize>> = HashMap::new();
    for (idx, decl) in all_decls.iter().enumerate() {
        match decl {
            BoogieDecl::Sort(name) => {
                trigger_index.entry(name.as_str()).or_default().push(idx);
            }
            BoogieDecl::Const { name, uses, .. } | BoogieDecl::Function { name, uses, .. } => {
                trigger_index.entry(name.as_str()).or_default().push(idx);
                for u in uses {
                    trigger_index.entry(u.as_str()).or_default().push(idx);
                }
            }
            BoogieDecl::Axiom { uses, .. } => {
                for u in uses {
                    trigger_index.entry(u.as_str()).or_default().push(idx);
                }
            }
        }
    }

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
        let Some(indices) = trigger_index.get(key.as_str()) else {
            continue;
        };
        for &idx in indices {
            if included[idx] {
                continue;
            }
            included[idx] = true;
            match &all_decls[idx] {
                BoogieDecl::Sort(name) => {
                    if !state.seen_keys.contains(name) {
                        state.push_key(name.clone());
                    }
                }
                BoogieDecl::Const {
                    name, sort, uses, ..
                } => {
                    if !state.seen_keys.contains(name) {
                        state.push_key(name.clone());
                    }
                    for u in uses {
                        state.push_tag(u);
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
                    if !state.seen_keys.contains(name) {
                        state.push_key(name.clone());
                    }
                    for u in uses {
                        state.push_tag(u);
                    }
                    for (_, s) in params {
                        state.collect_sort(s);
                    }
                    state.collect_sort(ret);
                    if let Some(b) = body {
                        state.collect_expr(b);
                    }
                }
                BoogieDecl::Axiom { expr, uses } => {
                    for u in uses {
                        state.push_tag(u);
                    }
                    state.collect_expr(expr);
                }
            }
        }
    }

    let decls = all_decls
        .iter()
        .enumerate()
        .filter_map(|(i, d)| included[i].then_some(d))
        .collect();
    PrunedDecls { decls }
}
