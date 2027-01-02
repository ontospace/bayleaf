//! Cone-of-influence backward slicing over `VcPlan::bool_defs` for a single target flag.
//!
//! Because every `bool_def` is an equality definition `bname == expr`, keeping only
//! the transitively referenced subset produces a strictly weaker (yet sound) VC plan:
//! any verified refutation of the sliced plan is a valid refutation of the original plan.

use bayleaf_boogie::BoogieExpr;
use bayleaf_core::{FastHashMap as HashMap, FastHashSet as HashSet};
use bayleaf_vc::VcPlan;

/// Precomputed index and reusable scratch buffers for slicing multiple flags from one [`VcPlan`].
pub struct SliceIndex<'a> {
    plan: &'a VcPlan,
    def_index: HashMap<&'a str, usize>,
    dsa_index: HashMap<&'a str, usize>,
    seen_defs: Vec<u32>,
    seen_dsa: Vec<u32>,
    epoch: u32,
    stack: Vec<usize>,
    bound: Vec<&'a str>,
    keep_defs: Vec<usize>,
    keep_dsa: Vec<usize>,
    var_names: HashSet<&'a str>,
}

impl<'a> SliceIndex<'a> {
    /// Build a reusable slicing index over `plan.bool_defs` and `plan.dsa_vars`.
    #[must_use]
    pub fn build(plan: &'a VcPlan) -> Self {
        let def_index: HashMap<&'a str, usize> = plan
            .bool_defs
            .iter()
            .enumerate()
            .map(|(i, (name, _))| (name.as_str(), i))
            .collect();
        let dsa_index: HashMap<&'a str, usize> = plan
            .dsa_vars
            .iter()
            .enumerate()
            .map(|(i, (name, _))| (name.as_str(), i))
            .collect();
        Self {
            plan,
            def_index,
            dsa_index,
            seen_defs: vec![0; plan.bool_defs.len()],
            seen_dsa: vec![0; plan.dsa_vars.len()],
            epoch: 0,
            stack: Vec::new(),
            bound: Vec::new(),
            keep_defs: Vec::new(),
            keep_dsa: Vec::new(),
            var_names: HashSet::default(),
        }
    }

    fn next_epoch(&mut self) -> u32 {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.seen_defs.fill(0);
            self.seen_dsa.fill(0);
            self.epoch = 1;
        }
        self.epoch
    }

    /// Slice the indexed plan down to the `bool_defs` transitively reachable from `flag_name`,
    /// setting `goal_formula = BoogieExpr::Var(flag_name)`.
    #[must_use]
    pub fn slice_for_flag(&mut self, flag_name: &str) -> VcPlan {
        let epoch = self.next_epoch();
        self.stack.clear();
        self.bound.clear();
        self.keep_defs.clear();
        self.keep_dsa.clear();
        self.var_names.clear();

        if let Some(&root_idx) = self.def_index.get(flag_name) {
            self.seen_defs[root_idx] = epoch;
            self.stack.push(root_idx);
            self.keep_defs.push(root_idx);
        }

        while let Some(idx) = self.stack.pop() {
            let expr = &self.plan.bool_defs[idx].1;
            collect_free_refs(
                expr,
                &self.def_index,
                &mut self.seen_defs,
                epoch,
                &mut self.stack,
                &mut self.keep_defs,
                &mut self.bound,
            );
        }

        self.keep_defs.sort_unstable();
        let mut bool_defs: Vec<(String, BoogieExpr)> = Vec::with_capacity(self.keep_defs.len());
        for &idx in &self.keep_defs {
            let entry = &self.plan.bool_defs[idx];
            collect_var_names(&entry.1, &mut self.var_names, &mut self.bound);
            bool_defs.push(entry.clone());
        }

        // Collect only DSA vars referenced in the sliced bool_defs (keeps the slice compact).
        for &vname in &self.var_names {
            if let Some(&didx) = self.dsa_index.get(vname)
                && self.seen_dsa[didx] != epoch
            {
                self.seen_dsa[didx] = epoch;
                self.keep_dsa.push(didx);
            }
        }
        self.keep_dsa.sort_unstable();
        let dsa_vars = self
            .keep_dsa
            .iter()
            .map(|&idx| self.plan.dsa_vars[idx].clone())
            .collect();

        VcPlan {
            bool_defs,
            dsa_vars,
            assertions: Vec::new(),
            parts: None,
            goal_formula: BoogieExpr::Var(flag_name.to_owned()),
            wp_goal: None,
            arithmetic_solver: self.plan.arithmetic_solver,
            resource_limit: self.plan.resource_limit,
            time_limit: self.plan.time_limit,
            revealed: self.plan.revealed.clone(),
            track_ids: Vec::new(),
            visible_fn_dep_ids: Vec::new(),
        }
    }
}

/// Slice `plan` down to the `bool_defs` transitively reachable from `flag_name`,
/// setting `goal_formula = BoogieExpr::Var(flag_name)`.
#[must_use]
pub fn slice_plan_for_flag(plan: &VcPlan, flag_name: &str) -> VcPlan {
    SliceIndex::build(plan).slice_for_flag(flag_name)
}

fn mark_ref(
    name: &str,
    def_index: &HashMap<&str, usize>,
    seen: &mut [u32],
    epoch: u32,
    stack: &mut Vec<usize>,
    keep: &mut Vec<usize>,
) {
    if let Some(&idx) = def_index.get(name)
        && seen[idx] != epoch
    {
        seen[idx] = epoch;
        stack.push(idx);
        keep.push(idx);
    }
}

fn collect_free_refs<'a>(
    expr: &'a BoogieExpr,
    def_index: &HashMap<&str, usize>,
    seen: &mut [u32],
    epoch: u32,
    stack: &mut Vec<usize>,
    keep: &mut Vec<usize>,
    bound: &mut Vec<&'a str>,
) {
    match expr {
        BoogieExpr::Var(name) => {
            if !bound.contains(&name.as_str()) {
                mark_ref(name.as_str(), def_index, seen, epoch, stack, keep);
            }
        }
        BoogieExpr::App(name, args) => {
            if args.is_empty() && !bound.contains(&name.as_str()) {
                mark_ref(name.as_str(), def_index, seen, epoch, stack, keep);
            }
            for a in args {
                collect_free_refs(a, def_index, seen, epoch, stack, keep, bound);
            }
        }
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => {
            collect_free_refs(e, def_index, seen, epoch, stack, keep, bound);
        }
        BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
            collect_free_refs(l, def_index, seen, epoch, stack, keep, bound);
            collect_free_refs(r, def_index, seen, epoch, stack, keep, bound);
        }
        BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
            collect_free_refs(c, def_index, seen, epoch, stack, keep, bound);
            collect_free_refs(t, def_index, seen, epoch, stack, keep, bound);
            collect_free_refs(e, def_index, seen, epoch, stack, keep, bound);
        }
        BoogieExpr::Let(binds, body) => {
            for (_, v) in binds {
                collect_free_refs(v, def_index, seen, epoch, stack, keep, bound);
            }
            let prev = bound.len();
            for (n, _) in binds {
                bound.push(n.as_str());
            }
            collect_free_refs(body, def_index, seen, epoch, stack, keep, bound);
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
                    collect_free_refs(t, def_index, seen, epoch, stack, keep, bound);
                }
            }
            collect_free_refs(body, def_index, seen, epoch, stack, keep, bound);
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
