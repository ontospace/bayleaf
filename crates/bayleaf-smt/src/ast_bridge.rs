//! Direct translation from Bayleaf Boogie IR (`BoogieDecl` / `BoogieExpr` / `VcPlan`)
//! into native Z3 AST nodes, bypassing SMT-LIB2 string serialization and Z3's parser.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::str::FromStr;

use bayleaf_boogie::{BBinOp, BUnOp, BoogieDecl, BoogieExpr, BoogieSort};
use bayleaf_vc::{PrunedDecls, VcPlan};
use z3::ast::{Array, Ast as _, BV, Bool, Dynamic, Int, Real, quantifier_const};
use z3::{FuncDecl, Pattern, Solver, Sort, Symbol};

/// Sentinel returned when a declaration or expression requires SMT-LIB2 fallback.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AstBridgeFallback;

type BridgeResult<T> = Result<T, AstBridgeFallback>;

const MAX_DEFINE_FUN_DEPTH: usize = 32;

const fn canonical_core_sort_name(name: &str) -> Option<&'static str> {
    match name.as_bytes() {
        b"Box" | b"DafnyBox" => Some("DafnyBox"),
        b"Ty" | b"DafnyTy" => Some("DafnyTy"),
        b"LayerType" | b"DafnyLayer" => Some("DafnyLayer"),
        b"char" | b"DafnyChar" => Some("DafnyChar"),
        b"Seq" | b"DafnySeq" => Some("DafnySeq"),
        b"Map" | b"DafnyMap" => Some("DafnyMap"),
        b"IMap" | b"DafnyIMap" => Some("DafnyIMap"),
        b"DatatypeType" | b"DafnyDt" => Some("DafnyDt"),
        b"HandleType" | b"DafnyHandle" => Some("DafnyHandle"),
        b"ref" | b"DafnyRef" => Some("DafnyRef"),
        b"Field" | b"DafnyField" => Some("DafnyField"),
        _ => None,
    }
}

/// Escape a Boogie symbol name identically to `bayleaf_vc::smt2::write_smt_sym`
/// so Z3 receives the same internal symbol strings on both the native AST and
/// SMT-LIB2 paths (avoiding Z3 hash-table / E-matching order divergence).
fn smt_symbol_name(raw: &str) -> String {
    if !raw.bytes().any(|b| matches!(b, b'$' | b'|' | b'\\')) {
        return raw.to_owned();
    }
    let mut out = String::with_capacity(raw.len() + 4);
    for ch in raw.chars() {
        match ch {
            '$' => out.push_str("$$"),
            '|' => out.push_str("$7c"),
            '\\' => out.push_str("$5c"),
            _ => out.push(ch),
        }
    }
    out
}

fn core_sort(env: &AstEnv<'_>, name: &'static str) -> Sort {
    env.sorts
        .get(name)
        .cloned()
        .unwrap_or_else(|| Sort::uninterpreted(Symbol::String(name.to_owned())))
}

#[allow(clippy::struct_field_names)]
struct CoreSorts {
    d_box: Sort,
    d_layer: Sort,
    d_char: Sort,
    d_seq: Sort,
    d_map: Sort,
    d_dt: Sort,
    d_handle: Sort,
    d_ref: Sort,
    d_field: Sort,
    d_set: Sort,
    d_multiset: Sort,
    d_heap: Sort,
    d_box_box: Sort,
}

impl CoreSorts {
    fn new() -> Self {
        let mk = |n: &str| Sort::uninterpreted(Symbol::String(n.to_owned()));
        let d_box = mk("DafnyBox");
        let d_ref = mk("DafnyRef");
        let d_field = mk("DafnyField");
        let d_set = Sort::array(&d_box, &Sort::bool());
        let d_multiset = Sort::array(&d_box, &Sort::int());
        let ref_inner = Sort::array(&d_field, &d_box);
        let d_heap = Sort::array(&d_ref, &ref_inner);
        let d_box_box = Sort::array(&d_box, &d_box);
        Self {
            d_box,
            d_layer: mk("DafnyLayer"),
            d_char: mk("DafnyChar"),
            d_seq: mk("DafnySeq"),
            d_map: mk("DafnyMap"),
            d_dt: mk("DafnyDt"),
            d_handle: mk("DafnyHandle"),
            d_ref,
            d_field,
            d_set,
            d_multiset,
            d_heap,
            d_box_box,
        }
    }
}

struct DefineFun<'a> {
    params: &'a [(String, BoogieSort)],
    body: &'a BoogieExpr,
}

/// Reusable AST symbol environment bound to the current thread-local Z3 `Context`.
pub struct AstEnv<'a> {
    core: CoreSorts,
    sorts: HashMap<String, Sort>,
    consts: HashMap<String, Dynamic>,
    unique_consts: BTreeMap<String, Vec<Dynamic>>,
    funcs: HashMap<String, FuncDecl>,
    func_domains: HashMap<String, Vec<Sort>>,
    define_funs: HashMap<String, DefineFun<'a>>,
    shared_set: HashSet<usize>,
    /// Tracks delta entries inserted during the current frame for rollback on `pop`.
    undo_sorts: Vec<String>,
    undo_consts: Vec<String>,
    undo_unique: Vec<(String, usize)>,
    undo_funcs: Vec<String>,
    undo_define_funs: Vec<String>,
}

impl<'a> AstEnv<'a> {
    /// Build a base environment from core sorts and optional `shared_indices`,
    /// asserting all shared axioms into `solver` at assertion depth 0.
    ///
    /// # Errors
    /// Returns [`AstBridgeFallback`] if any shared declaration cannot be translated natively.
    pub fn build_shared(
        all_decls: &'a [BoogieDecl],
        shared_indices: &[usize],
        solver: &Solver,
    ) -> BridgeResult<Self> {
        let core = CoreSorts::new();
        let mut sorts = HashMap::new();
        for n in [
            "DafnyBox",
            "DafnyTy",
            "DafnyLayer",
            "DafnyChar",
            "DafnySeq",
            "DafnyMap",
            "DafnyIMap",
            "DafnyDt",
            "DafnyHandle",
            "DafnyRef",
            "DafnyField",
        ] {
            let s = match n {
                "DafnyBox" => core.d_box.clone(),
                "DafnyLayer" => core.d_layer.clone(),
                "DafnyChar" => core.d_char.clone(),
                "DafnySeq" => core.d_seq.clone(),
                "DafnyMap" => core.d_map.clone(),
                "DafnyDt" => core.d_dt.clone(),
                "DafnyHandle" => core.d_handle.clone(),
                "DafnyRef" => core.d_ref.clone(),
                "DafnyField" => core.d_field.clone(),
                _ => Sort::uninterpreted(Symbol::String(n.to_owned())),
            };
            sorts.insert(n.to_owned(), s);
        }
        let mut env = Self {
            core,
            sorts,
            consts: HashMap::new(),
            unique_consts: BTreeMap::new(),
            funcs: HashMap::new(),
            func_domains: HashMap::new(),
            define_funs: HashMap::new(),
            shared_set: shared_indices.iter().copied().collect(),
            undo_sorts: Vec::new(),
            undo_consts: Vec::new(),
            undo_unique: Vec::new(),
            undo_funcs: Vec::new(),
            undo_define_funs: Vec::new(),
        };
        env.load_decls(all_decls, shared_indices, solver, false)?;
        env.clear_undo();
        Ok(env)
    }

    /// Build a standalone environment for a single VC and assert its axioms + tail.
    ///
    /// # Errors
    /// Returns [`AstBridgeFallback`] if any declaration or expression requires SMT-LIB2 fallback.
    pub fn load_standalone_vc(
        all_decls: &'a [BoogieDecl],
        plan: &VcPlan,
        pruned: &PrunedDecls<'a>,
        solver: &Solver,
    ) -> BridgeResult<Self> {
        let env = Self::load_vc_base(all_decls, plan, pruned, solver)?;
        env.assert_vc_goal(plan, solver)?;
        Ok(env)
    }

    /// Build a standalone environment for a single VC and assert all declarations, axioms,
    /// `dsa_vars`, and `bool_defs` WITHOUT asserting `plan.goal_formula`.
    ///
    /// Used by split-flag evaluation so `push`/`assert(flag_or)`/`pop` reuses the base solver.
    ///
    /// # Errors
    /// Returns [`AstBridgeFallback`] if any declaration or expression requires SMT-LIB2 fallback.
    pub fn load_vc_base(
        all_decls: &'a [BoogieDecl],
        plan: &VcPlan,
        pruned: &PrunedDecls<'a>,
        solver: &Solver,
    ) -> BridgeResult<Self> {
        let mut env = Self::build_shared(all_decls, &[], solver)?;
        env.load_decls(all_decls, &pruned.indices, solver, false)?;
        env.assert_vc_plan_defs(plan, solver)?;
        Ok(env)
    }

    /// Assert `plan.goal_formula` on a solver loaded via [`Self::load_vc_base`].
    ///
    /// # Errors
    /// Returns [`AstBridgeFallback`] if `plan.goal_formula` cannot be translated natively.
    pub fn assert_vc_goal(&self, plan: &VcPlan, solver: &Solver) -> BridgeResult<()> {
        let mut locals: HashMap<&str, Dynamic> =
            HashMap::with_capacity(plan.dsa_vars.len() + plan.bool_defs.len());
        for (vname, vsort) in &plan.dsa_vars {
            let sort = self.translate_sort(vsort)?;
            let val = Dynamic::new_const(Symbol::String(smt_symbol_name(vname)), &sort);
            locals.insert(vname.as_str(), val);
        }
        let bool_sort = Sort::bool();
        for (bname, _) in &plan.bool_defs {
            let val = Dynamic::new_const(Symbol::String(smt_symbol_name(bname)), &bool_sort);
            locals.insert(bname.as_str(), val);
        }
        let goal_bool = self
            .translate_expr(&plan.goal_formula, &locals, &HashMap::new(), 0)?
            .as_bool()
            .ok_or(AstBridgeFallback)?;
        solver.assert(goal_bool);
        Ok(())
    }

    fn clear_undo(&mut self) {
        self.undo_sorts.clear();
        self.undo_consts.clear();
        self.undo_unique.clear();
        self.undo_funcs.clear();
        self.undo_define_funs.clear();
    }

    fn rollback_undo(&mut self) {
        for k in self.undo_sorts.drain(..) {
            self.sorts.remove(&k);
        }
        for k in self.undo_consts.drain(..) {
            self.consts.remove(&k);
        }
        for (k, prev_len) in self.undo_unique.drain(..).rev() {
            if let Some(v) = self.unique_consts.get_mut(&k) {
                v.truncate(prev_len);
                if v.is_empty() {
                    self.unique_consts.remove(&k);
                }
            }
        }
        for k in self.undo_funcs.drain(..) {
            self.funcs.remove(&k);
            self.func_domains.remove(&k);
        }
        for k in self.undo_define_funs.drain(..) {
            self.define_funs.remove(&k);
        }
    }

    /// Assert a single delta VC on top of a pre-loaded shared solver frame (caller manages `push`/`pop`).
    ///
    /// # Errors
    /// Returns [`AstBridgeFallback`] if any delta declaration or expression cannot be translated.
    pub fn assert_delta_vc(
        &mut self,
        all_decls: &'a [BoogieDecl],
        plan: &VcPlan,
        pruned: &PrunedDecls<'a>,
        solver: &Solver,
    ) -> BridgeResult<()> {
        let delta: Vec<usize> = pruned
            .indices
            .iter()
            .copied()
            .filter(|id| !self.shared_set.contains(id))
            .collect();
        self.clear_undo();
        let res = (|| {
            self.load_decls(all_decls, &delta, solver, true)?;
            self.assert_vc_plan(plan, solver)?;
            Ok(())
        })();
        if res.is_err() {
            self.rollback_undo();
        }
        res
    }

    /// Restore environment maps after `solver.pop(1)` for a delta frame.
    pub fn end_delta_frame(&mut self) {
        self.rollback_undo();
    }

    /// Assert a disjunctive batch of VCs on top of the current solver frame.
    ///
    /// Sound for `UNSAT`: non-shared user axioms are guarded by selector booleans
    /// `bayleaf_batch_k`, matching `emit_batched_smt2_delta`.
    ///
    /// # Errors
    /// Returns [`AstBridgeFallback`] if any delta declaration or expression cannot be translated.
    #[allow(clippy::too_many_lines)]
    pub fn assert_delta_batch(
        &mut self,
        all_decls: &'a [BoogieDecl],
        items: &[(&VcPlan, &PrunedDecls<'a>)],
        core_decl_count: usize,
        solver: &Solver,
    ) -> BridgeResult<()> {
        if items.is_empty() {
            return Err(AstBridgeFallback);
        }
        self.clear_undo();
        let res = self.assert_delta_batch_inner(all_decls, items, core_decl_count, solver);
        if res.is_err() {
            self.rollback_undo();
        }
        res
    }

    #[allow(clippy::too_many_lines)]
    fn assert_delta_batch_inner(
        &mut self,
        all_decls: &'a [BoogieDecl],
        items: &[(&VcPlan, &PrunedDecls<'a>)],
        core_decl_count: usize,
        solver: &Solver,
    ) -> BridgeResult<()> {
        let mut decl_members: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for (k, (_, pruned)) in items.iter().enumerate() {
            for &idx in &pruned.indices {
                if !self.shared_set.contains(&idx) {
                    decl_members.entry(idx).or_default().push(k);
                }
            }
        }
        let delta_indices: Vec<usize> = decl_members.keys().copied().collect();

        let selectors: Vec<Bool> = if items.len() > 1 {
            let batch_flags: Vec<Bool> = (0..items.len())
                .map(|k| Bool::new_const(Symbol::String(format!("bayleaf_batch_{k}"))))
                .collect();
            let refs: Vec<&Bool> = batch_flags.iter().collect();
            solver.assert(Bool::or(&refs));
            for i in 0..batch_flags.len() {
                for j in (i + 1)..batch_flags.len() {
                    solver.assert(Bool::and(&[&batch_flags[i], &batch_flags[j]]).not());
                }
            }
            batch_flags
        } else {
            Vec::new()
        };

        self.register_decls_no_axioms(all_decls, &delta_indices, solver, true)?;

        // Assert axioms, guarding non-shared user axioms by batch selector booleans.
        for &idx in &delta_indices {
            let (BoogieDecl::Axiom { expr, .. } | BoogieDecl::GatedAxiom { expr, .. }) =
                &all_decls[idx]
            else {
                continue;
            };
            let ax_bool = self
                .translate_expr(expr, &HashMap::new(), &HashMap::new(), 0)?
                .as_bool()
                .ok_or(AstBridgeFallback)?;
            let members = decl_members.get(&idx).map_or(&[][..], Vec::as_slice);
            if items.len() == 1 || idx < core_decl_count || members.len() == items.len() {
                solver.assert(ax_bool);
            } else if members.len() == 1 {
                solver.assert(selectors[members[0]].implies(&ax_bool));
            } else {
                let refs: Vec<&Bool> = members.iter().map(|&k| &selectors[k]).collect();
                let guard = Bool::or(&refs);
                solver.assert(guard.implies(&ax_bool));
            }
        }

        // Assert per-member DSA vars, bool defs, and goal.
        for (k, (plan, _)) in items.iter().enumerate() {
            let prefix = format!("b{k}_");
            let mut locals: HashMap<&str, Dynamic> =
                HashMap::with_capacity(plan.dsa_vars.len() + plan.bool_defs.len());
            for (vname, vsort) in &plan.dsa_vars {
                let sort = self.translate_sort(vsort)?;
                let cname = format!("{prefix}{vname}");
                let val = Dynamic::new_const(Symbol::String(smt_symbol_name(&cname)), &sort);
                locals.insert(vname.as_str(), val);
            }
            let bool_sort = Sort::bool();
            for (bname, _) in &plan.bool_defs {
                let cname = format!("{prefix}{bname}");
                let val = Dynamic::new_const(Symbol::String(smt_symbol_name(&cname)), &bool_sort);
                locals.insert(bname.as_str(), val);
            }
            let empty_scope = HashMap::new();
            for (bname, bdef) in &plan.bool_defs {
                let lhs = locals.get(bname.as_str()).ok_or(AstBridgeFallback)?;
                let rhs = self.translate_expr(bdef, &locals, &empty_scope, 0)?;
                solver.assert(lhs.eq(&rhs));
            }
            let goal_bool = self
                .translate_expr(&plan.goal_formula, &locals, &empty_scope, 0)?
                .as_bool()
                .ok_or(AstBridgeFallback)?;
            if items.len() == 1 {
                solver.assert(goal_bool);
            } else {
                solver.assert(selectors[k].implies(&goal_bool));
            }
        }
        Ok(())
    }

    fn load_decls(
        &mut self,
        all_decls: &'a [BoogieDecl],
        indices: &[usize],
        solver: &Solver,
        track_undo: bool,
    ) -> BridgeResult<()> {
        self.register_decls_no_axioms(all_decls, indices, solver, track_undo)?;
        let empty_locals = HashMap::new();
        let empty_scope = HashMap::new();
        for &idx in indices {
            if let BoogieDecl::Axiom { expr, .. } | BoogieDecl::GatedAxiom { expr, .. } =
                &all_decls[idx]
            {
                let ax_bool = self
                    .translate_expr(expr, &empty_locals, &empty_scope, 0)?
                    .as_bool()
                    .ok_or(AstBridgeFallback)?;
                solver.assert(ax_bool);
            }
        }
        Ok(())
    }

    fn register_decls_no_axioms(
        &mut self,
        all_decls: &'a [BoogieDecl],
        indices: &[usize],
        solver: &Solver,
        track_undo: bool,
    ) -> BridgeResult<()> {
        // 1. Sorts
        for &idx in indices {
            if let BoogieDecl::Sort(name) = &all_decls[idx] {
                if canonical_core_sort_name(name).is_some() {
                    continue;
                }
                if !self.sorts.contains_key(name) {
                    let s = Sort::uninterpreted(Symbol::String(smt_symbol_name(name)));
                    self.sorts.insert(name.clone(), s);
                    if track_undo {
                        self.undo_sorts.push(name.clone());
                    }
                }
            }
        }

        // 2. Constants + distinct groups (including shared unique consts of touched sorts).
        let mut touched_unique_sorts: BTreeSet<String> = BTreeSet::new();
        for &idx in indices {
            if let BoogieDecl::Const {
                name, sort, unique, ..
            } = &all_decls[idx]
            {
                if self.consts.contains_key(name) {
                    continue;
                }
                let z3_sort = self.translate_sort(sort)?;
                let c = Dynamic::new_const(Symbol::String(smt_symbol_name(name)), &z3_sort);
                self.consts.insert(name.clone(), c.clone());
                if track_undo {
                    self.undo_consts.push(name.clone());
                }
                if *unique {
                    let skey = sort_key(sort);
                    let entry = self.unique_consts.entry(skey.clone()).or_default();
                    if track_undo {
                        self.undo_unique.push((skey.clone(), entry.len()));
                    }
                    entry.push(c);
                    touched_unique_sorts.insert(skey);
                }
            }
        }
        for skey in touched_unique_sorts {
            if let Some(group) = self.unique_consts.get(&skey)
                && group.len() >= 2
            {
                let refs: Vec<&Dynamic> = group.iter().collect();
                solver.assert(Dynamic::distinct(&refs));
            }
        }

        // 3. Uninterpreted functions
        for &idx in indices {
            if let BoogieDecl::Function {
                name,
                params,
                ret,
                body: None,
                ..
            } = &all_decls[idx]
            {
                if matches!(name.as_str(), "Real#FromInt" | "Real#Floor")
                    || self.funcs.contains_key(name)
                {
                    continue;
                }
                let mut domain = Vec::with_capacity(params.len());
                for (_, ps) in params {
                    domain.push(self.translate_sort(ps)?);
                }
                let domain_refs: Vec<&Sort> = domain.iter().collect();
                let ret_sort = self.translate_sort(ret)?;
                let fd = FuncDecl::new(
                    Symbol::String(smt_symbol_name(name)),
                    &domain_refs,
                    &ret_sort,
                );
                self.funcs.insert(name.clone(), fd);
                self.func_domains.insert(name.clone(), domain);
                if track_undo {
                    self.undo_funcs.push(name.clone());
                }
            }
        }

        // 4. Defined functions (expanded via lexical substitution at call sites).
        for &idx in indices {
            if let BoogieDecl::Function {
                name,
                params,
                body: Some(body),
                ..
            } = &all_decls[idx]
                && !self.define_funs.contains_key(name)
            {
                self.define_funs
                    .insert(name.clone(), DefineFun { params, body });
                if track_undo {
                    self.undo_define_funs.push(name.clone());
                }
            }
        }
        Ok(())
    }

    fn assert_vc_plan_defs(&self, plan: &VcPlan, solver: &Solver) -> BridgeResult<()> {
        let mut locals: HashMap<&str, Dynamic> =
            HashMap::with_capacity(plan.dsa_vars.len() + plan.bool_defs.len());
        for (vname, vsort) in &plan.dsa_vars {
            let sort = self.translate_sort(vsort)?;
            let val = Dynamic::new_const(Symbol::String(smt_symbol_name(vname)), &sort);
            locals.insert(vname.as_str(), val);
        }
        let bool_sort = Sort::bool();
        for (bname, _) in &plan.bool_defs {
            let val = Dynamic::new_const(Symbol::String(smt_symbol_name(bname)), &bool_sort);
            locals.insert(bname.as_str(), val);
        }
        let empty_scope = HashMap::new();
        for (bname, bdef) in &plan.bool_defs {
            let lhs = locals.get(bname.as_str()).ok_or(AstBridgeFallback)?;
            let rhs = self.translate_expr(bdef, &locals, &empty_scope, 0)?;
            solver.assert(lhs.eq(&rhs));
        }
        Ok(())
    }

    fn assert_vc_plan(&self, plan: &VcPlan, solver: &Solver) -> BridgeResult<()> {
        let mut locals: HashMap<&str, Dynamic> =
            HashMap::with_capacity(plan.dsa_vars.len() + plan.bool_defs.len());
        for (vname, vsort) in &plan.dsa_vars {
            let sort = self.translate_sort(vsort)?;
            let val = Dynamic::new_const(Symbol::String(smt_symbol_name(vname)), &sort);
            locals.insert(vname.as_str(), val);
        }
        let bool_sort = Sort::bool();
        for (bname, _) in &plan.bool_defs {
            let val = Dynamic::new_const(Symbol::String(smt_symbol_name(bname)), &bool_sort);
            locals.insert(bname.as_str(), val);
        }
        let empty_scope = HashMap::new();
        for (bname, bdef) in &plan.bool_defs {
            let lhs = locals.get(bname.as_str()).ok_or(AstBridgeFallback)?;
            let rhs = self.translate_expr(bdef, &locals, &empty_scope, 0)?;
            solver.assert(lhs.eq(&rhs));
        }
        let goal_bool = self
            .translate_expr(&plan.goal_formula, &locals, &empty_scope, 0)?
            .as_bool()
            .ok_or(AstBridgeFallback)?;
        solver.assert(goal_bool);
        Ok(())
    }

    fn translate_sort(&self, sort: &BoogieSort) -> BridgeResult<Sort> {
        Ok(match sort {
            BoogieSort::Bool => Sort::bool(),
            BoogieSort::Int => Sort::int(),
            BoogieSort::Real => Sort::real(),
            BoogieSort::BitVec(w) => Sort::bitvector(*w),
            BoogieSort::Box => self.core.d_box.clone(),
            BoogieSort::LayerType => self.core.d_layer.clone(),
            BoogieSort::Char => self.core.d_char.clone(),
            BoogieSort::Seq => self.core.d_seq.clone(),
            BoogieSort::Set => self.core.d_set.clone(),
            BoogieSort::MultiSet => self.core.d_multiset.clone(),
            BoogieSort::Map => self.core.d_map.clone(),
            BoogieSort::Datatype => self.core.d_dt.clone(),
            BoogieSort::Handle => self.core.d_handle.clone(),
            BoogieSort::Ref => self.core.d_ref.clone(),
            BoogieSort::Field => self.core.d_field.clone(),
            BoogieSort::Heap => self.core.d_heap.clone(),
            BoogieSort::Named(s) => {
                if s == "(Array Box Box)" || s == "(Array DafnyBox DafnyBox)" {
                    self.core.d_box_box.clone()
                } else if s.starts_with('(') {
                    return Err(AstBridgeFallback);
                } else if let Some(core_name) = canonical_core_sort_name(s) {
                    core_sort(self, core_name)
                } else if let Some(found) = self.sorts.get(s) {
                    found.clone()
                } else {
                    Sort::uninterpreted(Symbol::String(smt_symbol_name(s)))
                }
            }
        })
    }

    #[allow(clippy::too_many_lines)]
    fn translate_expr(
        &self,
        expr: &BoogieExpr,
        locals: &HashMap<&str, Dynamic>,
        scope: &HashMap<String, Dynamic>,
        depth: usize,
    ) -> BridgeResult<Dynamic> {
        if depth > MAX_DEFINE_FUN_DEPTH {
            return Err(AstBridgeFallback);
        }
        match expr {
            BoogieExpr::BoolLit(b) => Ok(Dynamic::from_ast(&Bool::from_bool(*b))),
            BoogieExpr::IntLit(s) => {
                if let Ok(v) = s.parse::<i64>() {
                    Ok(Dynamic::from_ast(&Int::from_i64(v)))
                } else if let Ok(v) = s.parse::<u64>() {
                    Ok(Dynamic::from_ast(&Int::from_u64(v)))
                } else {
                    let parsed = Int::from_str(s).map_err(|()| AstBridgeFallback)?;
                    Ok(Dynamic::from_ast(&parsed))
                }
            }
            BoogieExpr::RealLit(s) => translate_real_lit(s),
            BoogieExpr::BvLit(val, w) => {
                let bv = BV::from_str(*w, val).ok_or(AstBridgeFallback)?;
                Ok(Dynamic::from_ast(&bv))
            }
            BoogieExpr::BvZeroExtend(k, inner) => {
                let bv = self
                    .translate_expr(inner, locals, scope, depth)?
                    .as_bv()
                    .ok_or(AstBridgeFallback)?;
                Ok(Dynamic::from_ast(&bv.zero_ext(*k)))
            }
            BoogieExpr::BvExtract(hi, lo, inner) => {
                let bv = self
                    .translate_expr(inner, locals, scope, depth)?
                    .as_bv()
                    .ok_or(AstBridgeFallback)?;
                Ok(Dynamic::from_ast(&bv.extract(*hi, *lo)))
            }
            BoogieExpr::BvToInt(inner) => {
                let bv = self
                    .translate_expr(inner, locals, scope, depth)?
                    .as_bv()
                    .ok_or(AstBridgeFallback)?;
                Ok(Dynamic::from_ast(&bv.to_int(false)))
            }
            BoogieExpr::IntToBv(w, inner) => {
                let i = self
                    .translate_expr(inner, locals, scope, depth)?
                    .as_int()
                    .ok_or(AstBridgeFallback)?;
                Ok(Dynamic::from_ast(&BV::from_int(&i, *w)))
            }
            BoogieExpr::Var(name) => self.resolve_var(name, locals, scope, depth),
            BoogieExpr::App(name, args) => self.translate_app(name, args, locals, scope, depth),
            BoogieExpr::Unary(op, inner) => {
                let v = self.translate_expr(inner, locals, scope, depth)?;
                match op {
                    BUnOp::Not => Ok(Dynamic::from_ast(
                        &v.as_bool().ok_or(AstBridgeFallback)?.not(),
                    )),
                    BUnOp::Neg => v.as_int().map_or_else(
                        || {
                            v.as_real().map_or(Err(AstBridgeFallback), |r| {
                                Ok(Dynamic::from_ast(&r.unary_minus()))
                            })
                        },
                        |i| Ok(Dynamic::from_ast(&i.unary_minus())),
                    ),
                    BUnOp::BvNot => Ok(Dynamic::from_ast(
                        &v.as_bv().ok_or(AstBridgeFallback)?.bvnot(),
                    )),
                    BUnOp::BvNeg => Ok(Dynamic::from_ast(
                        &v.as_bv().ok_or(AstBridgeFallback)?.bvneg(),
                    )),
                }
            }
            BoogieExpr::Binary(op, l, r) => {
                let lv = self.translate_expr(l, locals, scope, depth)?;
                let rv = self.translate_expr(r, locals, scope, depth)?;
                translate_binary(*op, &lv, &rv)
            }
            BoogieExpr::Ite(c, t, e) => {
                let cb = self
                    .translate_expr(c, locals, scope, depth)?
                    .as_bool()
                    .ok_or(AstBridgeFallback)?;
                let tv = self.translate_expr(t, locals, scope, depth)?;
                let ev = self.translate_expr(e, locals, scope, depth)?;
                if tv.get_sort() != ev.get_sort() {
                    return Err(AstBridgeFallback);
                }
                Ok(cb.ite(&tv, &ev))
            }
            BoogieExpr::Select(arr, idx) => {
                let av = self
                    .translate_expr(arr, locals, scope, depth)?
                    .as_array()
                    .ok_or(AstBridgeFallback)?;
                let iv = self.translate_expr(idx, locals, scope, depth)?;
                if av.get_sort().array_domain().as_ref() != Some(&iv.get_sort()) {
                    return Err(AstBridgeFallback);
                }
                Ok(av.select(&iv))
            }
            BoogieExpr::Store(arr, idx, val) => {
                let av = self
                    .translate_expr(arr, locals, scope, depth)?
                    .as_array()
                    .ok_or(AstBridgeFallback)?;
                let iv = self.translate_expr(idx, locals, scope, depth)?;
                let vv = self.translate_expr(val, locals, scope, depth)?;
                let sort = av.get_sort();
                if sort.array_domain().as_ref() != Some(&iv.get_sort())
                    || sort.array_range().as_ref() != Some(&vv.get_sort())
                {
                    return Err(AstBridgeFallback);
                }
                Ok(Dynamic::from_ast(&av.store(&iv, &vv)))
            }
            BoogieExpr::ConstArray(idx_sort, _val_sort, val) => {
                let dom = self.translate_sort(idx_sort)?;
                let vv = self.translate_expr(val, locals, scope, depth)?;
                Ok(Dynamic::from_ast(&Array::const_array(&dom, &vv)))
            }
            BoogieExpr::Let(binds, body) => {
                let mut inner_scope = scope.clone();
                for (n, v) in binds {
                    let ev = self.translate_expr(v, locals, scope, depth)?;
                    inner_scope.insert(n.clone(), ev);
                }
                self.translate_expr(body, locals, &inner_scope, depth)
            }
            BoogieExpr::Quant {
                is_forall,
                vars,
                triggers,
                weight,
                body,
            } => self.translate_quant(
                *is_forall, vars, triggers, *weight, body, locals, scope, depth,
            ),
        }
    }

    fn resolve_var(
        &self,
        name: &str,
        locals: &HashMap<&str, Dynamic>,
        scope: &HashMap<String, Dynamic>,
        depth: usize,
    ) -> BridgeResult<Dynamic> {
        if let Some(v) = scope.get(name) {
            return Ok(v.clone());
        }
        if let Some(v) = locals.get(name) {
            return Ok(v.clone());
        }
        if let Some(c) = self.consts.get(name) {
            return Ok(c.clone());
        }
        if let Some(df) = self.define_funs.get(name)
            && df.params.is_empty()
        {
            return self.translate_expr(df.body, &HashMap::new(), &HashMap::new(), depth + 1);
        }
        if let Some(fd) = self.funcs.get(name)
            && fd.arity() == 0
        {
            return Ok(fd.apply(&[]));
        }
        Err(AstBridgeFallback)
    }

    fn translate_app(
        &self,
        name: &str,
        args: &[BoogieExpr],
        locals: &HashMap<&str, Dynamic>,
        scope: &HashMap<String, Dynamic>,
        depth: usize,
    ) -> BridgeResult<Dynamic> {
        if args.is_empty()
            && let Ok(v) = self.resolve_var(name, locals, scope, depth)
        {
            return Ok(v);
        }
        if name == "Real#FromInt" && args.len() == 1 {
            let i = self
                .translate_expr(&args[0], locals, scope, depth)?
                .as_int()
                .ok_or(AstBridgeFallback)?;
            return Ok(Dynamic::from_ast(&i.to_real()));
        }
        if name == "Real#Floor" && args.len() == 1 {
            let r = self
                .translate_expr(&args[0], locals, scope, depth)?
                .as_real()
                .ok_or(AstBridgeFallback)?;
            return Ok(Dynamic::from_ast(&r.to_int()));
        }
        if let Some(df) = self.define_funs.get(name)
            && df.params.len() == args.len()
        {
            let mut fn_scope = HashMap::with_capacity(df.params.len());
            for ((pname, _), arg_expr) in df.params.iter().zip(args) {
                let ev = self.translate_expr(arg_expr, locals, scope, depth)?;
                fn_scope.insert(pname.clone(), ev);
            }
            return self.translate_expr(df.body, &HashMap::new(), &fn_scope, depth + 1);
        }
        let fd = self.funcs.get(name).ok_or(AstBridgeFallback)?;
        if fd.arity() != args.len() {
            return Err(AstBridgeFallback);
        }
        let mut ev_args = Vec::with_capacity(args.len());
        for a in args {
            ev_args.push(self.translate_expr(a, locals, scope, depth)?);
        }
        if let Some(domains) = self.func_domains.get(name) {
            if domains.len() != ev_args.len() {
                return Err(AstBridgeFallback);
            }
            for (expected, actual) in domains.iter().zip(&ev_args) {
                if *expected != actual.get_sort() {
                    return Err(AstBridgeFallback);
                }
            }
        }
        let refs: Vec<&dyn z3::ast::Ast> = ev_args.iter().map(|a| a as &dyn z3::ast::Ast).collect();
        Ok(fd.apply(&refs))
    }

    #[allow(clippy::too_many_arguments)]
    fn translate_quant(
        &self,
        is_forall: bool,
        vars: &[(String, BoogieSort)],
        triggers: &[Vec<BoogieExpr>],
        weight: Option<i32>,
        body: &BoogieExpr,
        locals: &HashMap<&str, Dynamic>,
        scope: &HashMap<String, Dynamic>,
        depth: usize,
    ) -> BridgeResult<Dynamic> {
        if vars.is_empty() {
            return self.translate_expr(body, locals, scope, depth);
        }
        let w = match weight {
            Some(v) if v < 0 => return Err(AstBridgeFallback),
            Some(v) => u32::try_from(v).unwrap_or(1),
            // Match Z3 SMT-LIB2 parser default quantifier weight (1) rather than 0.
            None => 1,
        };
        let mut inner_scope = scope.clone();
        let mut bounds: Vec<Dynamic> = Vec::with_capacity(vars.len());
        for (n, s) in vars {
            let z3_sort = self.translate_sort(s)?;
            let bv = Dynamic::new_const(Symbol::String(smt_symbol_name(n)), &z3_sort);
            inner_scope.insert(n.clone(), bv.clone());
            bounds.push(bv);
        }
        let mut patterns: Vec<Pattern> = Vec::new();
        for tg in triggers {
            if tg.is_empty() || !tg.iter().all(is_valid_smt_pattern) {
                continue;
            }
            // Z3's C API rejects/panics on patterns that omit any bound variable.
            // Fall back to SMT-LIB2 so Z3 applies its exact warning/handling semantics.
            if !trigger_covers_all_vars(tg, vars) {
                return Err(AstBridgeFallback);
            }
            let mut terms: Vec<Dynamic> = Vec::with_capacity(tg.len());
            for t in tg {
                terms.push(self.translate_expr(t, locals, &inner_scope, depth)?);
            }
            let refs: Vec<&dyn z3::ast::Ast> =
                terms.iter().map(|a| a as &dyn z3::ast::Ast).collect();
            patterns.push(Pattern::new(&refs));
        }
        let body_bool = self
            .translate_expr(body, locals, &inner_scope, depth)?
            .as_bool()
            .ok_or(AstBridgeFallback)?;
        let bound_refs: Vec<&dyn z3::ast::Ast> =
            bounds.iter().map(|a| a as &dyn z3::ast::Ast).collect();
        let pat_refs: Vec<&Pattern> = patterns.iter().collect();
        let q = quantifier_const(
            is_forall,
            w,
            Symbol::Int(0),
            Symbol::Int(0),
            &bound_refs,
            &pat_refs,
            &[],
            &body_bool,
        );
        Ok(Dynamic::from_ast(&q))
    }
}

fn trigger_covers_all_vars(tg: &[BoogieExpr], vars: &[(String, BoogieSort)]) -> bool {
    let mut seen: HashSet<&str> = HashSet::new();
    for term in tg {
        collect_free_vars(term, &mut seen);
    }
    vars.iter().all(|(name, _)| seen.contains(name.as_str()))
}

fn collect_free_vars<'a>(expr: &'a BoogieExpr, out: &mut HashSet<&'a str>) {
    match expr {
        BoogieExpr::Var(name) => {
            out.insert(name.as_str());
        }
        BoogieExpr::App(_, args) => {
            for a in args {
                collect_free_vars(a, out);
            }
        }
        BoogieExpr::Unary(_, e)
        | BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => collect_free_vars(e, out),
        BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
            collect_free_vars(l, out);
            collect_free_vars(r, out);
        }
        BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
            collect_free_vars(c, out);
            collect_free_vars(t, out);
            collect_free_vars(e, out);
        }
        BoogieExpr::Let(binds, body) => {
            for (_, v) in binds {
                collect_free_vars(v, out);
            }
            collect_free_vars(body, out);
        }
        BoogieExpr::Quant { triggers, body, .. } => {
            for t in triggers.iter().flatten() {
                collect_free_vars(t, out);
            }
            collect_free_vars(body, out);
        }
        BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::BvLit(_, _) => {}
    }
}

fn translate_real_lit(s: &str) -> BridgeResult<Dynamic> {
    let trimmed = s.trim();
    if let Some((int_part, frac_part)) = trimmed.split_once('.') {
        let frac = frac_part.trim_end_matches('0');
        if frac.is_empty() {
            let r = Real::from_rational_str(int_part, "1").ok_or(AstBridgeFallback)?;
            return Ok(Dynamic::from_ast(&r));
        }
        let mut num = String::with_capacity(int_part.len() + frac.len());
        num.push_str(int_part);
        num.push_str(frac);
        let mut den = String::with_capacity(frac.len() + 1);
        den.push('1');
        for _ in 0..frac.len() {
            den.push('0');
        }
        let r = Real::from_rational_str(&num, &den).ok_or(AstBridgeFallback)?;
        Ok(Dynamic::from_ast(&r))
    } else {
        let r = Real::from_rational_str(trimmed, "1").ok_or(AstBridgeFallback)?;
        Ok(Dynamic::from_ast(&r))
    }
}

fn translate_binary(op: BBinOp, l: &Dynamic, r: &Dynamic) -> BridgeResult<Dynamic> {
    Ok(match op {
        BBinOp::Equiv | BBinOp::Eq => {
            if l.get_sort() != r.get_sort() {
                return Err(AstBridgeFallback);
            }
            Dynamic::from_ast(&l.eq(r))
        }
        BBinOp::Neq => {
            if l.get_sort() != r.get_sort() {
                return Err(AstBridgeFallback);
            }
            Dynamic::from_ast(&Dynamic::distinct(&[l, r]))
        }
        BBinOp::Implies => {
            let lb = l.as_bool().ok_or(AstBridgeFallback)?;
            let rb = r.as_bool().ok_or(AstBridgeFallback)?;
            Dynamic::from_ast(&lb.implies(&rb))
        }
        BBinOp::And => {
            let lb = l.as_bool().ok_or(AstBridgeFallback)?;
            let rb = r.as_bool().ok_or(AstBridgeFallback)?;
            Dynamic::from_ast(&Bool::and(&[&lb, &rb]))
        }
        BBinOp::Or => {
            let lb = l.as_bool().ok_or(AstBridgeFallback)?;
            let rb = r.as_bool().ok_or(AstBridgeFallback)?;
            Dynamic::from_ast(&Bool::or(&[&lb, &rb]))
        }
        BBinOp::Lt | BBinOp::Le | BBinOp::Gt | BBinOp::Ge => translate_cmp(op, l, r)?,
        BBinOp::Add | BBinOp::Sub | BBinOp::Mul => translate_arith(op, l, r)?,
        BBinOp::Div => {
            let li = l.as_int().ok_or(AstBridgeFallback)?;
            let ri = r.as_int().ok_or(AstBridgeFallback)?;
            Dynamic::from_ast(&li.div(&ri))
        }
        BBinOp::RealDiv => {
            let lr = l.as_real().ok_or(AstBridgeFallback)?;
            let rr = r.as_real().ok_or(AstBridgeFallback)?;
            Dynamic::from_ast(&lr.div(&rr))
        }
        BBinOp::Mod => {
            let li = l.as_int().ok_or(AstBridgeFallback)?;
            let ri = r.as_int().ok_or(AstBridgeFallback)?;
            Dynamic::from_ast(&li.modulo(&ri))
        }
        _ => translate_bv_bin(op, l, r)?,
    })
}

fn translate_cmp(op: BBinOp, l: &Dynamic, r: &Dynamic) -> BridgeResult<Dynamic> {
    if let (Some(li), Some(ri)) = (l.as_int(), r.as_int()) {
        let b = match op {
            BBinOp::Lt => li.lt(&ri),
            BBinOp::Le => li.le(&ri),
            BBinOp::Gt => li.gt(&ri),
            BBinOp::Ge => li.ge(&ri),
            _ => return Err(AstBridgeFallback),
        };
        Ok(Dynamic::from_ast(&b))
    } else if let (Some(lr), Some(rr)) = (l.as_real(), r.as_real()) {
        let b = match op {
            BBinOp::Lt => lr.lt(&rr),
            BBinOp::Le => lr.le(&rr),
            BBinOp::Gt => lr.gt(&rr),
            BBinOp::Ge => lr.ge(&rr),
            _ => return Err(AstBridgeFallback),
        };
        Ok(Dynamic::from_ast(&b))
    } else {
        Err(AstBridgeFallback)
    }
}

fn translate_arith(op: BBinOp, l: &Dynamic, r: &Dynamic) -> BridgeResult<Dynamic> {
    if let (Some(li), Some(ri)) = (l.as_int(), r.as_int()) {
        let res = match op {
            BBinOp::Add => Int::add(&[&li, &ri]),
            BBinOp::Sub => Int::sub(&[&li, &ri]),
            BBinOp::Mul => Int::mul(&[&li, &ri]),
            _ => return Err(AstBridgeFallback),
        };
        Ok(Dynamic::from_ast(&res))
    } else if let (Some(lr), Some(rr)) = (l.as_real(), r.as_real()) {
        let res = match op {
            BBinOp::Add => Real::add(&[&lr, &rr]),
            BBinOp::Sub => Real::sub(&[&lr, &rr]),
            BBinOp::Mul => Real::mul(&[&lr, &rr]),
            _ => return Err(AstBridgeFallback),
        };
        Ok(Dynamic::from_ast(&res))
    } else {
        Err(AstBridgeFallback)
    }
}

fn translate_bv_bin(op: BBinOp, l: &Dynamic, r: &Dynamic) -> BridgeResult<Dynamic> {
    let lb = l.as_bv().ok_or(AstBridgeFallback)?;
    let rb = r.as_bv().ok_or(AstBridgeFallback)?;
    Ok(match op {
        BBinOp::BvAdd => Dynamic::from_ast(&lb.bvadd(&rb)),
        BBinOp::BvSub => Dynamic::from_ast(&lb.bvsub(&rb)),
        BBinOp::BvMul => Dynamic::from_ast(&lb.bvmul(&rb)),
        BBinOp::BvUDiv => Dynamic::from_ast(&lb.bvudiv(&rb)),
        BBinOp::BvURem => Dynamic::from_ast(&lb.bvurem(&rb)),
        BBinOp::BvAnd => Dynamic::from_ast(&lb.bvand(&rb)),
        BBinOp::BvOr => Dynamic::from_ast(&lb.bvor(&rb)),
        BBinOp::BvXor => Dynamic::from_ast(&lb.bvxor(&rb)),
        BBinOp::BvShl => Dynamic::from_ast(&lb.bvshl(&rb)),
        BBinOp::BvLShr => Dynamic::from_ast(&lb.bvlshr(&rb)),
        BBinOp::BvULt => Dynamic::from_ast(&lb.bvult(&rb)),
        BBinOp::BvULe => Dynamic::from_ast(&lb.bvule(&rb)),
        BBinOp::BvUGt => Dynamic::from_ast(&lb.bvugt(&rb)),
        BBinOp::BvUGe => Dynamic::from_ast(&lb.bvuge(&rb)),
        _ => return Err(AstBridgeFallback),
    })
}

fn sort_key(sort: &BoogieSort) -> String {
    match sort {
        BoogieSort::Bool => "Bool".to_owned(),
        BoogieSort::Int => "Int".to_owned(),
        BoogieSort::Char => "DafnyChar".to_owned(),
        BoogieSort::Real => "Real".to_owned(),
        BoogieSort::BitVec(w) => format!("BV{w}"),
        BoogieSort::Box => "DafnyBox".to_owned(),
        BoogieSort::LayerType => "DafnyLayer".to_owned(),
        BoogieSort::Seq => "DafnySeq".to_owned(),
        BoogieSort::Set => "Set".to_owned(),
        BoogieSort::MultiSet => "MultiSet".to_owned(),
        BoogieSort::Map => "DafnyMap".to_owned(),
        BoogieSort::Datatype => "DafnyDt".to_owned(),
        BoogieSort::Handle => "DafnyHandle".to_owned(),
        BoogieSort::Ref => "DafnyRef".to_owned(),
        BoogieSort::Field => "DafnyField".to_owned(),
        BoogieSort::Heap => "Heap".to_owned(),
        BoogieSort::Named(s) => {
            canonical_core_sort_name(s).map_or_else(|| s.clone(), str::to_owned)
        }
    }
}

fn is_valid_smt_pattern(expr: &BoogieExpr) -> bool {
    match expr {
        BoogieExpr::App(_, args) => {
            !args.is_empty() && !args.iter().any(has_forbidden_pattern_node)
        }
        BoogieExpr::Select(a, i) => {
            !has_forbidden_pattern_node(a) && !has_forbidden_pattern_node(i)
        }
        _ => false,
    }
}

fn has_forbidden_pattern_node(expr: &BoogieExpr) -> bool {
    match expr {
        BoogieExpr::Quant { .. } | BoogieExpr::Let(_, _) | BoogieExpr::Ite(_, _, _) => true,
        BoogieExpr::Unary(op, e) => matches!(op, BUnOp::Not) || has_forbidden_pattern_node(e),
        BoogieExpr::BvZeroExtend(_, e)
        | BoogieExpr::BvExtract(_, _, e)
        | BoogieExpr::BvToInt(e)
        | BoogieExpr::IntToBv(_, e)
        | BoogieExpr::ConstArray(_, _, e) => has_forbidden_pattern_node(e),
        BoogieExpr::Binary(op, l, r) => {
            matches!(
                op,
                BBinOp::And
                    | BBinOp::Or
                    | BBinOp::Implies
                    | BBinOp::Equiv
                    | BBinOp::Eq
                    | BBinOp::Neq
                    | BBinOp::Lt
                    | BBinOp::Le
                    | BBinOp::Gt
                    | BBinOp::Ge
                    | BBinOp::BvULt
                    | BBinOp::BvULe
                    | BBinOp::BvUGt
                    | BBinOp::BvUGe
            ) || has_forbidden_pattern_node(l)
                || has_forbidden_pattern_node(r)
        }
        BoogieExpr::App(_, args) => args.iter().any(has_forbidden_pattern_node),
        BoogieExpr::Select(a, i) => has_forbidden_pattern_node(a) || has_forbidden_pattern_node(i),
        BoogieExpr::Store(a, i, v) => {
            has_forbidden_pattern_node(a)
                || has_forbidden_pattern_node(i)
                || has_forbidden_pattern_node(v)
        }
        BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::BvLit(_, _)
        | BoogieExpr::Var(_) => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::inproc::with_dafny_z3_context;

    #[test]
    fn smt_symbol_name_matches_smt2_escaping() {
        assert_eq!(smt_symbol_name("plain_var_1"), "plain_var_1");
        assert_eq!(smt_symbol_name("$Heap__0"), "$$Heap__0");
        assert_eq!(smt_symbol_name("$$LS"), "$$$$LS");
        assert_eq!(smt_symbol_name(r"a|b\c$d"), "a$7cb$5cc$$d");
    }

    #[test]
    fn neq_translates_to_distinct_node() {
        with_dafny_z3_context(|| {
            let decls = vec![
                BoogieDecl::Const {
                    name: "x".to_owned(),
                    sort: BoogieSort::Int,
                    unique: false,
                    uses: Vec::new(),
                },
                BoogieDecl::Const {
                    name: "y".to_owned(),
                    sort: BoogieSort::Int,
                    unique: false,
                    uses: Vec::new(),
                },
            ];
            let plan = VcPlan {
                dsa_vars: Vec::new(),
                bool_defs: Vec::new(),
                goal_formula: BoogieExpr::bin(
                    BBinOp::Neq,
                    BoogieExpr::Var("x".to_owned()),
                    BoogieExpr::Var("y".to_owned()),
                ),
                assertions: Vec::new(),
                time_limit: None,
                resource_limit: None,
            };
            let pruned = PrunedDecls {
                decls: decls.iter().collect(),
                indices: vec![0, 1],
            };
            let solver = Solver::new();
            AstEnv::load_standalone_vc(&decls, &plan, &pruned, &solver).expect("load ast");
            let dumped = solver.to_string();
            assert!(
                dumped.contains("distinct"),
                "expected distinct in solver dump: {dumped}"
            );
            assert!(
                !dumped.contains("(not (="),
                "unexpected (not (= in solver dump: {dumped}"
            );
        });
    }

    #[test]
    fn zero_arity_define_fun_resolves_via_var() {
        with_dafny_z3_context(|| {
            let decls = vec![BoogieDecl::Function {
                name: "ZeroConst".to_owned(),
                params: Vec::new(),
                ret: BoogieSort::Int,
                body: Some(BoogieExpr::int(42)),
                uses: Vec::new(),
            }];
            let plan = VcPlan {
                dsa_vars: Vec::new(),
                bool_defs: Vec::new(),
                goal_formula: BoogieExpr::bin(
                    BBinOp::Neq,
                    BoogieExpr::Var("ZeroConst".to_owned()),
                    BoogieExpr::int(42),
                ),
                assertions: Vec::new(),
                time_limit: None,
                resource_limit: None,
            };
            let pruned = PrunedDecls {
                decls: decls.iter().collect(),
                indices: vec![0],
            };
            let solver = Solver::new();
            AstEnv::load_standalone_vc(&decls, &plan, &pruned, &solver).expect("load ast");
            assert_eq!(solver.check(), z3::SatResult::Unsat);
        });
    }

    #[test]
    fn unique_consts_emit_deterministic_sort_order() {
        with_dafny_z3_context(|| {
            let decls = vec![
                BoogieDecl::Sort("ZSort".to_owned()),
                BoogieDecl::Sort("ASort".to_owned()),
                BoogieDecl::Const {
                    name: "z1".to_owned(),
                    sort: BoogieSort::Named("ZSort".to_owned()),
                    unique: true,
                    uses: Vec::new(),
                },
                BoogieDecl::Const {
                    name: "z2".to_owned(),
                    sort: BoogieSort::Named("ZSort".to_owned()),
                    unique: true,
                    uses: Vec::new(),
                },
                BoogieDecl::Const {
                    name: "a1".to_owned(),
                    sort: BoogieSort::Named("ASort".to_owned()),
                    unique: true,
                    uses: Vec::new(),
                },
                BoogieDecl::Const {
                    name: "a2".to_owned(),
                    sort: BoogieSort::Named("ASort".to_owned()),
                    unique: true,
                    uses: Vec::new(),
                },
            ];
            let plan = VcPlan {
                dsa_vars: Vec::new(),
                bool_defs: Vec::new(),
                goal_formula: BoogieExpr::BoolLit(true),
                assertions: Vec::new(),
                time_limit: None,
                resource_limit: None,
            };
            let pruned = PrunedDecls {
                decls: decls.iter().collect(),
                indices: vec![0, 1, 2, 3, 4, 5],
            };
            let solver = Solver::new();
            AstEnv::load_standalone_vc(&decls, &plan, &pruned, &solver).expect("load ast");
            let dumped = solver.to_string();
            let pos_a = dumped
                .find("(distinct a1 a2)")
                .expect("ASort distinct missing");
            let pos_z = dumped
                .find("(distinct z1 z2)")
                .expect("ZSort distinct missing");
            assert!(
                pos_a < pos_z,
                "expected ASort distinct before ZSort distinct:\n{dumped}"
            );
        });
    }
}
