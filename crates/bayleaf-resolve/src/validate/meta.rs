use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use bayleaf_core::{DafnyOptions, FunctionSyntax, Span};
use bayleaf_syntax::{
    AssignRhs, Attribute, BinOp, Expr, FunctionKind, MethodKind, SpecClause, Stmt,
    TypeCharacteristic, TypeParam, TypeSynonymRhs, UnOp, VarInit, Witness,
};

use crate::model::datatypes::DatatypeRules;
use crate::model::hir::{
    FunctionHir, MethodHir, TypeParamHir, TypedExpr, TypedExprKind, TypedStmt, TypedStmtKind,
    TypedVarInit,
};
use crate::model::scope::ResolverCtx;
use crate::model::types::{DefId, LocalId, Ty};
use crate::passes::decl_resolve::PendingUnits;

use super::visitor::{HirVisitor, walk_expr, walk_stmt};

#[inline]
pub(super) fn is_inc(pending: &PendingUnits, span: Span) -> bool {
    pending.included_files.contains(&span.file)
}

#[inline]
pub(super) fn has_attr(attrs: &[Attribute], name: &str) -> bool {
    attrs.iter().any(|a| {
        if a.is_at_attr {
            a.name.eq_ignore_ascii_case(name)
        } else {
            a.name == name
        }
    })
}

#[inline]
pub(super) fn attr_is_true_flag(attrs: &[Attribute], name: &str) -> bool {
    attrs.iter().any(|a| {
        let matches = if a.is_at_attr {
            a.name.eq_ignore_ascii_case(name)
        } else {
            a.name == name
        };
        matches && (a.args.is_empty() || matches!(a.args.first(), Some(Expr::BoolLit(true, _))))
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[allow(clippy::struct_excessive_bools)]
pub(super) struct TypeCharReq {
    pub(super) eq: bool,
    pub(super) auto_init: bool,
    pub(super) nonempty: bool,
    pub(super) no_ref: bool,
}

pub(super) type ParamBounds = (TypeCharReq, Vec<(DefId, bool)>);

#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub(super) enum WitnessKind {
    #[default]
    Default,
    Compiled,
    Ghost,
    Star,
}

impl WitnessKind {
    fn from_ast(w: Option<&Witness>) -> Self {
        match w {
            None => Self::Default,
            Some(Witness::Star) => Self::Star,
            Some(Witness::Expr { is_ghost: true, .. }) => Self::Ghost,
            Some(Witness::Expr {
                is_ghost: false, ..
            }) => Self::Compiled,
        }
    }
}

pub(super) struct ValidationMeta {
    pub(super) fn_arity: HashMap<DefId, (usize, usize)>,
    pub(super) method_arity: HashMap<DefId, (usize, usize)>,
    pub(super) ctor_arity: HashMap<(DefId, usize), (usize, usize)>,
    pub(super) lambdas_with_reads: HashSet<Span>,
    pub(super) ghost_consts: HashSet<DefId>,
    pub(super) extern_consts: HashSet<DefId>,
    pub(super) ghost_methods: HashSet<DefId>,
    pub(super) ghost_ctors: HashSet<(DefId, usize)>,
    pub(super) ghost_ctor_params: HashMap<(DefId, usize), Vec<bool>>,
    pub(super) ghost_dt_fields: HashMap<(DefId, String), bool>,
    pub(super) fn_is_ghost: HashMap<DefId, bool>,
    pub(super) fn_has_ghost_param: HashSet<DefId>,
    pub(super) class_has_ctor: HashSet<DefId>,
    /// Type characteristics & bounds on type params (DefId -> per-param reqs + `(trait_id, nullable)` bounds).
    pub(super) type_param_reqs: HashMap<DefId, Vec<ParamBounds>>,
    /// O(1) lookup from type-parameter ID to its declared characteristics.
    pub(super) tp_chars: HashMap<u32, TypeCharReq>,
    pub(super) opaque_chars: HashMap<DefId, TypeCharReq>,
    pub(super) subset_witness: HashMap<DefId, WitnessKind>,
    /// Filled by the ghost checks, see `ResolvedProgram::ghost_frames`.
    pub(super) ghost_frames: RefCell<HashSet<Span>>,
    pub(super) datatype_rules: DatatypeRules,
    pub(super) newtype_witness: HashMap<DefId, WitnessKind>,
    /// Subset/Newtype `(has_lower_bound, has_upper_bound)` inferred from constraint.
    pub(super) subset_bounds: HashMap<DefId, (bool, bool)>,
    pub(super) newtype_bounds: HashMap<DefId, (bool, bool)>,
    /// BoundVar spans whose AST node has a `<-` domain collection.
    pub(super) domain_bounded_spans: HashSet<Span>,
    /// Type params implicitly used as map keys / set elements in enclosing signatures.
    pub(super) inferred_eq_tps: HashSet<u32>,
    /// Type parameter IDs that appeared explicitly in AST `<...>` declarations.
    pub(super) explicit_tp_ids: HashSet<u32>,
    /// Compiled-function tail `if` expressions eligible for Ghost-ITE branch erasure (`then`, `else`).
    pub(super) ghost_ite_ifs: HashMap<Span, (bool, bool)>,
    /// `==` conjunct spans inside `:|` predicates whose equality serves as an assignment witness.
    pub(super) such_that_eq_spans: HashSet<Span>,
    /// Trait inheritance map for checking type bounds (`implements_trait`).
    pub(super) trait_extends: HashMap<DefId, Vec<DefId>>,
    pub(super) class_extends: HashMap<DefId, Vec<DefId>>,
    pub(super) datatype_extends: HashMap<DefId, Vec<DefId>>,
    pub(super) newtype_extends: HashMap<DefId, Vec<DefId>>,
    /// Subset and newtype types whose predicate constraint references ghost state.
    pub(super) ghost_constraint_types: HashSet<DefId>,
}

fn extract_tp_reqs(tps: &[TypeParam]) -> Vec<ParamBounds> {
    tps.iter()
        .map(|tp| {
            let req = TypeCharReq {
                eq: tp.characteristics.contains(&TypeCharacteristic::Equality),
                auto_init: tp.characteristics.contains(&TypeCharacteristic::AutoInit),
                nonempty: tp.characteristics.contains(&TypeCharacteristic::NonEmpty),
                no_ref: tp
                    .characteristics
                    .contains(&TypeCharacteristic::NoReference),
            };
            (req, Vec::new())
        })
        .collect()
}

fn collect_trait_ids(extends: &[Ty]) -> Vec<DefId> {
    extends
        .iter()
        .filter_map(|e| match e.unwrap_subset_base() {
            Ty::Trait { id, .. } => Some(*id),
            _ => None,
        })
        .collect()
}

fn populate_tp_meta(
    ctx: &ResolverCtx,
    def_id: DefId,
    type_params: &[TypeParamHir],
    type_param_reqs: &mut HashMap<DefId, Vec<ParamBounds>>,
    tp_chars: &mut HashMap<u32, TypeCharReq>,
    explicit_tp_ids: &mut HashSet<u32>,
) {
    let Some(reqs) = type_param_reqs.get_mut(&def_id) else {
        return;
    };
    for (tp, entry) in type_params.iter().zip(reqs.iter_mut()) {
        explicit_tp_ids.insert(tp.id);
        tp_chars.insert(tp.id, entry.0);
        if let Some(bounds) = ctx.program.type_param_bounds.get(&tp.id) {
            entry.1 = bounds
                .iter()
                .filter_map(|b| match b.unwrap_subset_base() {
                    Ty::Trait { id, nullable, .. } => Some((*id, *nullable)),
                    _ => None,
                })
                .collect();
        }
    }
}

impl ValidationMeta {
    pub(super) fn ghost_witnesses(&self) -> HashSet<DefId> {
        let witnesses = self.subset_witness.iter().chain(&self.newtype_witness);
        witnesses
            .filter(|(_, kind)| matches!(kind, WitnessKind::Ghost))
            .map(|(id, _)| *id)
            .collect()
    }

    #[must_use]
    pub(super) fn has_tp_char(&self, tp_id: u32, pred: impl Fn(&TypeCharReq) -> bool) -> bool {
        self.tp_chars.get(&tp_id).is_some_and(pred)
    }

    #[must_use]
    pub(super) fn is_method_ghost(&self, m: &MethodHir) -> bool {
        self.ghost_methods.contains(&m.id)
            || matches!(
                m.kind,
                MethodKind::Lemma
                    | MethodKind::LeastLemma
                    | MethodKind::GreatestLemma
                    | MethodKind::TwostateLemma
            )
    }

    #[must_use]
    pub(super) fn is_fn_ghost(&self, id: DefId) -> bool {
        self.fn_is_ghost.get(&id).copied().unwrap_or(false)
    }

    #[allow(clippy::too_many_lines)]
    pub(super) fn collect(ctx: &ResolverCtx, pending: &PendingUnits, opts: &DafnyOptions) -> Self {
        let mut fn_arity: HashMap<DefId, (usize, usize)> = HashMap::new();
        for f in &ctx.program.functions {
            fn_arity.insert(f.id, (f.params.len(), f.params.len()));
        }
        for pf in &pending.functions {
            let max = pf.decl.params.len();
            let min = pf
                .decl
                .params
                .iter()
                .filter(|p| p.default.is_none())
                .count();
            fn_arity.insert(pf.id, (min, max));
        }

        let mut method_arity: HashMap<DefId, (usize, usize)> = HashMap::new();
        for m in &ctx.program.methods {
            method_arity.insert(m.id, (m.params.len(), m.params.len()));
        }
        for pm in &pending.methods {
            let max = pm.decl.params.len();
            let min = pm
                .decl
                .params
                .iter()
                .filter(|p| p.default.is_none())
                .count();
            method_arity.insert(pm.id, (min, max));
        }

        // Propagate inherited default-parameter minimums across module/type refinements.
        let mut fn_by_key: HashMap<(usize, Option<DefId>, &str), DefId> = HashMap::new();
        for pf in &pending.functions {
            fn_by_key.insert(
                (
                    pf.mod_idx,
                    pf.enclosing_datatype,
                    pf.decl.name.name.as_str(),
                ),
                pf.id,
            );
        }
        let mut m_by_key: HashMap<(usize, Option<DefId>, &str), DefId> = HashMap::new();
        for pm in &pending.methods {
            if let Some(mname) = &pm.decl.name {
                m_by_key.insert(
                    (pm.mod_idx, pm.enclosing_datatype, mname.name.as_str()),
                    pm.id,
                );
            }
        }
        loop {
            let mut changed = false;
            for &(child_mod, parent_mod) in &pending.resolved_refinements {
                for pf in &pending.functions {
                    if pf.mod_idx != child_mod {
                        continue;
                    }
                    let parent_owner = pf
                        .enclosing_datatype
                        .and_then(|cid| ctx.program.refined_type_parents.get(&cid).copied())
                        .or(pf.enclosing_datatype);
                    if let Some(&pid) = fn_by_key
                        .get(&(parent_mod, parent_owner, pf.decl.name.name.as_str()))
                        .or_else(|| fn_by_key.get(&(parent_mod, None, pf.decl.name.name.as_str())))
                        && let Some(&(pmin, _)) = fn_arity.get(&pid)
                        && let Some((cmin, _)) = fn_arity.get_mut(&pf.id)
                        && pmin < *cmin
                    {
                        *cmin = pmin;
                        changed = true;
                    }
                }
                for pm in &pending.methods {
                    if pm.mod_idx != child_mod {
                        continue;
                    }
                    let Some(mname) = &pm.decl.name else {
                        continue;
                    };
                    let parent_owner = pm
                        .enclosing_datatype
                        .and_then(|cid| ctx.program.refined_type_parents.get(&cid).copied())
                        .or(pm.enclosing_datatype);
                    if let Some(&pid) = m_by_key
                        .get(&(parent_mod, parent_owner, mname.name.as_str()))
                        .or_else(|| m_by_key.get(&(parent_mod, None, mname.name.as_str())))
                        && let Some(&(pmin, _)) = method_arity.get(&pid)
                        && let Some((cmin, _)) = method_arity.get_mut(&pm.id)
                        && pmin < *cmin
                    {
                        *cmin = pmin;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }

        let mut ctor_arity: HashMap<(DefId, usize), (usize, usize)> = HashMap::new();
        for dt in &ctx.program.datatypes {
            for (cidx, c) in dt.ctors.iter().enumerate() {
                ctor_arity.insert((dt.id, cidx), (c.params.len(), c.params.len()));
            }
        }
        for pd in &pending.datatypes {
            for (cidx, c) in pd.decl.ctors.iter().enumerate() {
                let max = c.params.len();
                let min = c.params.iter().filter(|p| p.default.is_none()).count();
                ctor_arity.insert((pd.id, cidx), (min, max));
            }
        }

        let mut lambdas_with_reads = HashSet::new();
        for pf in &pending.functions {
            if let Some(body) = &pf.decl.body {
                collect_ast_lambdas_with_reads(body, &mut lambdas_with_reads);
            }
            if let Some(bm) = &pf.decl.by_method {
                collect_stmt_lambdas_with_reads(&bm.stmts, &mut lambdas_with_reads);
            }
        }
        for pm in &pending.methods {
            if let Some(body) = &pm.decl.body {
                collect_stmt_lambdas_with_reads(&body.stmts, &mut lambdas_with_reads);
            }
        }

        let mut ghost_consts = HashSet::new();
        let mut extern_consts = HashSet::new();
        for pc in &pending.consts {
            if pc.decl.is_ghost {
                ghost_consts.insert(pc.id);
            }
            if has_attr(&pc.decl.attrs, "extern") {
                extern_consts.insert(pc.id);
            }
        }
        let mut ghost_methods = HashSet::new();
        for pm in &pending.methods {
            if pm.decl.is_ghost {
                ghost_methods.insert(pm.id);
            }
        }

        let mut ghost_ctors = HashSet::new();
        let mut ghost_ctor_params: HashMap<(DefId, usize), Vec<bool>> = HashMap::new();
        let mut ghost_dt_fields: HashMap<(DefId, String), bool> = HashMap::new();
        let mut type_param_reqs: HashMap<DefId, Vec<ParamBounds>> = HashMap::new();

        for pd in &pending.datatypes {
            for (cidx, c) in pd.decl.ctors.iter().enumerate() {
                if c.is_ghost {
                    ghost_ctors.insert((pd.id, cidx));
                }
                let p_ghosts: Vec<bool> =
                    c.params.iter().map(|p| c.is_ghost || p.is_ghost).collect();
                for p in &c.params {
                    if let Some(n) = &p.name {
                        let entry = ghost_dt_fields
                            .entry((pd.id, n.name.clone()))
                            .or_insert(true);
                        *entry &= c.is_ghost || p.is_ghost;
                    }
                }
                ghost_ctor_params.insert((pd.id, cidx), p_ghosts);
            }
            type_param_reqs.insert(pd.id, extract_tp_reqs(&pd.decl.type_params));
        }
        for pc in &pending.classes {
            type_param_reqs.insert(pc.id, extract_tp_reqs(&pc.decl.type_params));
        }
        for pt in &pending.traits {
            type_param_reqs.insert(pt.id, extract_tp_reqs(&pt.decl.type_params));
        }
        for ps in &pending.subsets {
            type_param_reqs.insert(ps.id, extract_tp_reqs(&ps.decl.type_params));
        }
        for it in &pending.iterators {
            type_param_reqs.insert(it.class_id, extract_tp_reqs(&it.decl.type_params));
        }

        let mut opaque_chars = HashMap::new();
        let synonyms = pending.types.iter().map(|t| (t.id, &t.decl));
        let subsets = pending.subsets.iter().map(|t| (t.id, &t.decl));
        let opaques = pending.opaques.iter().map(|t| (t.id, &t.decl));
        for (id, decl) in synonyms.chain(subsets).chain(opaques) {
            let cs = &decl.characteristics;
            opaque_chars.insert(
                id,
                TypeCharReq {
                    eq: cs.contains(&TypeCharacteristic::Equality),
                    auto_init: cs.contains(&TypeCharacteristic::AutoInit),
                    nonempty: cs.contains(&TypeCharacteristic::NonEmpty),
                    no_ref: cs.contains(&TypeCharacteristic::NoReference),
                },
            );
        }
        for po in &pending.opaques {
            type_param_reqs.insert(po.id, extract_tp_reqs(&po.decl.type_params));
        }

        let mut fn_is_ghost = HashMap::new();
        let mut fn_has_ghost_param = HashSet::new();
        let mut explicit_ghost_fn: HashMap<DefId, bool> = HashMap::new();
        for pf in &pending.functions {
            explicit_ghost_fn.insert(pf.id, pf.decl.is_ghost);
            if pf.decl.params.iter().any(|p| p.is_ghost) {
                fn_has_ghost_param.insert(pf.id);
            }
            type_param_reqs.insert(pf.id, extract_tp_reqs(&pf.decl.type_params));
        }
        for pm in &pending.methods {
            type_param_reqs.insert(pm.id, extract_tp_reqs(&pm.decl.type_params));
        }

        let mut explicit_tp_ids = HashSet::new();
        let mut tp_chars = HashMap::new();
        for f in &ctx.program.functions {
            populate_tp_meta(
                ctx,
                f.id,
                &f.type_params,
                &mut type_param_reqs,
                &mut tp_chars,
                &mut explicit_tp_ids,
            );
            let explicit_ghost = explicit_ghost_fn.get(&f.id).copied().unwrap_or(false);
            let is_ghost = is_function_ghost(f, explicit_ghost, opts.function_syntax);
            fn_is_ghost.insert(f.id, is_ghost);
        }
        for m in &ctx.program.methods {
            populate_tp_meta(
                ctx,
                m.id,
                &m.type_params,
                &mut type_param_reqs,
                &mut tp_chars,
                &mut explicit_tp_ids,
            );
        }
        for dt in &ctx.program.datatypes {
            populate_tp_meta(
                ctx,
                dt.id,
                &dt.type_params,
                &mut type_param_reqs,
                &mut tp_chars,
                &mut explicit_tp_ids,
            );
        }
        for c in &ctx.program.classes {
            populate_tp_meta(
                ctx,
                c.id,
                &c.type_params,
                &mut type_param_reqs,
                &mut tp_chars,
                &mut explicit_tp_ids,
            );
        }
        for t in &ctx.program.traits {
            populate_tp_meta(
                ctx,
                t.id,
                &t.type_params,
                &mut type_param_reqs,
                &mut tp_chars,
                &mut explicit_tp_ids,
            );
        }
        for s in &ctx.program.subsets {
            populate_tp_meta(
                ctx,
                s.id,
                &s.type_params,
                &mut type_param_reqs,
                &mut tp_chars,
                &mut explicit_tp_ids,
            );
        }
        for o in &ctx.program.opaques {
            populate_tp_meta(
                ctx,
                o.id,
                &o.type_params,
                &mut type_param_reqs,
                &mut tp_chars,
                &mut explicit_tp_ids,
            );
        }

        let mut class_has_ctor = HashSet::new();
        for c in &ctx.program.classes {
            if c.methods.iter().any(|&mid| {
                ctx.method(mid)
                    .is_some_and(|m| m.kind == MethodKind::Constructor)
            }) {
                class_has_ctor.insert(c.id);
            }
        }

        let mut subset_witness = HashMap::new();
        for ps in &pending.subsets {
            if let Some(TypeSynonymRhs::Subset { witness, .. }) = &ps.decl.rhs {
                subset_witness.insert(ps.id, WitnessKind::from_ast((**witness).as_ref()));
            }
        }
        let mut newtype_witness = HashMap::new();
        for pn in &pending.newtypes {
            newtype_witness.insert(pn.id, WitnessKind::from_ast(pn.decl.witness.as_ref()));
        }

        let trait_extends: HashMap<DefId, Vec<DefId>> = ctx
            .program
            .traits
            .iter()
            .map(|t| (t.id, collect_trait_ids(&t.extends)))
            .collect();
        let class_extends: HashMap<DefId, Vec<DefId>> = ctx
            .program
            .classes
            .iter()
            .map(|c| (c.id, collect_trait_ids(&c.extends)))
            .collect();
        let datatype_extends: HashMap<DefId, Vec<DefId>> = ctx
            .program
            .datatypes
            .iter()
            .map(|d| (d.id, collect_trait_ids(&d.extends)))
            .collect();
        let newtype_extends: HashMap<DefId, Vec<DefId>> = ctx
            .program
            .newtypes
            .iter()
            .map(|n| (n.id, collect_trait_ids(&n.extends)))
            .collect();

        let mut subset_bounds = HashMap::new();
        for st in &ctx.program.subsets {
            let mut has_lo = matches!(st.base.unwrap_newtype_and_subset_base(), Ty::Nat);
            let mut has_hi = false;
            check_bound_expr(
                st.binder.id,
                &st.base,
                &st.constraint,
                &mut has_lo,
                &mut has_hi,
            );
            if has_lo || has_hi {
                subset_bounds.insert(st.id, (has_lo, has_hi));
            }
        }
        let mut newtype_bounds = HashMap::new();
        for nt in &ctx.program.newtypes {
            let mut has_lo = matches!(nt.base.unwrap_newtype_and_subset_base(), Ty::Nat);
            let mut has_hi = false;
            if let (Some(b), Some(c)) = (&nt.binder, &nt.constraint) {
                check_bound_expr(b.id, &nt.base, c, &mut has_lo, &mut has_hi);
            }
            if has_lo || has_hi {
                newtype_bounds.insert(nt.id, (has_lo, has_hi));
            }
        }
        loop {
            let mut changed = false;
            for st in &ctx.program.subsets {
                let inherited = match &st.base {
                    Ty::Subset { id: bid, .. } => subset_bounds.get(bid).copied(),
                    Ty::Newtype { id: bid, .. } => newtype_bounds.get(bid).copied(),
                    _ => None,
                };
                if let Some((lo, hi)) = inherited {
                    let cur = subset_bounds.entry(st.id).or_insert((false, false));
                    let next = (cur.0 | lo, cur.1 | hi);
                    if next != *cur {
                        *cur = next;
                        changed = true;
                    }
                }
            }
            for nt in &ctx.program.newtypes {
                let inherited = match &nt.base {
                    Ty::Newtype { id: bid, .. } => newtype_bounds.get(bid).copied(),
                    Ty::Subset { id: bid, .. } => subset_bounds.get(bid).copied(),
                    _ => None,
                };
                if let Some((lo, hi)) = inherited {
                    let cur = newtype_bounds.entry(nt.id).or_insert((false, false));
                    let next = (cur.0 | lo, cur.1 | hi);
                    if next != *cur {
                        *cur = next;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }

        let mut domain_bounded_spans = HashSet::new();
        for pf in &pending.functions {
            if !is_inc(pending, pf.decl.span) {
                if let Some(b) = &pf.decl.body {
                    collect_ast_domain_binders(b, &mut domain_bounded_spans);
                }
                if let Some(bm) = &pf.decl.by_method {
                    collect_stmt_domain_binders(&bm.stmts, &mut domain_bounded_spans);
                }
            }
        }
        for pm in &pending.methods {
            if !is_inc(pending, pm.decl.span)
                && let Some(b) = &pm.decl.body
            {
                collect_stmt_domain_binders(&b.stmts, &mut domain_bounded_spans);
            }
        }
        for pc in &pending.consts {
            if !is_inc(pending, pc.decl.span)
                && let Some(init) = &pc.decl.init
            {
                collect_ast_domain_binders(init, &mut domain_bounded_spans);
            }
        }

        let mut inferred_eq_tps = HashSet::new();
        for f in &ctx.program.functions {
            for p in &f.params {
                collect_eq_tps_from_ty(&p.ty, &mut inferred_eq_tps);
            }
            collect_eq_tps_from_ty(&f.return_ty, &mut inferred_eq_tps);
        }
        for m in &ctx.program.methods {
            for p in &m.params {
                collect_eq_tps_from_ty(&p.ty, &mut inferred_eq_tps);
            }
            for r in &m.returns {
                collect_eq_tps_from_ty(&r.ty, &mut inferred_eq_tps);
            }
        }

        let mut ghost_ite_ifs = HashMap::new();
        let mut such_that_collector = SuchThatEqCollector {
            spans: HashSet::new(),
        };
        for f in &ctx.program.functions {
            if !is_inc(pending, f.span)
                && f.by_method.is_none()
                && !fn_is_ghost.get(&f.id).copied().unwrap_or(false)
                && let Some(body) = &f.body
            {
                let empty_ok = HashSet::new();
                collect_ghost_ite_ifs(f, &empty_ok, body, &mut ghost_ite_ifs);
            }
            if !is_inc(pending, f.span) {
                if let Some(body) = &f.body {
                    such_that_collector.visit_expr(body);
                }
                if let Some(bm) = &f.by_method {
                    for s in bm {
                        such_that_collector.visit_stmt(s);
                    }
                }
            }
        }
        for m in &ctx.program.methods {
            if !is_inc(pending, m.span)
                && let Some(body) = &m.body
            {
                for s in body {
                    such_that_collector.visit_stmt(s);
                }
            }
        }
        for c in &ctx.program.consts {
            if !is_inc(pending, c.span)
                && let Some(init) = &c.init
            {
                such_that_collector.visit_expr(init);
            }
        }

        let mut ghost_constraint_types = HashSet::new();
        for st in &ctx.program.subsets {
            if constraint_expr_uses_ghost(
                ctx,
                &ghost_consts,
                &fn_is_ghost,
                &ghost_ctors,
                &ghost_dt_fields,
                &st.constraint,
            ) {
                ghost_constraint_types.insert(st.id);
            }
        }
        for nt in &ctx.program.newtypes {
            if let Some(c) = &nt.constraint
                && constraint_expr_uses_ghost(
                    ctx,
                    &ghost_consts,
                    &fn_is_ghost,
                    &ghost_ctors,
                    &ghost_dt_fields,
                    c,
                )
            {
                ghost_constraint_types.insert(nt.id);
            }
        }

        Self {
            fn_arity,
            method_arity,
            ctor_arity,
            lambdas_with_reads,
            ghost_consts,
            extern_consts,
            ghost_methods,
            ghost_ctors,
            ghost_ctor_params,
            ghost_dt_fields,
            fn_is_ghost,
            fn_has_ghost_param,
            class_has_ctor,
            type_param_reqs,
            tp_chars,
            opaque_chars,
            datatype_rules: DatatypeRules::new(&ctx.program, opts.general_traits, |id| {
                matches!(
                    subset_witness.get(&id),
                    Some(WitnessKind::Compiled | WitnessKind::Ghost)
                )
            }),
            subset_witness,
            ghost_frames: RefCell::default(),
            newtype_witness,
            subset_bounds,
            newtype_bounds,
            domain_bounded_spans,
            inferred_eq_tps,
            explicit_tp_ids,
            ghost_ite_ifs,
            such_that_eq_spans: such_that_collector.spans,
            trait_extends,
            class_extends,
            datatype_extends,
            newtype_extends,
            ghost_constraint_types,
        }
    }
}

fn is_function_ghost(f: &FunctionHir, explicit_ghost: bool, syntax: FunctionSyntax) -> bool {
    if f.by_method.is_some() {
        return false;
    }
    match syntax {
        FunctionSyntax::V4 | FunctionSyntax::ExperimentalDefaultCompiled => {
            explicit_ghost
                || matches!(
                    f.kind,
                    FunctionKind::LeastPredicate
                        | FunctionKind::GreatestPredicate
                        | FunctionKind::TwostateFunction
                        | FunctionKind::TwostatePredicate
                )
        }
        FunctionSyntax::ExperimentalPredicateAlwaysGhost => {
            explicit_ghost
                || matches!(
                    f.kind,
                    FunctionKind::Predicate
                        | FunctionKind::LeastPredicate
                        | FunctionKind::GreatestPredicate
                        | FunctionKind::TwostateFunction
                        | FunctionKind::TwostatePredicate
                )
        }
        FunctionSyntax::V3
        | FunctionSyntax::Migration3To4
        | FunctionSyntax::ExperimentalDefaultGhost => !matches!(
            f.kind,
            FunctionKind::FunctionMethod | FunctionKind::PredicateMethod
        ),
    }
}

fn constraint_expr_uses_ghost(
    ctx: &ResolverCtx,
    ghost_consts: &HashSet<DefId>,
    fn_is_ghost: &HashMap<DefId, bool>,
    ghost_ctors: &HashSet<(DefId, usize)>,
    ghost_dt_fields: &HashMap<(DefId, String), bool>,
    expr: &TypedExpr,
) -> bool {
    struct GhostRefFinder<'a> {
        ctx: &'a ResolverCtx,
        ghost_consts: &'a HashSet<DefId>,
        fn_is_ghost: &'a HashMap<DefId, bool>,
        ghost_ctors: &'a HashSet<(DefId, usize)>,
        ghost_dt_fields: &'a HashMap<(DefId, String), bool>,
        found: bool,
    }
    impl HirVisitor for GhostRefFinder<'_> {
        fn visit_expr(&mut self, expr: &TypedExpr) {
            if self.found {
                return;
            }
            match &expr.kind {
                TypedExprKind::ConstRef(cid, _, _, _) if self.ghost_consts.contains(cid) => {
                    self.found = true;
                }
                TypedExprKind::FunctionCall { func, .. }
                    if self.fn_is_ghost.get(func).copied().unwrap_or(false) =>
                {
                    self.found = true;
                }
                TypedExprKind::DatatypeCtor {
                    datatype, ctor_idx, ..
                } if self.ghost_ctors.contains(&(*datatype, *ctor_idx)) => {
                    self.found = true;
                }
                TypedExprKind::DatatypeDestructor {
                    datatype,
                    field_name,
                    ..
                } if self
                    .ghost_dt_fields
                    .get(&(*datatype, field_name.clone()))
                    .copied()
                    .unwrap_or(false) =>
                {
                    self.found = true;
                }
                TypedExprKind::FieldRead {
                    receiver,
                    owner,
                    field,
                } if is_field_ghost_in_constraint(
                    self.ctx,
                    self.ghost_consts,
                    self.ghost_dt_fields,
                    &receiver.ty,
                    *owner,
                    field,
                ) =>
                {
                    self.found = true;
                }
                TypedExprKind::Old { .. }
                | TypedExprKind::Fresh { .. }
                | TypedExprKind::Allocated(_)
                | TypedExprKind::Assigned(_)
                | TypedExprKind::Unchanged { .. } => {
                    self.found = true;
                }
                _ => walk_expr(self, expr),
            }
        }
    }
    let mut finder = GhostRefFinder {
        ctx,
        ghost_consts,
        fn_is_ghost,
        ghost_ctors,
        ghost_dt_fields,
        found: false,
    };
    finder.visit_expr(expr);
    finder.found
}

fn is_field_ghost_in_constraint(
    ctx: &ResolverCtx,
    ghost_consts: &HashSet<DefId>,
    ghost_dt_fields: &HashMap<(DefId, String), bool>,
    ty: &Ty,
    owner: Option<DefId>,
    field: &str,
) -> bool {
    let mut visited = HashSet::new();
    if is_field_ghost_in_ty(ctx, ghost_consts, ghost_dt_fields, ty, field, &mut visited) {
        return true;
    }
    owner.is_some_and(|oid| {
        if let Some(c) = ctx.class_decl(oid) {
            return c.fields.iter().any(|f| f.name == field && f.is_ghost)
                || c.consts.iter().any(|&cid| {
                    ctx.const_decl(cid)
                        .is_some_and(|cn| cn.name == field && ghost_consts.contains(&cid))
                });
        }
        if let Some(t) = ctx.trait_decl(oid) {
            return t.fields.iter().any(|f| f.name == field && f.is_ghost)
                || t.consts.iter().any(|&cid| {
                    ctx.const_decl(cid)
                        .is_some_and(|cn| cn.name == field && ghost_consts.contains(&cid))
                });
        }
        false
    })
}

fn is_field_ghost_in_ty(
    ctx: &ResolverCtx,
    ghost_consts: &HashSet<DefId>,
    ghost_dt_fields: &HashMap<(DefId, String), bool>,
    ty: &Ty,
    field: &str,
    visited: &mut HashSet<DefId>,
) -> bool {
    match ty.unwrap_subset_base() {
        Ty::Class { id, .. } => {
            if !visited.insert(*id) {
                return false;
            }
            ctx.class_decl(*id).is_some_and(|c| {
                c.fields.iter().find(|f| f.name == field).map_or_else(
                    || {
                        c.consts.iter().any(|&cid| {
                            ctx.const_decl(cid)
                                .is_some_and(|cn| cn.name == field && ghost_consts.contains(&cid))
                        }) || c.extends.iter().any(|ext| {
                            is_field_ghost_in_ty(
                                ctx,
                                ghost_consts,
                                ghost_dt_fields,
                                ext,
                                field,
                                visited,
                            )
                        })
                    },
                    |f| f.is_ghost,
                )
            })
        }
        Ty::Trait { id, .. } => {
            if !visited.insert(*id) {
                return false;
            }
            ctx.trait_decl(*id).is_some_and(|t| {
                t.fields.iter().find(|f| f.name == field).map_or_else(
                    || {
                        t.consts.iter().any(|&cid| {
                            ctx.const_decl(cid)
                                .is_some_and(|cn| cn.name == field && ghost_consts.contains(&cid))
                        }) || t.extends.iter().any(|ext| {
                            is_field_ghost_in_ty(
                                ctx,
                                ghost_consts,
                                ghost_dt_fields,
                                ext,
                                field,
                                visited,
                            )
                        })
                    },
                    |f| f.is_ghost,
                )
            })
        }
        Ty::Datatype { id, .. } => ghost_dt_fields
            .get(&(*id, field.to_owned()))
            .copied()
            .unwrap_or(false),
        _ => false,
    }
}

fn collect_ast_lambdas_with_reads(expr: &Expr, out: &mut HashSet<Span>) {
    match expr {
        Expr::Lambda {
            specs, body, span, ..
        } => {
            if specs
                .iter()
                .any(|sp| matches!(sp, SpecClause::Reads { .. }))
            {
                out.insert(*span);
            }
            for sp in specs {
                if let SpecClause::Requires { expr: r, .. } = sp {
                    collect_ast_lambdas_with_reads(r, out);
                }
            }
            collect_ast_lambdas_with_reads(body, out);
        }
        Expr::Apply { callee, args, .. } | Expr::Call { callee, args, .. } => {
            collect_ast_lambdas_with_reads(callee, out);
            for a in args {
                collect_ast_lambdas_with_reads(a, out);
            }
        }
        Expr::Binary { left, right, .. } => {
            collect_ast_lambdas_with_reads(left, out);
            collect_ast_lambdas_with_reads(right, out);
        }
        Expr::Unary { expr: e, .. }
        | Expr::Old { expr: e, .. }
        | Expr::Fresh { expr: e, .. }
        | Expr::Cardinality(e, _)
        | Expr::Paren(e, _)
        | Expr::Ghost(e, _)
        | Expr::As { expr: e, .. }
        | Expr::Is { expr: e, .. } => collect_ast_lambdas_with_reads(e, out),
        Expr::Member { receiver, .. } => collect_ast_lambdas_with_reads(receiver, out),
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            collect_ast_lambdas_with_reads(cond, out);
            collect_ast_lambdas_with_reads(then_branch, out);
            collect_ast_lambdas_with_reads(else_branch, out);
        }
        Expr::Let { rhs, body, .. } => {
            for r in rhs {
                collect_ast_lambdas_with_reads(r, out);
            }
            collect_ast_lambdas_with_reads(body, out);
        }
        Expr::Match {
            scrutinee, cases, ..
        } => {
            collect_ast_lambdas_with_reads(scrutinee, out);
            for c in cases {
                collect_ast_lambdas_with_reads(&c.body, out);
            }
        }
        Expr::Tuple(es, _)
        | Expr::SeqDisplay(es, _)
        | Expr::SetDisplay { elems: es, .. }
        | Expr::MultisetDisplay { elems: es, .. } => {
            for e in es {
                collect_ast_lambdas_with_reads(e, out);
            }
        }
        Expr::StmtExpr { stmt, expr, .. } => {
            collect_stmt_lambdas_with_reads(std::slice::from_ref(stmt.as_ref()), out);
            collect_ast_lambdas_with_reads(expr, out);
        }
        _ => {}
    }
}

fn collect_stmt_lambdas_with_reads(stmts: &[Stmt], out: &mut HashSet<Span>) {
    for s in stmts {
        match s {
            Stmt::Block(b)
            | Stmt::While { body: Some(b), .. }
            | Stmt::For { body: Some(b), .. }
            | Stmt::Forall { body: Some(b), .. }
            | Stmt::Opaque { body: b, .. } => collect_stmt_lambdas_with_reads(&b.stmts, out),
            Stmt::VarDecl {
                init: Some(VarInit::Assign(rhs)),
                ..
            }
            | Stmt::Assign { rhs, .. } => {
                for r in rhs {
                    match r {
                        AssignRhs::Expr(e) | AssignRhs::BindOrReturn(e) => {
                            collect_ast_lambdas_with_reads(e, out);
                        }
                        AssignRhs::Expect { expr, msg, .. } => {
                            collect_ast_lambdas_with_reads(expr, out);
                            if let Some(m) = msg {
                                collect_ast_lambdas_with_reads(m, out);
                            }
                        }
                        AssignRhs::New { .. } | AssignRhs::Havoc(_) => {}
                    }
                }
            }
            Stmt::CallOrExpr { expr: e, .. } | Stmt::Assume { expr: e, .. } => {
                collect_ast_lambdas_with_reads(e, out);
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                if let Some(c) = cond {
                    collect_ast_lambdas_with_reads(c, out);
                }
                collect_stmt_lambdas_with_reads(&then_branch.stmts, out);
                if let Some(eb) = else_branch {
                    collect_stmt_lambdas_with_reads(std::slice::from_ref(eb.as_ref()), out);
                }
            }
            Stmt::Match { cases, .. } => {
                for c in cases {
                    collect_stmt_lambdas_with_reads(&c.body, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_eq_tps_from_ty(ty: &Ty, out: &mut HashSet<u32>) {
    match ty {
        Ty::Set(t) | Ty::MultiSet(t) => {
            if let Ty::TypeParam { id, .. } = t.unwrap_subset_base() {
                out.insert(*id);
            }
            collect_eq_tps_from_ty(t, out);
        }
        Ty::Map(k, v) => {
            if let Ty::TypeParam { id, .. } = k.unwrap_subset_base() {
                out.insert(*id);
            }
            collect_eq_tps_from_ty(k, out);
            collect_eq_tps_from_ty(v, out);
        }
        Ty::Seq(t) | Ty::ISet(t) | Ty::Array { elem: t, .. } | Ty::Newtype { base: t, .. } => {
            collect_eq_tps_from_ty(t, out);
        }
        Ty::IMap(k, v) => {
            collect_eq_tps_from_ty(k, out);
            collect_eq_tps_from_ty(v, out);
        }
        Ty::Tuple(es) => {
            for e in es {
                collect_eq_tps_from_ty(e, out);
            }
        }
        Ty::Datatype { args, .. }
        | Ty::Class { args, .. }
        | Ty::Trait { args, .. }
        | Ty::Opaque { args, .. } => {
            for a in args {
                collect_eq_tps_from_ty(a, out);
            }
        }
        Ty::Subset { base, args, .. } => {
            collect_eq_tps_from_ty(base, out);
            for a in args {
                collect_eq_tps_from_ty(a, out);
            }
        }
        Ty::Arrow { params, ret, .. } => {
            for p in params {
                collect_eq_tps_from_ty(p, out);
            }
            collect_eq_tps_from_ty(ret, out);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_lines)]
fn collect_ast_domain_binders(expr: &Expr, out: &mut HashSet<Span>) {
    match expr {
        Expr::SetComprehension {
            binders,
            range,
            term,
            map_val,
            ..
        } => {
            for b in binders {
                if b.domain.is_some() {
                    out.insert(b.span);
                    out.insert(b.name.span);
                }
                if let Some(d) = &b.domain {
                    collect_ast_domain_binders(d, out);
                }
            }
            if let Some(r) = range {
                collect_ast_domain_binders(r, out);
            }
            if let Some(t) = term {
                collect_ast_domain_binders(t, out);
            }
            if let Some(mv) = map_val {
                collect_ast_domain_binders(mv, out);
            }
        }
        Expr::Quantifier {
            binders,
            range,
            body,
            ..
        } => {
            for b in binders {
                if b.domain.is_some() {
                    out.insert(b.span);
                    out.insert(b.name.span);
                }
                if let Some(d) = &b.domain {
                    collect_ast_domain_binders(d, out);
                }
            }
            if let Some(r) = range {
                collect_ast_domain_binders(r, out);
            }
            collect_ast_domain_binders(body, out);
        }
        Expr::Binary { left, right, .. } => {
            collect_ast_domain_binders(left, out);
            collect_ast_domain_binders(right, out);
        }
        Expr::Unary { expr: e, .. }
        | Expr::Paren(e, _)
        | Expr::Ghost(e, _)
        | Expr::As { expr: e, .. }
        | Expr::Is { expr: e, .. }
        | Expr::Old { expr: e, .. }
        | Expr::Fresh { expr: e, .. }
        | Expr::Cardinality(e, _) => collect_ast_domain_binders(e, out),
        Expr::Apply { callee, args, .. } | Expr::Call { callee, args, .. } => {
            collect_ast_domain_binders(callee, out);
            for a in args {
                collect_ast_domain_binders(a, out);
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            collect_ast_domain_binders(cond, out);
            collect_ast_domain_binders(then_branch, out);
            collect_ast_domain_binders(else_branch, out);
        }
        Expr::Let { rhs, body, .. } => {
            for r in rhs {
                collect_ast_domain_binders(r, out);
            }
            collect_ast_domain_binders(body, out);
        }
        Expr::Match {
            scrutinee, cases, ..
        } => {
            collect_ast_domain_binders(scrutinee, out);
            for c in cases {
                collect_ast_domain_binders(&c.body, out);
            }
        }
        Expr::Lambda { specs, body, .. } => {
            for sp in specs {
                if let SpecClause::Requires { expr: r, .. } = sp {
                    collect_ast_domain_binders(r, out);
                }
            }
            collect_ast_domain_binders(body, out);
        }
        Expr::Tuple(es, _)
        | Expr::SeqDisplay(es, _)
        | Expr::SetDisplay { elems: es, .. }
        | Expr::MultisetDisplay { elems: es, .. } => {
            for e in es {
                collect_ast_domain_binders(e, out);
            }
        }
        Expr::StmtExpr { stmt, expr, .. } => {
            collect_stmt_domain_binders(std::slice::from_ref(stmt.as_ref()), out);
            collect_ast_domain_binders(expr, out);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_lines)]
fn collect_stmt_domain_binders(stmts: &[Stmt], out: &mut HashSet<Span>) {
    for s in stmts {
        match s {
            Stmt::Block(b) => collect_stmt_domain_binders(&b.stmts, out),
            Stmt::VarDecl {
                init: Some(VarInit::Assign(rhs)),
                ..
            }
            | Stmt::Assign { rhs, .. } => {
                for r in rhs {
                    match r {
                        AssignRhs::Expr(e) | AssignRhs::BindOrReturn(e) => {
                            collect_ast_domain_binders(e, out);
                        }
                        AssignRhs::Expect { expr, msg, .. } => {
                            collect_ast_domain_binders(expr, out);
                            if let Some(m) = msg {
                                collect_ast_domain_binders(m, out);
                            }
                        }
                        _ => {}
                    }
                }
            }
            Stmt::VarDecl {
                init: Some(VarInit::SuchThat { pred, .. }),
                ..
            } => collect_ast_domain_binders(pred, out),
            Stmt::Forall {
                binders,
                range,
                ensures,
                body,
                ..
            } => {
                for b in binders {
                    if b.domain.is_some() {
                        out.insert(b.span);
                        out.insert(b.name.span);
                    }
                    if let Some(d) = &b.domain {
                        collect_ast_domain_binders(d, out);
                    }
                }
                if let Some(r) = range {
                    collect_ast_domain_binders(r, out);
                }
                for (_, e) in ensures {
                    collect_ast_domain_binders(e, out);
                }
                if let Some(b) = body {
                    collect_stmt_domain_binders(&b.stmts, out);
                }
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => {
                if let Some(c) = cond {
                    collect_ast_domain_binders(c, out);
                }
                collect_stmt_domain_binders(&then_branch.stmts, out);
                if let Some(eb) = else_branch {
                    collect_stmt_domain_binders(std::slice::from_ref(eb.as_ref()), out);
                }
            }
            Stmt::While { cond, body, .. } => {
                if let Some(c) = cond {
                    collect_ast_domain_binders(c, out);
                }
                if let Some(b) = body {
                    collect_stmt_domain_binders(&b.stmts, out);
                }
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    collect_ast_domain_binders(a, out);
                }
            }
            Stmt::For { body: Some(b), .. } | Stmt::Opaque { body: b, .. } => {
                collect_stmt_domain_binders(&b.stmts, out);
            }
            Stmt::Match {
                scrutinee, cases, ..
            } => {
                collect_ast_domain_binders(scrutinee, out);
                for c in cases {
                    collect_stmt_domain_binders(&c.body, out);
                }
            }
            Stmt::Expect { expr, msg, .. } => {
                collect_ast_domain_binders(expr, out);
                if let Some(m) = msg {
                    collect_ast_domain_binders(m, out);
                }
            }
            Stmt::Assert { expr, by_block, .. } | Stmt::CallOrExpr { expr, by_block, .. } => {
                collect_ast_domain_binders(expr, out);
                if let Some(b) = by_block {
                    collect_stmt_domain_binders(&b.stmts, out);
                }
            }
            Stmt::IfCase { cases, .. } => {
                for (_, cond, body, _) in cases {
                    collect_ast_domain_binders(cond, out);
                    collect_stmt_domain_binders(body, out);
                }
            }
            Stmt::Label { stmt: inner, .. } => {
                collect_stmt_domain_binders(std::slice::from_ref(inner.as_ref()), out);
            }
            Stmt::Assume { expr, .. } => {
                collect_ast_domain_binders(expr, out);
            }
            Stmt::Return { values, .. } => {
                for v in values {
                    collect_ast_domain_binders(v, out);
                }
            }
            _ => {}
        }
    }
}

fn expr_reduces_to_self_tail_call(
    f: &FunctionHir,
    ok_locals: &HashSet<LocalId>,
    expr: &TypedExpr,
) -> bool {
    match &expr.kind {
        TypedExprKind::Local(id, _) => ok_locals.contains(id),
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            ..
        } if *func == f.id => {
            (f.is_static
                || receiver
                    .as_deref()
                    .is_none_or(|r| matches!(r.kind, TypedExprKind::This)))
                && args.len() == f.params.len()
                && f.params.iter().zip(args).all(|(p, a)| {
                    p.is_ghost || matches!(&a.kind, TypedExprKind::Local(aid, _) if *aid == p.id)
                })
        }
        TypedExprKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            expr_reduces_to_self_tail_call(f, ok_locals, then_branch)
                && expr_reduces_to_self_tail_call(f, ok_locals, else_branch)
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            let mut next_ok = ok_locals.clone();
            for (idx, v) in vars.iter().enumerate() {
                if rhs
                    .get(idx)
                    .is_some_and(|r| expr_reduces_to_self_tail_call(f, ok_locals, r))
                {
                    next_ok.insert(v.id);
                }
            }
            expr_reduces_to_self_tail_call(f, &next_ok, body)
        }
        TypedExprKind::StmtExpr { expr: inner, .. } => {
            expr_reduces_to_self_tail_call(f, ok_locals, inner)
        }
        _ => false,
    }
}

fn collect_ghost_ite_ifs(
    f: &FunctionHir,
    ok_locals: &HashSet<LocalId>,
    expr: &TypedExpr,
    out: &mut HashMap<Span, (bool, bool)>,
) {
    match &expr.kind {
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            let mut next_ok = ok_locals.clone();
            for (idx, v) in vars.iter().enumerate() {
                if rhs
                    .get(idx)
                    .is_some_and(|r| expr_reduces_to_self_tail_call(f, ok_locals, r))
                {
                    next_ok.insert(v.id);
                }
            }
            collect_ghost_ite_ifs(f, &next_ok, body, out);
        }
        TypedExprKind::StmtExpr { expr: inner, .. } => {
            collect_ghost_ite_ifs(f, ok_locals, inner, out);
        }
        TypedExprKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            let then_ok = expr_reduces_to_self_tail_call(f, ok_locals, then_branch);
            let else_ok = expr_reduces_to_self_tail_call(f, ok_locals, else_branch);
            if then_ok || else_ok {
                out.insert(expr.span, (then_ok, else_ok));
            }
            if !then_ok {
                collect_ghost_ite_ifs(f, ok_locals, then_branch, out);
            }
            if !else_ok {
                collect_ghost_ite_ifs(f, ok_locals, else_branch, out);
            }
        }
        _ => {}
    }
}

struct SuchThatEqCollector {
    spans: HashSet<Span>,
}

impl HirVisitor for SuchThatEqCollector {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        if let TypedExprKind::Let {
            vars,
            is_such_that: true,
            rhs,
            ..
        } = &expr.kind
            && let Some(pred) = rhs.first()
        {
            let ids: Vec<LocalId> = vars.iter().map(|v| v.id).collect();
            mark_witness_eq_conjuncts(&ids, pred, &mut self.spans);
        }
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        match &stmt.kind {
            TypedStmtKind::VarDecl {
                vars,
                init:
                    Some(TypedVarInit::SuchThat {
                        predicate: pred, ..
                    }),
            } => {
                let ids: Vec<LocalId> = vars.iter().map(|v| v.id).collect();
                mark_witness_eq_conjuncts(&ids, pred, &mut self.spans);
            }
            TypedStmtKind::AssignSuchThat { lhs, predicate } => {
                let ids: Vec<LocalId> = lhs
                    .iter()
                    .filter_map(|l| match l {
                        crate::model::hir::TypedAssignLhs::Local(id, ..) => Some(*id),
                        _ => None,
                    })
                    .collect();
                mark_witness_eq_conjuncts(&ids, predicate, &mut self.spans);
            }
            _ => {}
        }
        walk_stmt(self, stmt);
    }
}

fn mark_witness_eq_conjuncts(ids: &[LocalId], expr: &TypedExpr, out: &mut HashSet<Span>) {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            mark_witness_eq_conjuncts(ids, left, out);
            mark_witness_eq_conjuncts(ids, right, out);
        }
        TypedExprKind::Binary {
            op: BinOp::Eq,
            left,
            right,
        } => {
            let left_ok = matches!(&left.kind, TypedExprKind::Local(id, _) if ids.contains(id) && !expr_mentions_local(right, *id));
            let right_ok = matches!(&right.kind, TypedExprKind::Local(id, _) if ids.contains(id) && !expr_mentions_local(left, *id));
            if left_ok || right_ok {
                out.insert(expr.span);
            }
        }
        _ => {}
    }
}

pub(super) fn is_local(expr: &TypedExpr, target: LocalId) -> bool {
    match &expr.kind {
        TypedExprKind::Local(id, _) => *id == target,
        TypedExprKind::Cast { expr: inner, .. } => is_local(inner, target),
        _ => false,
    }
}

pub(super) fn expr_mentions_local(expr: &TypedExpr, target: LocalId) -> bool {
    struct LocalFinder {
        target: LocalId,
        found: bool,
    }
    impl HirVisitor for LocalFinder {
        fn visit_expr(&mut self, expr: &TypedExpr) {
            if self.found {
                return;
            }
            if let TypedExprKind::Local(id, _) = &expr.kind
                && *id == self.target
            {
                self.found = true;
                return;
            }
            walk_expr(self, expr);
        }
    }
    let mut finder = LocalFinder {
        target,
        found: false,
    };
    finder.visit_expr(expr);
    finder.found
}

pub(super) fn check_bound_expr(
    var_id: LocalId,
    var_ty: &Ty,
    expr: &TypedExpr,
    has_lo: &mut bool,
    has_hi: &mut bool,
) -> bool {
    check_bound_expr_with_meta(None, var_id, var_ty, expr, has_lo, has_hi)
}

pub(super) fn expr_bounds_var(
    meta: &ValidationMeta,
    var_id: LocalId,
    var_ty: &Ty,
    expr: &TypedExpr,
) -> bool {
    let mut has_lo = matches!(var_ty.unwrap_subset_base(), Ty::Nat);
    let mut has_hi = false;
    if let Ty::Subset { id, .. } = var_ty
        && let Some(&(lo, hi)) = meta.subset_bounds.get(id)
    {
        has_lo |= lo;
        has_hi |= hi;
    }
    if let Ty::Newtype { id, .. } = var_ty
        && let Some(&(lo, hi)) = meta.newtype_bounds.get(id)
    {
        has_lo |= lo;
        has_hi |= hi;
    }
    check_bound_expr_with_meta(Some(meta), var_id, var_ty, expr, &mut has_lo, &mut has_hi)
        || (has_lo && has_hi)
}

pub(super) fn check_bound_expr_with_meta(
    meta: Option<&ValidationMeta>,
    var_id: LocalId,
    var_ty: &Ty,
    expr: &TypedExpr,
    has_lo: &mut bool,
    has_hi: &mut bool,
) -> bool {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            if check_bound_expr_with_meta(meta, var_id, var_ty, left, has_lo, has_hi)
                || check_bound_expr_with_meta(meta, var_id, var_ty, right, has_lo, has_hi)
            {
                return true;
            }
            *has_lo && *has_hi
        }
        TypedExprKind::Binary {
            op: BinOp::Or,
            left,
            right,
        } => meta.is_some_and(|m| {
            expr_bounds_var(m, var_id, var_ty, left) && expr_bounds_var(m, var_id, var_ty, right)
        }),
        TypedExprKind::Binary {
            op: BinOp::In,
            left,
            right,
        } => {
            is_local(left, var_id)
                && !matches!(right.ty.unwrap_subset_base(), Ty::ISet(_) | Ty::IMap(_, _))
        }
        TypedExprKind::Binary {
            op: BinOp::Eq,
            left,
            right,
        } => {
            (is_local(left, var_id) && !expr_mentions_local(right, var_id))
                || (is_local(right, var_id) && !expr_mentions_local(left, var_id))
        }
        TypedExprKind::Binary {
            op: rel_op @ (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge),
            left,
            right,
        } if is_compilable_int_range_ty(var_ty) => {
            update_rel_bounds(var_id, *rel_op, left, right, has_lo, has_hi);
            *has_lo && *has_hi
        }
        TypedExprKind::Binary {
            op: rel_op @ (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge),
            left,
            right,
        } if matches!(var_ty.unwrap_subset_base(), Ty::Set(_)) => match rel_op {
            BinOp::Le | BinOp::Lt => is_local(left, var_id) && !expr_mentions_local(right, var_id),
            BinOp::Ge | BinOp::Gt => is_local(right, var_id) && !expr_mentions_local(left, var_id),
            _ => false,
        },
        TypedExprKind::ChainedRel { first, ops } => {
            let mut prev = first.as_ref();
            for (op, next) in ops {
                match op {
                    BinOp::In => {
                        if is_local(prev, var_id)
                            && !matches!(next.ty.unwrap_subset_base(), Ty::ISet(_) | Ty::IMap(_, _))
                        {
                            return true;
                        }
                    }
                    BinOp::Eq => {
                        if (is_local(prev, var_id) && !expr_mentions_local(next, var_id))
                            || (is_local(next, var_id) && !expr_mentions_local(prev, var_id))
                        {
                            return true;
                        }
                    }
                    BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                        if is_compilable_int_range_ty(var_ty) =>
                    {
                        update_rel_bounds(var_id, *op, prev, next, has_lo, has_hi);
                        if *has_lo && *has_hi {
                            return true;
                        }
                    }
                    _ => {}
                }
                prev = next;
            }
            false
        }
        _ => false,
    }
}

fn is_compilable_int_range_ty(ty: &Ty) -> bool {
    matches!(
        ty.unwrap_newtype_and_subset_base(),
        Ty::Int | Ty::Nat | Ty::BitVec(_)
    )
}

fn update_rel_bounds(
    var_id: LocalId,
    op: BinOp,
    left: &TypedExpr,
    right: &TypedExpr,
    has_lo: &mut bool,
    has_hi: &mut bool,
) {
    let apply = |lhs_dir: i8, has_lo: &mut bool, has_hi: &mut bool| match (op, lhs_dir) {
        (BinOp::Lt | BinOp::Le, 1) | (BinOp::Gt | BinOp::Ge, -1) => *has_hi = true,
        (BinOp::Lt | BinOp::Le, -1) | (BinOp::Gt | BinOp::Ge, 1) => *has_lo = true,
        _ => {}
    };
    if let Some(dir) = linear_var_sign(left, var_id)
        && !expr_mentions_local(right, var_id)
    {
        apply(dir, has_lo, has_hi);
    }
    if let Some(dir) = linear_var_sign(right, var_id)
        && !expr_mentions_local(left, var_id)
    {
        // `right` is on the RHS of `op`, which flips the bound direction.
        apply(-dir, has_lo, has_hi);
    }
}

fn linear_var_sign(expr: &TypedExpr, target: LocalId) -> Option<i8> {
    match &expr.kind {
        TypedExprKind::Local(id, _) if *id == target => Some(1),
        TypedExprKind::Cast { expr: inner, .. } => linear_var_sign(inner, target),
        TypedExprKind::Unary {
            op: UnOp::Neg,
            expr: inner,
        } => linear_var_sign(inner, target).map(|s| -s),
        TypedExprKind::Binary {
            op: BinOp::Add,
            left,
            right,
        } => {
            if !expr_mentions_local(right, target) {
                linear_var_sign(left, target)
            } else if !expr_mentions_local(left, target) {
                linear_var_sign(right, target)
            } else {
                None
            }
        }
        TypedExprKind::Binary {
            op: BinOp::Sub,
            left,
            right,
        } => {
            if !expr_mentions_local(right, target) {
                linear_var_sign(left, target)
            } else if !expr_mentions_local(left, target) {
                linear_var_sign(right, target).map(|s| -s)
            } else {
                None
            }
        }
        _ => None,
    }
}
