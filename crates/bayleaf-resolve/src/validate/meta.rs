use std::collections::{HashMap, HashSet};

use bayleaf_core::{DafnyOptions, FunctionSyntax, Span};
use bayleaf_syntax::{
    AssignRhs, Attribute, BinOp, Expr, FunctionKind, MethodKind, SpecClause, Stmt,
    TypeCharacteristic, TypeParam, TypeSynonymRhs, VarInit, Witness,
};

use crate::model::datatypes::DatatypeRules;
use crate::model::hir::{
    FunctionHir, MethodHir, TypeParamHir, TypedExpr, TypedExprKind, TypedStmt, TypedStmtKind,
    TypedVarInit,
};
use crate::model::scope::{ResolverCtx, TypeDef};
use crate::model::types::{DefId, LocalId, Ty};
use crate::passes::decl_resolve::{ModuleSpans, PendingUnits};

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
    pub(super) datatype_rules: DatatypeRules,
    pub(super) newtype_witness: HashMap<DefId, WitnessKind>,
    pub(super) module_spans: ModuleSpans,
    /// The modules with errors from the stages before the ghost check.
    pub(super) failed_modules: HashSet<usize>,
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

fn declared_chars(characteristics: &[TypeCharacteristic]) -> TypeCharReq {
    TypeCharReq {
        eq: characteristics.contains(&TypeCharacteristic::Equality),
        auto_init: characteristics.contains(&TypeCharacteristic::AutoInit),
        nonempty: characteristics.contains(&TypeCharacteristic::NonEmpty),
        no_ref: characteristics.contains(&TypeCharacteristic::NoReference),
    }
}

fn extract_tp_reqs(tps: &[TypeParam]) -> Vec<ParamBounds> {
    tps.iter()
        .map(|tp| (declared_chars(&tp.characteristics), Vec::new()))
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
    /// Records the modules of `errors`, which come from a stage before the ghost check.
    pub(super) fn fail_modules(&mut self, errors: &[(Span, String)]) {
        let modules = errors
            .iter()
            .map(|(span, _)| self.module_spans.module_at(*span));
        self.failed_modules.extend(modules);
    }

    /// Whether an earlier stage found an error in the module at `span`. Then Dafny does not check
    /// ghost code in this module.
    pub(super) fn has_failed(&self, span: Span) -> bool {
        self.failed_modules
            .contains(&self.module_spans.module_at(span))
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
        for pt in &pending.types {
            type_param_reqs.insert(pt.id, extract_tp_reqs(&pt.decl.type_params));
        }
        for it in &pending.iterators {
            type_param_reqs.insert(it.class_id, extract_tp_reqs(&it.decl.type_params));
        }

        // An export set can hide the definition of a synonym, a subset type or a trait. Then only
        // the declaration tells what the type supports.
        let mut opaque_chars = HashMap::new();
        for pt in &pending.types {
            opaque_chars.insert(pt.id, declared_chars(&pt.decl.characteristics));
        }
        for ps in &pending.subsets {
            opaque_chars.insert(ps.id, declared_chars(&ps.decl.characteristics));
        }
        for pt in &pending.traits {
            let support = TypeCharReq {
                eq: true,
                ..declared_chars(&[])
            };
            opaque_chars.insert(pt.id, support);
        }
        for po in &pending.opaques {
            let support = TypeCharReq {
                no_ref: ctx.opaque(po.id).is_some_and(|o| o.is_no_ref),
                ..declared_chars(&po.decl.characteristics)
            };
            opaque_chars.insert(po.id, support);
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
        let synonyms: Vec<_> = pending
            .types
            .iter()
            .filter_map(
                |pt| match ctx.modules[pt.mod_idx].types.get(&pt.decl.name.name)? {
                    TypeDef::Synonym { id, params, rhs } if *id == pt.id => {
                        Some((*id, params, rhs))
                    }
                    _ => None,
                },
            )
            .collect();
        for (id, params, _) in &synonyms {
            populate_tp_meta(
                ctx,
                *id,
                params,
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

        // A declaration that needs `==` for its parameter can cause the same need in another one.
        let program = &ctx.program;
        let is_ghost = |id: DefId| {
            fn_is_ghost.get(&id).copied().unwrap_or(false) || ghost_methods.contains(&id)
        };
        let mut eq_support = EqSupport::default();
        let mut infer = |id: DefId, params: &[TypeParamHir], tys: &mut dyn Iterator<Item = &Ty>| {
            let owned = params.iter().enumerate().map(|(i, p)| (p.id, (id, i)));
            eq_support.owners.extend(owned);
            tys.for_each(|ty| eq_support.collect(ty, &type_param_reqs));
        };
        for d in &program.datatypes {
            let fields = d.ctors.iter().flat_map(|c| &c.params);
            infer(
                d.id,
                &d.type_params,
                &mut fields.map(|p| &p.ty).chain(&d.extends),
            );
        }
        for (id, params, rhs) in &synonyms {
            infer(*id, params, &mut std::iter::once(*rhs));
        }
        for s in &program.subsets {
            infer(s.id, &s.type_params, &mut std::iter::once(&s.base));
        }
        for n in &program.newtypes {
            infer(n.id, &n.type_params, &mut std::iter::once(&n.base));
        }
        for c in program.classes.iter().filter(|c| c.is_iterator) {
            infer(c.id, &c.type_params, &mut c.fields.iter().map(|f| &f.ty));
        }
        for f in program.functions.iter().filter(|f| !is_ghost(f.id)) {
            let params = f.params.iter().map(|p| &p.ty);
            infer(f.id, &f.type_params, &mut params.chain([&f.return_ty]));
        }
        for m in program.methods.iter().filter(|m| !is_ghost(m.id)) {
            let vars = m.params.iter().chain(&m.returns);
            infer(m.id, &m.type_params, &mut vars.map(|v| &v.ty));
        }
        let inferred_eq_tps = eq_support.solve(&mut type_param_reqs);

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
            newtype_witness,
            module_spans: pending.module_spans.clone(),
            failed_modules: (ctx.diagnostics.iter())
                .filter(|d| !ctx.late_error_spans.contains(&d.span))
                .map(|d| pending.module_spans.module_at(d.span))
                .collect(),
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
                TypedExprKind::ConstRef(cid, _, _) if self.ghost_consts.contains(cid) => {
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
            Stmt::ByProof { stmt, proof } => {
                collect_stmt_lambdas_with_reads(std::slice::from_ref(stmt.as_ref()), out);
                collect_stmt_lambdas_with_reads(&proof.stmts, out);
            }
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

/// `InferRequiredEqualitySupport` in Dafny: finds the type parameters that need `==`, because a
/// declaration uses them as the element of a set or as an argument that must support equality.
#[derive(Default)]
struct EqSupport {
    /// The declaration of each type parameter that can get the need, and its position there.
    owners: HashMap<u32, (DefId, usize)>,
    /// The type parameters that need `==` if the parameter at this position needs it.
    dependents: HashMap<(DefId, usize), Vec<u32>>,
    needed: Vec<u32>,
}

impl EqSupport {
    fn collect(&mut self, ty: &Ty, reqs: &HashMap<DefId, Vec<ParamBounds>>) {
        let param = |t: &Ty| match t.unwrap_subset_base() {
            Ty::TypeParam { id, .. } => Some(*id),
            _ => None,
        };
        match ty {
            Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Map(t, _) | Ty::IMap(t, _) => {
                self.needed.extend(param(t));
            }
            Ty::Datatype { id, args, .. }
            | Ty::Class { id, args, .. }
            | Ty::Trait { id, args, .. }
            | Ty::Opaque { id, args, .. }
            | Ty::Subset { id, args, .. } => {
                let params = reqs.get(id).into_iter().flatten();
                for (index, ((req, _), arg)) in params.zip(args).enumerate() {
                    if req.eq {
                        self.needed.extend(param(arg));
                    } else if let Some(arg) = param(arg) {
                        self.dependents.entry((*id, index)).or_default().push(arg);
                    }
                }
            }
            _ => {}
        }
        ty.for_each_child(&mut |child| self.collect(child, reqs));
    }

    fn solve(mut self, reqs: &mut HashMap<DefId, Vec<ParamBounds>>) -> HashSet<u32> {
        let mut inferred = HashSet::new();
        while let Some(param) = self.needed.pop() {
            if inferred.insert(param)
                && let Some(position @ (id, index)) = self.owners.get(&param)
                && let Some((req, _)) = reqs.get_mut(id).and_then(|r| r.get_mut(*index))
            {
                req.eq = true;
                self.needed
                    .extend(self.dependents.remove(position).into_iter().flatten());
            }
        }
        inferred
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
