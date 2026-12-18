use std::collections::{HashMap, HashSet};

use bayleaf_core::{DafnyOptions, FunctionSyntax, Span};
use bayleaf_syntax::{
    BinOp, CompKind, Expr, FunctionKind, MethodKind, QuantKind, Stmt, TypeCharacteristic,
    TypeSynonymRhs, UnOp, Witness,
};

use crate::decl_resolve::PendingUnits;
use crate::hir::{
    FunctionHir, MethodHir, TypedAssignLhs, TypedAssignRhs, TypedDecreases, TypedExpr,
    TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit,
};
use crate::scope::ResolverCtx;
use crate::types::{DefId, LocalId, Ty};

/// Batch 2 semantic checks for Dafny modules and declarations.
///
/// Checks cycles, collisions, static/old/fresh/decreases-to, auto-init consts,
/// ghost/spec contexts, compilable quantifiers/comprehensions, and type characteristics.
pub fn validate_batch2(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) {
    let meta = Meta2::collect(ctx, pending, opts);
    check_module_cycles_and_names(ctx, pending, diags);
    check_decl_cycles(ctx, pending, diags);
    check_uninit_consts(ctx, pending, &meta, opts, diags);
    check_bodies_semantic(ctx, pending, &meta, opts, diags);
    check_ast_by_blocks(ctx, pending, &meta, diags);
}

fn is_inc(pending: &PendingUnits, span: Span) -> bool {
    pending.included_files.contains(&span.file)
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[allow(clippy::struct_excessive_bools)]
struct TypeCharReq {
    eq: bool,
    auto_init: bool,
    nonempty: bool,
    no_ref: bool,
}

type ParamBounds = (TypeCharReq, Vec<(DefId, bool)>);

struct Meta2 {
    ghost_consts: HashSet<DefId>,
    extern_consts: HashSet<DefId>,
    ghost_methods: HashSet<DefId>,
    ghost_ctors: HashSet<(DefId, usize)>,
    ghost_ctor_params: HashMap<(DefId, usize), Vec<bool>>,
    ghost_dt_fields: HashMap<(DefId, String), bool>,
    fn_is_ghost: HashMap<DefId, bool>,
    fn_has_ghost_param: HashSet<DefId>,
    class_has_ctor: HashSet<DefId>,
    /// Type characteristics & bounds on type params (DefId -> per-param reqs + `(trait_id, nullable)` bounds).
    type_param_reqs: HashMap<DefId, Vec<ParamBounds>>,
    opaque_chars: HashMap<DefId, TypeCharReq>,
    subset_has_witness: HashMap<DefId, bool>,
    newtype_has_witness: HashMap<DefId, bool>,
    /// Subset/Newtype `(has_lower_bound, has_upper_bound)` inferred from constraint.
    subset_bounds: HashMap<DefId, (bool, bool)>,
    newtype_bounds: HashMap<DefId, (bool, bool)>,
    /// BoundVar spans whose AST node has a `<-` domain collection.
    domain_bounded_spans: HashSet<Span>,
    /// Type params implicitly used as map keys / set elements in enclosing signatures.
    inferred_eq_tps: HashSet<u32>,
    /// Type parameter IDs that appeared explicitly in AST `<...>` declarations.
    explicit_tp_ids: HashSet<u32>,
    /// Compiled-function tail `if` expressions eligible for Ghost-ITE branch erasure (`then`, `else`).
    ghost_ite_ifs: HashMap<Span, (bool, bool)>,
    /// `==` conjunct spans inside `:|` predicates whose equality serves as an assignment witness.
    such_that_eq_spans: HashSet<Span>,
    /// Trait inheritance map for checking type bounds (`implements_trait`).
    trait_extends: HashMap<DefId, Vec<DefId>>,
    class_extends: HashMap<DefId, Vec<DefId>>,
    datatype_extends: HashMap<DefId, Vec<DefId>>,
    newtype_extends: HashMap<DefId, Vec<DefId>>,
    /// Subset and newtype types whose predicate constraint references ghost state.
    ghost_constraint_types: HashSet<DefId>,
}

impl Meta2 {
    #[allow(clippy::too_many_lines)]
    fn collect(ctx: &ResolverCtx, pending: &PendingUnits, opts: &DafnyOptions) -> Self {
        let mut ghost_consts = HashSet::new();
        let mut extern_consts = HashSet::new();
        for pc in &pending.consts {
            if pc.decl.is_ghost {
                ghost_consts.insert(pc.id);
            }
            if pc.decl.attrs.iter().any(|a| a.name == "extern") {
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

        let extract_tp_reqs = |tps: &[bayleaf_syntax::TypeParam]| -> Vec<ParamBounds> {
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
        };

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
                            .or_insert(false);
                        *entry |= c.is_ghost || p.is_ghost;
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
        for po in &pending.opaques {
            let cs = &po.decl.characteristics;
            opaque_chars.insert(
                po.id,
                TypeCharReq {
                    eq: cs.contains(&TypeCharacteristic::Equality),
                    auto_init: cs.contains(&TypeCharacteristic::AutoInit),
                    nonempty: cs.contains(&TypeCharacteristic::NonEmpty),
                    no_ref: cs.contains(&TypeCharacteristic::NoReference),
                },
            );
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
        // Populate resolved trait bounds & explicit AST type param IDs.
        let mut explicit_tp_ids = HashSet::new();
        for f in &ctx.program.functions {
            if let Some(reqs) = type_param_reqs.get_mut(&f.id) {
                for (tp, entry) in f.type_params.iter().zip(reqs.iter_mut()) {
                    explicit_tp_ids.insert(tp.id);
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
            let explicit_ghost = explicit_ghost_fn.get(&f.id).copied().unwrap_or(false);
            let is_ghost = is_function_ghost(f, explicit_ghost, opts.function_syntax);
            fn_is_ghost.insert(f.id, is_ghost);
        }
        for m in &ctx.program.methods {
            if let Some(reqs) = type_param_reqs.get_mut(&m.id) {
                for (tp, entry) in m.type_params.iter().zip(reqs.iter_mut()) {
                    explicit_tp_ids.insert(tp.id);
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
        }
        for dt in &ctx.program.datatypes {
            if let Some(reqs) = type_param_reqs.get_mut(&dt.id) {
                for (tp, entry) in dt.type_params.iter().zip(reqs.iter_mut()) {
                    explicit_tp_ids.insert(tp.id);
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
        }
        for c in &ctx.program.classes {
            if let Some(reqs) = type_param_reqs.get_mut(&c.id) {
                for (tp, entry) in c.type_params.iter().zip(reqs.iter_mut()) {
                    explicit_tp_ids.insert(tp.id);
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
        }
        for t in &ctx.program.traits {
            if let Some(reqs) = type_param_reqs.get(&t.id) {
                for tp in t.type_params.iter().take(reqs.len()) {
                    explicit_tp_ids.insert(tp.id);
                }
            }
        }
        for s in &ctx.program.subsets {
            if let Some(reqs) = type_param_reqs.get(&s.id) {
                for tp in s.type_params.iter().take(reqs.len()) {
                    explicit_tp_ids.insert(tp.id);
                }
            }
        }
        for o in &ctx.program.opaques {
            if let Some(reqs) = type_param_reqs.get(&o.id) {
                for tp in o.type_params.iter().take(reqs.len()) {
                    explicit_tp_ids.insert(tp.id);
                }
            }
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

        let mut subset_has_witness = HashMap::new();
        for ps in &pending.subsets {
            if let Some(TypeSynonymRhs::Subset { witness, .. }) = &ps.decl.rhs {
                let has_w = !matches!(witness.as_ref(), Some(Witness::Star));
                subset_has_witness.insert(ps.id, has_w);
            }
        }
        let mut newtype_has_witness = HashMap::new();
        for pn in &pending.newtypes {
            let has_w = !matches!(pn.decl.witness, Some(Witness::Star));
            newtype_has_witness.insert(pn.id, has_w);
        }

        let mut trait_extends = HashMap::new();
        for t in &ctx.program.traits {
            let exts = t
                .extends
                .iter()
                .filter_map(|e| match e.unwrap_subset_base() {
                    Ty::Trait { id, .. } => Some(*id),
                    _ => None,
                })
                .collect();
            trait_extends.insert(t.id, exts);
        }
        let mut class_extends = HashMap::new();
        for c in &ctx.program.classes {
            let exts = c
                .extends
                .iter()
                .filter_map(|e| match e.unwrap_subset_base() {
                    Ty::Trait { id, .. } => Some(*id),
                    _ => None,
                })
                .collect();
            class_extends.insert(c.id, exts);
        }
        let mut datatype_extends = HashMap::new();
        for dt in &ctx.program.datatypes {
            let exts = dt
                .extends
                .iter()
                .filter_map(|e| match e.unwrap_subset_base() {
                    Ty::Trait { id, .. } => Some(*id),
                    _ => None,
                })
                .collect();
            datatype_extends.insert(dt.id, exts);
        }
        let mut newtype_extends = HashMap::new();
        for nt in &ctx.program.newtypes {
            let exts = nt
                .extends
                .iter()
                .filter_map(|e| match e.unwrap_subset_base() {
                    Ty::Trait { id, .. } => Some(*id),
                    _ => None,
                })
                .collect();
            newtype_extends.insert(nt.id, exts);
        }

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
        for _ in 0..4 {
            for st in &ctx.program.subsets {
                if let Ty::Subset { id: bid, .. } = &st.base
                    && let Some(&(lo, hi)) = subset_bounds.get(bid)
                {
                    let cur = subset_bounds.entry(st.id).or_insert((false, false));
                    cur.0 |= lo;
                    cur.1 |= hi;
                } else if let Ty::Newtype { id: bid, .. } = &st.base
                    && let Some(&(lo, hi)) = newtype_bounds.get(bid)
                {
                    let cur = subset_bounds.entry(st.id).or_insert((false, false));
                    cur.0 |= lo;
                    cur.1 |= hi;
                }
            }
            for nt in &ctx.program.newtypes {
                if let Ty::Newtype { id: bid, .. } = &nt.base
                    && let Some(&(lo, hi)) = newtype_bounds.get(bid)
                {
                    let cur = newtype_bounds.entry(nt.id).or_insert((false, false));
                    cur.0 |= lo;
                    cur.1 |= hi;
                } else if let Ty::Subset { id: bid, .. } = &nt.base
                    && let Some(&(lo, hi)) = subset_bounds.get(bid)
                {
                    let cur = newtype_bounds.entry(nt.id).or_insert((false, false));
                    cur.0 |= lo;
                    cur.1 |= hi;
                }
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
        let mut such_that_eq_spans = HashSet::new();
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
                    collect_such_that_eq_expr(body, &mut such_that_eq_spans);
                }
                if let Some(bm) = &f.by_method {
                    collect_such_that_eq_stmts(bm, &mut such_that_eq_spans);
                }
            }
        }
        for m in &ctx.program.methods {
            if !is_inc(pending, m.span)
                && let Some(body) = &m.body
            {
                collect_such_that_eq_stmts(body, &mut such_that_eq_spans);
            }
        }
        for c in &ctx.program.consts {
            if !is_inc(pending, c.span)
                && let Some(init) = &c.init
            {
                collect_such_that_eq_expr(init, &mut such_that_eq_spans);
            }
        }
        let mut ghost_constraint_types = HashSet::new();
        for st in &ctx.program.subsets {
            if constraint_expr_uses_ghost(&ghost_consts, &fn_is_ghost, &ghost_ctors, &st.constraint)
            {
                ghost_constraint_types.insert(st.id);
            }
        }
        for nt in &ctx.program.newtypes {
            if let Some(c) = &nt.constraint
                && constraint_expr_uses_ghost(&ghost_consts, &fn_is_ghost, &ghost_ctors, c)
            {
                ghost_constraint_types.insert(nt.id);
            }
        }

        Self {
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
            opaque_chars,
            subset_has_witness,
            newtype_has_witness,
            subset_bounds,
            newtype_bounds,
            domain_bounded_spans,
            inferred_eq_tps,
            explicit_tp_ids,
            ghost_ite_ifs,
            such_that_eq_spans,
            trait_extends,
            class_extends,
            datatype_extends,
            newtype_extends,
            ghost_constraint_types,
        }
    }
}

fn constraint_expr_uses_ghost(
    ghost_consts: &HashSet<DefId>,
    fn_is_ghost: &HashMap<DefId, bool>,
    ghost_ctors: &HashSet<(DefId, usize)>,
    expr: &TypedExpr,
) -> bool {
    match &expr.kind {
        TypedExprKind::ConstRef(cid, _, r) => {
            ghost_consts.contains(cid)
                || r.as_ref().is_some_and(|rec| {
                    constraint_expr_uses_ghost(ghost_consts, fn_is_ghost, ghost_ctors, rec)
                })
        }
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            ..
        } => {
            fn_is_ghost.get(func).copied().unwrap_or(false)
                || receiver.as_ref().is_some_and(|r| {
                    constraint_expr_uses_ghost(ghost_consts, fn_is_ghost, ghost_ctors, r)
                })
                || args
                    .iter()
                    .any(|a| constraint_expr_uses_ghost(ghost_consts, fn_is_ghost, ghost_ctors, a))
        }
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            ghost_ctors.contains(&(*datatype, *ctor_idx))
                || args
                    .iter()
                    .any(|a| constraint_expr_uses_ghost(ghost_consts, fn_is_ghost, ghost_ctors, a))
        }
        TypedExprKind::Binary { left, right, .. } => {
            constraint_expr_uses_ghost(ghost_consts, fn_is_ghost, ghost_ctors, left)
                || constraint_expr_uses_ghost(ghost_consts, fn_is_ghost, ghost_ctors, right)
        }
        TypedExprKind::ChainedRel { first, ops } => {
            constraint_expr_uses_ghost(ghost_consts, fn_is_ghost, ghost_ctors, first)
                || ops.iter().any(|(_, r)| {
                    constraint_expr_uses_ghost(ghost_consts, fn_is_ghost, ghost_ctors, r)
                })
        }
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::IsType { expr: e, .. }
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::Cardinality(e) => {
            constraint_expr_uses_ghost(ghost_consts, fn_is_ghost, ghost_ctors, e)
        }
        TypedExprKind::Apply { callee, args } => {
            constraint_expr_uses_ghost(ghost_consts, fn_is_ghost, ghost_ctors, callee)
                || args
                    .iter()
                    .any(|a| constraint_expr_uses_ghost(ghost_consts, fn_is_ghost, ghost_ctors, a))
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            constraint_expr_uses_ghost(ghost_consts, fn_is_ghost, ghost_ctors, cond)
                || constraint_expr_uses_ghost(ghost_consts, fn_is_ghost, ghost_ctors, then_branch)
                || constraint_expr_uses_ghost(ghost_consts, fn_is_ghost, ghost_ctors, else_branch)
        }
        _ => false,
    }
}

fn binder_has_ghost_subset_test(
    meta: &Meta2,
    binder_id: LocalId,
    binder_ty: &Ty,
    guard_expr: Option<&TypedExpr>,
) -> bool {
    if !ty_uses_ghost_constraint(meta, binder_ty) {
        return false;
    }
    if let Some(g) = guard_expr
        && binder_drawn_from_exact_type(binder_id, binder_ty, g)
    {
        return false;
    }
    true
}

fn ty_uses_ghost_constraint(meta: &Meta2, ty: &Ty) -> bool {
    match ty {
        Ty::Subset { id, base, .. } | Ty::Newtype { id, base, .. } => {
            meta.ghost_constraint_types.contains(id) || ty_uses_ghost_constraint(meta, base)
        }
        _ => false,
    }
}

fn binder_drawn_from_exact_type(binder_id: LocalId, binder_ty: &Ty, expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::In,
            left,
            right,
        } if is_local(left, binder_id) => {
            let elem = match right.ty.unwrap_subset_base() {
                Ty::Set(e) | Ty::Seq(e) | Ty::MultiSet(e) | Ty::Map(e, _) => e.as_ref(),
                _ => return false,
            };
            elem == binder_ty
        }
        TypedExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            binder_drawn_from_exact_type(binder_id, binder_ty, left)
                || binder_drawn_from_exact_type(binder_id, binder_ty, right)
        }
        TypedExprKind::Binary {
            op: BinOp::Implies,
            left,
            ..
        } => binder_drawn_from_exact_type(binder_id, binder_ty, left),
        _ => false,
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

fn is_method_ghost(meta: &Meta2, m: &MethodHir) -> bool {
    meta.ghost_methods.contains(&m.id)
        || matches!(
            m.kind,
            MethodKind::Lemma
                | MethodKind::LeastLemma
                | MethodKind::GreatestLemma
                | MethodKind::TwostateLemma
        )
}

fn check_module_cycles_and_names(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    diags: &mut Vec<(Span, String)>,
) {
    // 1. Duplicate export set names and duplicate import names within a module.
    let mut exports_by_mod: HashMap<usize, HashMap<&str, Span>> = HashMap::new();
    for (mod_idx, exp) in &pending.exports {
        if is_inc(pending, exp.span) {
            continue;
        }
        let map = exports_by_mod.entry(*mod_idx).or_default();
        let name = exp.name.as_ref().map_or("", |i| i.name.as_str());
        if !name.is_empty() && map.insert(name, exp.span).is_some() {
            diags.push((exp.span, format!("duplicate name of export set: {name}")));
        }
    }

    let mut import_spans: HashMap<usize, HashMap<&str, Span>> = HashMap::new();
    let mut import_edges: HashMap<usize, Vec<(usize, Span)>> = HashMap::new();
    for &(mod_idx, lookup_mod, ref imp) in &pending.imports {
        if is_inc(pending, imp.span) || mod_idx != lookup_mod {
            continue;
        }
        let local_name = imp
            .local_name
            .as_ref()
            .or_else(|| imp.target.last())
            .map_or("", |i| i.name.as_str());
        if !local_name.is_empty() {
            let mod_scope = &ctx.modules[mod_idx];
            if !imp.opened && mod_idx != 0 && mod_scope.submodules.contains_key(local_name) {
                diags.push((
                    imp.span,
                    format!("Import declaration uses same name as a module in the same scope: {local_name}"),
                ));
            }
            let seen = import_spans.entry(mod_idx).or_default();
            if seen.insert(local_name, imp.span).is_some() {
                diags.push((imp.span, format!("Duplicate name of import: {local_name}")));
            }
        }
        let path: Vec<String> = imp.target.iter().map(|i| i.name.clone()).collect();
        if let Some(target_mod) = ctx.lookup_module_path(lookup_mod, &path) {
            import_edges
                .entry(mod_idx)
                .or_default()
                .push((target_mod, imp.span));
            let mut anc = ctx.modules[target_mod].parent;
            while let Some(p) = anc {
                if p == 0 {
                    break;
                }
                if !is_mod_descendant(ctx, mod_idx, p) {
                    import_edges.entry(mod_idx).or_default().push((p, imp.span));
                }
                anc = ctx.modules[p].parent;
            }
        }
    }

    // 2. Module dependency cycle detection: parent -> child submodule, importer -> imported.
    // Skip export views.
    let mut state: HashMap<usize, u8> = HashMap::new(); // 1=visiting, 2=done
    for (mod_idx, edges) in &import_edges {
        if ctx.modules[*mod_idx].is_export_view {
            continue;
        }
        if !edges.is_empty() {
            dfs_mod_cycle(ctx, *mod_idx, &import_edges, &mut state, diags);
        }
    }
}

fn is_mod_descendant(ctx: &ResolverCtx, node: usize, ancestor: usize) -> bool {
    let mut cur = Some(node);
    while let Some(c) = cur {
        if c == ancestor {
            return true;
        }
        cur = ctx.modules.get(c).and_then(|m| m.parent);
    }
    false
}

fn dfs_mod_cycle(
    ctx: &ResolverCtx,
    u: usize,
    import_edges: &HashMap<usize, Vec<(usize, Span)>>,
    state: &mut HashMap<usize, u8>,
    diags: &mut Vec<(Span, String)>,
) -> bool {
    match state.get(&u).copied() {
        Some(1) => return true,
        Some(2) => return false,
        _ => {}
    }
    state.insert(u, 1);
    if let Some(edges) = import_edges.get(&u) {
        for &(v, span) in edges {
            if !ctx.modules[v].is_export_view && dfs_mod_cycle(ctx, v, import_edges, state, diags) {
                diags.push((
                    span,
                    "module definition contains a cycle (note: parent modules implicitly depend on submodules)".to_owned(),
                ));
                state.insert(u, 2);
                return false;
            }
        }
    }
    for &sub in ctx.modules[u].submodules.values() {
        if !ctx.modules[sub].is_export_view && dfs_mod_cycle(ctx, sub, import_edges, state, diags) {
            state.insert(u, 2);
            return true;
        }
    }
    state.insert(u, 2);
    false
}

fn check_decl_cycles(ctx: &ResolverCtx, pending: &PendingUnits, diags: &mut Vec<(Span, String)>) {
    let mut adj: HashMap<DefId, Vec<DefId>> = HashMap::new();
    let mut spans: HashMap<DefId, Span> = HashMap::new();
    let mut names: HashMap<DefId, &str> = HashMap::new();
    let mut fn_ids: HashSet<DefId> = HashSet::new();

    for st in &ctx.program.subsets {
        if is_inc(pending, st.span) {
            continue;
        }
        spans.insert(st.id, st.span);
        names.insert(st.id, st.name.as_str());
        let deps = adj.entry(st.id).or_default();
        collect_ty_def_ids(&st.base, deps);
        collect_expr_decl_refs(&st.constraint, deps);
    }
    for nt in &ctx.program.newtypes {
        if is_inc(pending, nt.span) {
            continue;
        }
        spans.insert(nt.id, nt.span);
        names.insert(nt.id, nt.name.as_str());
        let deps = adj.entry(nt.id).or_default();
        collect_ty_def_ids(&nt.base, deps);
        if let Some(c) = &nt.constraint {
            collect_expr_decl_refs(c, deps);
        }
    }
    for c in &ctx.program.consts {
        if c.is_included || is_inc(pending, c.span) {
            continue;
        }
        spans.insert(c.id, c.span);
        names.insert(c.id, c.name.as_str());
        let deps = adj.entry(c.id).or_default();
        collect_ty_def_ids(&c.ty, deps);
        if let Some(init) = &c.init {
            collect_expr_decl_refs(init, deps);
        }
    }
    for f in &ctx.program.functions {
        if f.is_included || is_inc(pending, f.span) {
            continue;
        }
        fn_ids.insert(f.id);
        spans.insert(f.id, f.span);
        names.insert(f.id, f.name.as_str());
        let deps = adj.entry(f.id).or_default();
        for p in &f.params {
            collect_ty_def_ids(&p.ty, deps);
        }
        collect_ty_def_ids(&f.return_ty, deps);
    }

    let mut color: HashMap<DefId, u8> = HashMap::new();
    let mut keys: Vec<DefId> = adj.keys().copied().collect();
    keys.sort_unstable();
    for id in keys {
        if color.get(&id).copied().unwrap_or(0) == 0 {
            dfs_decl_cycle(id, &adj, &spans, &names, &fn_ids, &mut color, diags);
        }
    }
}

fn dfs_decl_cycle(
    u: DefId,
    adj: &HashMap<DefId, Vec<DefId>>,
    spans: &HashMap<DefId, Span>,
    names: &HashMap<DefId, &str>,
    fn_ids: &HashSet<DefId>,
    color: &mut HashMap<DefId, u8>,
    diags: &mut Vec<(Span, String)>,
) {
    color.insert(u, 1);
    if let Some(neighbors) = adj.get(&u) {
        for &v in neighbors {
            if !adj.contains_key(&v) {
                continue;
            }
            // Self-edge from a function's own signature only happens for invalid type refs, skip trivial.
            match color.get(&v).copied().unwrap_or(0) {
                1 => {
                    if let (Some(&sp), Some(&uname), Some(&vname)) =
                        (spans.get(&u), names.get(&u), names.get(&v))
                    {
                        if fn_ids.contains(&u) && u == v {
                            continue;
                        }
                        diags.push((
                            sp,
                            format!("Cyclic dependency among declarations: {uname} -> {vname}"),
                        ));
                    }
                }
                0 => dfs_decl_cycle(v, adj, spans, names, fn_ids, color, diags),
                _ => {}
            }
        }
    }
    color.insert(u, 2);
}

fn collect_ty_def_ids(ty: &Ty, out: &mut Vec<DefId>) {
    match ty {
        Ty::Subset { id, base, args, .. } => {
            out.push(*id);
            collect_ty_def_ids(base, out);
            for a in args {
                collect_ty_def_ids(a, out);
            }
        }
        Ty::Newtype { id, base, .. } => {
            out.push(*id);
            collect_ty_def_ids(base, out);
        }
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Array { elem: t, .. } => {
            collect_ty_def_ids(t, out);
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            collect_ty_def_ids(k, out);
            collect_ty_def_ids(v, out);
        }
        Ty::Tuple(es) => {
            for e in es {
                collect_ty_def_ids(e, out);
            }
        }
        Ty::Arrow { params, ret, .. } => {
            for p in params {
                collect_ty_def_ids(p, out);
            }
            collect_ty_def_ids(ret, out);
        }
        Ty::Datatype { args, .. }
        | Ty::Opaque { args, .. }
        | Ty::Class { args, .. }
        | Ty::Trait { args, .. } => {
            for a in args {
                collect_ty_def_ids(a, out);
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_lines)]
fn collect_expr_decl_refs(expr: &TypedExpr, out: &mut Vec<DefId>) {
    match &expr.kind {
        TypedExprKind::ConstRef(id, _, r) => {
            out.push(*id);
            if let Some(rec) = r {
                collect_expr_decl_refs(rec, out);
            }
        }
        TypedExprKind::FunctionCall {
            func,
            receiver,
            prefix_k,
            args,
            type_args,
        } => {
            out.push(*func);
            for t in type_args {
                collect_ty_def_ids(t, out);
            }
            if let Some(r) = receiver {
                collect_expr_decl_refs(r, out);
            }
            if let Some(k) = prefix_k {
                collect_expr_decl_refs(k, out);
            }
            for a in args {
                collect_expr_decl_refs(a, out);
            }
        }
        TypedExprKind::DatatypeCtor {
            args, type_args, ..
        } => {
            for t in type_args {
                collect_ty_def_ids(t, out);
            }
            for a in args {
                collect_expr_decl_refs(a, out);
            }
        }
        TypedExprKind::Binary { left, right, .. } => {
            collect_expr_decl_refs(left, out);
            collect_expr_decl_refs(right, out);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            collect_expr_decl_refs(k, out);
            collect_expr_decl_refs(left, out);
            collect_expr_decl_refs(right, out);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            collect_expr_decl_refs(first, out);
            for (_, r) in ops {
                collect_expr_decl_refs(r, out);
            }
        }
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::IsType { expr: e, .. }
        | TypedExprKind::Cardinality(e)
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e) => collect_expr_decl_refs(e, out),
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_expr_decl_refs(cond, out);
            collect_expr_decl_refs(then_branch, out);
            collect_expr_decl_refs(else_branch, out);
        }
        TypedExprKind::Let { rhs, body, .. } => {
            for r in rhs {
                collect_expr_decl_refs(r, out);
            }
            collect_expr_decl_refs(body, out);
        }
        TypedExprKind::Quantifier { range, body, .. } => {
            if let Some(r) = range {
                collect_expr_decl_refs(r, out);
            }
            collect_expr_decl_refs(body, out);
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            collect_expr_decl_refs(callee, out);
            for a in args {
                collect_expr_decl_refs(a, out);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            collect_expr_decl_refs(receiver, out);
            for i in indices {
                collect_expr_decl_refs(i, out);
            }
        }
        TypedExprKind::Tuple(es)
        | TypedExprKind::SeqDisplay(es)
        | TypedExprKind::MultiSetDisplay(es) => {
            for e in es {
                collect_expr_decl_refs(e, out);
            }
        }
        TypedExprKind::SetDisplay { elems, .. } => {
            for e in elems {
                collect_expr_decl_refs(e, out);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                collect_expr_decl_refs(k, out);
                collect_expr_decl_refs(v, out);
            }
        }
        _ => {}
    }
}

fn check_uninit_consts(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &Meta2,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) {
    let const_in_abstract_mod: HashSet<DefId> = pending
        .consts
        .iter()
        .filter(|pc| ctx.modules.get(pc.mod_idx).is_some_and(|m| m.is_abstract))
        .map(|pc| pc.id)
        .collect();
    let const_mod: HashMap<DefId, usize> = pending
        .consts
        .iter()
        .map(|pc| (pc.id, pc.mod_idx))
        .collect();
    for c in &ctx.program.consts {
        if c.is_included
            || is_inc(pending, c.span)
            || c.init.is_some()
            || meta.extern_consts.contains(&c.id)
            || const_in_abstract_mod.contains(&c.id)
        {
            continue;
        }
        let is_ghost = meta.ghost_consts.contains(&c.id);
        let needs_check = c.is_static
            || c.enclosing_type.is_none_or(|owner| {
                if ctx.trait_decl(owner).is_some() {
                    false
                } else if ctx.class_decl(owner).is_some() {
                    !opts.relax_definite_assignment && !meta.class_has_ctor.contains(&owner)
                } else {
                    true
                }
            });
        if !needs_check {
            continue;
        }
        if is_ghost {
            if !supports_nonempty(ctx, meta, &c.ty) {
                diags.push((
                    c.span,
                    format!(
                        "ghost const field '{}' of type '{}' (which may be empty) must be initialized",
                        c.name, c.ty
                    ),
                ));
            }
        } else if !supports_auto_init_in_mod(ctx, meta, const_mod.get(&c.id).copied(), &c.ty) {
            diags.push((
                c.span,
                format!(
                    "static non-ghost const field '{}' of type '{}' (which does not have a default compiled value) must be initialized",
                    c.name, c.ty
                ),
            ));
        }
    }
}

fn supports_equality_rec(
    ctx: &ResolverCtx,
    meta: &Meta2,
    ty: &Ty,
    allow_unbounded_tp: bool,
    allow_iset_imap: bool,
    visited: &mut HashSet<DefId>,
) -> bool {
    match ty {
        Ty::Bool
        | Ty::Int
        | Ty::Nat
        | Ty::Real
        | Ty::Char
        | Ty::BitVec(_)
        | Ty::Ordinal
        | Ty::Field
        | Ty::Class { .. }
        | Ty::Trait { .. }
        | Ty::Array { .. }
        | Ty::Object { .. }
        | Ty::Proxy(_)
        | Ty::Error => true,
        Ty::Arrow { .. } | Ty::Ghost(_) => false,
        Ty::ISet(_) | Ty::IMap(_, _) => allow_iset_imap,
        Ty::Seq(t) | Ty::Set(t) | Ty::MultiSet(t) => {
            supports_equality_rec(ctx, meta, t, allow_unbounded_tp, allow_iset_imap, visited)
        }
        Ty::Map(k, v) => {
            supports_equality_rec(ctx, meta, k, allow_unbounded_tp, allow_iset_imap, visited)
                && supports_equality_rec(ctx, meta, v, allow_unbounded_tp, allow_iset_imap, visited)
        }
        Ty::Tuple(es) => es.iter().all(|e| {
            supports_equality_rec(ctx, meta, e, allow_unbounded_tp, allow_iset_imap, visited)
        }),
        Ty::Newtype { base, .. } | Ty::Subset { base, .. } => supports_equality_rec(
            ctx,
            meta,
            base,
            allow_unbounded_tp,
            allow_iset_imap,
            visited,
        ),
        Ty::Opaque { id, .. } => meta.opaque_chars.get(id).is_some_and(|c| c.eq),
        Ty::TypeParam { id, name } => {
            allow_unbounded_tp
                || !meta.explicit_tp_ids.contains(id)
                || name.starts_with("_T")
                || meta.inferred_eq_tps.contains(id)
                || has_tp_char(ctx, meta, *id, |c| c.eq)
        }
        Ty::Datatype { id, args, .. } => {
            let Some(dt) = ctx.datatype(*id) else {
                return true;
            };
            if dt.is_codatatype
                && dt
                    .ctors
                    .iter()
                    .any(|c| c.params.iter().any(|p| ty_mentions_def_id(&p.ty, *id)))
            {
                return false;
            }
            if !visited.insert(*id) {
                return true;
            }
            let mapping: Vec<(u32, Ty)> = dt
                .type_params
                .iter()
                .map(|tp| tp.id)
                .zip(args.iter().cloned())
                .collect();
            let ok = dt.ctors.iter().all(|c| {
                c.params.iter().all(|p| {
                    let concrete = p.ty.substitute_params(&mapping);
                    supports_equality_rec(
                        ctx,
                        meta,
                        &concrete,
                        allow_unbounded_tp,
                        allow_iset_imap,
                        visited,
                    )
                })
            });
            visited.remove(id);
            ok
        }
    }
}

fn supports_equality(ctx: &ResolverCtx, meta: &Meta2, ty: &Ty) -> bool {
    let mut visited = HashSet::new();
    supports_equality_rec(ctx, meta, ty, false, false, &mut visited)
}

fn supports_equality_tp_arg(ctx: &ResolverCtx, meta: &Meta2, ty: &Ty) -> bool {
    let mut visited = HashSet::new();
    supports_equality_rec(ctx, meta, ty, false, true, &mut visited)
}

fn supports_equality_concrete(ctx: &ResolverCtx, meta: &Meta2, ty: &Ty) -> bool {
    let mut visited = HashSet::new();
    supports_equality_rec(ctx, meta, ty, true, false, &mut visited)
}

fn supports_auto_init(ctx: &ResolverCtx, meta: &Meta2, ty: &Ty) -> bool {
    let mut visited = HashSet::new();
    supports_auto_init_rec(ctx, meta, None, ty, &mut visited)
}

fn supports_auto_init_in_mod(
    ctx: &ResolverCtx,
    meta: &Meta2,
    viewer_mod: Option<usize>,
    ty: &Ty,
) -> bool {
    let mut visited = HashSet::new();
    supports_auto_init_rec(ctx, meta, viewer_mod, ty, &mut visited)
}

fn supports_auto_init_rec(
    ctx: &ResolverCtx,
    meta: &Meta2,
    viewer_mod: Option<usize>,
    ty: &Ty,
    visited: &mut HashSet<String>,
) -> bool {
    match ty {
        Ty::Bool
        | Ty::Int
        | Ty::Nat
        | Ty::Real
        | Ty::Char
        | Ty::BitVec(_)
        | Ty::Ordinal
        | Ty::Field
        | Ty::Seq(_)
        | Ty::Set(_)
        | Ty::ISet(_)
        | Ty::MultiSet(_)
        | Ty::Map(_, _)
        | Ty::IMap(_, _)
        | Ty::Proxy(_)
        | Ty::Error => true,
        Ty::Class { nullable, .. }
        | Ty::Trait { nullable, .. }
        | Ty::Array { nullable, .. }
        | Ty::Object { nullable } => *nullable,
        Ty::Tuple(es) => es
            .iter()
            .all(|e| supports_auto_init_rec(ctx, meta, viewer_mod, e, visited)),
        Ty::Subset { id, base, .. } => {
            meta.subset_has_witness.get(id).copied().unwrap_or(false)
                && supports_nonempty(ctx, meta, base)
        }
        Ty::Newtype { id, base, .. } => {
            meta.newtype_has_witness.get(id).copied().unwrap_or(true)
                && supports_auto_init_rec(ctx, meta, viewer_mod, base, visited)
        }
        Ty::Opaque { id, .. } => meta.opaque_chars.get(id).is_some_and(|c| c.auto_init),
        Ty::TypeParam { id, .. } => has_tp_char(ctx, meta, *id, |c| c.auto_init),
        Ty::Datatype { id, args, .. } => {
            if let Some(vm) = viewer_mod
                && !ctx.module_reveals_datatype(vm, *id)
            {
                return false;
            }
            let Some(dt) = ctx.datatype(*id) else {
                return true;
            };
            if dt.ctors.is_empty() {
                return false;
            }
            let key = format!("{id:?}:{args:?}");
            if visited.len() >= 16 {
                return false;
            }
            if !visited.insert(key.clone()) {
                return dt.is_codatatype;
            }
            let mapping: Vec<(u32, Ty)> = dt
                .type_params
                .iter()
                .map(|tp| tp.id)
                .zip(args.iter().cloned())
                .collect();
            let ok = dt.ctors.iter().any(|c| {
                c.params.iter().all(|p| {
                    supports_auto_init_rec(
                        ctx,
                        meta,
                        viewer_mod,
                        &p.ty.substitute_params(&mapping),
                        visited,
                    )
                })
            });
            visited.remove(&key);
            ok
        }
        Ty::Arrow { kind, ret, .. } => {
            *kind != bayleaf_syntax::ArrowKind::Pure
                || supports_auto_init_rec(ctx, meta, viewer_mod, ret, visited)
        }
        Ty::Ghost(t) => supports_auto_init_rec(ctx, meta, viewer_mod, t, visited),
    }
}

fn supports_nonempty(ctx: &ResolverCtx, meta: &Meta2, ty: &Ty) -> bool {
    let mut visited = HashSet::new();
    supports_nonempty_rec(ctx, meta, ty, &mut visited)
}

fn supports_nonempty_rec(
    ctx: &ResolverCtx,
    meta: &Meta2,
    ty: &Ty,
    visited: &mut HashSet<String>,
) -> bool {
    match ty {
        Ty::Opaque { id, .. } => meta
            .opaque_chars
            .get(id)
            .is_some_and(|c| c.nonempty || c.auto_init),
        Ty::TypeParam { id, .. } => has_tp_char(ctx, meta, *id, |c| c.nonempty || c.auto_init),
        Ty::Subset { id, base, .. } => {
            meta.subset_has_witness.get(id).copied().unwrap_or(false)
                && supports_nonempty_rec(ctx, meta, base, visited)
        }
        Ty::Newtype { id, base, .. } => {
            meta.newtype_has_witness.get(id).copied().unwrap_or(true)
                && supports_nonempty_rec(ctx, meta, base, visited)
        }
        Ty::Tuple(es) => es
            .iter()
            .all(|e| supports_nonempty_rec(ctx, meta, e, visited)),
        Ty::Datatype { id, args, .. } => {
            let Some(dt) = ctx.datatype(*id) else {
                return true;
            };
            if dt.ctors.is_empty() {
                return false;
            }
            let key = format!("{id:?}:{args:?}");
            if visited.len() >= 16 || !visited.insert(key.clone()) {
                return dt.is_codatatype;
            }
            let mapping: Vec<(u32, Ty)> = dt
                .type_params
                .iter()
                .map(|tp| tp.id)
                .zip(args.iter().cloned())
                .collect();
            let ok = dt.ctors.iter().any(|c| {
                c.params.iter().all(|p| {
                    supports_nonempty_rec(ctx, meta, &p.ty.substitute_params(&mapping), visited)
                })
            });
            visited.remove(&key);
            ok
        }
        _ => true,
    }
}

fn contains_no_references(ctx: &ResolverCtx, meta: &Meta2, ty: &Ty) -> bool {
    let mut visited = HashSet::new();
    contains_no_refs_rec(ctx, meta, ty, &mut visited)
}

fn contains_no_refs_rec(
    ctx: &ResolverCtx,
    meta: &Meta2,
    ty: &Ty,
    visited: &mut HashSet<DefId>,
) -> bool {
    match ty {
        Ty::Class { .. } | Ty::Trait { .. } | Ty::Array { .. } | Ty::Object { .. } => false,
        Ty::Opaque { id, args, .. } => {
            meta.opaque_chars.get(id).is_some_and(|c| c.no_ref)
                && args
                    .iter()
                    .all(|a| contains_no_refs_rec(ctx, meta, a, visited))
        }
        Ty::TypeParam { id, .. } => has_tp_char(ctx, meta, *id, |c| c.no_ref),
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Newtype { base: t, .. } => {
            contains_no_refs_rec(ctx, meta, t, visited)
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            contains_no_refs_rec(ctx, meta, k, visited)
                && contains_no_refs_rec(ctx, meta, v, visited)
        }
        Ty::Tuple(es) => es
            .iter()
            .all(|e| contains_no_refs_rec(ctx, meta, e, visited)),
        Ty::Subset { base, .. } => contains_no_refs_rec(ctx, meta, base, visited),
        Ty::Arrow { kind, params, ret } => {
            *kind == bayleaf_syntax::ArrowKind::Pure
                && params
                    .iter()
                    .all(|p| contains_no_refs_rec(ctx, meta, p, visited))
                && contains_no_refs_rec(ctx, meta, ret, visited)
        }
        Ty::Datatype { id, args, .. } => {
            let Some(dt) = ctx.datatype(*id) else {
                return true;
            };
            if !visited.insert(*id) {
                return true;
            }
            let mapping: Vec<(u32, Ty)> = dt
                .type_params
                .iter()
                .map(|tp| tp.id)
                .zip(args.iter().cloned())
                .collect();
            let ok = dt.ctors.iter().all(|c| {
                c.params.iter().all(|p| {
                    contains_no_refs_rec(ctx, meta, &p.ty.substitute_params(&mapping), visited)
                })
            });
            visited.remove(id);
            ok
        }
        _ => true,
    }
}

fn has_tp_char(
    ctx: &ResolverCtx,
    meta: &Meta2,
    tp_id: u32,
    pred: impl Fn(&TypeCharReq) -> bool,
) -> bool {
    for f in &ctx.program.functions {
        if let Some(reqs) = meta.type_param_reqs.get(&f.id) {
            for (tp, (req, _)) in f.type_params.iter().zip(reqs) {
                if tp.id == tp_id {
                    return pred(req);
                }
            }
        }
    }
    for m in &ctx.program.methods {
        if let Some(reqs) = meta.type_param_reqs.get(&m.id) {
            for (tp, (req, _)) in m.type_params.iter().zip(reqs) {
                if tp.id == tp_id {
                    return pred(req);
                }
            }
        }
    }
    for dt in &ctx.program.datatypes {
        if let Some(reqs) = meta.type_param_reqs.get(&dt.id) {
            for (tp, (req, _)) in dt.type_params.iter().zip(reqs) {
                if tp.id == tp_id {
                    return pred(req);
                }
            }
        }
    }
    for c in &ctx.program.classes {
        if let Some(reqs) = meta.type_param_reqs.get(&c.id) {
            for (tp, (req, _)) in c.type_params.iter().zip(reqs) {
                if tp.id == tp_id {
                    return pred(req);
                }
            }
        }
    }
    for t in &ctx.program.traits {
        if let Some(reqs) = meta.type_param_reqs.get(&t.id) {
            for (tp, (req, _)) in t.type_params.iter().zip(reqs) {
                if tp.id == tp_id {
                    return pred(req);
                }
            }
        }
    }
    for s in &ctx.program.subsets {
        if let Some(reqs) = meta.type_param_reqs.get(&s.id) {
            for (tp, (req, _)) in s.type_params.iter().zip(reqs) {
                if tp.id == tp_id {
                    return pred(req);
                }
            }
        }
    }
    for o in &ctx.program.opaques {
        if let Some(reqs) = meta.type_param_reqs.get(&o.id) {
            for (tp, (req, _)) in o.type_params.iter().zip(reqs) {
                if tp.id == tp_id {
                    return pred(req);
                }
            }
        }
    }
    false
}

fn ty_satisfies_trait(meta: &Meta2, ty: &Ty, bound_trait: DefId, bound_nullable: bool) -> bool {
    match ty.unwrap_subset_base() {
        Ty::Trait { id, nullable, .. } => {
            (!*nullable || bound_nullable)
                && (*id == bound_trait || trait_extends_rec(meta, *id, bound_trait))
        }
        Ty::Class { id, nullable, .. } => {
            (!*nullable || bound_nullable)
                && meta.class_extends.get(id).is_some_and(|exts| {
                    exts.iter()
                        .any(|&t| t == bound_trait || trait_extends_rec(meta, t, bound_trait))
                })
        }
        Ty::Datatype { id, .. } => meta.datatype_extends.get(id).is_some_and(|exts| {
            exts.iter()
                .any(|&t| t == bound_trait || trait_extends_rec(meta, t, bound_trait))
        }),
        Ty::Newtype { id, .. } => meta.newtype_extends.get(id).is_some_and(|exts| {
            exts.iter()
                .any(|&t| t == bound_trait || trait_extends_rec(meta, t, bound_trait))
        }),
        Ty::TypeParam { .. } | Ty::Proxy(_) | Ty::Error => true,
        _ => false,
    }
}

fn trait_extends_rec(meta: &Meta2, start: DefId, target: DefId) -> bool {
    let mut stack = vec![start];
    let mut seen = HashSet::new();
    while let Some(cur) = stack.pop() {
        if cur == target {
            return true;
        }
        if !seen.insert(cur) {
            continue;
        }
        if let Some(exts) = meta.trait_extends.get(&cur) {
            stack.extend(exts);
        }
    }
    false
}

#[derive(Clone, Copy)]
#[allow(clippy::struct_excessive_bools)]
struct SemCtx {
    is_static: bool,
    in_ghost: bool,
    allow_old: bool,
    allow_fresh: bool,
    in_ghost_block: bool,
    in_non_ghost_method: bool,
}

struct ReturnMeta<'a> {
    ids: &'a HashSet<LocalId>,
    ghost_slots: &'a [bool],
}

#[allow(clippy::too_many_lines)]
fn check_bodies_semantic(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &Meta2,
    _opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) {
    for st in &ctx.program.subsets {
        if is_inc(pending, st.span) {
            continue;
        }
        let mut ghosts = HashSet::new();
        let sc = SemCtx {
            is_static: true,
            in_ghost: true,
            allow_old: false,
            allow_fresh: false,
            in_ghost_block: false,
            in_non_ghost_method: false,
        };
        check_expr_sem(ctx, meta, sc, &mut ghosts, &st.constraint, diags);
    }
    for nt in &ctx.program.newtypes {
        if is_inc(pending, nt.span) {
            continue;
        }
        if let Some(c) = &nt.constraint {
            let mut ghosts = HashSet::new();
            let sc = SemCtx {
                is_static: true,
                in_ghost: true,
                allow_old: false,
                allow_fresh: false,
                in_ghost_block: false,
                in_non_ghost_method: false,
            };
            check_expr_sem(ctx, meta, sc, &mut ghosts, c, diags);
        }
    }
    for c in &ctx.program.consts {
        if c.is_included || is_inc(pending, c.span) {
            continue;
        }
        let is_ghost = meta.ghost_consts.contains(&c.id);
        let mut ghosts = HashSet::new();
        check_ty_args_constraints(ctx, meta, &c.ty, is_ghost, c.span, diags);
        if let Some(init) = &c.init {
            let sc = SemCtx {
                is_static: c.is_static,
                in_ghost: is_ghost,
                allow_old: false,
                allow_fresh: false,
                in_ghost_block: false,
                in_non_ghost_method: false,
            };
            check_expr_sem(ctx, meta, sc, &mut ghosts, init, diags);
        }
    }
    for it in &pending.iterators {
        if is_inc(pending, it.decl.span) {
            continue;
        }
        let Some(cls) = ctx.class_decl(it.class_id) else {
            continue;
        };
        for y in &it.decl.yields {
            if y.is_ghost {
                continue;
            }
            if let Some(n) = &y.name
                && let Some(field) = cls.fields.iter().find(|f| f.name == n.name)
                && !supports_auto_init(ctx, meta, &field.ty)
            {
                diags.push((
                    y.span,
                    format!(
                        "yield parameter '{}' of iterator '{}' has type '{}' which does not have a known auto-initializer",
                        n.name, it.decl.name.name, field.ty
                    ),
                ));
            }
        }
    }
    for f in &ctx.program.functions {
        if f.is_included || is_inc(pending, f.span) {
            continue;
        }
        let f_ghost = meta.fn_is_ghost.get(&f.id).copied().unwrap_or(false);
        let is_twostate = matches!(
            f.kind,
            FunctionKind::TwostateFunction | FunctionKind::TwostatePredicate
        );
        let mut ghosts: HashSet<LocalId> = f
            .params
            .iter()
            .filter(|p| p.is_ghost)
            .map(|p| p.id)
            .collect();
        for p in &f.params {
            check_ty_args_constraints(ctx, meta, &p.ty, f_ghost || p.is_ghost, p.span, diags);
        }
        check_ty_args_constraints(ctx, meta, &f.return_ty, f_ghost, f.span, diags);

        let req_sc = SemCtx {
            is_static: f.is_static,
            in_ghost: true,
            allow_old: is_twostate,
            allow_fresh: false,
            in_ghost_block: false,
            in_non_ghost_method: false,
        };
        for r in &f.requires {
            check_expr_sem(ctx, meta, req_sc, &mut ghosts, &r.expr, diags);
        }
        let ens_sc = SemCtx {
            is_static: f.is_static,
            in_ghost: true,
            allow_old: is_twostate,
            allow_fresh: is_twostate,
            in_ghost_block: false,
            in_non_ghost_method: false,
        };
        for e in &f.ensures {
            check_expr_sem(ctx, meta, ens_sc, &mut ghosts, &e.expr, diags);
        }
        for d in &f.decreases {
            if let TypedDecreases::Expr(e) = d {
                check_expr_sem(ctx, meta, req_sc, &mut ghosts, e, diags);
            }
        }
        if let Some(body) = &f.body {
            let body_sc = SemCtx {
                is_static: f.is_static,
                in_ghost: f_ghost || f.by_method.is_some(),
                allow_old: is_twostate,
                allow_fresh: is_twostate,
                in_ghost_block: false,
                in_non_ghost_method: false,
            };
            check_expr_sem(ctx, meta, body_sc, &mut ghosts, body, diags);
        }
        if let Some(stmts) = &f.by_method {
            let mut bm_returns: HashSet<LocalId> = HashSet::new();
            let mut bm_ghost_slots = Vec::new();
            if let Some(rv) = &f.return_var {
                bm_returns.insert(rv.id);
                bm_ghost_slots.push(rv.is_ghost);
            }
            let ret_meta = ReturnMeta {
                ids: &bm_returns,
                ghost_slots: &bm_ghost_slots,
            };
            let bm_sc = SemCtx {
                is_static: f.is_static,
                in_ghost: false,
                allow_old: is_twostate,
                allow_fresh: false,
                in_ghost_block: false,
                in_non_ghost_method: true,
            };
            for s in stmts {
                check_stmt_sem(ctx, meta, bm_sc, &ret_meta, &mut ghosts, s, diags);
            }
        }
    }
    for m in &ctx.program.methods {
        if m.is_included || is_inc(pending, m.span) {
            continue;
        }
        let m_ghost = is_method_ghost(meta, m);
        let is_twostate = m.kind == MethodKind::TwostateLemma;
        let return_ids: HashSet<LocalId> = m.returns.iter().map(|r| r.id).collect();
        let return_ghost_slots: Vec<bool> =
            m.returns.iter().map(|r| m_ghost || r.is_ghost).collect();
        let ret_meta = ReturnMeta {
            ids: &return_ids,
            ghost_slots: &return_ghost_slots,
        };
        let mut ghosts: HashSet<LocalId> = m
            .params
            .iter()
            .chain(&m.returns)
            .filter(|v| m_ghost || v.is_ghost)
            .map(|v| v.id)
            .collect();
        for p in &m.params {
            check_ty_args_constraints(ctx, meta, &p.ty, m_ghost || p.is_ghost, p.span, diags);
        }
        for r in &m.returns {
            check_ty_args_constraints(ctx, meta, &r.ty, m_ghost || r.is_ghost, r.span, diags);
        }
        let req_sc = SemCtx {
            is_static: m.is_static,
            in_ghost: true,
            allow_old: is_twostate,
            allow_fresh: false,
            in_ghost_block: false,
            in_non_ghost_method: false,
        };
        for r in &m.requires {
            check_expr_sem(ctx, meta, req_sc, &mut ghosts, &r.expr, diags);
        }
        let ens_sc = SemCtx {
            is_static: m.is_static,
            in_ghost: true,
            allow_old: true,
            allow_fresh: true,
            in_ghost_block: false,
            in_non_ghost_method: false,
        };
        for e in &m.ensures {
            check_expr_sem(ctx, meta, ens_sc, &mut ghosts, &e.expr, diags);
        }
        for d in &m.decreases {
            if let TypedDecreases::Expr(e) = d {
                check_expr_sem(ctx, meta, req_sc, &mut ghosts, e, diags);
            }
        }
        if let Some(stmts) = &m.body {
            let body_sc = SemCtx {
                is_static: m.is_static,
                in_ghost: m_ghost,
                allow_old: true,
                allow_fresh: true,
                in_ghost_block: false,
                in_non_ghost_method: !m_ghost,
            };
            for s in stmts {
                check_stmt_sem(ctx, meta, body_sc, &ret_meta, &mut ghosts, s, diags);
            }
        }
    }
}

fn check_ty_args_constraints(
    ctx: &ResolverCtx,
    meta: &Meta2,
    ty: &Ty,
    in_ghost: bool,
    span: Span,
    diags: &mut Vec<(Span, String)>,
) {
    match ty {
        Ty::Datatype { id, args, name }
        | Ty::Class { id, args, name, .. }
        | Ty::Trait { id, args, name, .. }
        | Ty::Opaque { id, args, name } => {
            check_def_type_args(ctx, meta, *id, name, args, in_ghost, span, diags);
            for a in args {
                check_ty_args_constraints(ctx, meta, a, in_ghost, span, diags);
            }
        }
        Ty::Subset {
            id,
            args,
            base,
            name,
        } => {
            check_def_type_args(ctx, meta, *id, name, args, in_ghost, span, diags);
            check_ty_args_constraints(ctx, meta, base, in_ghost, span, diags);
            for a in args {
                check_ty_args_constraints(ctx, meta, a, in_ghost, span, diags);
            }
        }
        Ty::Seq(t) | Ty::ISet(t) | Ty::Array { elem: t, .. } | Ty::Newtype { base: t, .. } => {
            check_ty_args_constraints(ctx, meta, t, in_ghost, span, diags);
        }
        Ty::Set(t) | Ty::MultiSet(t) => {
            if !in_ghost && !supports_equality_concrete(ctx, meta, t) {
                diags.push((
                    span,
                    format!("set element type '{t}' must support equality"),
                ));
            }
            check_ty_args_constraints(ctx, meta, t, in_ghost, span, diags);
        }
        Ty::Map(k, v) => {
            if !in_ghost && !supports_equality_concrete(ctx, meta, k) {
                diags.push((span, format!("map key type '{k}' must support equality")));
            }
            check_ty_args_constraints(ctx, meta, k, in_ghost, span, diags);
            check_ty_args_constraints(ctx, meta, v, in_ghost, span, diags);
        }
        Ty::IMap(k, v) => {
            check_ty_args_constraints(ctx, meta, k, in_ghost, span, diags);
            check_ty_args_constraints(ctx, meta, v, in_ghost, span, diags);
        }
        Ty::Tuple(es) => {
            for e in es {
                check_ty_args_constraints(ctx, meta, e, in_ghost, span, diags);
            }
        }
        Ty::Arrow { params, ret, .. } => {
            for p in params {
                check_ty_args_constraints(ctx, meta, p, in_ghost, span, diags);
            }
            check_ty_args_constraints(ctx, meta, ret, in_ghost, span, diags);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn check_def_type_args(
    ctx: &ResolverCtx,
    meta: &Meta2,
    def_id: DefId,
    def_name: &str,
    type_args: &[Ty],
    in_ghost: bool,
    span: Span,
    diags: &mut Vec<(Span, String)>,
) {
    let Some(reqs) = meta.type_param_reqs.get(&def_id) else {
        return;
    };
    for ((req, bounds), arg) in reqs.iter().zip(type_args) {
        if matches!(arg, Ty::Proxy(_) | Ty::Error) {
            continue;
        }
        let eq_ok = if in_ghost && matches!(arg, Ty::TypeParam { .. }) {
            true
        } else {
            supports_equality_tp_arg(ctx, meta, arg)
        };
        if req.eq && !eq_ok {
            diags.push((
                span,
                format!(
                    "type parameter passed to '{def_name}' must support equality (got '{arg}')"
                ),
            ));
        }
        if req.nonempty && !supports_nonempty(ctx, meta, arg) {
            diags.push((
                span,
                format!("type parameter passed to '{def_name}' must be nonempty (got '{arg}')"),
            ));
        }
        if req.auto_init && !supports_auto_init(ctx, meta, arg) {
            diags.push((
                span,
                format!("type parameter passed to '{def_name}' must be auto-init (got '{arg}')"),
            ));
        }
        if req.no_ref && !contains_no_references(ctx, meta, arg) {
            diags.push((
                span,
                format!(
                    "type parameter passed to '{def_name}' must contain no references (got '{arg}')"
                ),
            ));
        }
        for &(b, b_nullable) in bounds {
            if !ty_satisfies_trait(meta, arg, b, b_nullable) {
                let bname = ctx.trait_decl(b).map_or("trait", |t| t.name.as_str());
                diags.push((
                    span,
                    format!("type parameter passed to '{def_name}' must meet type bound '{bname}' (got '{arg}')"),
                ));
            }
        }
    }
}

#[allow(clippy::too_many_lines)]
fn check_expr_sem(
    ctx: &ResolverCtx,
    meta: &Meta2,
    sc: SemCtx,
    ghosts: &mut HashSet<LocalId>,
    expr: &TypedExpr,
    diags: &mut Vec<(Span, String)>,
) {
    match &expr.kind {
        TypedExprKind::This => {
            if sc.is_static {
                diags.push((
                    expr.span,
                    "'this' is not allowed in a 'static' context".to_owned(),
                ));
            }
        }
        TypedExprKind::Old { expr: inner, .. } => {
            if !sc.allow_old {
                diags.push((
                    expr.span,
                    "old expressions are not allowed in this context".to_owned(),
                ));
            }
            let inner_sc = SemCtx {
                in_ghost: true,
                ..sc
            };
            check_expr_sem(ctx, meta, inner_sc, ghosts, inner, diags);
        }
        TypedExprKind::Fresh { expr: inner, .. } => {
            if !sc.allow_fresh {
                diags.push((
                    expr.span,
                    "fresh expressions are not allowed in this context".to_owned(),
                ));
            }
            let inner_sc = SemCtx {
                in_ghost: true,
                ..sc
            };
            check_expr_sem(ctx, meta, inner_sc, ghosts, inner, diags);
        }
        TypedExprKind::Allocated(inner) => {
            let inner_sc = SemCtx {
                in_ghost: true,
                ..sc
            };
            check_expr_sem(ctx, meta, inner_sc, ghosts, inner, diags);
        }
        TypedExprKind::Local(id, name) => {
            if !sc.in_ghost && ghosts.contains(id) {
                diags.push((
                    expr.span,
                    format!(
                        "ghost variables such as {name} are allowed only in specification contexts"
                    ),
                ));
            }
        }
        TypedExprKind::ConstRef(cid, name, r) => {
            if let Some(rec) = r {
                check_expr_sem(ctx, meta, sc, ghosts, rec, diags);
            }
            if !sc.in_ghost && meta.ghost_consts.contains(cid) {
                diags.push((
                    expr.span,
                    format!("ghost constant '{name}' is allowed only in specification contexts"),
                ));
            }
        }
        TypedExprKind::FunctionCall {
            func,
            type_args,
            receiver,
            prefix_k,
            args,
        } => {
            if let Some(f) = ctx.function(*func) {
                check_def_type_args(
                    ctx,
                    meta,
                    *func,
                    &f.name,
                    type_args,
                    sc.in_ghost,
                    expr.span,
                    diags,
                );
                let is_fn_value =
                    args.is_empty() && matches!(expr.ty.unwrap_subset_base(), Ty::Arrow { .. });
                let f_is_ghost = meta.fn_is_ghost.get(func).copied().unwrap_or(false);
                if !sc.in_ghost {
                    if f_is_ghost {
                        diags.push((
                            expr.span,
                            format!("a call to a ghost function ('{}') is allowed only in specification contexts", f.name),
                        ));
                    } else if is_fn_value && meta.fn_has_ghost_param.contains(func) {
                        diags.push((
                            expr.span,
                            format!("a function with ghost parameters ('{}') can be used as a value only in specification contexts", f.name),
                        ));
                    }
                }
                if let Some(k) = prefix_k {
                    let k_sc = SemCtx {
                        in_ghost: true,
                        ..sc
                    };
                    check_expr_sem(ctx, meta, k_sc, ghosts, k, diags);
                }
                if let Some(rec) = receiver {
                    let rec_sc = if f_is_ghost {
                        SemCtx {
                            in_ghost: true,
                            ..sc
                        }
                    } else {
                        sc
                    };
                    check_expr_sem(ctx, meta, rec_sc, ghosts, rec, diags);
                }
                for (idx, a) in args.iter().enumerate() {
                    let param_ghost = f.params.get(idx).is_some_and(|p| p.is_ghost);
                    let arg_sc = if param_ghost {
                        SemCtx {
                            in_ghost: true,
                            ..sc
                        }
                    } else {
                        sc
                    };
                    check_expr_sem(ctx, meta, arg_sc, ghosts, a, diags);
                }
            }
        }
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            type_args,
            args,
        } => {
            let ctor_is_ghost = meta.ghost_ctors.contains(&(*datatype, *ctor_idx));
            if let Some(dt) = ctx.datatype(*datatype) {
                check_def_type_args(
                    ctx,
                    meta,
                    *datatype,
                    &dt.name,
                    type_args,
                    sc.in_ghost,
                    expr.span,
                    diags,
                );
                if !sc.in_ghost && ctor_is_ghost {
                    diags.push((
                        expr.span,
                        "a ghost datatype constructor is allowed only in specification contexts"
                            .to_owned(),
                    ));
                }
            }
            let p_ghosts = meta.ghost_ctor_params.get(&(*datatype, *ctor_idx));
            for (idx, a) in args.iter().enumerate() {
                let param_ghost = ctor_is_ghost
                    || p_ghosts.is_some_and(|pg| pg.get(idx).copied().unwrap_or(false));
                let arg_sc = if param_ghost {
                    SemCtx {
                        in_ghost: true,
                        ..sc
                    }
                } else {
                    sc
                };
                check_expr_sem(ctx, meta, arg_sc, ghosts, a, diags);
            }
        }
        TypedExprKind::DatatypeDiscriminator {
            receiver,
            datatype,
            ctor_idx,
        } => {
            if !sc.in_ghost && meta.ghost_ctors.contains(&(*datatype, *ctor_idx)) {
                diags.push((
                    expr.span,
                    "a ghost discriminator is allowed only in specification contexts".to_owned(),
                ));
            }
            check_expr_sem(ctx, meta, sc, ghosts, receiver, diags);
        }
        TypedExprKind::Binary { op, left, right } => {
            if matches!(op, BinOp::DecreasesTo | BinOp::NonincreasesTo) && !sc.in_ghost {
                diags.push((
                    expr.span,
                    "a `decreases to` expression is allowed only in specification and ghost contexts".to_owned(),
                ));
            }
            if !sc.in_ghost
                && matches!(op, BinOp::Eq | BinOp::Neq)
                && !meta.such_that_eq_spans.contains(&expr.span)
                && !is_simple_ctor_value(ctx, meta, left)
                && !is_simple_ctor_value(ctx, meta, right)
                && !is_empty_collection_or_null(left)
                && !is_empty_collection_or_null(right)
                && (!supports_equality_tp_arg(ctx, meta, &left.ty)
                    || !supports_equality_tp_arg(ctx, meta, &right.ty))
            {
                diags.push((
                    expr.span,
                    format!("== can only be applied to expressions of types that support equality (got '{}')", left.ty),
                ));
            }
            check_expr_sem(ctx, meta, sc, ghosts, left, diags);
            check_expr_sem(ctx, meta, sc, ghosts, right, diags);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            let g_sc = SemCtx {
                in_ghost: true,
                ..sc
            };
            check_expr_sem(ctx, meta, g_sc, ghosts, k, diags);
            check_expr_sem(ctx, meta, sc, ghosts, left, diags);
            check_expr_sem(ctx, meta, sc, ghosts, right, diags);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            check_expr_sem(ctx, meta, sc, ghosts, first, diags);
            for (op, rhs) in ops {
                if !sc.in_ghost
                    && matches!(op, BinOp::Eq | BinOp::Neq)
                    && !is_simple_ctor_value(ctx, meta, first)
                    && !is_simple_ctor_value(ctx, meta, rhs)
                    && !is_empty_collection_or_null(first)
                    && !is_empty_collection_or_null(rhs)
                    && !supports_equality_tp_arg(ctx, meta, &rhs.ty)
                {
                    diags.push((
                        expr.span,
                        format!("== can only be applied to expressions of types that support equality (got '{}')", rhs.ty),
                    ));
                }
                check_expr_sem(ctx, meta, sc, ghosts, rhs, diags);
            }
        }
        TypedExprKind::SetDisplay { elems, .. } => {
            for e in elems {
                check_expr_sem(ctx, meta, sc, ghosts, e, diags);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                check_expr_sem(ctx, meta, sc, ghosts, k, diags);
                check_expr_sem(ctx, meta, sc, ghosts, v, diags);
            }
        }
        TypedExprKind::MapMember { receiver, member } => {
            if !sc.in_ghost
                && matches!(
                    member,
                    crate::hir::MapMemberKind::Values | crate::hir::MapMemberKind::Items
                )
                && let Ty::Map(_, val_ty) = receiver.ty.unwrap_subset_base()
                && !supports_equality_tp_arg(ctx, meta, val_ty)
            {
                diags.push((
                    expr.span,
                    format!("Cannot compute the set of Values because the type of the range of the map ({val_ty}) does not support equality"),
                ));
            }
            check_expr_sem(ctx, meta, sc, ghosts, receiver, diags);
        }
        TypedExprKind::SetComprehension {
            kind,
            binders,
            range,
            term,
            map_val,
            triggers,
        } => {
            if !sc.in_ghost {
                for b in binders {
                    if !has_finite_compilable_bound(
                        ctx,
                        meta,
                        b.id,
                        &b.ty,
                        b.span,
                        range.as_deref(),
                        None,
                    ) || range
                        .as_deref()
                        .is_some_and(|r| expr_has_uncompilable_type_test_bound(b.id, &b.ty, r))
                        || binder_has_ghost_subset_test(meta, b.id, &b.ty, range.as_deref())
                    {
                        let msg = if matches!(kind, CompKind::Iset | CompKind::Imap) {
                            "the result of a set comprehension must be finite in non-ghost contexts"
                        } else {
                            "set comprehensions in non-ghost contexts must be compilable"
                        };
                        diags.push((b.span, msg.to_owned()));
                    }
                }
            } else if matches!(kind, CompKind::Set | CompKind::Map)
                && let Some(r) = range.as_deref()
            {
                for b in binders {
                    if expr_uses_infinite_in(b.id, r)
                        && !has_finite_compilable_bound(
                            ctx,
                            meta,
                            b.id,
                            &b.ty,
                            b.span,
                            Some(r),
                            None,
                        )
                    {
                        diags.push((
                            b.span,
                            "the result of a set comprehension must be finite".to_owned(),
                        ));
                    }
                }
            }
            for b in binders {
                check_ty_args_constraints(ctx, meta, &b.ty, sc.in_ghost, b.span, diags);
                if sc.in_ghost && b.is_ghost {
                    ghosts.insert(b.id);
                }
            }
            if let Some(r) = range {
                check_expr_sem(ctx, meta, sc, ghosts, r, diags);
            }
            if let Some(t) = term {
                check_expr_sem(ctx, meta, sc, ghosts, t, diags);
            }
            if let Some(mv) = map_val {
                check_expr_sem(ctx, meta, sc, ghosts, mv, diags);
            }
            for tr in triggers {
                for e in tr {
                    check_expr_sem(ctx, meta, sc, ghosts, e, diags);
                }
            }
        }
        TypedExprKind::Quantifier {
            kind,
            binders,
            range,
            body,
            triggers,
            ..
        } => {
            if !sc.in_ghost {
                for b in binders {
                    let quant_guard = range.as_deref().or_else(|| match kind {
                        QuantKind::Forall => match &body.kind {
                            TypedExprKind::Binary {
                                op: BinOp::Implies,
                                left,
                                ..
                            } => Some(left.as_ref()),
                            _ => Some(body.as_ref()),
                        },
                        QuantKind::Exists => Some(body.as_ref()),
                    });
                    if !has_finite_compilable_bound(
                        ctx,
                        meta,
                        b.id,
                        &b.ty,
                        b.span,
                        range.as_deref(),
                        Some((*kind, body.as_ref())),
                    ) || binder_has_ghost_subset_test(meta, b.id, &b.ty, quant_guard)
                    {
                        diags.push((
                            b.span,
                            "quantifiers in non-ghost contexts must be compilable".to_owned(),
                        ));
                    }
                }
            }
            for b in binders {
                check_ty_args_constraints(ctx, meta, &b.ty, sc.in_ghost, b.span, diags);
                if sc.in_ghost && b.is_ghost {
                    ghosts.insert(b.id);
                }
            }
            if let Some(r) = range {
                check_expr_sem(ctx, meta, sc, ghosts, r, diags);
            }
            check_expr_sem(ctx, meta, sc, ghosts, body, diags);
            for tr in triggers {
                for e in tr {
                    check_expr_sem(ctx, meta, sc, ghosts, e, diags);
                }
            }
        }
        TypedExprKind::Let {
            is_ghost,
            vars,
            is_such_that,
            rhs,
            body,
        } => {
            let rhs_sc = if *is_ghost {
                SemCtx {
                    in_ghost: true,
                    ..sc
                }
            } else {
                sc
            };
            for r in rhs {
                check_expr_sem(ctx, meta, rhs_sc, ghosts, r, diags);
            }
            for (idx, v) in vars.iter().enumerate() {
                let inferred = *is_ghost
                    || v.is_ghost
                    || (*is_such_that
                        && rhs
                            .first()
                            .is_some_and(|p| expr_references_ghost(ctx, meta, ghosts, p)))
                    || rhs
                        .get(idx)
                        .is_some_and(|r| expr_references_ghost(ctx, meta, ghosts, r));
                if inferred {
                    ghosts.insert(v.id);
                }
            }
            check_expr_sem(ctx, meta, sc, ghosts, body, diags);
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            field_name,
            ..
        } => {
            if !sc.in_ghost && is_field_ghost_on_ty(ctx, meta, &receiver.ty, field_name) {
                diags.push((
                    expr.span,
                    format!("ghost field '{field_name}' is allowed only in specification contexts"),
                ));
            }
            check_expr_sem(ctx, meta, sc, ghosts, receiver, diags);
        }
        TypedExprKind::Tuple(es)
        | TypedExprKind::SeqDisplay(es)
        | TypedExprKind::MultiSetDisplay(es) => {
            for e in es {
                check_expr_sem(ctx, meta, sc, ghosts, e, diags);
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            check_expr_sem(ctx, meta, sc, ghosts, len, diags);
            check_expr_sem(ctx, meta, sc, ghosts, init, diags);
        }
        TypedExprKind::Cardinality(e)
        | TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::IsType { expr: e, .. }
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::MultiSetFrom(e) => check_expr_sem(ctx, meta, sc, ghosts, e, diags),
        TypedExprKind::DatatypeUpdate {
            receiver,
            datatype,
            updates,
        } => {
            check_expr_sem(ctx, meta, sc, ghosts, receiver, diags);
            for (fname, v) in updates {
                let f_ghost = meta
                    .ghost_dt_fields
                    .get(&(*datatype, fname.clone()))
                    .copied()
                    .unwrap_or(false);
                let v_sc = if f_ghost {
                    SemCtx {
                        in_ghost: true,
                        ..sc
                    }
                } else {
                    sc
                };
                check_expr_sem(ctx, meta, v_sc, ghosts, v, diags);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            check_expr_sem(ctx, meta, sc, ghosts, callee, diags);
            for a in args {
                check_expr_sem(ctx, meta, sc, ghosts, a, diags);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            check_expr_sem(ctx, meta, sc, ghosts, receiver, diags);
            for i in indices {
                check_expr_sem(ctx, meta, sc, ghosts, i, diags);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            check_expr_sem(ctx, meta, sc, ghosts, receiver, diags);
            check_expr_sem(ctx, meta, sc, ghosts, index, diags);
            check_expr_sem(ctx, meta, sc, ghosts, value, diags);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            check_expr_sem(ctx, meta, sc, ghosts, receiver, diags);
            if let Some(s) = start {
                check_expr_sem(ctx, meta, sc, ghosts, s, diags);
            }
            if let Some(e) = end {
                check_expr_sem(ctx, meta, sc, ghosts, e, diags);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(&(erase_then, erase_else)) = meta.ghost_ite_ifs.get(&expr.span) {
                let g_sc = SemCtx {
                    in_ghost: true,
                    ..sc
                };
                check_expr_sem(ctx, meta, g_sc, ghosts, cond, diags);
                let then_sc = if erase_then { g_sc } else { sc };
                let else_sc = if erase_else { g_sc } else { sc };
                check_expr_sem(ctx, meta, then_sc, ghosts, then_branch, diags);
                check_expr_sem(ctx, meta, else_sc, ghosts, else_branch, diags);
            } else {
                check_expr_sem(ctx, meta, sc, ghosts, cond, diags);
                check_expr_sem(ctx, meta, sc, ghosts, then_branch, diags);
                check_expr_sem(ctx, meta, sc, ghosts, else_branch, diags);
            }
        }
        TypedExprKind::Match { scrutinee, cases } => {
            check_expr_sem(ctx, meta, sc, ghosts, scrutinee, diags);
            for c in cases {
                check_pattern_sem(&c.pattern, ghosts);
                check_expr_sem(ctx, meta, sc, ghosts, &c.body, diags);
            }
        }
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            body,
            ..
        } => {
            let l_sc = SemCtx {
                allow_fresh: false,
                ..sc
            };
            for p in params {
                if p.is_ghost {
                    ghosts.insert(p.id);
                }
            }
            let r_sc = SemCtx {
                in_ghost: true,
                ..l_sc
            };
            for r in reads {
                check_expr_sem(ctx, meta, r_sc, ghosts, r, diags);
            }
            for r in requires {
                check_expr_sem(ctx, meta, r_sc, ghosts, r, diags);
            }
            check_expr_sem(ctx, meta, l_sc, ghosts, body, diags);
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            let empty_ids = HashSet::new();
            let empty = ReturnMeta {
                ids: &empty_ids,
                ghost_slots: &[],
            };
            let stmt_sc = SemCtx {
                in_ghost: true,
                in_ghost_block: true,
                ..sc
            };
            check_stmt_sem(ctx, meta, stmt_sc, &empty, ghosts, stmt, diags);
            check_expr_sem(ctx, meta, sc, ghosts, inner, diags);
        }
        TypedExprKind::FieldRead { receiver, .. } | TypedExprKind::ArrayLength { receiver, .. } => {
            check_expr_sem(ctx, meta, sc, ghosts, receiver, diags);
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            if let Some(r) = receiver {
                check_expr_sem(ctx, meta, sc, ghosts, r, diags);
            }
            for i in indices {
                check_expr_sem(ctx, meta, sc, ghosts, i, diags);
            }
        }
        TypedExprKind::NewObject { ctor_id, args, .. } => {
            let ctor_opt = ctor_id.and_then(|cid| ctx.method(cid));
            let m_ghost = ctor_opt.is_some_and(|m| is_method_ghost(meta, m));
            for (idx, a) in args.iter().enumerate() {
                let p_ghost = m_ghost
                    || ctor_opt.is_some_and(|m| m.params.get(idx).is_some_and(|p| p.is_ghost));
                let a_sc = if p_ghost {
                    SemCtx {
                        in_ghost: true,
                        ..sc
                    }
                } else {
                    sc
                };
                check_expr_sem(ctx, meta, a_sc, ghosts, a, diags);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                check_expr_sem(ctx, meta, sc, ghosts, d, diags);
            }
            if let Some(i) = init {
                check_expr_sem(ctx, meta, sc, ghosts, i, diags);
            }
        }
        TypedExprKind::Unchanged { exprs, .. } => {
            let u_sc = SemCtx {
                allow_old: true,
                ..sc
            };
            for e in exprs {
                check_expr_sem(ctx, meta, u_sc, ghosts, e, diags);
            }
        }
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Null
        | TypedExprKind::Error
        | TypedExprKind::Unreachable => {}
    }
}

fn check_pattern_sem(pat: &TypedPattern, ghosts: &mut HashSet<LocalId>) {
    match pat {
        TypedPattern::Var(v) if v.is_ghost => {
            ghosts.insert(v.id);
        }
        TypedPattern::Ctor { args, .. } => {
            for a in args {
                check_pattern_sem(a, ghosts);
            }
        }
        TypedPattern::Tuple { elems, .. } => {
            for e in elems {
                check_pattern_sem(e, ghosts);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            check_pattern_sem(left, ghosts);
            check_pattern_sem(right, ghosts);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_lines)]
fn check_stmt_sem(
    ctx: &ResolverCtx,
    meta: &Meta2,
    sc: SemCtx,
    ret_meta: &ReturnMeta<'_>,
    ghosts: &mut HashSet<LocalId>,
    stmt: &TypedStmt,
    diags: &mut Vec<(Span, String)>,
) {
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => {
            for s in stmts {
                check_stmt_sem(ctx, meta, sc, ret_meta, ghosts, s, diags);
            }
        }
        TypedStmtKind::VarDecl { vars, init } => {
            for v in vars {
                check_ty_args_constraints(
                    ctx,
                    meta,
                    &v.ty,
                    sc.in_ghost || v.is_ghost,
                    v.span,
                    diags,
                );
                if v.is_ghost || sc.in_ghost {
                    ghosts.insert(v.id);
                }
            }
            if let Some(init) = init {
                match init {
                    TypedVarInit::Assign(rhs) => {
                        if rhs.len() == 1
                            && vars.len() > 1
                            && let Some(TypedAssignRhs::Expr(e)) = rhs.first()
                        {
                            let rhs_ghost = vars.iter().any(|v| v.is_ghost)
                                || sc.in_ghost
                                || expr_references_ghost(ctx, meta, ghosts, e);
                            if rhs_ghost {
                                for v in vars {
                                    ghosts.insert(v.id);
                                }
                            }
                            let g_sc = if rhs_ghost {
                                SemCtx {
                                    in_ghost: true,
                                    ..sc
                                }
                            } else {
                                sc
                            };
                            check_expr_sem(ctx, meta, g_sc, ghosts, e, diags);
                        } else {
                            for (idx, v) in vars.iter().enumerate() {
                                let rhs_sc = if v.is_ghost || sc.in_ghost {
                                    SemCtx {
                                        in_ghost: true,
                                        ..sc
                                    }
                                } else {
                                    sc
                                };
                                if let Some(TypedAssignRhs::Expr(e)) = rhs.get(idx) {
                                    if !v.is_ghost
                                        && !sc.in_ghost
                                        && expr_references_ghost(ctx, meta, ghosts, e)
                                    {
                                        // Unannotated `var x := ghost_expr` could be auto-ghosted, OR check explicit.
                                        // Check RHS in ghost mode so nested ops don't fail unnecessarily, mark v ghost!
                                        ghosts.insert(v.id);
                                        let g_sc = SemCtx {
                                            in_ghost: true,
                                            ..sc
                                        };
                                        check_expr_sem(ctx, meta, g_sc, ghosts, e, diags);
                                    } else {
                                        check_expr_sem(ctx, meta, rhs_sc, ghosts, e, diags);
                                    }
                                }
                            }
                        }
                        let lhs_ids: Vec<Option<LocalId>> =
                            vars.iter().map(|v| Some(v.id)).collect();
                        check_bind_or_return_ghost(
                            ctx,
                            meta,
                            sc,
                            ret_meta,
                            ghosts,
                            stmt.span,
                            &lhs_ids,
                            &[],
                            diags,
                        );
                    }
                    TypedVarInit::SuchThat {
                        predicate: pred, ..
                    } => {
                        let is_assume = ctx.assume_such_that_spans.contains(&stmt.span);
                        let any_ghost = vars.iter().any(|v| v.is_ghost)
                            || (!is_assume && expr_references_ghost(ctx, meta, ghosts, pred));
                        if any_ghost || sc.in_ghost {
                            for v in vars {
                                ghosts.insert(v.id);
                            }
                        }
                        let pred_sc = if any_ghost || sc.in_ghost || is_assume {
                            SemCtx {
                                in_ghost: true,
                                ..sc
                            }
                        } else {
                            sc
                        };
                        check_expr_sem(ctx, meta, pred_sc, ghosts, pred, diags);
                    }
                }
            }
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            for (idx, l) in lhs.iter().enumerate() {
                let mut lhs_ghost = assign_lhs_is_ghost(ctx, meta, ghosts, l);
                if (sc.in_ghost || sc.in_ghost_block) && !lhs_ghost && sc.in_non_ghost_method {
                    diags.push((
                        stmt.span,
                        "assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context".to_owned(),
                    ));
                }
                if let Some(TypedAssignRhs::Expr(e)) = rhs.get(idx) {
                    if !sc.in_ghost_block
                        && !lhs_ghost
                        && !sc.in_ghost
                        && let TypedAssignLhs::Local(lid, _, _, _) = l
                        && !ret_meta.ids.contains(lid)
                        && expr_references_ghost(ctx, meta, ghosts, e)
                    {
                        ghosts.insert(*lid);
                        lhs_ghost = true;
                    }
                    let r_sc = if lhs_ghost {
                        SemCtx {
                            in_ghost: true,
                            ..sc
                        }
                    } else {
                        sc
                    };
                    check_expr_sem(ctx, meta, r_sc, ghosts, e, diags);
                }
            }
            check_bind_or_return_ghost(ctx, meta, sc, ret_meta, ghosts, stmt.span, &[], lhs, diags);
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            let lhs_ghost = lhs
                .iter()
                .all(|l| assign_lhs_is_ghost(ctx, meta, ghosts, l));
            let p_sc = if lhs_ghost || sc.in_ghost {
                SemCtx {
                    in_ghost: true,
                    ..sc
                }
            } else {
                sc
            };
            check_expr_sem(ctx, meta, p_sc, ghosts, predicate, diags);
        }
        TypedStmtKind::MethodCall {
            method,
            type_args,
            receiver,
            prefix_k,
            args,
            outs,
        } => {
            if let Some(m) = ctx.method(*method) {
                check_def_type_args(
                    ctx,
                    meta,
                    *method,
                    &m.name,
                    type_args,
                    sc.in_ghost,
                    stmt.span,
                    diags,
                );
                let m_ghost = is_method_ghost(meta, m);
                if let Some(k) = prefix_k {
                    let k_sc = SemCtx {
                        in_ghost: true,
                        ..sc
                    };
                    check_expr_sem(ctx, meta, k_sc, ghosts, k, diags);
                }
                if let Some(rec) = receiver {
                    let rec_sc = if m_ghost {
                        SemCtx {
                            in_ghost: true,
                            ..sc
                        }
                    } else {
                        sc
                    };
                    check_expr_sem(ctx, meta, rec_sc, ghosts, rec, diags);
                }
                for (idx, a) in args.iter().enumerate() {
                    let p_ghost = m_ghost || m.params.get(idx).is_some_and(|p| p.is_ghost);
                    let a_sc = if p_ghost {
                        SemCtx {
                            in_ghost: true,
                            ..sc
                        }
                    } else {
                        sc
                    };
                    check_expr_sem(ctx, meta, a_sc, ghosts, a, diags);
                }
                for (idx, o) in outs.iter().enumerate() {
                    let r_ghost = m_ghost || m.returns.get(idx).is_some_and(|r| r.is_ghost);
                    let lhs_ghost = assign_lhs_is_ghost(ctx, meta, ghosts, o);
                    if !lhs_ghost && (r_ghost || sc.in_ghost || sc.in_ghost_block) {
                        if let TypedAssignLhs::Local(lid, _, _, _) = o
                            && !ret_meta.ids.contains(lid)
                            && !sc.in_ghost_block
                        {
                            ghosts.insert(*lid);
                        } else {
                            diags.push((
                                stmt.span,
                                "cannot assign ghost out-parameter to non-ghost variable"
                                    .to_owned(),
                            ));
                        }
                    }
                }
            }
            check_bind_or_return_ghost(
                ctx,
                meta,
                sc,
                ret_meta,
                ghosts,
                stmt.span,
                &[],
                outs,
                diags,
            );
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cond_ghost = cond
                .as_ref()
                .is_some_and(|c| expr_references_ghost(ctx, meta, ghosts, c));
            let ghost_body = cond_ghost
                && stmts_are_ghost_only(ctx, meta, ghosts, then_branch)
                && else_branch
                    .as_deref()
                    .is_none_or(|eb| stmt_is_ghost_only(ctx, meta, ghosts, eb));
            let eff_sc = if ghost_body {
                SemCtx {
                    in_ghost: true,
                    in_ghost_block: sc.in_ghost_block,
                    ..sc
                }
            } else {
                sc
            };
            if let Some(c) = cond {
                check_expr_sem(ctx, meta, eff_sc, ghosts, c, diags);
            }
            for s in then_branch {
                check_stmt_sem(ctx, meta, eff_sc, ret_meta, ghosts, s, diags);
            }
            if let Some(eb) = else_branch {
                check_stmt_sem(ctx, meta, eff_sc, ret_meta, ghosts, eb, diags);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, body, _) in cases {
                let ghost_body = expr_references_ghost(ctx, meta, ghosts, g)
                    && stmts_are_ghost_only(ctx, meta, ghosts, body);
                let eff_sc = if ghost_body {
                    SemCtx {
                        in_ghost: true,
                        ..sc
                    }
                } else {
                    sc
                };
                check_expr_sem(ctx, meta, eff_sc, ghosts, g, diags);
                for s in body {
                    check_stmt_sem(ctx, meta, eff_sc, ret_meta, ghosts, s, diags);
                }
            }
        }
        TypedStmtKind::While {
            cond,
            invariants,
            decreases,
            body,
            ..
        } => {
            let cond_ghost = cond
                .as_ref()
                .is_some_and(|c| expr_references_ghost(ctx, meta, ghosts, c));
            let ghost_loop = cond_ghost
                && body
                    .as_ref()
                    .is_some_and(|b| !b.is_empty() && stmts_are_ghost_only(ctx, meta, ghosts, b));
            let eff_sc = if ghost_loop {
                SemCtx {
                    in_ghost: true,
                    ..sc
                }
            } else {
                sc
            };
            if let Some(c) = cond {
                check_expr_sem(ctx, meta, eff_sc, ghosts, c, diags);
            }
            let spec_sc = SemCtx {
                in_ghost: true,
                allow_old: sc.allow_old,
                allow_fresh: sc.allow_fresh,
                ..sc
            };
            for inv in invariants {
                check_expr_sem(ctx, meta, spec_sc, ghosts, &inv.expr, diags);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    check_expr_sem(ctx, meta, spec_sc, ghosts, e, diags);
                }
            }
            if let Some(b) = body {
                for s in b {
                    check_stmt_sem(ctx, meta, eff_sc, ret_meta, ghosts, s, diags);
                }
            }
        }
        TypedStmtKind::For {
            var,
            start,
            end,
            invariants,
            decreases,
            body,
            ..
        } => {
            if var.is_ghost {
                ghosts.insert(var.id);
            }
            check_expr_sem(ctx, meta, sc, ghosts, start, diags);
            if let Some(e) = end {
                check_expr_sem(ctx, meta, sc, ghosts, e, diags);
            }
            let spec_sc = SemCtx {
                in_ghost: true,
                ..sc
            };
            for inv in invariants {
                check_expr_sem(ctx, meta, spec_sc, ghosts, &inv.expr, diags);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    check_expr_sem(ctx, meta, spec_sc, ghosts, e, diags);
                }
            }
            if let Some(b) = body {
                for s in b {
                    check_stmt_sem(ctx, meta, sc, ret_meta, ghosts, s, diags);
                }
            }
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            let cond_ghost = expr_references_ghost(ctx, meta, ghosts, scrutinee);
            let ghost_body = cond_ghost
                && cases
                    .iter()
                    .all(|c| stmts_are_ghost_only(ctx, meta, ghosts, &c.body));
            let eff_sc = if ghost_body {
                SemCtx {
                    in_ghost: true,
                    in_ghost_block: sc.in_ghost_block,
                    ..sc
                }
            } else {
                sc
            };
            check_expr_sem(ctx, meta, eff_sc, ghosts, scrutinee, diags);
            for c in cases {
                check_pattern_sem(&c.pattern, ghosts);
                for s in &c.body {
                    check_stmt_sem(ctx, meta, eff_sc, ret_meta, ghosts, s, diags);
                }
            }
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            let g_sc = SemCtx {
                in_ghost: true,
                in_ghost_block: true,
                ..sc
            };
            check_expr_sem(ctx, meta, g_sc, ghosts, expr, diags);
            if let Some(b) = by_block {
                for s in b {
                    check_stmt_sem(ctx, meta, g_sc, ret_meta, ghosts, s, diags);
                }
            }
        }
        TypedStmtKind::Assume { expr, .. } | TypedStmtKind::AssumeWf { expr } => {
            let g_sc = SemCtx {
                in_ghost: true,
                in_ghost_block: true,
                ..sc
            };
            check_expr_sem(ctx, meta, g_sc, ghosts, expr, diags);
        }
        TypedStmtKind::Opaque { ensures, body } => {
            let g_sc = SemCtx {
                in_ghost: true,
                in_ghost_block: true,
                ..sc
            };
            for e in ensures {
                check_expr_sem(ctx, meta, g_sc, ghosts, &e.expr, diags);
            }
            for s in body {
                check_stmt_sem(ctx, meta, sc, ret_meta, ghosts, s, diags);
            }
        }
        TypedStmtKind::Calc {
            default_op_k,
            lines,
            ..
        } => {
            let g_sc = SemCtx {
                in_ghost: true,
                in_ghost_block: true,
                ..sc
            };
            if let Some(k) = default_op_k {
                check_expr_sem(ctx, meta, g_sc, ghosts, k, diags);
            }
            for l in lines {
                check_expr_sem(ctx, meta, g_sc, ghosts, &l.expr, diags);
                if let Some(k) = &l.op_k {
                    check_expr_sem(ctx, meta, g_sc, ghosts, k, diags);
                }
                for h in &l.hints {
                    for s in h {
                        check_stmt_sem(ctx, meta, g_sc, ret_meta, ghosts, s, diags);
                    }
                }
            }
        }
        TypedStmtKind::Forall {
            binders,
            range,
            ensures,
            body,
        } => {
            let is_proof_forall = body.is_none()
                || !ensures.is_empty()
                || body
                    .as_ref()
                    .is_some_and(|b| stmts_are_ghost_only(ctx, meta, ghosts, b));
            for b in binders {
                check_ty_args_constraints(ctx, meta, &b.ty, sc.in_ghost, b.span, diags);
                if (sc.in_ghost || is_proof_forall) && b.is_ghost {
                    ghosts.insert(b.id);
                }
            }
            if !sc.in_ghost && !is_proof_forall && body.is_some() {
                for b in binders {
                    if !has_finite_compilable_bound(
                        ctx,
                        meta,
                        b.id,
                        &b.ty,
                        b.span,
                        range.as_ref(),
                        None,
                    ) {
                        diags.push((
                            b.span,
                            "non-compilable range in forall statement".to_owned(),
                        ));
                    }
                }
            }
            let r_sc = if is_proof_forall {
                SemCtx {
                    in_ghost: true,
                    ..sc
                }
            } else {
                sc
            };
            if let Some(r) = range {
                check_expr_sem(ctx, meta, r_sc, ghosts, r, diags);
            }
            let g_sc = SemCtx {
                in_ghost: true,
                ..sc
            };
            for e in ensures {
                check_expr_sem(ctx, meta, g_sc, ghosts, e, diags);
            }
            if let Some(b) = body {
                for s in b {
                    check_stmt_sem(ctx, meta, r_sc, ret_meta, ghosts, s, diags);
                }
            }
        }
        TypedStmtKind::ExprStmt(e) => check_expr_sem(ctx, meta, sc, ghosts, e, diags),
        TypedStmtKind::Expect { expr, msg } => {
            check_expr_sem(ctx, meta, sc, ghosts, expr, diags);
            if let Some(m) = msg {
                check_expr_sem(ctx, meta, sc, ghosts, m, diags);
            }
        }
        TypedStmtKind::Return { values } => {
            for (idx, v) in values.iter().enumerate() {
                let r_ghost = ret_meta.ghost_slots.get(idx).copied().unwrap_or(false);
                let v_sc = if r_ghost {
                    SemCtx {
                        in_ghost: true,
                        ..sc
                    }
                } else {
                    sc
                };
                check_expr_sem(ctx, meta, v_sc, ghosts, v, diags);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            check_stmt_sem(ctx, meta, sc, ret_meta, ghosts, inner, diags);
        }
        TypedStmtKind::Print(args) => {
            for a in args {
                check_expr_sem(ctx, meta, sc, ghosts, a, diags);
            }
        }
        TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => {}
    }
}

fn is_outcome_member_ghost(ctx: &ResolverCtx, meta: &Meta2, ty: &Ty, member: &str) -> bool {
    let check_fns_methods = |fns: &[DefId], methods: &[DefId]| -> Option<bool> {
        for &fid in fns {
            if let Some(f) = ctx.function(fid)
                && f.name == member
            {
                return Some(meta.fn_is_ghost.get(&fid).copied().unwrap_or(false));
            }
        }
        for &mid in methods {
            if let Some(m) = ctx.method(mid)
                && m.name == member
            {
                return Some(is_method_ghost(meta, m));
            }
        }
        None
    };
    match ty.unwrap_subset_base() {
        Ty::Datatype { id, .. } => {
            let Some(dt) = ctx.datatype(*id) else {
                return false;
            };
            if let Some(g) = check_fns_methods(&dt.functions, &dt.methods) {
                return g;
            }
            meta.ghost_dt_fields
                .get(&(*id, member.to_owned()))
                .copied()
                .unwrap_or(false)
        }
        Ty::Class { id, .. } => {
            let Some(cl) = ctx.class_decl(*id) else {
                return false;
            };
            if let Some(g) = check_fns_methods(&cl.functions, &cl.methods) {
                return g;
            }
            if let Some(f) = cl.fields.iter().find(|f| f.name == member) {
                return f.is_ghost;
            }
            for &cid in &cl.consts {
                if let Some(c) = ctx.program.consts.iter().find(|c| c.id == cid)
                    && c.name == member
                {
                    return meta.ghost_consts.contains(&cid);
                }
            }
            false
        }
        Ty::Trait { id, .. } => {
            let Some(tr) = ctx.trait_decl(*id) else {
                return false;
            };
            if let Some(g) = check_fns_methods(&tr.functions, &tr.methods) {
                return g;
            }
            tr.fields.iter().any(|f| f.name == member && f.is_ghost)
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn check_bind_or_return_ghost(
    ctx: &ResolverCtx,
    meta: &Meta2,
    sc: SemCtx,
    ret_meta: &ReturnMeta<'_>,
    ghosts: &mut HashSet<LocalId>,
    span: Span,
    var_ids: &[Option<LocalId>],
    lhs: &[TypedAssignLhs],
    diags: &mut Vec<(Span, String)>,
) {
    let Some((rhs0_ty, is_var_decl)) = ctx.bind_or_return_info.get(&span) else {
        return;
    };
    if is_outcome_member_ghost(ctx, meta, rhs0_ty, "Extract") {
        if *is_var_decl {
            for id in var_ids.iter().flatten() {
                ghosts.insert(*id);
            }
            for l in lhs {
                if let TypedAssignLhs::Local(id, ..) = l {
                    ghosts.insert(*id);
                }
            }
        } else {
            let all_lhs_ghost = lhs
                .iter()
                .all(|l| assign_lhs_is_ghost(ctx, meta, ghosts, l));
            if !all_lhs_ghost && !sc.in_ghost {
                diags.push((
                    span,
                    "The Extract member may not be ghost unless the initial LHS is ghost"
                        .to_owned(),
                ));
            }
        }
    }
    if is_outcome_member_ghost(ctx, meta, rhs0_ty, "PropagateFailure")
        && !sc.in_ghost
        && !ret_meta.ghost_slots.is_empty()
        && ret_meta.ghost_slots.iter().any(|&g| !g)
    {
        diags.push((
            span,
            "The PropagateFailure member may not be ghost unless the enclosing method's result is ghost".to_owned(),
        ));
    }
    if is_outcome_member_ghost(ctx, meta, rhs0_ty, "IsFailure")
        && !sc.in_ghost
        && !sc.in_ghost_block
    {
        diags.push((
            span,
            "The IsFailure member may not be ghost in a non-ghost method".to_owned(),
        ));
    }
}

fn stmts_are_ghost_only(
    ctx: &ResolverCtx,
    meta: &Meta2,
    ghosts: &HashSet<LocalId>,
    stmts: &[TypedStmt],
) -> bool {
    let mut local_vars = HashSet::new();
    stmts_are_ghost_only_with_locals(ctx, meta, ghosts, &mut local_vars, stmts)
}

fn stmts_are_ghost_only_with_locals(
    ctx: &ResolverCtx,
    meta: &Meta2,
    ghosts: &HashSet<LocalId>,
    local_vars: &mut HashSet<LocalId>,
    stmts: &[TypedStmt],
) -> bool {
    stmts
        .iter()
        .all(|s| stmt_is_ghost_only_with_locals(ctx, meta, ghosts, local_vars, s))
}

fn stmt_is_ghost_only(
    ctx: &ResolverCtx,
    meta: &Meta2,
    ghosts: &HashSet<LocalId>,
    stmt: &TypedStmt,
) -> bool {
    let mut local_vars = HashSet::new();
    stmt_is_ghost_only_with_locals(ctx, meta, ghosts, &mut local_vars, stmt)
}

fn stmt_is_ghost_only_with_locals(
    ctx: &ResolverCtx,
    meta: &Meta2,
    ghosts: &HashSet<LocalId>,
    local_vars: &mut HashSet<LocalId>,
    stmt: &TypedStmt,
) -> bool {
    match &stmt.kind {
        TypedStmtKind::Assert { .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::While { body: None, .. }
        | TypedStmtKind::For { body: None, .. } => true,
        TypedStmtKind::Opaque { body, .. } => {
            stmts_are_ghost_only_with_locals(ctx, meta, ghosts, local_vars, body)
        }
        TypedStmtKind::Block(stmts) => {
            stmts_are_ghost_only_with_locals(ctx, meta, ghosts, local_vars, stmts)
        }
        TypedStmtKind::VarDecl { vars, .. } => {
            for v in vars {
                local_vars.insert(v.id);
            }
            true
        }
        TypedStmtKind::Assign { lhs, .. } | TypedStmtKind::AssignSuchThat { lhs, .. } => {
            lhs.iter().all(|l| match l {
                TypedAssignLhs::Local(id, ..) => ghosts.contains(id) || local_vars.contains(id),
                _ => assign_lhs_is_ghost(ctx, meta, ghosts, l),
            })
        }
        TypedStmtKind::MethodCall { method, outs, .. } => {
            ctx.method(*method)
                .is_some_and(|m| is_method_ghost(meta, m))
                && outs.iter().all(|o| match o {
                    TypedAssignLhs::Local(id, ..) => ghosts.contains(id) || local_vars.contains(id),
                    _ => assign_lhs_is_ghost(ctx, meta, ghosts, o),
                })
        }
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            stmts_are_ghost_only_with_locals(ctx, meta, ghosts, local_vars, then_branch)
                && else_branch.as_deref().is_none_or(|eb| {
                    stmt_is_ghost_only_with_locals(ctx, meta, ghosts, local_vars, eb)
                })
        }
        TypedStmtKind::IfCase { cases } => cases.iter().all(|(_, body, _)| {
            stmts_are_ghost_only_with_locals(ctx, meta, ghosts, local_vars, body)
        }),
        TypedStmtKind::While { body: Some(b), .. } | TypedStmtKind::For { body: Some(b), .. } => {
            stmts_are_ghost_only_with_locals(ctx, meta, ghosts, local_vars, b)
        }
        TypedStmtKind::Match { cases, .. } => cases
            .iter()
            .all(|c| stmts_are_ghost_only_with_locals(ctx, meta, ghosts, local_vars, &c.body)),
        TypedStmtKind::Forall { body, .. } => body
            .as_ref()
            .is_none_or(|b| stmts_are_ghost_only_with_locals(ctx, meta, ghosts, local_vars, b)),
        TypedStmtKind::Label { stmt: inner, .. } => {
            stmt_is_ghost_only_with_locals(ctx, meta, ghosts, local_vars, inner)
        }
        _ => false,
    }
}

fn assign_lhs_is_ghost(
    ctx: &ResolverCtx,
    meta: &Meta2,
    ghosts: &HashSet<LocalId>,
    lhs: &TypedAssignLhs,
) -> bool {
    match lhs {
        TypedAssignLhs::Local(id, _, _, _) => ghosts.contains(id),
        TypedAssignLhs::Field {
            receiver, field, ..
        } => is_field_ghost_on_ty(ctx, meta, &receiver.ty, field),
        TypedAssignLhs::Index { .. } => false,
    }
}

fn is_field_ghost_on_ty(ctx: &ResolverCtx, meta: &Meta2, ty: &Ty, field: &str) -> bool {
    match ty.unwrap_subset_base() {
        Ty::Class { id, .. } => {
            if let Some(c) = ctx.class_decl(*id) {
                if let Some(f) = c.fields.iter().find(|f| f.name == field) {
                    return f.is_ghost;
                }
                if c.consts.iter().any(|&cid| {
                    ctx.const_decl(cid)
                        .is_some_and(|cn| cn.name == field && meta.ghost_consts.contains(&cid))
                }) {
                    return true;
                }
                for ext in &c.extends {
                    if is_field_ghost_on_ty(ctx, meta, ext, field) {
                        return true;
                    }
                }
            }
            false
        }
        Ty::Trait { id, .. } => {
            if let Some(t) = ctx.trait_decl(*id) {
                if let Some(f) = t.fields.iter().find(|f| f.name == field) {
                    return f.is_ghost;
                }
                if t.consts.iter().any(|&cid| {
                    ctx.const_decl(cid)
                        .is_some_and(|cn| cn.name == field && meta.ghost_consts.contains(&cid))
                }) {
                    return true;
                }
                for ext in &t.extends {
                    if is_field_ghost_on_ty(ctx, meta, ext, field) {
                        return true;
                    }
                }
            }
            false
        }
        _ => false,
    }
}

#[allow(clippy::too_many_lines)]
fn expr_references_ghost(
    ctx: &ResolverCtx,
    meta: &Meta2,
    ghosts: &HashSet<LocalId>,
    expr: &TypedExpr,
) -> bool {
    match &expr.kind {
        TypedExprKind::Local(id, _) => ghosts.contains(id),
        TypedExprKind::ConstRef(cid, _, r) => {
            meta.ghost_consts.contains(cid)
                || r.as_ref()
                    .is_some_and(|rec| expr_references_ghost(ctx, meta, ghosts, rec))
        }
        TypedExprKind::Old { .. }
        | TypedExprKind::Fresh { .. }
        | TypedExprKind::Allocated(_)
        | TypedExprKind::Unchanged { .. } => true,
        TypedExprKind::Quantifier {
            kind,
            binders,
            range,
            body,
            ..
        } => {
            !binders.iter().all(|b| {
                has_finite_compilable_bound(
                    ctx,
                    meta,
                    b.id,
                    &b.ty,
                    b.span,
                    range.as_deref(),
                    Some((*kind, body.as_ref())),
                )
            }) || range
                .as_deref()
                .is_some_and(|r| expr_references_ghost(ctx, meta, ghosts, r))
                || expr_references_ghost(ctx, meta, ghosts, body)
        }
        TypedExprKind::SetComprehension {
            binders,
            range,
            term,
            map_val,
            ..
        } => {
            !binders.iter().all(|b| {
                has_finite_compilable_bound(ctx, meta, b.id, &b.ty, b.span, range.as_deref(), None)
            }) || range
                .as_deref()
                .is_some_and(|r| expr_references_ghost(ctx, meta, ghosts, r))
                || term
                    .as_deref()
                    .is_some_and(|t| expr_references_ghost(ctx, meta, ghosts, t))
                || map_val
                    .as_deref()
                    .is_some_and(|m| expr_references_ghost(ctx, meta, ghosts, m))
        }
        TypedExprKind::FunctionCall {
            func,
            args,
            receiver,
            ..
        } => {
            let fn_params = ctx.function(*func);
            meta.fn_is_ghost.get(func).copied().unwrap_or(false)
                || receiver
                    .as_ref()
                    .is_some_and(|r| expr_references_ghost(ctx, meta, ghosts, r))
                || args.iter().enumerate().any(|(i, a)| {
                    !fn_params.is_some_and(|f| f.params.get(i).is_some_and(|p| p.is_ghost))
                        && expr_references_ghost(ctx, meta, ghosts, a)
                })
        }
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let ctor_params = ctx
                .datatype(*datatype)
                .and_then(|dt| dt.ctors.get(*ctor_idx));
            meta.ghost_ctors.contains(&(*datatype, *ctor_idx))
                || args.iter().enumerate().any(|(i, a)| {
                    !ctor_params.is_some_and(|c| c.params.get(i).is_some_and(|p| p.is_ghost))
                        && expr_references_ghost(ctx, meta, ghosts, a)
                })
        }
        TypedExprKind::Binary { op, left, right } => {
            matches!(op, BinOp::DecreasesTo | BinOp::NonincreasesTo)
                || expr_references_ghost(ctx, meta, ghosts, left)
                || expr_references_ghost(ctx, meta, ghosts, right)
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            expr_references_ghost(ctx, meta, ghosts, k)
                || expr_references_ghost(ctx, meta, ghosts, left)
                || expr_references_ghost(ctx, meta, ghosts, right)
        }
        TypedExprKind::ChainedRel { first, ops } => {
            expr_references_ghost(ctx, meta, ghosts, first)
                || ops
                    .iter()
                    .any(|(_, r)| expr_references_ghost(ctx, meta, ghosts, r))
        }
        TypedExprKind::Index { receiver, indices } => {
            expr_references_ghost(ctx, meta, ghosts, receiver)
                || indices
                    .iter()
                    .any(|i| expr_references_ghost(ctx, meta, ghosts, i))
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            expr_references_ghost(ctx, meta, ghosts, receiver)
                || start
                    .as_deref()
                    .is_some_and(|s| expr_references_ghost(ctx, meta, ghosts, s))
                || end
                    .as_deref()
                    .is_some_and(|e| expr_references_ghost(ctx, meta, ghosts, e))
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            expr_references_ghost(ctx, meta, ghosts, callee)
                || args
                    .iter()
                    .any(|a| expr_references_ghost(ctx, meta, ghosts, a))
        }
        TypedExprKind::Tuple(es)
        | TypedExprKind::SeqDisplay(es)
        | TypedExprKind::MultiSetDisplay(es) => es
            .iter()
            .any(|e| expr_references_ghost(ctx, meta, ghosts, e)),
        TypedExprKind::SetDisplay { elems, .. } => elems
            .iter()
            .any(|e| expr_references_ghost(ctx, meta, ghosts, e)),
        TypedExprKind::MapDisplay { entries, .. } => entries.iter().any(|(k, v)| {
            expr_references_ghost(ctx, meta, ghosts, k)
                || expr_references_ghost(ctx, meta, ghosts, v)
        }),
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::Cardinality(e)
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. } => {
            expr_references_ghost(ctx, meta, ghosts, e)
        }
        TypedExprKind::NewObject { ctor_id, args, .. } => {
            let ctor_opt = ctor_id.and_then(|cid| ctx.method(cid));
            ctor_opt.is_some_and(|m| is_method_ghost(meta, m))
                || args.iter().enumerate().any(|(idx, a)| {
                    let is_ghost_param =
                        ctor_opt.is_some_and(|m| m.params.get(idx).is_some_and(|p| p.is_ghost));
                    !is_ghost_param && expr_references_ghost(ctx, meta, ghosts, a)
                })
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            dims.iter()
                .any(|d| expr_references_ghost(ctx, meta, ghosts, d))
                || init
                    .as_deref()
                    .is_some_and(|i| expr_references_ghost(ctx, meta, ghosts, i))
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_references_ghost(ctx, meta, ghosts, cond)
                || expr_references_ghost(ctx, meta, ghosts, then_branch)
                || expr_references_ghost(ctx, meta, ghosts, else_branch)
        }
        TypedExprKind::Let { vars, body, .. } => {
            if vars.iter().any(|v| v.is_ghost) {
                let mut inner_ghosts = ghosts.clone();
                for v in vars {
                    if v.is_ghost {
                        inner_ghosts.insert(v.id);
                    }
                }
                expr_references_ghost(ctx, meta, &inner_ghosts, body)
            } else {
                expr_references_ghost(ctx, meta, ghosts, body)
            }
        }
        _ => false,
    }
}

fn is_finite_ty(ctx: &ResolverCtx, ty: &Ty) -> bool {
    match ty.unwrap_subset_base() {
        Ty::Bool | Ty::Char | Ty::BitVec(_) => true,
        Ty::Newtype { base, .. } if matches!(base.as_ref(), Ty::BitVec(_)) => true,
        Ty::Datatype { id, args, .. } => {
            let Some(dt) = ctx.datatype(*id) else {
                return false;
            };
            if dt.is_codatatype {
                return false;
            }
            let mapping: Vec<(u32, Ty)> = dt
                .type_params
                .iter()
                .map(|tp| tp.id)
                .zip(args.iter().cloned())
                .collect();
            dt.ctors.iter().all(|c| {
                c.params.iter().all(|p| {
                    let pt = p.ty.substitute_params(&mapping);
                    !ty_mentions_def_id(&pt, *id) && is_finite_ty(ctx, &pt)
                })
            })
        }
        _ => false,
    }
}

fn has_finite_compilable_bound(
    ctx: &ResolverCtx,
    meta: &Meta2,
    binder_id: LocalId,
    binder_ty: &Ty,
    binder_span: Span,
    range: Option<&TypedExpr>,
    quant_body: Option<(QuantKind, &TypedExpr)>,
) -> bool {
    if meta.domain_bounded_spans.contains(&binder_span) || is_finite_ty(ctx, binder_ty) {
        return true;
    }

    let mut clauses: Vec<&TypedExpr> = Vec::new();
    if let Some(r) = range {
        clauses.push(r);
    }
    if let Some((kind, body)) = quant_body {
        match kind {
            QuantKind::Forall => {
                if let TypedExprKind::Binary {
                    op: BinOp::Implies,
                    left,
                    ..
                } = &body.kind
                {
                    clauses.push(left);
                } else {
                    clauses.push(body);
                }
            }
            QuantKind::Exists => clauses.push(body),
        }
    }
    if clauses.is_empty() {
        return false;
    }
    clauses
        .into_iter()
        .any(|c| expr_bounds_var(meta, binder_id, binder_ty, c))
}

fn ty_has_erased_subset_constraint(ty: &Ty) -> bool {
    match ty {
        Ty::Nat | Ty::Subset { .. } => true,
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Ghost(t) => {
            ty_has_erased_subset_constraint(t)
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            ty_has_erased_subset_constraint(k) || ty_has_erased_subset_constraint(v)
        }
        Ty::Tuple(ts) => ts.iter().any(ty_has_erased_subset_constraint),
        Ty::Datatype { args, .. }
        | Ty::Class { args, .. }
        | Ty::Trait { args, .. }
        | Ty::Opaque { args, .. } => args.iter().any(ty_has_erased_subset_constraint),
        Ty::Array { elem, .. } => ty_has_erased_subset_constraint(elem),
        _ => false,
    }
}

fn ty_needs_uncompilable_runtime_type_test(var_ty: &Ty, elem_ty: &Ty) -> bool {
    if var_ty == elem_ty {
        return false;
    }
    match var_ty.unwrap_subset_base() {
        Ty::Class { args, .. } | Ty::Trait { args, .. } | Ty::Datatype { args, .. } => {
            args.iter().any(ty_has_erased_subset_constraint)
        }
        Ty::Array { elem, .. } => ty_has_erased_subset_constraint(elem),
        _ => false,
    }
}

fn expr_has_uncompilable_type_test_bound(var_id: LocalId, var_ty: &Ty, expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            expr_has_uncompilable_type_test_bound(var_id, var_ty, left)
                || expr_has_uncompilable_type_test_bound(var_id, var_ty, right)
        }
        TypedExprKind::Binary {
            op: BinOp::In,
            left,
            right,
        } if is_local(left, var_id) => {
            let elem = match right.ty.unwrap_subset_base() {
                Ty::Set(e) | Ty::Seq(e) | Ty::MultiSet(e) | Ty::Map(e, _) => e.as_ref(),
                _ => return false,
            };
            ty_needs_uncompilable_runtime_type_test(var_ty, elem)
        }
        _ => false,
    }
}

fn expr_bounds_var(meta: &Meta2, var_id: LocalId, var_ty: &Ty, expr: &TypedExpr) -> bool {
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

fn check_bound_expr(
    var_id: LocalId,
    var_ty: &Ty,
    expr: &TypedExpr,
    has_lo: &mut bool,
    has_hi: &mut bool,
) -> bool {
    check_bound_expr_with_meta(None, var_id, var_ty, expr, has_lo, has_hi)
}

fn expr_uses_infinite_in(var_id: LocalId, expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::And | BinOp::Or,
            left,
            right,
        } => expr_uses_infinite_in(var_id, left) || expr_uses_infinite_in(var_id, right),
        TypedExprKind::Binary {
            op: BinOp::In | BinOp::NotIn,
            left,
            right,
        } => {
            is_local(left, var_id)
                && matches!(right.ty.unwrap_subset_base(), Ty::ISet(_) | Ty::IMap(_, _))
        }
        TypedExprKind::ChainedRel { first, ops } => {
            let mut prev = first.as_ref();
            for (op, next) in ops {
                if *op == BinOp::In
                    && is_local(prev, var_id)
                    && matches!(next.ty.unwrap_subset_base(), Ty::ISet(_) | Ty::IMap(_, _))
                {
                    return true;
                }
                prev = next;
            }
            false
        }
        _ => false,
    }
}

#[allow(clippy::too_many_lines)]
fn check_bound_expr_with_meta(
    meta: Option<&Meta2>,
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
            op: BinOp::In | BinOp::NotIn,
            left,
            right,
        } => {
            is_local(left, var_id)
                && !matches!(right.ty.unwrap_subset_base(), Ty::ISet(_) | Ty::IMap(_, _))
        }
        TypedExprKind::Unary {
            op: UnOp::Not,
            expr: inner,
        } => {
            matches!(
                &inner.kind,
                TypedExprKind::Binary {
                    op: BinOp::In,
                    left,
                    right,
                } if is_local(left, var_id)
                    && !matches!(
                        right.ty.unwrap_subset_base(),
                        Ty::ISet(_) | Ty::IMap(_, _)
                    )
            )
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

fn is_local(expr: &TypedExpr, target: LocalId) -> bool {
    match &expr.kind {
        TypedExprKind::Local(id, _) => *id == target,
        TypedExprKind::Cast { expr: inner, .. } => is_local(inner, target),
        _ => false,
    }
}

fn expr_mentions_local(expr: &TypedExpr, target: LocalId) -> bool {
    match &expr.kind {
        TypedExprKind::Local(id, _) => *id == target,
        TypedExprKind::Binary { left, right, .. } => {
            expr_mentions_local(left, target) || expr_mentions_local(right, target)
        }
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::Cardinality(e) => expr_mentions_local(e, target),
        TypedExprKind::FunctionCall { receiver, args, .. } => {
            receiver
                .as_ref()
                .is_some_and(|r| expr_mentions_local(r, target))
                || args.iter().any(|a| expr_mentions_local(a, target))
        }
        TypedExprKind::Index { receiver, indices } => {
            expr_mentions_local(receiver, target)
                || indices.iter().any(|i| expr_mentions_local(i, target))
        }
        _ => false,
    }
}

fn check_ast_by_blocks(
    _ctx: &ResolverCtx,
    pending: &PendingUnits,
    _meta: &Meta2,
    diags: &mut Vec<(Span, String)>,
) {
    for pm in &pending.methods {
        if is_inc(pending, pm.decl.span) || pm.decl.is_ghost {
            continue;
        }
        if let Some(body) = &pm.decl.body {
            walk_ast_by_blocks(&body.stmts, false, diags);
        }
    }
}

fn walk_ast_by_blocks(stmts: &[Stmt], in_by: bool, diags: &mut Vec<(Span, String)>) {
    for s in stmts {
        match s {
            Stmt::CallOrExpr {
                by_block: Some(bb), ..
            } => {
                walk_ast_by_blocks(&bb.stmts, true, diags);
            }
            Stmt::Assign { lhs, span, .. } if in_by => {
                if !lhs.is_empty() {
                    diags.push((
                        *span,
                        "assignment to non-ghost variable is not allowed in a `by` block"
                            .to_owned(),
                    ));
                }
            }
            Stmt::Block(b)
            | Stmt::While { body: Some(b), .. }
            | Stmt::For { body: Some(b), .. }
            | Stmt::Opaque { body: b, .. } => walk_ast_by_blocks(&b.stmts, in_by, diags),
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                walk_ast_by_blocks(&then_branch.stmts, in_by, diags);
                if let Some(eb) = else_branch {
                    walk_ast_by_blocks(std::slice::from_ref(eb.as_ref()), in_by, diags);
                }
            }
            _ => {}
        }
    }
}

fn ty_mentions_def_id(ty: &Ty, target: DefId) -> bool {
    match ty {
        Ty::Datatype { id, args, .. }
        | Ty::Class { id, args, .. }
        | Ty::Trait { id, args, .. }
        | Ty::Opaque { id, args, .. } => {
            *id == target || args.iter().any(|a| ty_mentions_def_id(a, target))
        }
        Ty::Subset { id, base, args, .. } => {
            *id == target
                || ty_mentions_def_id(base, target)
                || args.iter().any(|a| ty_mentions_def_id(a, target))
        }
        Ty::Newtype { id, base, .. } => *id == target || ty_mentions_def_id(base, target),
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Array { elem: t, .. } => {
            ty_mentions_def_id(t, target)
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            ty_mentions_def_id(k, target) || ty_mentions_def_id(v, target)
        }
        Ty::Tuple(es) => es.iter().any(|e| ty_mentions_def_id(e, target)),
        Ty::Arrow { params, ret, .. } => {
            params.iter().any(|p| ty_mentions_def_id(p, target)) || ty_mentions_def_id(ret, target)
        }
        _ => false,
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

fn is_empty_collection_or_null(expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::Null => true,
        TypedExprKind::SeqDisplay(e) | TypedExprKind::MultiSetDisplay(e) => e.is_empty(),
        TypedExprKind::SetDisplay { elems, .. } => elems.is_empty(),
        TypedExprKind::MapDisplay { entries, .. } => entries.is_empty(),
        _ => false,
    }
}

fn is_simple_ctor_value(ctx: &ResolverCtx, meta: &Meta2, expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::DatatypeCtor { args, .. } => args
            .iter()
            .all(|a| is_simple_ctor_value(ctx, meta, a) || supports_equality(ctx, meta, &a.ty)),
        _ => false,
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
                if let bayleaf_syntax::SpecClause::Requires { expr: r, .. } = sp {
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
                init: Some(bayleaf_syntax::VarInit::Assign(rhs)),
                ..
            } => {
                for r in rhs {
                    match r {
                        bayleaf_syntax::AssignRhs::Expr(e)
                        | bayleaf_syntax::AssignRhs::BindOrReturn(e) => {
                            collect_ast_domain_binders(e, out);
                        }
                        bayleaf_syntax::AssignRhs::Expect { expr, msg, .. } => {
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
                init: Some(bayleaf_syntax::VarInit::SuchThat { pred, .. }),
                ..
            } => collect_ast_domain_binders(pred, out),
            Stmt::Assign { rhs, .. } => {
                for r in rhs {
                    match r {
                        bayleaf_syntax::AssignRhs::Expr(e)
                        | bayleaf_syntax::AssignRhs::BindOrReturn(e) => {
                            collect_ast_domain_binders(e, out);
                        }
                        bayleaf_syntax::AssignRhs::Expect { expr, msg, .. } => {
                            collect_ast_domain_binders(expr, out);
                            if let Some(m) = msg {
                                collect_ast_domain_binders(m, out);
                            }
                        }
                        _ => {}
                    }
                }
            }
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

#[allow(clippy::too_many_lines)]
fn collect_such_that_eq_expr(expr: &TypedExpr, out: &mut HashSet<Span>) {
    match &expr.kind {
        TypedExprKind::Let {
            vars,
            is_such_that,
            rhs,
            body,
            ..
        } => {
            if *is_such_that && let Some(pred) = rhs.first() {
                let ids: Vec<LocalId> = vars.iter().map(|v| v.id).collect();
                mark_witness_eq_conjuncts(&ids, pred, out);
            }
            for r in rhs {
                collect_such_that_eq_expr(r, out);
            }
            collect_such_that_eq_expr(body, out);
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            collect_such_that_eq_stmts(std::slice::from_ref(stmt.as_ref()), out);
            collect_such_that_eq_expr(inner, out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_such_that_eq_expr(cond, out);
            collect_such_that_eq_expr(then_branch, out);
            collect_such_that_eq_expr(else_branch, out);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            collect_such_that_eq_expr(scrutinee, out);
            for c in cases {
                collect_such_that_eq_expr(&c.body, out);
            }
        }
        TypedExprKind::Binary { left, right, .. } => {
            collect_such_that_eq_expr(left, out);
            collect_such_that_eq_expr(right, out);
        }
        TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::Old { expr: inner, .. }
        | TypedExprKind::Fresh { expr: inner, .. }
        | TypedExprKind::Allocated(inner)
        | TypedExprKind::Cast { expr: inner, .. }
        | TypedExprKind::IsType { expr: inner, .. }
        | TypedExprKind::Cardinality(inner)
        | TypedExprKind::MultiSetFrom(inner)
        | TypedExprKind::RealFloor(inner)
        | TypedExprKind::TupleIndex {
            receiver: inner, ..
        }
        | TypedExprKind::DatatypeDiscriminator {
            receiver: inner, ..
        }
        | TypedExprKind::DatatypeDestructor {
            receiver: inner, ..
        }
        | TypedExprKind::MapMember {
            receiver: inner, ..
        } => {
            collect_such_that_eq_expr(inner, out);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            collect_such_that_eq_expr(first, out);
            for (_, rhs) in ops {
                collect_such_that_eq_expr(rhs, out);
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            collect_such_that_eq_expr(len, out);
            collect_such_that_eq_expr(init, out);
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            collect_such_that_eq_expr(receiver, out);
            for (_, v) in updates {
                collect_such_that_eq_expr(v, out);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            collect_such_that_eq_expr(callee, out);
            for a in args {
                collect_such_that_eq_expr(a, out);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            collect_such_that_eq_expr(receiver, out);
            for idx in indices {
                collect_such_that_eq_expr(idx, out);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            collect_such_that_eq_expr(receiver, out);
            collect_such_that_eq_expr(index, out);
            collect_such_that_eq_expr(value, out);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            collect_such_that_eq_expr(receiver, out);
            if let Some(s) = start {
                collect_such_that_eq_expr(s, out);
            }
            if let Some(e) = end {
                collect_such_that_eq_expr(e, out);
            }
        }
        TypedExprKind::FunctionCall { receiver, args, .. } => {
            if let Some(r) = receiver {
                collect_such_that_eq_expr(r, out);
            }
            for a in args {
                collect_such_that_eq_expr(a, out);
            }
        }
        TypedExprKind::DatatypeCtor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::SeqDisplay(args)
        | TypedExprKind::SetDisplay { elems: args, .. }
        | TypedExprKind::MultiSetDisplay(args) => {
            for a in args {
                collect_such_that_eq_expr(a, out);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                collect_such_that_eq_expr(k, out);
                collect_such_that_eq_expr(v, out);
            }
        }
        TypedExprKind::Lambda {
            requires,
            reads,
            body,
            ..
        } => {
            for r in requires {
                collect_such_that_eq_expr(r, out);
            }
            for r in reads {
                collect_such_that_eq_expr(r, out);
            }
            collect_such_that_eq_expr(body, out);
        }
        TypedExprKind::Quantifier { range, body, .. } => {
            if let Some(r) = range {
                collect_such_that_eq_expr(r, out);
            }
            collect_such_that_eq_expr(body, out);
        }
        TypedExprKind::SetComprehension {
            range,
            term,
            map_val,
            ..
        } => {
            if let Some(r) = range {
                collect_such_that_eq_expr(r, out);
            }
            if let Some(t) = term {
                collect_such_that_eq_expr(t, out);
            }
            if let Some(v) = map_val {
                collect_such_that_eq_expr(v, out);
            }
        }
        _ => {}
    }
}

fn collect_such_that_eq_stmts(stmts: &[TypedStmt], out: &mut HashSet<Span>) {
    for s in stmts {
        match &s.kind {
            TypedStmtKind::Block(b) => collect_such_that_eq_stmts(b, out),
            TypedStmtKind::VarDecl {
                vars,
                init: Some(init),
            } => match init {
                TypedVarInit::SuchThat {
                    predicate: pred, ..
                } => {
                    let ids: Vec<LocalId> = vars.iter().map(|v| v.id).collect();
                    mark_witness_eq_conjuncts(&ids, pred, out);
                    collect_such_that_eq_expr(pred, out);
                }
                TypedVarInit::Assign(rhs) => {
                    for r in rhs {
                        if let TypedAssignRhs::Expr(e) = r {
                            collect_such_that_eq_expr(e, out);
                        }
                    }
                }
            },
            TypedStmtKind::Assign { rhs, .. } => {
                for r in rhs {
                    if let TypedAssignRhs::Expr(e) = r {
                        collect_such_that_eq_expr(e, out);
                    }
                }
            }
            TypedStmtKind::AssignSuchThat { lhs, predicate } => {
                let ids: Vec<LocalId> = lhs
                    .iter()
                    .filter_map(|l| match l {
                        TypedAssignLhs::Local(id, ..) => Some(*id),
                        _ => None,
                    })
                    .collect();
                mark_witness_eq_conjuncts(&ids, predicate, out);
                collect_such_that_eq_expr(predicate, out);
            }
            TypedStmtKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                if let Some(c) = cond {
                    collect_such_that_eq_expr(c, out);
                }
                collect_such_that_eq_stmts(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_such_that_eq_stmts(std::slice::from_ref(eb.as_ref()), out);
                }
            }
            TypedStmtKind::IfCase { cases } => {
                for (g, b, _) in cases {
                    collect_such_that_eq_expr(g, out);
                    collect_such_that_eq_stmts(b, out);
                }
            }
            TypedStmtKind::While { cond, body, .. } => {
                if let Some(c) = cond {
                    collect_such_that_eq_expr(c, out);
                }
                if let Some(b) = body {
                    collect_such_that_eq_stmts(b, out);
                }
            }
            TypedStmtKind::For { body: Some(b), .. } | TypedStmtKind::Opaque { body: b, .. } => {
                collect_such_that_eq_stmts(b, out);
            }
            TypedStmtKind::Match { scrutinee, cases } => {
                collect_such_that_eq_expr(scrutinee, out);
                for c in cases {
                    collect_such_that_eq_stmts(&c.body, out);
                }
            }
            TypedStmtKind::Forall {
                range,
                ensures,
                body,
                ..
            } => {
                if let Some(r) = range {
                    collect_such_that_eq_expr(r, out);
                }
                for e in ensures {
                    collect_such_that_eq_expr(e, out);
                }
                if let Some(b) = body {
                    collect_such_that_eq_stmts(b, out);
                }
            }
            TypedStmtKind::Label { stmt: inner, .. } => {
                collect_such_that_eq_stmts(std::slice::from_ref(inner.as_ref()), out);
            }
            _ => {}
        }
    }
}
