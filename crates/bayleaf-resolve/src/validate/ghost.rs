use std::collections::{HashMap, HashSet};
use std::slice::from_ref;

use bayleaf_core::{DafnyOptions, Span};
use bayleaf_syntax::{BinOp, CompKind, Expr, FunctionKind, MethodKind, QuantKind, Stmt, UnOp};

use crate::model::hir::{
    MapMemberKind, TypedAssignLhs, TypedAssignRhs, TypedDecreases, TypedExpr, TypedExprKind,
    TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit,
};
use crate::model::scope::ResolverCtx;
use crate::model::types::{DefId, LocalId, Ty};
use crate::passes::decl_resolve::PendingUnits;

use super::meta::{ValidationMeta, has_attr, is_inc};
use super::types::{
    check_def_type_args, check_ty_args_constraints, is_finite_ty, supports_equality,
};

/// Returns the ghost variables, which include each variable of a ghost statement or method.
pub(super) fn validate_ghost_and_frames(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) -> HashSet<LocalId> {
    let ghost_locals = check_bodies_semantic(ctx, pending, meta, diags);
    check_ast_by_blocks(ctx, pending, meta, diags);
    check_reads_clauses(ctx, pending, diags);
    validate_print_effects(ctx, pending, opts, diags);
    ghost_locals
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
    /// The method has `decreases *`.
    may_diverge: bool,
}

struct ReturnMeta<'a> {
    ids: &'a HashSet<LocalId>,
    ghost_slots: &'a [bool],
}

#[allow(clippy::too_many_lines)]
fn check_bodies_semantic(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
    diags: &mut Vec<(Span, String)>,
) -> HashSet<LocalId> {
    let mut all_ghosts = HashSet::new();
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
            may_diverge: false,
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
                may_diverge: false,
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
                may_diverge: false,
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
                && !super::types::supports_auto_init(ctx, meta, &field.ty)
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
        let f_ghost = meta.is_fn_ghost(f.id);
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
            may_diverge: false,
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
            may_diverge: false,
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
                may_diverge: false,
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
                may_diverge: false,
            };
            for s in stmts {
                check_stmt_sem(ctx, meta, bm_sc, &ret_meta, &mut ghosts, s, diags);
            }
        }
        all_ghosts.extend(ghosts);
    }
    for m in &ctx.program.methods {
        if m.is_included || is_inc(pending, m.span) {
            continue;
        }
        let m_ghost = meta.is_method_ghost(m);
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
            may_diverge: false,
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
            may_diverge: false,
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
                may_diverge: m
                    .decreases
                    .iter()
                    .any(|d| matches!(d, TypedDecreases::Star(_))),
            };
            for s in stmts {
                check_stmt_sem(ctx, meta, body_sc, &ret_meta, &mut ghosts, s, diags);
            }
        }
        all_ghosts.extend(ghosts);
    }
    all_ghosts
}

/// Dafny reports a ghost loop with `decreases *` only in a method that can have such a loop.
fn check_ghost_loop_ends(
    sc: SemCtx,
    decreases: &[TypedDecreases],
    span: Span,
    diags: &mut Vec<(Span, String)>,
) {
    let has_star = decreases
        .iter()
        .any(|d| matches!(d, TypedDecreases::Star(_)));
    if has_star && sc.in_ghost && sc.may_diverge {
        diags.push((
            span,
            "'decreases *' is not allowed on ghost loops".to_owned(),
        ));
    }
}

#[allow(clippy::too_many_lines)]
fn check_expr_sem(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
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
        TypedExprKind::Allocated(inner) | TypedExprKind::Assigned(inner) => {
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
        TypedExprKind::ConstRef(cid, name, r, _) => {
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
            ..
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
                let f_is_ghost = meta.is_fn_ghost(*func);
                if !sc.in_ghost {
                    if f_is_ghost {
                        diags.push((
                            expr.span,
                            format!(
                                "a call to a ghost function ('{}') is allowed only in specification contexts",
                                f.name
                            ),
                        ));
                    } else if is_fn_value && meta.fn_has_ghost_param.contains(func) {
                        diags.push((
                            expr.span,
                            format!(
                                "a function with ghost parameters ('{}') can be used as a value only in specification contexts",
                                f.name
                            ),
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
                    "a `decreases to` expression is allowed only in specification and ghost contexts"
                        .to_owned(),
                ));
            }
            if !sc.in_ghost
                && matches!(op, BinOp::Eq | BinOp::Neq)
                && !meta.such_that_eq_spans.contains(&expr.span)
                && !is_simple_ctor_value(meta, left)
                && !is_simple_ctor_value(meta, right)
                && !is_empty_collection_or_null(left)
                && !is_empty_collection_or_null(right)
                && (!super::types::supports_equality_operator(ctx, meta, &left.ty)
                    || !super::types::supports_equality_operator(ctx, meta, &right.ty))
            {
                diags.push((
                    expr.span,
                    format!(
                        "== can only be applied to expressions of types that support equality (got '{}')",
                        left.ty
                    ),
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
                    && !is_simple_ctor_value(meta, first)
                    && !is_simple_ctor_value(meta, rhs)
                    && !is_empty_collection_or_null(first)
                    && !is_empty_collection_or_null(rhs)
                    && !super::types::supports_equality_operator(ctx, meta, &rhs.ty)
                {
                    diags.push((
                        expr.span,
                        format!(
                            "== can only be applied to expressions of types that support equality (got '{}')",
                            rhs.ty
                        ),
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
                && matches!(member, MapMemberKind::Values | MapMemberKind::Items)
                && let Ty::Map(_, val_ty) = receiver.ty.unwrap_subset_base()
                && !super::types::supports_equality_tp_arg(meta, val_ty)
            {
                diags.push((
                    expr.span,
                    format!(
                        "Cannot compute the set of Values because the type of the range of the map ({val_ty}) does not support equality"
                    ),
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
            for (idx, r) in rhs.iter().enumerate() {
                let var_ghost = if *is_such_that || (rhs.len() == 1 && vars.len() > 1) {
                    !vars.is_empty() && vars.iter().all(|v| v.is_ghost)
                } else {
                    vars.get(idx).is_some_and(|v| v.is_ghost)
                };
                let rhs_sc = if *is_ghost || var_ghost {
                    SemCtx {
                        in_ghost: true,
                        ..sc
                    }
                } else {
                    sc
                };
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
            datatype,
            field_name,
        } => {
            let is_ghost = meta
                .ghost_dt_fields
                .get(&(*datatype, field_name.clone()))
                .copied()
                .unwrap_or(false)
                || is_field_ghost_on_ty(ctx, meta, &receiver.ty, field_name);
            if !sc.in_ghost && is_ghost {
                diags.push((
                    expr.span,
                    format!("ghost field '{field_name}' is allowed only in specification contexts"),
                ));
            }
            check_expr_sem(ctx, meta, sc, ghosts, receiver, diags);
        }
        TypedExprKind::FieldRead {
            receiver,
            owner,
            field,
        } => {
            let is_ghost = is_field_ghost_on_ty(ctx, meta, &receiver.ty, field)
                || owner.is_some_and(|oid| is_field_ghost_on_owner(ctx, meta, oid, field));
            if !sc.in_ghost && is_ghost {
                diags.push((
                    expr.span,
                    format!("ghost field '{field}' is allowed only in specification contexts"),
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
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::ArrayLength { receiver: e, .. } => {
            check_expr_sem(ctx, meta, sc, ghosts, e, diags);
        }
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
            let m_ghost = ctor_opt.is_some_and(|m| meta.is_method_ghost(m));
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
    meta: &ValidationMeta,
    sc: SemCtx,
    ret_meta: &ReturnMeta<'_>,
    ghosts: &mut HashSet<LocalId>,
    stmt: &TypedStmt,
    diags: &mut Vec<(Span, String)>,
) {
    let is_ghost_frame = match &stmt.kind {
        TypedStmtKind::Modify { .. } => sc.in_ghost || sc.in_ghost_block,
        TypedStmtKind::While { .. } | TypedStmtKind::For { .. } => {
            sc.in_ghost || sc.in_ghost_block || stmts_are_erased(ctx, meta, ghosts, from_ref(stmt))
        }
        _ => false,
    };
    if is_ghost_frame {
        meta.ghost_frames.borrow_mut().insert(stmt.span);
    }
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
            let p_sc =
                if lhs_ghost || sc.in_ghost || ctx.assume_such_that_spans.contains(&stmt.span) {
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
            owner_args: _,
            type_args,
            receiver,
            prefix_k,
            args,
            outs,
            by_block: _,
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
                let m_ghost = meta.is_method_ghost(m);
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
                let is_erased = stmts_are_erased(ctx, meta, ghosts, then_branch)
                    && else_branch
                        .as_deref()
                        .is_none_or(|eb| stmts_are_erased(ctx, meta, ghosts, from_ref(eb)));
                check_expr_sem(ctx, meta, guard_sc(eff_sc, is_erased), ghosts, c, diags);
            }
            for s in then_branch {
                check_stmt_sem(ctx, meta, eff_sc, ret_meta, ghosts, s, diags);
            }
            if let Some(eb) = else_branch {
                check_stmt_sem(ctx, meta, eff_sc, ret_meta, ghosts, eb, diags);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            let is_erased = cases
                .iter()
                .all(|(_, body, _)| stmts_are_erased(ctx, meta, ghosts, body));
            let has_ghost_guard = cases
                .iter()
                .any(|(g, ..)| expr_references_ghost(ctx, meta, ghosts, g));
            for (g, body, _) in cases {
                let ghost_body = has_ghost_guard && stmts_are_ghost_only(ctx, meta, ghosts, body);
                let eff_sc = if ghost_body {
                    SemCtx {
                        in_ghost: true,
                        ..sc
                    }
                } else {
                    sc
                };
                check_expr_sem(ctx, meta, guard_sc(eff_sc, is_erased), ghosts, g, diags);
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
                    .is_none_or(|b| !b.is_empty() && stmts_are_ghost_only(ctx, meta, ghosts, b));
            if ghost_loop {
                meta.ghost_frames.borrow_mut().insert(stmt.span);
            }
            let eff_sc = if ghost_loop {
                SemCtx {
                    in_ghost: true,
                    ..sc
                }
            } else {
                sc
            };
            let is_ghost = SemCtx {
                in_ghost: eff_sc.in_ghost || cond_ghost,
                ..sc
            };
            check_ghost_loop_ends(is_ghost, decreases, stmt.span, diags);
            if let Some(c) = cond {
                let is_erased = body
                    .as_ref()
                    .is_some_and(|b| stmts_are_erased(ctx, meta, ghosts, b))
                    && !decreases
                        .iter()
                        .any(|d| matches!(d, TypedDecreases::Star(_)));
                check_expr_sem(ctx, meta, guard_sc(eff_sc, is_erased), ghosts, c, diags);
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
            // A loop is ghost if its bounds are.
            let ghost_bounds = std::iter::once(start)
                .chain(end)
                .any(|e| expr_references_ghost(ctx, meta, ghosts, e));
            let is_ghost_loop = ghost_bounds
                && body
                    .as_ref()
                    .is_none_or(|b| stmts_are_ghost_only(ctx, meta, ghosts, b));
            let loop_sc = SemCtx {
                in_ghost: sc.in_ghost || is_ghost_loop,
                ..sc
            };
            let bounds_sc = SemCtx {
                in_ghost: loop_sc.in_ghost || body.is_none(),
                ..sc
            };
            for e in std::iter::once(start).chain(end) {
                check_expr_sem(ctx, meta, bounds_sc, ghosts, e, diags);
            }
            if end.is_none() {
                check_ghost_loop_ends(loop_sc, decreases, stmt.span, diags);
                if decreases.is_empty() && loop_sc.in_ghost && sc.may_diverge {
                    diags.push((
                        stmt.span,
                        "a ghost loop must be terminating; make the end-expression specific or add a 'decreases' clause".to_owned(),
                    ));
                }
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
                    check_stmt_sem(ctx, meta, loop_sc, ret_meta, ghosts, s, diags);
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
            let is_erased = cases
                .iter()
                .all(|c| stmts_are_erased(ctx, meta, ghosts, &c.body));
            check_expr_sem(
                ctx,
                meta,
                guard_sc(eff_sc, is_erased),
                ghosts,
                scrutinee,
                diags,
            );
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
        TypedStmtKind::Print(args) | TypedStmtKind::Yield(args) => {
            for a in args {
                check_expr_sem(ctx, meta, sc, ghosts, a, diags);
            }
        }
        TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Modify { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => {}
    }
}

fn is_outcome_member_ghost(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ty: &Ty,
    member: &str,
) -> bool {
    let check_fns_methods = |fns: &[DefId], methods: &[DefId]| -> Option<bool> {
        for &fid in fns {
            if let Some(f) = ctx.function(fid)
                && f.name == member
            {
                return Some(meta.is_fn_ghost(fid));
            }
        }
        for &mid in methods {
            if let Some(m) = ctx.method(mid)
                && m.name == member
            {
                return Some(meta.is_method_ghost(m));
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
                if let Some(c) = ctx.const_decl(cid)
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
    meta: &ValidationMeta,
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

/// The context of a guard. If the compiler erases all that the guard controls, it erases the guard.
const fn guard_sc(sc: SemCtx, is_erased: bool) -> SemCtx {
    SemCtx {
        in_ghost: sc.in_ghost || is_erased,
        ..sc
    }
}

/// Whether the compiler erases `stmts`. Unlike [`stmts_are_ghost_only`], this is false for a jump
/// and for the declaration of a variable that is not ghost.
fn stmts_are_erased(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ghosts: &HashSet<LocalId>,
    stmts: &[TypedStmt],
) -> bool {
    stmts_are_ghost_only(ctx, meta, ghosts, stmts) && !has_compiled_part(stmts)
}

fn has_compiled_part(stmts: &[TypedStmt]) -> bool {
    stmts.iter().enumerate().any(|(i, stmt)| match &stmt.kind {
        TypedStmtKind::Break { .. } | TypedStmtKind::Continue { .. } => true,
        TypedStmtKind::Modify { is_block_start, .. } => !is_block_start,
        TypedStmtKind::VarDecl { vars, .. } => {
            // A variable that gets the result of a lemma is ghost.
            let is_result = |id: LocalId| {
                matches!(
                    stmts.get(i + 1).map(|next| &next.kind),
                    Some(TypedStmtKind::MethodCall { outs, .. })
                        if outs.iter().any(|o| matches!(o, TypedAssignLhs::Local(out, ..) if *out == id))
                )
            };
            vars.iter().any(|v| !v.is_ghost && !is_result(v.id))
        }
        TypedStmtKind::Opaque { body, .. } | TypedStmtKind::Block(body) => has_compiled_part(body),
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            has_compiled_part(then_branch)
                || else_branch
                    .as_deref()
                    .is_some_and(|eb| has_compiled_part(from_ref(eb)))
        }
        TypedStmtKind::IfCase { cases } => cases.iter().any(|(_, body, _)| has_compiled_part(body)),
        // A loop without a body, or one that may not end, is not ghost.
        TypedStmtKind::While {
            body, decreases, ..
        } => {
            decreases
                .iter()
                .any(|d| matches!(d, TypedDecreases::Star(_)))
                || body.as_deref().is_none_or(has_compiled_part)
        }
        TypedStmtKind::For { body, .. } => body.as_deref().is_none_or(has_compiled_part),
        TypedStmtKind::Match { cases, .. } => cases.iter().any(|c| has_compiled_part(&c.body)),
        TypedStmtKind::Label { stmt, .. } => has_compiled_part(from_ref(stmt)),
        _ => false,
    })
}

fn stmts_are_ghost_only(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ghosts: &HashSet<LocalId>,
    stmts: &[TypedStmt],
) -> bool {
    let mut local_vars = HashSet::new();
    stmts_are_ghost_only_with_locals(ctx, meta, ghosts, &mut local_vars, stmts)
}

fn stmts_are_ghost_only_with_locals(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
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
    meta: &ValidationMeta,
    ghosts: &HashSet<LocalId>,
    stmt: &TypedStmt,
) -> bool {
    let mut local_vars = HashSet::new();
    stmt_is_ghost_only_with_locals(ctx, meta, ghosts, &mut local_vars, stmt)
}

fn stmt_is_ghost_only_with_locals(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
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
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Modify { .. }
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::While { body: None, .. }
        | TypedStmtKind::For { body: None, .. } => true,
        TypedStmtKind::Opaque { body, .. } | TypedStmtKind::Block(body) => {
            stmts_are_ghost_only_with_locals(ctx, meta, ghosts, local_vars, body)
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
            ctx.method(*method).is_some_and(|m| meta.is_method_ghost(m))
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

pub(super) fn assign_lhs_is_ghost(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ghosts: &HashSet<LocalId>,
    lhs: &TypedAssignLhs,
) -> bool {
    match lhs {
        TypedAssignLhs::Local(id, _, _, _) => ghosts.contains(id),
        TypedAssignLhs::Field {
            receiver,
            owner,
            field,
            ..
        } => {
            is_field_ghost_on_ty(ctx, meta, &receiver.ty, field)
                || owner.is_some_and(|oid| is_field_ghost_on_owner(ctx, meta, oid, field))
        }
        TypedAssignLhs::Index { .. } => false,
    }
}

fn is_field_ghost_on_owner(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    owner: DefId,
    field: &str,
) -> bool {
    if let Some(c) = ctx.class_decl(owner) {
        if let Some(f) = c.fields.iter().find(|f| f.name == field) {
            return f.is_ghost;
        }
        if c.consts.iter().any(|&cid| {
            ctx.const_decl(cid)
                .is_some_and(|cn| cn.name == field && meta.ghost_consts.contains(&cid))
        }) {
            return true;
        }
        let mut visited = HashSet::new();
        visited.insert(owner);
        return c
            .extends
            .iter()
            .any(|ext| is_field_ghost_on_ty_rec(ctx, meta, ext, field, &mut visited));
    }
    if let Some(t) = ctx.trait_decl(owner) {
        if let Some(f) = t.fields.iter().find(|f| f.name == field) {
            return f.is_ghost;
        }
        if t.consts.iter().any(|&cid| {
            ctx.const_decl(cid)
                .is_some_and(|cn| cn.name == field && meta.ghost_consts.contains(&cid))
        }) {
            return true;
        }
        let mut visited = HashSet::new();
        visited.insert(owner);
        return t
            .extends
            .iter()
            .any(|ext| is_field_ghost_on_ty_rec(ctx, meta, ext, field, &mut visited));
    }
    if let Some(dt) = ctx.datatype(owner) {
        return meta
            .ghost_dt_fields
            .get(&(dt.id, field.to_owned()))
            .copied()
            .unwrap_or(false)
            || dt.consts.iter().any(|&cid| {
                ctx.const_decl(cid)
                    .is_some_and(|cn| cn.name == field && meta.ghost_consts.contains(&cid))
            });
    }
    false
}

fn is_field_ghost_on_ty(ctx: &ResolverCtx, meta: &ValidationMeta, ty: &Ty, field: &str) -> bool {
    let mut visited = HashSet::new();
    is_field_ghost_on_ty_rec(ctx, meta, ty, field, &mut visited)
}

fn is_field_ghost_on_ty_rec(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ty: &Ty,
    field: &str,
    visited: &mut HashSet<DefId>,
) -> bool {
    match ty.unwrap_subset_base() {
        Ty::Class { id, .. } => {
            if !visited.insert(*id) {
                return false;
            }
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
                    if is_field_ghost_on_ty_rec(ctx, meta, ext, field, visited) {
                        return true;
                    }
                }
            }
            false
        }
        Ty::Trait { id, .. } => {
            if !visited.insert(*id) {
                return false;
            }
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
                    if is_field_ghost_on_ty_rec(ctx, meta, ext, field, visited) {
                        return true;
                    }
                }
            }
            false
        }
        Ty::Datatype { id, .. } => {
            meta.ghost_dt_fields
                .get(&(*id, field.to_owned()))
                .copied()
                .unwrap_or(false)
                || ctx.datatype(*id).is_some_and(|dt| {
                    dt.consts.iter().any(|&cid| {
                        ctx.const_decl(cid)
                            .is_some_and(|cn| cn.name == field && meta.ghost_consts.contains(&cid))
                    })
                })
        }
        _ => false,
    }
}

#[allow(clippy::too_many_lines)]
fn expr_references_ghost(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ghosts: &HashSet<LocalId>,
    expr: &TypedExpr,
) -> bool {
    match &expr.kind {
        TypedExprKind::Local(id, _) => ghosts.contains(id),
        TypedExprKind::ConstRef(cid, _, r, _) => {
            meta.ghost_consts.contains(cid)
                || r.as_ref()
                    .is_some_and(|rec| expr_references_ghost(ctx, meta, ghosts, rec))
        }
        TypedExprKind::Old { .. }
        | TypedExprKind::Fresh { .. }
        | TypedExprKind::Allocated(_)
        | TypedExprKind::Assigned(_)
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
            meta.is_fn_ghost(*func)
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
        TypedExprKind::DatatypeDestructor {
            receiver,
            datatype,
            field_name,
        } => {
            meta.ghost_dt_fields
                .get(&(*datatype, field_name.clone()))
                .copied()
                .unwrap_or(false)
                || is_field_ghost_on_ty(ctx, meta, &receiver.ty, field_name)
                || expr_references_ghost(ctx, meta, ghosts, receiver)
        }
        TypedExprKind::FieldRead {
            receiver,
            owner,
            field,
        } => {
            is_field_ghost_on_ty(ctx, meta, &receiver.ty, field)
                || owner.is_some_and(|oid| is_field_ghost_on_owner(ctx, meta, oid, field))
                || expr_references_ghost(ctx, meta, ghosts, receiver)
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
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. } => {
            expr_references_ghost(ctx, meta, ghosts, e)
        }
        TypedExprKind::NewObject { ctor_id, args, .. } => {
            let ctor_opt = ctor_id.and_then(|cid| ctx.method(cid));
            ctor_opt.is_some_and(|m| meta.is_method_ghost(m))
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

fn has_finite_compilable_bound(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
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
    if clauses
        .iter()
        .any(|c| super::meta::expr_bounds_var(meta, binder_id, binder_ty, c))
    {
        return true;
    }
    matches!(quant_body, Some((QuantKind::Forall, _)))
        && clauses
            .iter()
            .any(|c| expr_bounds_forall_not_in(binder_id, c))
}

fn expr_bounds_forall_not_in(var_id: LocalId, expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::NotIn,
            left,
            right,
        } => {
            super::meta::is_local(left, var_id)
                && !matches!(right.ty.unwrap_subset_base(), Ty::ISet(_) | Ty::IMap(_, _))
        }
        TypedExprKind::Unary {
            op: UnOp::Not,
            expr: inner,
        } => matches!(
            &inner.kind,
            TypedExprKind::Binary {
                op: BinOp::In,
                left,
                right,
            } if super::meta::is_local(left, var_id)
                && !matches!(right.ty.unwrap_subset_base(), Ty::ISet(_) | Ty::IMap(_, _))
        ),
        TypedExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => expr_bounds_forall_not_in(var_id, left) || expr_bounds_forall_not_in(var_id, right),
        _ => false,
    }
}

fn binder_has_ghost_subset_test(
    meta: &ValidationMeta,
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

fn ty_uses_ghost_constraint(meta: &ValidationMeta, ty: &Ty) -> bool {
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
        } if super::meta::is_local(left, binder_id) => {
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
        } if super::meta::is_local(left, var_id) => {
            let elem = match right.ty.unwrap_subset_base() {
                Ty::Set(e) | Ty::Seq(e) | Ty::MultiSet(e) | Ty::Map(e, _) => e.as_ref(),
                _ => return false,
            };
            ty_needs_uncompilable_runtime_type_test(var_ty, elem)
        }
        _ => false,
    }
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
            super::meta::is_local(left, var_id)
                && matches!(right.ty.unwrap_subset_base(), Ty::ISet(_) | Ty::IMap(_, _))
        }
        TypedExprKind::ChainedRel { first, ops } => {
            let mut prev = first.as_ref();
            for (op, next) in ops {
                if *op == BinOp::In
                    && super::meta::is_local(prev, var_id)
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

fn is_empty_collection_or_null(expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::Null => true,
        TypedExprKind::SeqDisplay(e) | TypedExprKind::MultiSetDisplay(e) => e.is_empty(),
        TypedExprKind::SetDisplay { elems, .. } => elems.is_empty(),
        TypedExprKind::MapDisplay { entries, .. } => entries.is_empty(),
        _ => false,
    }
}

fn is_simple_ctor_value(meta: &ValidationMeta, expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::DatatypeCtor { args, .. } => args
            .iter()
            .all(|a| is_simple_ctor_value(meta, a) || supports_equality(meta, &a.ty)),
        _ => false,
    }
}

fn collect_hir_local_tys_stmts(stmts: &[TypedStmt], out: &mut HashMap<String, Ty>) {
    for s in stmts {
        match &s.kind {
            TypedStmtKind::VarDecl { vars, .. } => {
                for v in vars {
                    out.insert(v.name.clone(), v.ty.clone());
                }
            }
            TypedStmtKind::Block(b)
            | TypedStmtKind::Opaque { body: b, .. }
            | TypedStmtKind::While { body: Some(b), .. }
            | TypedStmtKind::For { body: Some(b), .. }
            | TypedStmtKind::Forall { body: Some(b), .. } => {
                collect_hir_local_tys_stmts(b, out);
            }
            TypedStmtKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                collect_hir_local_tys_stmts(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_hir_local_tys_stmts(from_ref(eb.as_ref()), out);
                }
            }
            TypedStmtKind::IfCase { cases } => {
                for (_, b, _) in cases {
                    collect_hir_local_tys_stmts(b, out);
                }
            }
            TypedStmtKind::Match { cases, .. } => {
                for c in cases {
                    collect_hir_local_tys_stmts(&c.body, out);
                }
            }
            TypedStmtKind::Label { stmt: inner, .. } => {
                collect_hir_local_tys_stmts(from_ref(inner.as_ref()), out);
            }
            _ => {}
        }
    }
}

struct ByBlockScope<'a> {
    ctx: &'a ResolverCtx,
    meta: &'a ValidationMeta,
    enclosing_owner: Option<DefId>,
    local_tys: &'a HashMap<String, Ty>,
}

fn ast_lhs_is_ghost(scope: &ByBlockScope<'_>, ghost_vars: &HashSet<String>, lhs: &Expr) -> bool {
    let mut cur = lhs;
    while let Expr::Paren(inner, _) = cur {
        cur = inner;
    }
    match cur {
        Expr::Ident(id) => {
            ghost_vars.contains(&id.name)
                || scope.enclosing_owner.is_some_and(|oid| {
                    is_field_ghost_on_owner(scope.ctx, scope.meta, oid, &id.name)
                })
        }
        Expr::Member {
            receiver, member, ..
        } => {
            let mut rec = receiver.as_ref();
            while let Expr::Paren(inner, _) = rec {
                rec = inner;
            }
            match rec {
                Expr::This(_) => scope.enclosing_owner.is_some_and(|oid| {
                    is_field_ghost_on_owner(scope.ctx, scope.meta, oid, &member.name)
                }),
                Expr::Ident(rid) => scope.local_tys.get(&rid.name).is_some_and(|ty| {
                    is_field_ghost_on_ty(scope.ctx, scope.meta, ty, &member.name)
                }),
                _ => false,
            }
        }
        _ => false,
    }
}

fn check_ast_by_blocks(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
    diags: &mut Vec<(Span, String)>,
) {
    for pm in &pending.methods {
        if is_inc(pending, pm.decl.span)
            || pm.decl.is_ghost
            || matches!(
                pm.decl.kind,
                MethodKind::Lemma
                    | MethodKind::LeastLemma
                    | MethodKind::GreatestLemma
                    | MethodKind::TwostateLemma
            )
        {
            continue;
        }
        let Some(body) = &pm.decl.body else {
            continue;
        };
        let mut ghost_vars = HashSet::new();
        for p in pm.decl.params.iter().chain(&pm.decl.returns) {
            if p.is_ghost
                && let Some(n) = &p.name
            {
                ghost_vars.insert(n.name.clone());
            }
        }
        let mut local_tys = HashMap::new();
        if let Some(mh) = ctx.method(pm.id) {
            for p in mh.params.iter().chain(&mh.returns) {
                local_tys.insert(p.name.clone(), p.ty.clone());
            }
            if let Some(mb) = &mh.body {
                collect_hir_local_tys_stmts(mb, &mut local_tys);
            }
        }
        let scope = ByBlockScope {
            ctx,
            meta,
            enclosing_owner: pm.enclosing_datatype,
            local_tys: &local_tys,
        };
        walk_ast_by_blocks(&scope, &body.stmts, false, &mut ghost_vars, diags);
    }

    for pf in &pending.functions {
        if is_inc(pending, pf.decl.span) {
            continue;
        }
        let Some(bm) = &pf.decl.by_method else {
            continue;
        };
        let mut ghost_vars = HashSet::new();
        for p in &pf.decl.params {
            if p.is_ghost
                && let Some(n) = &p.name
            {
                ghost_vars.insert(n.name.clone());
            }
        }
        let mut local_tys = HashMap::new();
        if let Some(fh) = ctx.function(pf.id) {
            for p in &fh.params {
                local_tys.insert(p.name.clone(), p.ty.clone());
            }
            if let Some(rv) = &fh.return_var {
                if rv.is_ghost {
                    ghost_vars.insert(rv.name.clone());
                }
                local_tys.insert(rv.name.clone(), rv.ty.clone());
            }
            if let Some(fbm) = &fh.by_method {
                collect_hir_local_tys_stmts(fbm, &mut local_tys);
            }
        }
        let scope = ByBlockScope {
            ctx,
            meta,
            enclosing_owner: pf.enclosing_datatype,
            local_tys: &local_tys,
        };
        walk_ast_by_blocks(&scope, &bm.stmts, false, &mut ghost_vars, diags);
    }
}

fn walk_ast_by_blocks(
    scope: &ByBlockScope<'_>,
    stmts: &[Stmt],
    in_by: bool,
    ghost_vars: &mut HashSet<String>,
    diags: &mut Vec<(Span, String)>,
) {
    for s in stmts {
        match s {
            Stmt::VarDecl { is_ghost, vars, .. } => {
                if *is_ghost || in_by {
                    for v in vars {
                        ghost_vars.insert(v.name.name.clone());
                    }
                }
            }
            Stmt::CallOrExpr {
                by_block: Some(bb), ..
            } => {
                let mut by_ghosts = ghost_vars.clone();
                walk_ast_by_blocks(scope, &bb.stmts, true, &mut by_ghosts, diags);
            }
            Stmt::Assign { lhs, span, .. } | Stmt::AssignSuchThat { lhs, span, .. } if in_by => {
                if lhs.iter().any(|l| !ast_lhs_is_ghost(scope, ghost_vars, l)) {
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
            | Stmt::Forall { body: Some(b), .. }
            | Stmt::Opaque { body: b, .. } => {
                let mut inner_ghosts = ghost_vars.clone();
                walk_ast_by_blocks(scope, &b.stmts, in_by, &mut inner_ghosts, diags);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                let mut then_ghosts = ghost_vars.clone();
                walk_ast_by_blocks(scope, &then_branch.stmts, in_by, &mut then_ghosts, diags);
                if let Some(eb) = else_branch {
                    let mut else_ghosts = ghost_vars.clone();
                    walk_ast_by_blocks(
                        scope,
                        from_ref(eb.as_ref()),
                        in_by,
                        &mut else_ghosts,
                        diags,
                    );
                }
            }
            Stmt::IfCase { cases, .. } => {
                for (_, _, body, _) in cases {
                    let mut case_ghosts = ghost_vars.clone();
                    walk_ast_by_blocks(scope, body, in_by, &mut case_ghosts, diags);
                }
            }
            Stmt::Match { cases, .. } => {
                for c in cases {
                    let mut case_ghosts = ghost_vars.clone();
                    walk_ast_by_blocks(scope, &c.body, in_by, &mut case_ghosts, diags);
                }
            }
            Stmt::Label { stmt: inner, .. } => {
                walk_ast_by_blocks(scope, from_ref(inner.as_ref()), in_by, ghost_vars, diags);
            }
            _ => {}
        }
    }
}

fn check_reads_clauses(ctx: &ResolverCtx, pending: &PendingUnits, diags: &mut Vec<(Span, String)>) {
    for f in &ctx.program.functions {
        if is_inc(pending, f.span) {
            continue;
        }
        for r in &f.reads {
            let mut unwrapped = r;
            while let TypedExprKind::Lambda { body, .. }
            | TypedExprKind::StmtExpr { expr: body, .. } = &unwrapped.kind
            {
                unwrapped = body.as_ref();
            }
            let is_empty_display = matches!(
                &unwrapped.kind,
                TypedExprKind::SetDisplay { elems, .. }
                | TypedExprKind::SeqDisplay(elems)
                | TypedExprKind::MultiSetDisplay(elems)
                if elems.is_empty()
            );
            if !is_empty_display && !is_valid_reads_ty(&unwrapped.ty, ctx.referrers) {
                diags.push((
                    r.span,
                    "a reads-clause expression must denote an object, a single field location, or a collection of such".to_owned(),
                ));
            }
            if expr_binds_ref_comprehension(r) {
                diags.push((
                    r.span,
                    "a set comprehension involved in a function definition is not allowed to depend on the set of allocated references".to_owned(),
                ));
            }
        }
    }
}

pub(super) fn is_valid_reads_ty(ty: &Ty, referrers: bool) -> bool {
    match ty.unwrap_newtype_and_subset_base() {
        Ty::Class { .. }
        | Ty::Trait { .. }
        | Ty::Object { .. }
        | Ty::Array { .. }
        | Ty::TypeParam { .. }
        | Ty::Proxy(_)
        | Ty::Error => true,
        Ty::Tuple(elems) if referrers && elems.len() == 2 => {
            matches!(
                elems[0].unwrap_newtype_and_subset_base(),
                Ty::Object { .. }
                    | Ty::Class { .. }
                    | Ty::Trait { .. }
                    | Ty::Array { .. }
                    | Ty::Proxy(_)
                    | Ty::Error
            ) && matches!(
                elems[1].unwrap_newtype_and_subset_base(),
                Ty::Field | Ty::Proxy(_) | Ty::Error
            )
        }
        Ty::Set(elem) | Ty::ISet(elem) | Ty::Seq(elem) | Ty::MultiSet(elem) => {
            is_valid_reads_ty(elem, referrers)
        }
        Ty::Arrow { ret, .. } => is_valid_reads_ty(ret, referrers),
        _ => false,
    }
}

fn reads_expr_bounds_binder(id: LocalId, expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::In | BinOp::Eq,
            left,
            right,
        } => {
            matches!(&left.kind, TypedExprKind::Local(lid, _) if *lid == id)
                || matches!(&right.kind, TypedExprKind::Local(lid, _) if *lid == id)
        }
        TypedExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => reads_expr_bounds_binder(id, left) || reads_expr_bounds_binder(id, right),
        TypedExprKind::ChainedRel { first, ops } => ops.iter().enumerate().any(|(i, (op, rhs))| {
            let prev = if i == 0 {
                first.as_ref()
            } else {
                &ops[i - 1].1
            };
            matches!(op, BinOp::In | BinOp::Eq)
                && (matches!(&prev.kind, TypedExprKind::Local(lid, _) if *lid == id)
                    || matches!(&rhs.kind, TypedExprKind::Local(lid, _) if *lid == id))
        }),
        _ => false,
    }
}

fn expr_binds_ref_comprehension(expr: &TypedExpr) -> bool {
    if let TypedExprKind::SetComprehension { binders, range, .. } = &expr.kind {
        for b in binders {
            if matches!(
                b.ty.unwrap_subset_base(),
                Ty::Class { .. } | Ty::Trait { .. } | Ty::Object { .. } | Ty::Array { .. }
            ) && !range
                .as_ref()
                .is_some_and(|r| reads_expr_bounds_binder(b.id, r))
            {
                return true;
            }
        }
    }
    match &expr.kind {
        TypedExprKind::Binary { left, right, .. } => {
            expr_binds_ref_comprehension(left) || expr_binds_ref_comprehension(right)
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_binds_ref_comprehension(cond)
                || expr_binds_ref_comprehension(then_branch)
                || expr_binds_ref_comprehension(else_branch)
        }
        _ => false,
    }
}

fn validate_print_effects(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) {
    if !opts.track_print_effects {
        return;
    }
    let print_methods: HashSet<DefId> = pending
        .methods
        .iter()
        .filter(|pm| has_attr(&pm.decl.attrs, "print"))
        .map(|pm| pm.id)
        .collect();
    for f in &ctx.program.functions {
        if !is_inc(pending, f.span)
            && let Some(bm) = &f.by_method
        {
            check_stmts_print(bm, false, true, &print_methods, diags);
        }
    }
    for m in &ctx.program.methods {
        if !is_inc(pending, m.span)
            && let Some(body) = &m.body
        {
            let caller_has_print = print_methods.contains(&m.id);
            check_stmts_print(body, caller_has_print, false, &print_methods, diags);
        }
    }
}

#[allow(clippy::literal_string_with_formatting_args, clippy::too_many_lines)]
fn check_stmts_print(
    stmts: &[TypedStmt],
    caller_has_print: bool,
    in_fn_by_method: bool,
    print_methods: &HashSet<DefId>,
    diags: &mut Vec<(Span, String)>,
) {
    for s in stmts {
        match &s.kind {
            TypedStmtKind::Print(_) => {
                if in_fn_by_method {
                    diags.push((
                        s.span,
                        "a function-by-method is not allowed to use print statements".to_owned(),
                    ));
                } else if !caller_has_print {
                    diags.push((
                        s.span,
                        "to use a print statement, the enclosing method must be marked with {:print}".to_owned(),
                    ));
                }
            }
            TypedStmtKind::MethodCall { method, args, .. } => {
                if !caller_has_print && print_methods.contains(method) {
                    diags.push((
                        s.span,
                        "to call a method with print effects, the enclosing method must be marked with {:print}".to_owned(),
                    ));
                }
                for a in args {
                    check_expr_print(a, caller_has_print, print_methods, diags);
                }
            }
            TypedStmtKind::VarDecl {
                init: Some(TypedVarInit::Assign(rhs)),
                ..
            }
            | TypedStmtKind::Assign { rhs, .. } => {
                for r in rhs {
                    check_rhs_print(r, caller_has_print, print_methods, diags);
                }
            }
            TypedStmtKind::Block(b)
            | TypedStmtKind::Opaque { body: b, .. }
            | TypedStmtKind::While { body: Some(b), .. }
            | TypedStmtKind::For { body: Some(b), .. }
            | TypedStmtKind::Forall { body: Some(b), .. } => {
                check_stmts_print(b, caller_has_print, in_fn_by_method, print_methods, diags);
            }
            TypedStmtKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                check_stmts_print(
                    then_branch,
                    caller_has_print,
                    in_fn_by_method,
                    print_methods,
                    diags,
                );
                if let Some(eb) = else_branch {
                    check_stmts_print(
                        from_ref(eb.as_ref()),
                        caller_has_print,
                        in_fn_by_method,
                        print_methods,
                        diags,
                    );
                }
            }
            TypedStmtKind::IfCase { cases } => {
                for (_, b, _) in cases {
                    check_stmts_print(b, caller_has_print, in_fn_by_method, print_methods, diags);
                }
            }
            TypedStmtKind::Match { cases, .. } => {
                for c in cases {
                    check_stmts_print(
                        &c.body,
                        caller_has_print,
                        in_fn_by_method,
                        print_methods,
                        diags,
                    );
                }
            }
            TypedStmtKind::Label { stmt, .. } => {
                check_stmts_print(
                    from_ref(stmt.as_ref()),
                    caller_has_print,
                    in_fn_by_method,
                    print_methods,
                    diags,
                );
            }
            _ => {}
        }
    }
}

fn check_rhs_print(
    rhs: &TypedAssignRhs,
    caller_has_print: bool,
    print_methods: &HashSet<DefId>,
    diags: &mut Vec<(Span, String)>,
) {
    if let TypedAssignRhs::Expr(e) = rhs {
        check_expr_print(e, caller_has_print, print_methods, diags);
    }
}

#[allow(clippy::literal_string_with_formatting_args)]
fn check_expr_print(
    expr: &TypedExpr,
    caller_has_print: bool,
    print_methods: &HashSet<DefId>,
    diags: &mut Vec<(Span, String)>,
) {
    if let TypedExprKind::NewObject {
        ctor_id: Some(cid), ..
    } = &expr.kind
        && !caller_has_print
        && print_methods.contains(cid)
    {
        diags.push((
            expr.span,
            "to call a method with print effects, the enclosing method must be marked with {:print}".to_owned(),
        ));
    }
}
