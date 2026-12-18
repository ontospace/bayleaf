use std::collections::{HashMap, HashSet};

use bayleaf_core::{DafnyOptions, GeneralTraits, Span};
use bayleaf_syntax::{AssignRhs, Expr, FunctionKind, MethodKind, Stmt, UnOp, VarInit};

use crate::decl_resolve::PendingUnits;
use crate::hir::{
    TypedAssignLhs, TypedAssignRhs, TypedDecreases, TypedExpr, TypedExprKind, TypedPattern,
    TypedStmt, TypedStmtKind, TypedVarInit,
};
use crate::scope::ResolverCtx;
use crate::types::{DefId, Ty};

#[inline]
fn is_inc(pending: &PendingUnits, span: Span) -> bool {
    pending.included_files.contains(&span.file)
}

#[inline]
fn has_attr(attrs: &[bayleaf_syntax::Attribute], name: &str) -> bool {
    attrs.iter().any(|a| a.name == name)
}

#[inline]
fn attr_is_true_flag(attrs: &[bayleaf_syntax::Attribute], name: &str) -> bool {
    attrs.iter().any(|a| {
        a.name == name
            && (a.args.is_empty()
                || matches!(a.args.first(), Some(bayleaf_syntax::Expr::BoolLit(true, _))))
    })
}

/// Pre-finalization check flagging remaining unsolved non-numeric type proxies.
pub fn validate_pre_finalize(ctx: &mut ResolverCtx, pending: &PendingUnits, _opts: &DafnyOptions) {
    let mut diags: Vec<(Span, String)> = Vec::new();
    for s in &ctx.program.subsets {
        if !is_inc(pending, s.span) {
            let base = ctx.unifier.resolve(&s.base);
            if matches!(base, Ty::Proxy(id) if !ctx.unifier.is_numeric_proxy(id))
                && !has_error_ty(&base)
            {
                diags.push((
                    s.span,
                    format!(
                        "base type of subset type '{}' is not fully determined",
                        s.name
                    ),
                ));
            }
        }
    }
    for n in &ctx.program.newtypes {
        if !is_inc(pending, n.span) {
            let base = ctx.unifier.resolve(&n.base);
            if has_non_numeric_proxy(&ctx.unifier, &base) && !has_error_ty(&base) {
                diags.push((
                    n.span,
                    format!("base type of newtype '{}' is not fully determined", n.name),
                ));
            }
        }
    }
    for (sp, msg) in diags {
        ctx.error(sp, msg);
    }
}

fn has_non_numeric_proxy(unifier: &crate::unify::TypeUnifier, ty: &Ty) -> bool {
    let r = unifier.resolve(ty);
    match r {
        Ty::Proxy(id) => !unifier.is_numeric_proxy(id),
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Array { elem: t, .. } => {
            has_non_numeric_proxy(unifier, &t)
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            has_non_numeric_proxy(unifier, &k) || has_non_numeric_proxy(unifier, &v)
        }
        Ty::Tuple(es) => es.iter().any(|e| has_non_numeric_proxy(unifier, e)),
        Ty::Datatype { args, .. }
        | Ty::Class { args, .. }
        | Ty::Trait { args, .. }
        | Ty::Opaque { args, .. } => args.iter().any(|a| has_non_numeric_proxy(unifier, a)),
        Ty::Subset { base, args, .. } => {
            has_non_numeric_proxy(unifier, &base)
                || args.iter().any(|a| has_non_numeric_proxy(unifier, a))
        }
        Ty::Ghost(base) => has_non_numeric_proxy(unifier, &base),
        Ty::Arrow { params, ret, .. } => {
            params.iter().any(|p| has_non_numeric_proxy(unifier, p))
                || has_non_numeric_proxy(unifier, &ret)
        }
        _ => false,
    }
}

fn has_error_ty(ty: &Ty) -> bool {
    match ty {
        Ty::Error => true,
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Array { elem: t, .. } => {
            has_error_ty(t)
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => has_error_ty(k) || has_error_ty(v),
        Ty::Tuple(es) => es.iter().any(has_error_ty),
        Ty::Datatype { args, .. }
        | Ty::Class { args, .. }
        | Ty::Trait { args, .. }
        | Ty::Opaque { args, .. } => args.iter().any(has_error_ty),
        Ty::Subset { base, args, .. } => has_error_ty(base) || args.iter().any(has_error_ty),
        Ty::Newtype { base, .. } | Ty::Ghost(base) => has_error_ty(base),
        Ty::Arrow { params, ret, .. } => params.iter().any(has_error_ty) || has_error_ty(ret),
        _ => false,
    }
}

fn collect_ty_proxies(unifier: &crate::unify::TypeUnifier, ty: &Ty, out: &mut HashSet<u32>) {
    match unifier.resolve(ty) {
        Ty::Proxy(id) => {
            out.insert(id);
        }
        Ty::Seq(t)
        | Ty::Set(t)
        | Ty::ISet(t)
        | Ty::MultiSet(t)
        | Ty::Ghost(t)
        | Ty::Newtype { base: t, .. }
        | Ty::Array { elem: t, .. } => collect_ty_proxies(unifier, &t, out),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            collect_ty_proxies(unifier, &k, out);
            collect_ty_proxies(unifier, &v, out);
        }
        Ty::Tuple(es) => {
            for e in &es {
                collect_ty_proxies(unifier, e, out);
            }
        }
        Ty::Datatype { args, .. }
        | Ty::Class { args, .. }
        | Ty::Trait { args, .. }
        | Ty::Opaque { args, .. } => {
            for a in &args {
                collect_ty_proxies(unifier, a, out);
            }
        }
        Ty::Subset { base, args, .. } => {
            collect_ty_proxies(unifier, &base, out);
            for a in &args {
                collect_ty_proxies(unifier, a, out);
            }
        }
        Ty::Arrow { params, ret, .. } => {
            for p in &params {
                collect_ty_proxies(unifier, p, out);
            }
            collect_ty_proxies(unifier, &ret, out);
        }
        _ => {}
    }
}

fn has_non_numeric_proxy_excluding(
    unifier: &crate::unify::TypeUnifier,
    ty: &Ty,
    excluded: &HashSet<u32>,
) -> bool {
    match unifier.resolve(ty) {
        Ty::Proxy(id) => !unifier.is_numeric_proxy(id) && !excluded.contains(&id),
        Ty::Seq(t)
        | Ty::Set(t)
        | Ty::ISet(t)
        | Ty::MultiSet(t)
        | Ty::Array { elem: t, .. }
        | Ty::Ghost(t) => has_non_numeric_proxy_excluding(unifier, &t, excluded),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            has_non_numeric_proxy_excluding(unifier, &k, excluded)
                || has_non_numeric_proxy_excluding(unifier, &v, excluded)
        }
        Ty::Tuple(es) => es
            .iter()
            .any(|e| has_non_numeric_proxy_excluding(unifier, e, excluded)),
        Ty::Datatype { args, .. }
        | Ty::Class { args, .. }
        | Ty::Trait { args, .. }
        | Ty::Opaque { args, .. } => args
            .iter()
            .any(|a| has_non_numeric_proxy_excluding(unifier, a, excluded)),
        Ty::Subset { base, args, .. } => {
            has_non_numeric_proxy_excluding(unifier, &base, excluded)
                || args
                    .iter()
                    .any(|a| has_non_numeric_proxy_excluding(unifier, a, excluded))
        }
        Ty::Arrow { params, ret, .. } => {
            params
                .iter()
                .any(|p| has_non_numeric_proxy_excluding(unifier, p, excluded))
                || has_non_numeric_proxy_excluding(unifier, &ret, excluded)
        }
        _ => false,
    }
}

pub(crate) fn check_pre_finalize_bodies(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    let mut diags: Vec<(Span, String)> = Vec::new();
    for nt in &ctx.program.newtypes {
        if pending.included_files.contains(&nt.span.file) {
            continue;
        }
        let resolved = ctx.unifier.resolve(&nt.base);
        if matches!(resolved, Ty::Proxy(_)) {
            diags.push((
                nt.span,
                format!(
                    "base type of newtype '{}' is not fully determined; add an explicit type for bound variable",
                    nt.name
                ),
            ));
        }
    }
    for f in &ctx.program.functions {
        if f.is_included || pending.included_files.contains(&f.span.file) {
            continue;
        }
        let mut param_proxies = HashSet::new();
        for p in &f.params {
            collect_ty_proxies(&ctx.unifier, &p.ty, &mut param_proxies);
        }
        collect_ty_proxies(&ctx.unifier, &f.return_ty, &mut param_proxies);
        for cl in f.requires.iter().chain(&f.ensures) {
            pre_finalize_check_expr(&ctx.unifier, &cl.expr, &param_proxies, &mut diags);
        }
        for r in &f.reads {
            pre_finalize_check_expr(&ctx.unifier, r, &param_proxies, &mut diags);
        }
        if let Some(b) = &f.body {
            pre_finalize_check_expr(&ctx.unifier, b, &param_proxies, &mut diags);
        }
        if let Some(bm) = &f.by_method {
            for s in bm {
                pre_finalize_check_stmt(&ctx.unifier, s, &param_proxies, &mut diags);
            }
        }
    }
    for m in &ctx.program.methods {
        if m.is_included || pending.included_files.contains(&m.span.file) {
            continue;
        }
        let mut param_proxies = HashSet::new();
        for p in &m.params {
            collect_ty_proxies(&ctx.unifier, &p.ty, &mut param_proxies);
        }
        for r in &m.returns {
            collect_ty_proxies(&ctx.unifier, &r.ty, &mut param_proxies);
        }
        for cl in m.requires.iter().chain(&m.ensures) {
            pre_finalize_check_expr(&ctx.unifier, &cl.expr, &param_proxies, &mut diags);
        }
        if let Some(b) = &m.body {
            for s in b {
                pre_finalize_check_stmt(&ctx.unifier, s, &param_proxies, &mut diags);
            }
        }
    }
    let empty = HashSet::new();
    for c in &ctx.program.consts {
        if c.is_included || pending.included_files.contains(&c.span.file) {
            continue;
        }
        if let Some(init) = &c.init {
            pre_finalize_check_expr(&ctx.unifier, init, &empty, &mut diags);
        }
    }
    for (sp, msg) in diags {
        ctx.error(sp, msg);
    }
}

fn check_pre_finalize_ty(
    unifier: &crate::unify::TypeUnifier,
    ty: &Ty,
    span: Span,
    param_proxies: &HashSet<u32>,
    diags: &mut Vec<(Span, String)>,
) {
    let resolved = unifier.resolve(ty);
    if has_non_numeric_proxy_excluding(unifier, &resolved, param_proxies)
        && !has_error_ty(&resolved)
    {
        diags.push((
            span,
            format!("the type ('{resolved}') of this variable or expression is underspecified"),
        ));
    }
}

#[allow(clippy::too_many_lines)]
fn pre_finalize_check_stmt(
    unifier: &crate::unify::TypeUnifier,
    stmt: &crate::TypedStmt,
    param_proxies: &HashSet<u32>,
    diags: &mut Vec<(Span, String)>,
) {
    match &stmt.kind {
        TypedStmtKind::Block(stmts) | TypedStmtKind::Opaque { body: stmts, .. } => {
            for s in stmts {
                pre_finalize_check_stmt(unifier, s, param_proxies, diags);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            pre_finalize_check_stmt(unifier, inner, param_proxies, diags);
        }
        TypedStmtKind::VarDecl { vars, init } => {
            for v in vars {
                if vars.len() == 1 && v.name == "_" {
                    check_pre_finalize_ty(unifier, &v.ty, v.span, param_proxies, diags);
                } else {
                    check_pre_finalize_subset_args(unifier, &v.ty, v.span, param_proxies, diags);
                }
            }
            if let Some(init) = init {
                match init {
                    TypedVarInit::Assign(rhs) => {
                        for r in rhs {
                            if let TypedAssignRhs::Expr(e) = r {
                                pre_finalize_check_expr(unifier, e, param_proxies, diags);
                            }
                        }
                    }
                    TypedVarInit::SuchThat {
                        predicate: pred, ..
                    } => {
                        pre_finalize_check_expr(unifier, pred, param_proxies, diags);
                    }
                }
            }
        }
        TypedStmtKind::Assign { rhs, .. } => {
            for r in rhs {
                if let TypedAssignRhs::Expr(e) = r {
                    pre_finalize_check_expr(unifier, e, param_proxies, diags);
                }
            }
        }
        TypedStmtKind::AssignSuchThat { predicate, .. } => {
            pre_finalize_check_expr(unifier, predicate, param_proxies, diags);
        }
        TypedStmtKind::MethodCall { receiver, args, .. } => {
            if let Some(r) = receiver {
                pre_finalize_check_expr(unifier, r, param_proxies, diags);
            }
            for a in args {
                pre_finalize_check_expr(unifier, a, param_proxies, diags);
            }
        }
        TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e, .. }
        | TypedStmtKind::AssumeWf { expr: e } => {
            pre_finalize_check_expr(unifier, e, param_proxies, diags);
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            pre_finalize_check_expr(unifier, expr, param_proxies, diags);
            if let Some(b) = by_block {
                for s in b {
                    pre_finalize_check_stmt(unifier, s, param_proxies, diags);
                }
            }
        }
        TypedStmtKind::Expect { expr, msg } => {
            pre_finalize_check_expr(unifier, expr, param_proxies, diags);
            if let Some(m) = msg {
                pre_finalize_check_expr(unifier, m, param_proxies, diags);
            }
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                pre_finalize_check_expr(unifier, c, param_proxies, diags);
            }
            for s in then_branch {
                pre_finalize_check_stmt(unifier, s, param_proxies, diags);
            }
            if let Some(eb) = else_branch {
                pre_finalize_check_stmt(unifier, eb, param_proxies, diags);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                pre_finalize_check_expr(unifier, g, param_proxies, diags);
                for s in b {
                    pre_finalize_check_stmt(unifier, s, param_proxies, diags);
                }
            }
        }
        TypedStmtKind::While {
            cond,
            invariants,
            body,
            ..
        } => {
            if let Some(c) = cond {
                pre_finalize_check_expr(unifier, c, param_proxies, diags);
            }
            for cl in invariants {
                pre_finalize_check_expr(unifier, &cl.expr, param_proxies, diags);
            }
            if let Some(b) = body {
                for s in b {
                    pre_finalize_check_stmt(unifier, s, param_proxies, diags);
                }
            }
        }
        TypedStmtKind::For {
            var,
            start,
            end,
            invariants,
            body,
            ..
        } => {
            check_pre_finalize_ty(unifier, &var.ty, var.span, param_proxies, diags);
            pre_finalize_check_expr(unifier, start, param_proxies, diags);
            if let Some(e) = end {
                pre_finalize_check_expr(unifier, e, param_proxies, diags);
            }
            for cl in invariants {
                pre_finalize_check_expr(unifier, &cl.expr, param_proxies, diags);
            }
            if let Some(b) = body {
                for s in b {
                    pre_finalize_check_stmt(unifier, s, param_proxies, diags);
                }
            }
        }
        TypedStmtKind::Forall {
            binders,
            range,
            ensures,
            body,
        } => {
            for b in binders {
                check_pre_finalize_ty(unifier, &b.ty, b.span, param_proxies, diags);
            }
            if let Some(r) = range {
                pre_finalize_check_expr(unifier, r, param_proxies, diags);
            }
            for e in ensures {
                pre_finalize_check_expr(unifier, e, param_proxies, diags);
            }
            if let Some(b) = body {
                for s in b {
                    pre_finalize_check_stmt(unifier, s, param_proxies, diags);
                }
            }
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            pre_finalize_check_expr(unifier, scrutinee, param_proxies, diags);
            for c in cases {
                pre_finalize_check_pattern(unifier, &c.pattern, param_proxies, diags);
                for s in &c.body {
                    pre_finalize_check_stmt(unifier, s, param_proxies, diags);
                }
            }
        }
        TypedStmtKind::Return { values } | TypedStmtKind::Print(values) => {
            for v in values {
                pre_finalize_check_expr(unifier, v, param_proxies, diags);
            }
        }
        _ => {}
    }
}

fn is_pure_empty_collection_expr(expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::SeqDisplay(es)
        | TypedExprKind::MultiSetDisplay(es)
        | TypedExprKind::SetDisplay { elems: es, .. } => {
            es.iter().all(is_pure_empty_collection_expr)
        }
        TypedExprKind::MapDisplay { entries, .. } => entries.is_empty(),
        _ => false,
    }
}

fn has_subset_arg_proxy(
    unifier: &crate::unify::TypeUnifier,
    ty: &Ty,
    param_proxies: &HashSet<u32>,
) -> bool {
    match unifier.resolve(ty) {
        Ty::Subset { base, args, .. } => {
            args.iter()
                .any(|a| has_non_numeric_proxy_excluding(unifier, a, param_proxies))
                || has_subset_arg_proxy(unifier, &base, param_proxies)
        }
        Ty::Seq(t)
        | Ty::Set(t)
        | Ty::ISet(t)
        | Ty::MultiSet(t)
        | Ty::Ghost(t)
        | Ty::Newtype { base: t, .. }
        | Ty::Array { elem: t, .. } => has_subset_arg_proxy(unifier, &t, param_proxies),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            has_subset_arg_proxy(unifier, &k, param_proxies)
                || has_subset_arg_proxy(unifier, &v, param_proxies)
        }
        Ty::Tuple(ts) => ts
            .iter()
            .any(|t| has_subset_arg_proxy(unifier, t, param_proxies)),
        Ty::Datatype { args, .. }
        | Ty::Class { args, .. }
        | Ty::Trait { args, .. }
        | Ty::Opaque { args, .. } => args
            .iter()
            .any(|a| has_subset_arg_proxy(unifier, a, param_proxies)),
        Ty::Arrow { params, ret, .. } => {
            params
                .iter()
                .any(|p| has_subset_arg_proxy(unifier, p, param_proxies))
                || has_subset_arg_proxy(unifier, &ret, param_proxies)
        }
        _ => false,
    }
}

fn check_pre_finalize_subset_args(
    unifier: &crate::unify::TypeUnifier,
    ty: &Ty,
    span: Span,
    param_proxies: &HashSet<u32>,
    diags: &mut Vec<(Span, String)>,
) {
    let resolved = unifier.resolve(ty);
    if has_subset_arg_proxy(unifier, &resolved, param_proxies) && !has_error_ty(&resolved) {
        diags.push((
            span,
            format!("the type ('{resolved}') of this variable is underspecified"),
        ));
    }
}

fn pre_finalize_check_pattern(
    unifier: &crate::unify::TypeUnifier,
    pat: &TypedPattern,
    param_proxies: &HashSet<u32>,
    diags: &mut Vec<(Span, String)>,
) {
    match pat {
        TypedPattern::Var(v) => {
            check_pre_finalize_subset_args(unifier, &v.ty, v.span, param_proxies, diags);
        }
        TypedPattern::Wildcard(ty, span) => {
            check_pre_finalize_subset_args(unifier, ty, *span, param_proxies, diags);
        }
        TypedPattern::Ctor { args, .. } => {
            for a in args {
                pre_finalize_check_pattern(unifier, a, param_proxies, diags);
            }
        }
        TypedPattern::Tuple { elems, .. } => {
            for e in elems {
                pre_finalize_check_pattern(unifier, e, param_proxies, diags);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            pre_finalize_check_pattern(unifier, left, param_proxies, diags);
            pre_finalize_check_pattern(unifier, right, param_proxies, diags);
        }
        TypedPattern::Lit(e) => pre_finalize_check_expr(unifier, e, param_proxies, diags),
    }
}

#[allow(clippy::too_many_lines)]
fn pre_finalize_check_expr(
    unifier: &crate::unify::TypeUnifier,
    expr: &TypedExpr,
    param_proxies: &HashSet<u32>,
    diags: &mut Vec<(Span, String)>,
) {
    match &expr.kind {
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            body,
            ..
        } => {
            for p in params {
                check_pre_finalize_ty(unifier, &p.ty, p.span, param_proxies, diags);
            }
            for r in requires {
                pre_finalize_check_expr(unifier, r, param_proxies, diags);
            }
            for r in reads {
                pre_finalize_check_expr(unifier, r, param_proxies, diags);
            }
            pre_finalize_check_expr(unifier, body, param_proxies, diags);
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            triggers,
            ..
        } => {
            for b in binders {
                let resolved = unifier.resolve(&b.ty);
                if matches!(
                    resolved.unwrap_subset_base(),
                    Ty::Map(_, _) | Ty::IMap(_, _)
                ) && has_non_numeric_proxy_excluding(unifier, &resolved, param_proxies)
                    && !has_error_ty(&resolved)
                {
                    diags.push((
                        b.span,
                        format!("the type ('{resolved}') of this variable or expression is underspecified"),
                    ));
                }
            }
            if let Some(r) = range {
                pre_finalize_check_expr(unifier, r, param_proxies, diags);
            }
            pre_finalize_check_expr(unifier, body, param_proxies, diags);
            for tr in triggers {
                for e in tr {
                    pre_finalize_check_expr(unifier, e, param_proxies, diags);
                }
            }
        }
        TypedExprKind::SetComprehension {
            binders,
            range,
            term,
            map_val,
            triggers,
            ..
        } => {
            for b in binders {
                check_pre_finalize_ty(unifier, &b.ty, b.span, param_proxies, diags);
            }
            if let Some(r) = range {
                pre_finalize_check_expr(unifier, r, param_proxies, diags);
            }
            if let Some(t) = term {
                pre_finalize_check_expr(unifier, t, param_proxies, diags);
            }
            if let Some(mv) = map_val {
                pre_finalize_check_expr(unifier, mv, param_proxies, diags);
            }
            for tr in triggers {
                for e in tr {
                    pre_finalize_check_expr(unifier, e, param_proxies, diags);
                }
            }
        }
        TypedExprKind::ConstRef(_, _, r) => {
            if let Some(rec) = r {
                pre_finalize_check_expr(unifier, rec, param_proxies, diags);
            }
            if matches!(
                unifier.resolve(&expr.ty),
                Ty::Proxy(id) if !unifier.is_numeric_proxy(id) && !param_proxies.contains(&id)
            ) {
                diags.push((
                    expr.span,
                    "the type of this variable or expression is underspecified".to_owned(),
                ));
            }
        }
        TypedExprKind::DatatypeCtor { args, .. } => {
            for a in args {
                pre_finalize_check_expr(unifier, a, param_proxies, diags);
            }
        }
        TypedExprKind::Let { rhs, body, .. } => {
            for r in rhs {
                pre_finalize_check_expr(unifier, r, param_proxies, diags);
            }
            pre_finalize_check_expr(unifier, body, param_proxies, diags);
        }
        TypedExprKind::FunctionCall { receiver, args, .. } => {
            if let Some(r) = receiver {
                pre_finalize_check_expr(unifier, r, param_proxies, diags);
            }
            for a in args {
                pre_finalize_check_expr(unifier, a, param_proxies, diags);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            pre_finalize_check_expr(unifier, callee, param_proxies, diags);
            for a in args {
                pre_finalize_check_expr(unifier, a, param_proxies, diags);
            }
        }
        TypedExprKind::Binary { op, left, right } => {
            if matches!(op, bayleaf_syntax::BinOp::Eq | bayleaf_syntax::BinOp::Neq)
                && is_pure_empty_collection_expr(left)
                && is_pure_empty_collection_expr(right)
            {
                check_pre_finalize_ty(unifier, &left.ty, left.span, param_proxies, diags);
            }
            pre_finalize_check_expr(unifier, left, param_proxies, diags);
            pre_finalize_check_expr(unifier, right, param_proxies, diags);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            pre_finalize_check_expr(unifier, first, param_proxies, diags);
            for (_, r) in ops {
                pre_finalize_check_expr(unifier, r, param_proxies, diags);
            }
        }
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e)
        | TypedExprKind::Cardinality(e)
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::IsType { expr: e, .. }
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::RealFloor(e) => pre_finalize_check_expr(unifier, e, param_proxies, diags),
        TypedExprKind::SeqDisplay(es)
        | TypedExprKind::MultiSetDisplay(es)
        | TypedExprKind::Tuple(es)
        | TypedExprKind::SetDisplay { elems: es, .. } => {
            for e in es {
                pre_finalize_check_expr(unifier, e, param_proxies, diags);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                pre_finalize_check_expr(unifier, k, param_proxies, diags);
                pre_finalize_check_expr(unifier, v, param_proxies, diags);
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            pre_finalize_check_expr(unifier, len, param_proxies, diags);
            pre_finalize_check_expr(unifier, init, param_proxies, diags);
        }
        TypedExprKind::Index { receiver, indices } => {
            pre_finalize_check_expr(unifier, receiver, param_proxies, diags);
            for i in indices {
                pre_finalize_check_expr(unifier, i, param_proxies, diags);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            pre_finalize_check_expr(unifier, receiver, param_proxies, diags);
            pre_finalize_check_expr(unifier, index, param_proxies, diags);
            pre_finalize_check_expr(unifier, value, param_proxies, diags);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            pre_finalize_check_expr(unifier, receiver, param_proxies, diags);
            if let Some(s) = start {
                pre_finalize_check_expr(unifier, s, param_proxies, diags);
            }
            if let Some(e) = end {
                pre_finalize_check_expr(unifier, e, param_proxies, diags);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            pre_finalize_check_expr(unifier, cond, param_proxies, diags);
            pre_finalize_check_expr(unifier, then_branch, param_proxies, diags);
            pre_finalize_check_expr(unifier, else_branch, param_proxies, diags);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            pre_finalize_check_expr(unifier, scrutinee, param_proxies, diags);
            for c in cases {
                pre_finalize_check_pattern(unifier, &c.pattern, param_proxies, diags);
                pre_finalize_check_expr(unifier, &c.body, param_proxies, diags);
            }
        }
        TypedExprKind::StmtExpr { stmt, expr: e } => {
            pre_finalize_check_stmt(unifier, stmt, param_proxies, diags);
            pre_finalize_check_expr(unifier, e, param_proxies, diags);
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            pre_finalize_check_expr(unifier, receiver, param_proxies, diags);
            for (_, v) in updates {
                pre_finalize_check_expr(unifier, v, param_proxies, diags);
            }
        }
        _ => {}
    }
}

/// Runs Batch 3 semantic validation rules across resolved HIR and AST declarations.
pub fn validate_batch3(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) {
    check_modules_and_duplicates(ctx, pending, diags);
    check_traits_and_overrides(ctx, pending, opts, diags);
    check_recursion_and_coinductive(ctx, pending, diags);
    check_reads_and_tail_recursion(ctx, pending, diags);
    check_patterns_casts_and_stmts(ctx, pending, opts, diags);
}

#[allow(clippy::too_many_lines)]
fn check_modules_and_duplicates(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    diags: &mut Vec<(Span, String)>,
) {
    for (sp, msg) in &pending.pre_validation_diags {
        if !is_inc(pending, *sp) {
            diags.push((*sp, msg.clone()));
        }
    }

    // Duplicate top-level type declarations per module (skipping refining decls & included files).
    let mut type_names: HashMap<usize, HashMap<String, Span>> = HashMap::new();
    let mut check_top_type = |mod_idx: usize, name: &str, is_refining: bool, span: Span| {
        if is_inc(pending, span) || is_refining {
            return;
        }
        let seen = type_names.entry(mod_idx).or_default();
        if seen.insert(name.to_owned(), span).is_some()
            || ctx
                .modules
                .get(mod_idx)
                .is_some_and(|m| m.submodules.contains_key(name))
        {
            diags.push((
                span,
                format!("duplicate name of top-level declaration: {name}"),
            ));
        }
    };
    for pd in &pending.datatypes {
        check_top_type(
            pd.mod_idx,
            &pd.decl.name.name,
            pd.decl.is_refining,
            pd.decl.span,
        );
    }
    for pc in &pending.classes {
        check_top_type(
            pc.mod_idx,
            &pc.decl.name.name,
            pc.decl.is_refining,
            pc.decl.span,
        );
    }
    for pt in &pending.traits {
        check_top_type(
            pt.mod_idx,
            &pt.decl.name.name,
            pt.decl.is_refining,
            pt.decl.span,
        );
    }
    for pn in &pending.newtypes {
        check_top_type(
            pn.mod_idx,
            &pn.decl.name.name,
            pn.decl.is_refining,
            pn.decl.span,
        );
    }
    for po in &pending.opaques {
        check_top_type(
            po.mod_idx,
            &po.decl.name.name,
            po.decl.is_refining,
            po.decl.span,
        );
    }
    for ps in &pending.subsets {
        check_top_type(
            ps.mod_idx,
            &ps.decl.name.name,
            ps.decl.is_refining,
            ps.decl.span,
        );
    }
    for pt in &pending.types {
        check_top_type(
            pt.mod_idx,
            &pt.decl.name.name,
            pt.decl.is_refining,
            pt.decl.span,
        );
    }

    // Duplicate top-level value members per module (const / function / method).
    let mut top_vals: HashMap<usize, HashMap<String, Span>> = HashMap::new();
    let mut check_top_val = |mod_idx: usize, name: &str, is_refining: bool, span: Span| {
        if is_inc(pending, span) || is_refining {
            return;
        }
        let seen = top_vals.entry(mod_idx).or_default();
        if seen.insert(name.to_owned(), span).is_some()
            || ctx
                .modules
                .get(mod_idx)
                .is_some_and(|m| m.submodules.contains_key(name))
        {
            diags.push((span, format!("Duplicate member name: {name}")));
        }
    };
    for pc in &pending.consts {
        if pc.enclosing_type.is_none() {
            check_top_val(pc.mod_idx, &pc.decl.name.name, false, pc.decl.span);
        }
    }
    for pf in &pending.functions {
        if pf.enclosing_datatype.is_none() {
            check_top_val(
                pf.mod_idx,
                &pf.decl.name.name,
                pf.decl.is_refining,
                pf.decl.span,
            );
        }
    }
    for pm in &pending.methods {
        if pm.enclosing_datatype.is_none()
            && let Some(n) = &pm.decl.name
        {
            check_top_val(pm.mod_idx, &n.name, pm.decl.is_refining, pm.decl.span);
        }
    }

    // Abstract `:` import only allowed inside abstract/replaceable modules, and compiled modules cannot import non-replaceable abstract modules.
    for &(dest_mod, lookup_mod, ref imp) in &pending.imports {
        if is_inc(pending, imp.span) || pending.inherited_imports.contains(&(dest_mod, imp.span)) {
            continue;
        }
        let dest_abs = ctx.modules.get(dest_mod).is_some_and(|m| m.is_abstract);
        if imp.is_abstract && !dest_abs {
            let alias = imp.local_name.as_ref().map_or_else(
                || imp.target.last().map_or("import", |i| i.name.as_str()),
                |i| i.name.as_str(),
            );
            diags.push((
                imp.span,
                format!("The abstract import named {alias} (using :) may only be used in an abstract or replaceable module"),
            ));
        }
        if !imp.is_abstract && !dest_abs {
            let path: Vec<String> = imp.target.iter().map(|i| i.name.clone()).collect();
            if let Some(target_mod) = ctx.lookup_module_path(lookup_mod, &path)
                && ctx
                    .modules
                    .get(target_mod)
                    .is_some_and(|m| m.is_abstract && !m.is_replaceable)
            {
                let dest_name = ctx
                    .modules
                    .get(dest_mod)
                    .map_or("module", |m| m.path.last().map_or("module", String::as_str));
                let tgt_name = ctx.modules.get(target_mod).map_or("abstract", |m| {
                    m.path.last().map_or("abstract", String::as_str)
                });
                diags.push((
                    imp.span,
                    format!("a compiled module ({dest_name}) is not allowed to import an abstract module ({tgt_name})"),
                ));
            }
        }
    }
}

fn check_extends_are_traits(extends: &[Ty], span: Span, diags: &mut Vec<(Span, String)>) {
    for e in extends {
        match e.unwrap_subset_base() {
            Ty::Trait { .. } | Ty::Object { .. } | Ty::Proxy(_) | Ty::Error => {}
            other => {
                diags.push((
                    span,
                    format!("a type can only extend traits (found '{other}')"),
                ));
            }
        }
    }
}

fn collect_super_traits(ctx: &ResolverCtx, direct: &[Ty]) -> Vec<DefId> {
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    let mut stack: Vec<DefId> = direct
        .iter()
        .filter_map(|t| match t.unwrap_subset_base() {
            Ty::Trait { id, .. } => Some(*id),
            _ => None,
        })
        .collect();
    while let Some(tid) = stack.pop() {
        if !seen.insert(tid) {
            continue;
        }
        out.push(tid);
        if let Some(tr) = ctx.trait_decl(tid) {
            for e in &tr.extends {
                if let Ty::Trait { id, .. } = e.unwrap_subset_base() {
                    stack.push(*id);
                }
            }
        }
    }
    out
}

#[allow(clippy::too_many_lines)]
fn check_traits_and_overrides(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) {
    for t in &ctx.program.traits {
        if !is_inc(pending, t.span) {
            check_extends_are_traits(&t.extends, t.span, diags);
        }
    }
    for c in &ctx.program.classes {
        if !is_inc(pending, c.span) {
            check_extends_are_traits(&c.extends, c.span, diags);
        }
    }
    for d in &ctx.program.datatypes {
        if !is_inc(pending, d.span) {
            check_extends_are_traits(&d.extends, d.span, diags);
        }
    }
    for n in &ctx.program.newtypes {
        if !is_inc(pending, n.span) {
            check_extends_are_traits(&n.extends, n.span, diags);
        }
    }

    let trait_mod: HashMap<DefId, (usize, bool)> = pending
        .traits
        .iter()
        .map(|pt| {
            let term_false = pt.decl.attrs.iter().any(|a| {
                a.name == "termination"
                    && matches!(
                        a.args.first(),
                        Some(bayleaf_syntax::Expr::BoolLit(false, _))
                    )
            });
            (pt.id, (pt.mod_idx, term_false))
        })
        .collect();

    let refining_fns: HashSet<DefId> = pending
        .functions
        .iter()
        .filter(|pf| pf.decl.is_refining)
        .map(|pf| pf.id)
        .collect();

    // Check cross-module trait inheritance for Legacy general-traits mode.
    if opts.general_traits == GeneralTraits::Legacy {
        for pc in &pending.classes {
            if is_inc(pending, pc.decl.span)
                || has_attr(&pc.decl.attrs, "AssumeCrossModuleTermination")
            {
                continue;
            }
            if let Some(ch) = ctx.class_decl(pc.id) {
                for ext in &ch.extends {
                    if let Ty::Trait { id, name, .. } = ext.unwrap_subset_base()
                        && let Some(&(t_mod, term_false)) = trait_mod.get(id)
                        && !term_false
                        && t_mod != pc.mod_idx
                    {
                        diags.push((
                            pc.decl.span,
                            format!(
                                "class '{}' is in a different module than trait '{name}'; a class may only extend a trait in the same module",
                                ch.name
                            ),
                        ));
                    }
                }
            }
        }
    }

    let check_member_overrides =
        |owner_fields: &[crate::hir::FieldHir],
         owner_consts: &[DefId],
         owner_fns: &[DefId],
         owner_methods: &[DefId],
         super_traits: &[DefId],
         is_refining_owner: bool,
         diags: &mut Vec<(Span, String)>| {
            if super_traits.is_empty() {
                return;
            }
            let mut super_fields: HashMap<&str, &str> = HashMap::new();
            let mut super_consts: HashMap<&str, (DefId, &str)> = HashMap::new();
            let mut super_fns: HashMap<&str, (DefId, &str)> = HashMap::new();
            let mut super_methods: HashMap<&str, (DefId, &str)> = HashMap::new();
            for &tid in super_traits {
                let Some(tr) = ctx.trait_decl(tid) else {
                    continue;
                };
                for fld in &tr.fields {
                    super_fields
                        .entry(fld.name.as_str())
                        .or_insert(tr.name.as_str());
                }
                for &cid in &tr.consts {
                    if let Some(c) = ctx.const_decl(cid) {
                        super_consts
                            .entry(c.name.as_str())
                            .or_insert((cid, tr.name.as_str()));
                    }
                }
                for &fid in &tr.functions {
                    if let Some(f) = ctx.function(fid) {
                        super_fns
                            .entry(f.name.as_str())
                            .or_insert((fid, tr.name.as_str()));
                    }
                }
                for &mid in &tr.methods {
                    if let Some(m) = ctx.method(mid) {
                        super_methods
                            .entry(m.name.as_str())
                            .or_insert((mid, tr.name.as_str()));
                    }
                }
            }

            if !is_refining_owner {
                for fld in owner_fields {
                    if !is_inc(pending, fld.span)
                        && let Some(tname) = super_fields.get(fld.name.as_str())
                    {
                        diags.push((
                        fld.span,
                        format!(
                            "field '{}' is inherited from trait '{tname}' and is not allowed to be re-declared",
                            fld.name
                        ),
                    ));
                    }
                }
            }
            for &cid in owner_consts {
                let Some(c) = ctx.const_decl(cid) else {
                    continue;
                };
                if is_inc(pending, c.span) {
                    continue;
                }
                if let Some(&(scid, tname)) = super_consts.get(c.name.as_str())
                    && !is_refining_owner
                    && ctx.const_decl(scid).is_some_and(|sc| sc.init.is_some())
                    && c.init.is_some()
                {
                    diags.push((
                    c.span,
                    format!(
                        "const '{}' is inherited with an initializer from trait '{tname}' and is not allowed to be re-declared",
                        c.name
                    ),
                ));
                }
            }
            for &fid in owner_fns {
                let Some(f) = ctx.function(fid) else { continue };
                if is_inc(pending, f.span) {
                    continue;
                }
                if let Some(&(_, tname)) = super_methods.get(f.name.as_str()) {
                    diags.push((
                        f.span,
                        format!(
                            "method '{}' in trait '{tname}' can only be overridden by a method",
                            f.name
                        ),
                    ));
                }
                if let Some(&(sfid, tname)) = super_fns.get(f.name.as_str())
                    && let Some(sf) = ctx.function(sfid)
                {
                    if sf.body.is_some()
                        && f.body.is_some()
                        && !refining_fns.contains(&fid)
                        && !is_refining_owner
                    {
                        diags.push((
                        f.span,
                        format!(
                            "fully defined function '{}' is inherited from trait '{tname}' and is not allowed to be re-declared",
                            f.name
                        ),
                    ));
                    }
                    let super_term = !sf
                        .decreases
                        .iter()
                        .any(|d| matches!(d, TypedDecreases::Star(_)));
                    let child_wild = f
                        .decreases
                        .iter()
                        .any(|d| matches!(d, TypedDecreases::Star(_)));
                    if super_term && child_wild {
                        diags.push((
                        f.span,
                        format!("not allowed to override a terminating function with a possibly non-terminating function ('{}')", f.name),
                    ));
                    }
                }
            }
            for &mid in owner_methods {
                let Some(m) = ctx.method(mid) else { continue };
                if is_inc(pending, m.span) {
                    continue;
                }
                if let Some(&(_, tname)) = super_fns.get(m.name.as_str()) {
                    diags.push((
                        m.span,
                        format!(
                            "function '{}' in trait '{tname}' can only be overridden by a function",
                            m.name
                        ),
                    ));
                }
                if let Some(&(smid, _)) = super_methods.get(m.name.as_str())
                    && let Some(sm) = ctx.method(smid)
                {
                    let super_term = !sm
                        .decreases
                        .iter()
                        .any(|d| matches!(d, TypedDecreases::Star(_)));
                    let child_wild = m
                        .decreases
                        .iter()
                        .any(|d| matches!(d, TypedDecreases::Star(_)));
                    if super_term && child_wild {
                        diags.push((
                        m.span,
                        format!("not allowed to override a terminating method with a possibly non-terminating method ('{}')", m.name),
                    ));
                    }
                }
            }
        };

    for pc in &pending.classes {
        if let Some(c) = ctx.class_decl(pc.id) {
            let supers = collect_super_traits(ctx, &c.extends);
            check_member_overrides(
                &c.fields,
                &c.consts,
                &c.functions,
                &c.methods,
                &supers,
                pc.decl.is_refining,
                diags,
            );
        }
    }
    for dt in &ctx.program.datatypes {
        let supers = collect_super_traits(ctx, &dt.extends);
        check_member_overrides(
            &[],
            &dt.consts,
            &dt.functions,
            &dt.methods,
            &supers,
            false,
            diags,
        );
    }
    for nt in &ctx.program.newtypes {
        if !is_inc(pending, nt.span) && matches!(nt.base.unwrap_newtype_and_subset_base(), Ty::Real)
        {
            for &cid in &nt.consts {
                if let Some(c) = ctx.const_decl(cid)
                    && c.name == "Floor"
                {
                    diags.push((c.span, format!("field 'Floor' is inherited from type 'real' and is not allowed to be re-declared in newtype '{}'", nt.name)));
                }
            }
            for &fid in &nt.functions {
                if let Some(f) = ctx.function(fid)
                    && f.name == "Floor"
                {
                    diags.push((f.span, format!("member 'Floor' is inherited from type 'real' and is not allowed to be re-declared in newtype '{}'", nt.name)));
                }
            }
            for &mid in &nt.methods {
                if let Some(m) = ctx.method(mid)
                    && m.name == "Floor"
                {
                    diags.push((m.span, format!("member 'Floor' is inherited from type 'real' and is not allowed to be re-declared in newtype '{}'", nt.name)));
                }
            }
        }
        let supers = collect_super_traits(ctx, &nt.extends);
        check_member_overrides(
            &[],
            &nt.consts,
            &nt.functions,
            &nt.methods,
            &supers,
            false,
            diags,
        );
    }
    for tr in &ctx.program.traits {
        let supers = collect_super_traits(ctx, &tr.extends);
        check_member_overrides(
            &tr.fields,
            &tr.consts,
            &tr.functions,
            &tr.methods,
            &supers,
            false,
            diags,
        );
    }
}

fn has_proxy_or_error(ty: &Ty) -> bool {
    match ty {
        Ty::Proxy(_) | Ty::Error => true,
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Array { elem: t, .. } => {
            has_proxy_or_error(t)
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => has_proxy_or_error(k) || has_proxy_or_error(v),
        Ty::Tuple(es) => es.iter().any(has_proxy_or_error),
        Ty::Datatype { args, .. }
        | Ty::Class { args, .. }
        | Ty::Trait { args, .. }
        | Ty::Opaque { args, .. } => args.iter().any(has_proxy_or_error),
        Ty::Subset { base, args, .. } => {
            has_proxy_or_error(base) || args.iter().any(has_proxy_or_error)
        }
        Ty::Newtype { base, .. } => has_proxy_or_error(base),
        Ty::Arrow { params, ret, .. } => {
            params.iter().any(has_proxy_or_error) || has_proxy_or_error(ret)
        }
        _ => false,
    }
}

#[allow(clippy::too_many_lines)]
fn collect_fn_calls_expr(
    expr: &TypedExpr,
    calls: &mut HashSet<DefId>,
    naked: &mut Vec<(DefId, Span)>,
) {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            ..
        } => {
            if args.is_empty() && matches!(expr.ty.unwrap_subset_base(), Ty::Arrow { .. }) {
                naked.push((*func, expr.span));
            }
            calls.insert(*func);
            if let Some(r) = receiver {
                collect_fn_calls_expr(r, calls, naked);
            }
            for a in args {
                collect_fn_calls_expr(a, calls, naked);
            }
        }
        TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            collect_fn_calls_expr(callee, calls, naked);
            for a in args {
                collect_fn_calls_expr(a, calls, naked);
            }
        }
        TypedExprKind::Apply { callee, args } => {
            if let TypedExprKind::FunctionCall {
                func,
                receiver,
                args: cargs,
                ..
            } = &callee.kind
                && cargs.is_empty()
            {
                calls.insert(*func);
                if let Some(r) = receiver {
                    collect_fn_calls_expr(r, calls, naked);
                }
            } else {
                collect_fn_calls_expr(callee, calls, naked);
            }
            for a in args {
                collect_fn_calls_expr(a, calls, naked);
            }
        }
        TypedExprKind::Binary { left, right, .. } => {
            collect_fn_calls_expr(left, calls, naked);
            collect_fn_calls_expr(right, calls, naked);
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
            collect_fn_calls_expr(inner, calls, naked);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_fn_calls_expr(cond, calls, naked);
            collect_fn_calls_expr(then_branch, calls, naked);
            collect_fn_calls_expr(else_branch, calls, naked);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            collect_fn_calls_expr(scrutinee, calls, naked);
            for c in cases {
                collect_fn_calls_expr(&c.body, calls, naked);
            }
        }
        TypedExprKind::Let { rhs, body, .. } => {
            for r in rhs {
                collect_fn_calls_expr(r, calls, naked);
            }
            collect_fn_calls_expr(body, calls, naked);
        }
        TypedExprKind::Lambda {
            requires,
            reads,
            body,
            ..
        } => {
            for r in requires {
                collect_fn_calls_expr(r, calls, naked);
            }
            for r in reads {
                collect_fn_calls_expr(r, calls, naked);
            }
            collect_fn_calls_expr(body, calls, naked);
        }
        TypedExprKind::Quantifier { range, body, .. } => {
            if let Some(r) = range {
                collect_fn_calls_expr(r, calls, naked);
            }
            collect_fn_calls_expr(body, calls, naked);
        }
        TypedExprKind::SetComprehension {
            range,
            term,
            map_val,
            ..
        } => {
            if let Some(r) = range {
                collect_fn_calls_expr(r, calls, naked);
            }
            if let Some(t) = term {
                collect_fn_calls_expr(t, calls, naked);
            }
            if let Some(v) = map_val {
                collect_fn_calls_expr(v, calls, naked);
            }
        }
        TypedExprKind::DatatypeCtor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::SeqDisplay(args)
        | TypedExprKind::SetDisplay { elems: args, .. }
        | TypedExprKind::MultiSetDisplay(args) => {
            for a in args {
                collect_fn_calls_expr(a, calls, naked);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                collect_fn_calls_expr(k, calls, naked);
                collect_fn_calls_expr(v, calls, naked);
            }
        }
        TypedExprKind::ChainedRel { first, ops } => {
            collect_fn_calls_expr(first, calls, naked);
            for (_, r) in ops {
                collect_fn_calls_expr(r, calls, naked);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            collect_fn_calls_expr(receiver, calls, naked);
            for idx in indices {
                collect_fn_calls_expr(idx, calls, naked);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            collect_fn_calls_expr(receiver, calls, naked);
            collect_fn_calls_expr(index, calls, naked);
            collect_fn_calls_expr(value, calls, naked);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            collect_fn_calls_expr(receiver, calls, naked);
            if let Some(s) = start {
                collect_fn_calls_expr(s, calls, naked);
            }
            if let Some(e) = end {
                collect_fn_calls_expr(e, calls, naked);
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            collect_fn_calls_expr(len, calls, naked);
            collect_fn_calls_expr(init, calls, naked);
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            collect_fn_calls_expr(receiver, calls, naked);
            for (_, v) in updates {
                collect_fn_calls_expr(v, calls, naked);
            }
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            collect_fn_calls_stmt(stmt, calls, naked);
            collect_fn_calls_expr(inner, calls, naked);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_lines)]
fn collect_fn_calls_stmt(
    stmt: &TypedStmt,
    calls: &mut HashSet<DefId>,
    naked: &mut Vec<(DefId, Span)>,
) {
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => {
            for s in stmts {
                collect_fn_calls_stmt(s, calls, naked);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => collect_fn_calls_stmt(inner, calls, naked),
        TypedStmtKind::Opaque { ensures, body } => {
            for e in ensures {
                collect_fn_calls_expr(&e.expr, calls, naked);
            }
            for s in body {
                collect_fn_calls_stmt(s, calls, naked);
            }
        }
        TypedStmtKind::VarDecl {
            init: Some(init), ..
        } => match init {
            TypedVarInit::Assign(rhs) => {
                for r in rhs {
                    if let TypedAssignRhs::Expr(e) = r {
                        collect_fn_calls_expr(e, calls, naked);
                    }
                }
            }
            TypedVarInit::SuchThat {
                predicate: pred, ..
            } => collect_fn_calls_expr(pred, calls, naked),
        },
        TypedStmtKind::Assign { rhs, .. } => {
            for r in rhs {
                if let TypedAssignRhs::Expr(e) = r {
                    collect_fn_calls_expr(e, calls, naked);
                }
            }
        }
        TypedStmtKind::AssignSuchThat { predicate, .. } => {
            collect_fn_calls_expr(predicate, calls, naked);
        }
        TypedStmtKind::MethodCall { receiver, args, .. } => {
            if let Some(r) = receiver {
                collect_fn_calls_expr(r, calls, naked);
            }
            for a in args {
                collect_fn_calls_expr(a, calls, naked);
            }
        }
        TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e, .. }
        | TypedStmtKind::AssumeWf { expr: e } => {
            collect_fn_calls_expr(e, calls, naked);
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            collect_fn_calls_expr(expr, calls, naked);
            if let Some(b) = by_block {
                for s in b {
                    collect_fn_calls_stmt(s, calls, naked);
                }
            }
        }
        TypedStmtKind::Expect { expr, msg } => {
            collect_fn_calls_expr(expr, calls, naked);
            if let Some(m) = msg {
                collect_fn_calls_expr(m, calls, naked);
            }
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                collect_fn_calls_expr(c, calls, naked);
            }
            for s in then_branch {
                collect_fn_calls_stmt(s, calls, naked);
            }
            if let Some(eb) = else_branch {
                collect_fn_calls_stmt(eb, calls, naked);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, body, _) in cases {
                collect_fn_calls_expr(g, calls, naked);
                for s in body {
                    collect_fn_calls_stmt(s, calls, naked);
                }
            }
        }
        TypedStmtKind::While {
            cond,
            invariants,
            body,
            ..
        } => {
            if let Some(c) = cond {
                collect_fn_calls_expr(c, calls, naked);
            }
            for inv in invariants {
                collect_fn_calls_expr(&inv.expr, calls, naked);
            }
            if let Some(b) = body {
                for s in b {
                    collect_fn_calls_stmt(s, calls, naked);
                }
            }
        }
        TypedStmtKind::For {
            start,
            end,
            invariants,
            body,
            ..
        } => {
            collect_fn_calls_expr(start, calls, naked);
            if let Some(e) = end {
                collect_fn_calls_expr(e, calls, naked);
            }
            for inv in invariants {
                collect_fn_calls_expr(&inv.expr, calls, naked);
            }
            if let Some(b) = body {
                for s in b {
                    collect_fn_calls_stmt(s, calls, naked);
                }
            }
        }
        TypedStmtKind::Forall {
            range,
            ensures,
            body,
            ..
        } => {
            if let Some(r) = range {
                collect_fn_calls_expr(r, calls, naked);
            }
            for e in ensures {
                collect_fn_calls_expr(e, calls, naked);
            }
            if let Some(b) = body {
                for s in b {
                    collect_fn_calls_stmt(s, calls, naked);
                }
            }
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            collect_fn_calls_expr(scrutinee, calls, naked);
            for c in cases {
                for s in &c.body {
                    collect_fn_calls_stmt(s, calls, naked);
                }
            }
        }
        TypedStmtKind::Calc { lines, .. } => {
            for l in lines {
                collect_fn_calls_expr(&l.expr, calls, naked);
                for h in &l.hints {
                    for s in h {
                        collect_fn_calls_stmt(s, calls, naked);
                    }
                }
            }
        }
        TypedStmtKind::Return { values } | TypedStmtKind::Print(values) => {
            for v in values {
                collect_fn_calls_expr(v, calls, naked);
            }
        }
        TypedStmtKind::VarDecl { init: None, .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => {}
    }
}

fn fn_can_reach(adj: &HashMap<DefId, HashSet<DefId>>, src: DefId, dst: DefId) -> bool {
    let mut seen = HashSet::new();
    let mut stack = vec![src];
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) {
            continue;
        }
        if let Some(nexts) = adj.get(&cur) {
            for &nx in nexts {
                if nx == dst {
                    return true;
                }
                stack.push(nx);
            }
        }
    }
    false
}

fn check_greatest_pred_polarity(
    adj: &HashMap<DefId, HashSet<DefId>>,
    self_id: DefId,
    expr: &TypedExpr,
    positive: bool,
    diags: &mut Vec<(Span, String)>,
) {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            args,
            receiver,
            ..
        } => {
            if !positive && (*func == self_id || fn_can_reach(adj, *func, self_id)) {
                diags.push((
                    expr.span,
                    "a greatest predicate can be called recursively only in positive positions"
                        .to_owned(),
                ));
            }
            if let Some(r) = receiver {
                check_greatest_pred_polarity(adj, self_id, r, true, diags);
            }
            for a in args {
                check_greatest_pred_polarity(adj, self_id, a, true, diags);
            }
        }
        TypedExprKind::Unary {
            op: UnOp::Not,
            expr: inner,
        } => {
            check_greatest_pred_polarity(adj, self_id, inner, !positive, diags);
        }
        TypedExprKind::Binary {
            op: bayleaf_syntax::BinOp::Implies,
            left,
            right,
        } => {
            check_greatest_pred_polarity(adj, self_id, left, !positive, diags);
            check_greatest_pred_polarity(adj, self_id, right, positive, diags);
        }
        TypedExprKind::Binary {
            op: bayleaf_syntax::BinOp::And | bayleaf_syntax::BinOp::Or,
            left,
            right,
        } => {
            check_greatest_pred_polarity(adj, self_id, left, positive, diags);
            check_greatest_pred_polarity(adj, self_id, right, positive, diags);
        }
        TypedExprKind::Binary {
            op:
                bayleaf_syntax::BinOp::Equiv | bayleaf_syntax::BinOp::Eq | bayleaf_syntax::BinOp::Neq,
            left,
            right,
        } if matches!(left.ty, Ty::Bool) => {
            check_greatest_pred_polarity(adj, self_id, left, false, diags);
            check_greatest_pred_polarity(adj, self_id, right, false, diags);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            check_greatest_pred_polarity(adj, self_id, cond, false, diags);
            check_greatest_pred_polarity(adj, self_id, then_branch, positive, diags);
            check_greatest_pred_polarity(adj, self_id, else_branch, positive, diags);
        }
        TypedExprKind::Quantifier { range, body, .. } => {
            if let Some(r) = range {
                check_greatest_pred_polarity(adj, self_id, r, !positive, diags);
            }
            check_greatest_pred_polarity(adj, self_id, body, positive, diags);
        }
        TypedExprKind::Match { cases, .. } => {
            for c in cases {
                check_greatest_pred_polarity(adj, self_id, &c.body, positive, diags);
            }
        }
        TypedExprKind::Let { body, .. } => {
            check_greatest_pred_polarity(adj, self_id, body, positive, diags);
        }
        TypedExprKind::StmtExpr { expr: inner, .. } => {
            check_greatest_pred_polarity(adj, self_id, inner, positive, diags);
        }
        _ => {}
    }
}

fn check_recursion_and_coinductive(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    diags: &mut Vec<(Span, String)>,
) {
    let mut adj: HashMap<DefId, HashSet<DefId>> = HashMap::new();
    let mut naked_in_fn: HashMap<DefId, Vec<(DefId, Span)>> = HashMap::new();
    let mut dec_calls_in_fn: HashMap<DefId, Vec<(DefId, Span)>> = HashMap::new();

    for f in &ctx.program.functions {
        let mut calls = HashSet::new();
        let mut naked = Vec::new();
        if let Some(b) = &f.body {
            collect_fn_calls_expr(b, &mut calls, &mut naked);
        }
        for r in &f.requires {
            collect_fn_calls_expr(&r.expr, &mut calls, &mut naked);
        }
        for r in &f.reads {
            collect_fn_calls_expr(r, &mut calls, &mut Vec::new());
        }
        let mut dec_calls = Vec::new();
        for d in &f.decreases {
            if let TypedDecreases::Expr(e) = d {
                let mut dc = HashSet::new();
                collect_fn_calls_expr(e, &mut dc, &mut Vec::new());
                for cid in dc {
                    calls.insert(cid);
                    dec_calls.push((cid, e.span));
                }
            }
        }
        adj.insert(f.id, calls);
        naked_in_fn.insert(f.id, naked);
        dec_calls_in_fn.insert(f.id, dec_calls);
    }

    for f in &ctx.program.functions {
        if is_inc(pending, f.span) {
            continue;
        }
        if let Some(naked) = naked_in_fn.get(&f.id) {
            for &(target, span) in naked {
                if target == f.id || fn_can_reach(&adj, target, f.id) {
                    diags.push((
                        span,
                        "cannot use naked function in recursive setting. Possible solution: eta expansion.".to_owned(),
                    ));
                }
            }
        }
        if let Some(dcs) = dec_calls_in_fn.get(&f.id) {
            for &(target, span) in dcs {
                if target == f.id || fn_can_reach(&adj, target, f.id) {
                    let tname = ctx.function(target).map_or("callee", |tf| tf.name.as_str());
                    diags.push((
                        span,
                        format!("the decreases clause of function '{}' is not allowed to call '{tname}', because they are mutually recursive", f.name),
                    ));
                }
            }
        }
        if matches!(f.kind, FunctionKind::GreatestPredicate)
            && let Some(body) = &f.body
        {
            check_greatest_pred_polarity(&adj, f.id, body, true, diags);
        }
    }
}

fn is_valid_reads_ty(ty: &Ty, referrers: bool) -> bool {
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

fn reads_expr_bounds_binder(id: crate::types::LocalId, expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::Binary {
            op: bayleaf_syntax::BinOp::In | bayleaf_syntax::BinOp::Eq,
            left,
            right,
        } => {
            matches!(&left.kind, TypedExprKind::Local(lid, _) if *lid == id)
                || matches!(&right.kind, TypedExprKind::Local(lid, _) if *lid == id)
        }
        TypedExprKind::Binary {
            op: bayleaf_syntax::BinOp::And,
            left,
            right,
        } => reads_expr_bounds_binder(id, left) || reads_expr_bounds_binder(id, right),
        TypedExprKind::ChainedRel { first, ops } => ops.iter().enumerate().any(|(i, (op, rhs))| {
            let prev = if i == 0 {
                first.as_ref()
            } else {
                &ops[i - 1].1
            };
            matches!(op, bayleaf_syntax::BinOp::In | bayleaf_syntax::BinOp::Eq)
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

fn collect_ghost_locals(stmts: &[TypedStmt], out: &mut HashSet<crate::LocalId>) {
    for s in stmts {
        match &s.kind {
            TypedStmtKind::Block(inner) | TypedStmtKind::Opaque { body: inner, .. } => {
                collect_ghost_locals(inner, out);
            }
            TypedStmtKind::Label { stmt: inner, .. } => {
                collect_ghost_locals(std::slice::from_ref(inner.as_ref()), out);
            }
            TypedStmtKind::VarDecl { vars, .. } => {
                for v in vars {
                    if v.is_ghost {
                        out.insert(v.id);
                    }
                }
            }
            TypedStmtKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                collect_ghost_locals(then_branch, out);
                if let Some(eb) = else_branch {
                    collect_ghost_locals(std::slice::from_ref(eb.as_ref()), out);
                }
            }
            TypedStmtKind::IfCase { cases } => {
                for (_, b, _) in cases {
                    collect_ghost_locals(b, out);
                }
            }
            TypedStmtKind::While { body: Some(b), .. }
            | TypedStmtKind::For { body: Some(b), .. }
            | TypedStmtKind::Forall { body: Some(b), .. } => {
                collect_ghost_locals(b, out);
            }
            TypedStmtKind::Match { cases, .. } => {
                for c in cases {
                    collect_ghost_locals(&c.body, out);
                }
            }
            _ => {}
        }
    }
}

fn stmts_tail_call_ok(
    ctx: &ResolverCtx,
    self_id: DefId,
    stmts: &[TypedStmt],
    in_tail: bool,
    ghost_methods: &HashSet<DefId>,
    ghost_locals: &HashSet<crate::LocalId>,
    diags: &mut Vec<(Span, String)>,
) {
    for (idx, s) in stmts.iter().enumerate() {
        let rest_ghost = stmts[idx + 1..]
            .iter()
            .all(|later| stmt_is_trivial_ghost(ctx, later, ghost_methods, ghost_locals));
        let cur_tail = in_tail && rest_ghost;
        match &s.kind {
            TypedStmtKind::Block(b) => {
                stmts_tail_call_ok(
                    ctx,
                    self_id,
                    b,
                    cur_tail,
                    ghost_methods,
                    ghost_locals,
                    diags,
                );
            }
            TypedStmtKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                stmts_tail_call_ok(
                    ctx,
                    self_id,
                    then_branch,
                    cur_tail,
                    ghost_methods,
                    ghost_locals,
                    diags,
                );
                if let Some(eb) = else_branch {
                    stmts_tail_call_ok(
                        ctx,
                        self_id,
                        std::slice::from_ref(eb.as_ref()),
                        cur_tail,
                        ghost_methods,
                        ghost_locals,
                        diags,
                    );
                }
            }
            TypedStmtKind::MethodCall { method, .. } if *method == self_id && !cur_tail => {
                diags.push((
                    s.span,
                    "this recursive call is not recognized as being tail recursive, because it is followed by non-ghost operations".to_owned(),
                ));
            }
            _ => {}
        }
    }
}

fn stmt_is_trivial_ghost(
    ctx: &ResolverCtx,
    s: &TypedStmt,
    ghost_methods: &HashSet<DefId>,
    ghost_locals: &HashSet<crate::LocalId>,
) -> bool {
    match &s.kind {
        TypedStmtKind::Assert { .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Opaque { .. } => true,
        TypedStmtKind::Block(inner) => inner
            .iter()
            .all(|sub| stmt_is_trivial_ghost(ctx, sub, ghost_methods, ghost_locals)),
        TypedStmtKind::Label { stmt: inner, .. } => {
            stmt_is_trivial_ghost(ctx, inner, ghost_methods, ghost_locals)
        }
        TypedStmtKind::VarDecl { vars, .. } => vars.iter().all(|v| v.is_ghost),
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            then_branch
                .iter()
                .all(|sub| stmt_is_trivial_ghost(ctx, sub, ghost_methods, ghost_locals))
                && else_branch
                    .as_ref()
                    .is_none_or(|eb| stmt_is_trivial_ghost(ctx, eb, ghost_methods, ghost_locals))
        }
        TypedStmtKind::While { body, .. } => body.as_ref().is_none_or(|b| {
            b.iter()
                .all(|sub| stmt_is_trivial_ghost(ctx, sub, ghost_methods, ghost_locals))
        }),
        TypedStmtKind::MethodCall { method, .. } => {
            ghost_methods.contains(method)
                || ctx.method(*method).is_some_and(|m| {
                    matches!(
                        m.kind,
                        MethodKind::Lemma
                            | MethodKind::LeastLemma
                            | MethodKind::GreatestLemma
                            | MethodKind::TwostateLemma
                    )
                })
        }
        TypedStmtKind::Assign { lhs, .. } => lhs
            .iter()
            .all(|l| matches!(l, TypedAssignLhs::Local(id, ..) if ghost_locals.contains(id))),
        _ => false,
    }
}

fn check_reads_and_tail_recursion(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    diags: &mut Vec<(Span, String)>,
) {
    let mut ghost_methods = HashSet::new();
    for pm in &pending.methods {
        if pm.decl.is_ghost {
            ghost_methods.insert(pm.id);
        }
    }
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
    for pm in &pending.methods {
        if !is_inc(pending, pm.decl.span)
            && attr_is_true_flag(&pm.decl.attrs, "tailrecursion")
            && let Some(m) = ctx.method(pm.id)
            && let Some(body) = &m.body
        {
            let mut ghost_locals = HashSet::new();
            for p in &m.params {
                if p.is_ghost {
                    ghost_locals.insert(p.id);
                }
            }
            collect_ghost_locals(body, &mut ghost_locals);
            stmts_tail_call_ok(ctx, m.id, body, true, &ghost_methods, &ghost_locals, diags);
        }
    }
}

fn pattern_binds_vars(pat: &TypedPattern) -> bool {
    match pat {
        TypedPattern::Var(_) => true,
        TypedPattern::Ctor { args, .. } => args.iter().any(pattern_binds_vars),
        TypedPattern::Tuple { elems, .. } => elems.iter().any(pattern_binds_vars),
        TypedPattern::Or { left, right, .. } => {
            pattern_binds_vars(left) || pattern_binds_vars(right)
        }
        TypedPattern::Wildcard(..) | TypedPattern::Lit(_) => false,
    }
}

fn same_class_type_args_compatible(ctx: &ResolverCtx, a: &Ty, b: &Ty) -> bool {
    if a == b || matches!(a, Ty::Proxy(_) | Ty::Error) || matches!(b, Ty::Proxy(_) | Ty::Error) {
        return true;
    }
    if matches!(a, Ty::TypeParam { .. }) || matches!(b, Ty::TypeParam { .. }) {
        return false;
    }
    if !ctx.type_system_refresh
        && let (
            Ty::Subset {
                id: s1, args: sa1, ..
            },
            Ty::Subset {
                id: s2, args: sa2, ..
            },
        ) = (a, b)
        && s1 == s2
    {
        return sa1.len() == sa2.len()
            && sa1
                .iter()
                .zip(sa2)
                .all(|(x, y)| same_class_type_args_compatible(ctx, x, y));
    }
    is_cast_or_is_compatible(ctx, a, b)
}

fn is_static_subset_of(got: &Ty, target: &Ty) -> bool {
    if matches!(got, Ty::Proxy(_) | Ty::Error) {
        return true;
    }
    let mut cur = got;
    for _ in 0..16 {
        if cur == target {
            return true;
        }
        match cur {
            Ty::Subset { base, .. } => cur = base,
            _ => return false,
        }
    }
    false
}

fn is_cast_or_is_compatible(ctx: &ResolverCtx, src: &Ty, dst: &Ty) -> bool {
    let s = src.unwrap_newtype_and_subset_base();
    let d = dst.unwrap_newtype_and_subset_base();
    if matches!(s, Ty::Proxy(_) | Ty::Error | Ty::TypeParam { .. })
        || matches!(d, Ty::Proxy(_) | Ty::Error | Ty::TypeParam { .. })
    {
        return true;
    }
    if s == d {
        return true;
    }
    match (s, d) {
        (
            Ty::Class {
                id: i1, args: a1, ..
            },
            Ty::Class {
                id: i2, args: a2, ..
            },
        ) if i1 == i2 => {
            a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2)
                    .all(|(x, y)| same_class_type_args_compatible(ctx, x, y))
        }
        (
            Ty::Int | Ty::Nat | Ty::Real | Ty::Char | Ty::BitVec(_),
            Ty::Int | Ty::Nat | Ty::Real | Ty::Char | Ty::BitVec(_),
        )
        | (
            Ty::Class { .. } | Ty::Trait { .. } | Ty::Object { .. } | Ty::Array { .. },
            Ty::Class { .. } | Ty::Trait { .. } | Ty::Object { .. } | Ty::Array { .. },
        )
        | (Ty::Trait { .. } | Ty::Object { .. }, _)
        | (_, Ty::Trait { .. } | Ty::Object { .. }) => true,
        (
            Ty::Datatype {
                id: i1, args: a1, ..
            },
            Ty::Datatype {
                id: i2, args: a2, ..
            },
        ) if i1 == i2 => {
            a1.len() == a2.len()
                && a1
                    .iter()
                    .zip(a2)
                    .all(|(x, y)| is_cast_or_is_compatible(ctx, x, y))
        }
        _ => false,
    }
}

#[allow(clippy::too_many_lines)]
fn check_hir_expr_misc(ctx: &ResolverCtx, expr: &TypedExpr, diags: &mut Vec<(Span, String)>) {
    match &expr.kind {
        TypedExprKind::IsType {
            expr: inner,
            target,
        } => {
            if !is_cast_or_is_compatible(ctx, &inner.ty, target) {
                diags.push((
                    expr.span,
                    format!(
                        "type test for type '{target}' must be from an expression assignable to it (got '{}')",
                        inner.ty
                    ),
                ));
            } else if !ctx.type_system_refresh
                && matches!(target, Ty::Nat | Ty::Subset { .. })
                && !matches!(
                    target.unwrap_newtype_and_subset_base(),
                    Ty::Class { .. } | Ty::Trait { .. } | Ty::Object { .. } | Ty::Array { .. }
                )
                && !is_static_subset_of(&inner.ty, target)
            {
                diags.push((
                    expr.span,
                    format!(
                        "in the legacy resolver, a type test to '{target}' requires the expression to already be of type '{target}' or a subset of it (got '{}')",
                        inner.ty
                    ),
                ));
            }
            check_hir_expr_misc(ctx, inner, diags);
        }
        TypedExprKind::Index { receiver, indices } => {
            if let Ty::Array { dims, .. } = receiver.ty.unwrap_subset_base() {
                if indices.len() != *dims {
                    diags.push((
                        expr.span,
                        format!(
                            "wrong number of indices for multi-selection (expected {dims}, got {})",
                            indices.len()
                        ),
                    ));
                }
                if *dims > 1 || indices.len() > 1 {
                    for idx in indices {
                        let base = idx.ty.unwrap_newtype_and_subset_base();
                        if !base.is_int_family()
                            && !matches!(base, Ty::BitVec(_) | Ty::Proxy(_) | Ty::Error)
                        {
                            diags.push((
                                idx.span,
                                format!("multi-element selection expression must have an integer or bitvector type (got '{}')", idx.ty),
                            ));
                        }
                    }
                }
            }
            check_hir_expr_misc(ctx, receiver, diags);
            for idx in indices {
                check_hir_expr_misc(ctx, idx, diags);
            }
        }
        TypedExprKind::SeqDisplay(elems)
        | TypedExprKind::SetDisplay { elems, .. }
        | TypedExprKind::MultiSetDisplay(elems) => {
            check_collection_elems_compat(elems, diags);
            for elem in elems {
                check_hir_expr_misc(ctx, elem, diags);
            }
        }
        TypedExprKind::Match { scrutinee, cases } => {
            check_hir_expr_misc(ctx, scrutinee, diags);
            for c in cases {
                check_hir_pattern(ctx, &c.pattern, diags);
                check_hir_expr_misc(ctx, &c.body, diags);
            }
        }
        TypedExprKind::Binary { left, right, .. } => {
            check_hir_expr_misc(ctx, left, diags);
            check_hir_expr_misc(ctx, right, diags);
        }
        TypedExprKind::Cast { expr: inner, to } => {
            if let (Ty::Class { id: i1, .. }, Ty::Class { id: i2, .. }) = (
                inner.ty.unwrap_newtype_and_subset_base(),
                to.unwrap_newtype_and_subset_base(),
            ) && i1 == i2
                && !is_cast_or_is_compatible(ctx, &inner.ty, to)
            {
                diags.push((
                    expr.span,
                    format!(
                        "a type cast to a reference type ({to}) must be from a compatible type (got {}); this cast could never succeed",
                        inner.ty
                    ),
                ));
            }
            check_hir_expr_misc(ctx, inner, diags);
        }
        TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::Old { expr: inner, .. }
        | TypedExprKind::Fresh { expr: inner, .. }
        | TypedExprKind::Allocated(inner)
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
            check_hir_expr_misc(ctx, inner, diags);
        }
        TypedExprKind::FunctionCall { receiver, args, .. } => {
            if let Some(r) = receiver {
                check_hir_expr_misc(ctx, r, diags);
            }
            for a in args {
                check_hir_expr_misc(ctx, a, diags);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            check_hir_expr_misc(ctx, callee, diags);
            for a in args {
                check_hir_expr_misc(ctx, a, diags);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            check_hir_expr_misc(ctx, cond, diags);
            check_hir_expr_misc(ctx, then_branch, diags);
            check_hir_expr_misc(ctx, else_branch, diags);
        }
        TypedExprKind::Let { rhs, body, .. } => {
            for r in rhs {
                check_hir_expr_misc(ctx, r, diags);
            }
            check_hir_expr_misc(ctx, body, diags);
        }
        TypedExprKind::Lambda { body, .. } | TypedExprKind::Quantifier { body, .. } => {
            check_hir_expr_misc(ctx, body, diags);
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            check_hir_stmts_misc(ctx, std::slice::from_ref(stmt.as_ref()), diags);
            check_hir_expr_misc(ctx, inner, diags);
        }
        _ => {}
    }
}

#[derive(PartialEq, Eq, Clone, Copy)]
enum ElemCat {
    Bool,
    Int,
    Real,
    Char,
    BitVec(u32),
    Seq,
    Set,
    ISet,
    MultiSet,
    Map,
    IMap,
    Tuple(usize),
    Datatype(DefId),
    Newtype(DefId),
}

fn elem_ty_category(ty: &Ty) -> Option<ElemCat> {
    match ty.unwrap_subset_base() {
        Ty::Bool => Some(ElemCat::Bool),
        Ty::Int | Ty::Nat => Some(ElemCat::Int),
        Ty::Real => Some(ElemCat::Real),
        Ty::Char => Some(ElemCat::Char),
        Ty::BitVec(w) => Some(ElemCat::BitVec(*w)),
        Ty::Seq(_) => Some(ElemCat::Seq),
        Ty::Set(_) => Some(ElemCat::Set),
        Ty::ISet(_) => Some(ElemCat::ISet),
        Ty::MultiSet(_) => Some(ElemCat::MultiSet),
        Ty::Map(_, _) => Some(ElemCat::Map),
        Ty::IMap(_, _) => Some(ElemCat::IMap),
        Ty::Tuple(ts) => Some(ElemCat::Tuple(ts.len())),
        Ty::Datatype { id, .. } => Some(ElemCat::Datatype(*id)),
        Ty::Newtype { id, .. } => Some(ElemCat::Newtype(*id)),
        _ => None,
    }
}

fn check_collection_elems_compat(elems: &[TypedExpr], diags: &mut Vec<(Span, String)>) {
    let mut first: Option<(ElemCat, &Ty)> = None;
    for elem in elems {
        if let Some(cat) = elem_ty_category(&elem.ty) {
            if let Some((f_cat, f_ty)) = first {
                if cat != f_cat {
                    diags.push((
                        elem.span,
                        format!(
                            "all elements of display must have some common supertype (got '{}', expected '{}')",
                            elem.ty, f_ty
                        ),
                    ));
                }
            } else {
                first = Some((cat, &elem.ty));
            }
        }
    }
}

fn check_pat_dup_vars<'a>(
    pat: &'a TypedPattern,
    seen: &mut HashSet<&'a str>,
    diags: &mut Vec<(Span, String)>,
) {
    match pat {
        TypedPattern::Var(v) => {
            if !v.name.is_empty() && !v.name.starts_with('_') && !seen.insert(v.name.as_str()) {
                diags.push((
                    v.span,
                    format!("Duplicate parameter name in pattern: {}", v.name),
                ));
            }
        }
        TypedPattern::Ctor { args, .. } => {
            for a in args {
                check_pat_dup_vars(a, seen, diags);
            }
        }
        TypedPattern::Tuple { elems, .. } => {
            for e in elems {
                check_pat_dup_vars(e, seen, diags);
            }
        }
        TypedPattern::Or { .. } | TypedPattern::Wildcard(..) | TypedPattern::Lit(_) => {}
    }
}

fn check_hir_pattern_inner(ctx: &ResolverCtx, pat: &TypedPattern, diags: &mut Vec<(Span, String)>) {
    match pat {
        TypedPattern::Or {
            left, right, span, ..
        } => {
            if pattern_binds_vars(left) || pattern_binds_vars(right) {
                diags.push((
                    *span,
                    "Disjunctive patterns may not bind variables".to_owned(),
                ));
            }
            check_hir_pattern_inner(ctx, left, diags);
            check_hir_pattern_inner(ctx, right, diags);
        }
        TypedPattern::Ctor {
            datatype,
            ctor_idx,
            args,
            span,
            ..
        } => {
            if args.is_empty()
                && let Some(dt) = ctx.datatype(*datatype)
                && let Some(ctor) = dt.ctors.get(*ctor_idx)
                && !ctor.params.is_empty()
            {
                diags.push((
                    *span,
                    format!(
                        "constructor '{}' expects {} arguments, found 0",
                        ctor.name,
                        ctor.params.len()
                    ),
                ));
            }
            for a in args {
                check_hir_pattern_inner(ctx, a, diags);
            }
        }
        TypedPattern::Tuple { elems, .. } => {
            for e in elems {
                check_hir_pattern_inner(ctx, e, diags);
            }
        }
        _ => {}
    }
}

fn check_hir_pattern(ctx: &ResolverCtx, pat: &TypedPattern, diags: &mut Vec<(Span, String)>) {
    check_pat_dup_vars(pat, &mut HashSet::new(), diags);
    check_hir_pattern_inner(ctx, pat, diags);
}

fn check_hir_stmts_misc(ctx: &ResolverCtx, stmts: &[TypedStmt], diags: &mut Vec<(Span, String)>) {
    for s in stmts {
        match &s.kind {
            TypedStmtKind::Block(b) => check_hir_stmts_misc(ctx, b, diags),
            TypedStmtKind::VarDecl {
                init: Some(TypedVarInit::Assign(rhs)),
                ..
            }
            | TypedStmtKind::Assign { rhs, .. } => {
                for r in rhs {
                    if let TypedAssignRhs::Expr(e) = r {
                        check_hir_expr_misc(ctx, e, diags);
                    }
                }
            }
            TypedStmtKind::MethodCall { receiver, args, .. } => {
                if let Some(r) = receiver {
                    check_hir_expr_misc(ctx, r, diags);
                }
                for a in args {
                    check_hir_expr_misc(ctx, a, diags);
                }
            }
            TypedStmtKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                if let Some(c) = cond {
                    check_hir_expr_misc(ctx, c, diags);
                }
                check_hir_stmts_misc(ctx, then_branch, diags);
                if let Some(eb) = else_branch {
                    check_hir_stmts_misc(ctx, std::slice::from_ref(eb.as_ref()), diags);
                }
            }
            TypedStmtKind::IfCase { cases } => {
                for (g, b, _) in cases {
                    check_hir_expr_misc(ctx, g, diags);
                    check_hir_stmts_misc(ctx, b, diags);
                }
            }
            TypedStmtKind::While { cond, body, .. } => {
                if let Some(c) = cond {
                    check_hir_expr_misc(ctx, c, diags);
                }
                if let Some(b) = body {
                    check_hir_stmts_misc(ctx, b, diags);
                }
            }
            TypedStmtKind::For {
                start, end, body, ..
            } => {
                check_hir_expr_misc(ctx, start, diags);
                if let Some(e) = end {
                    check_hir_expr_misc(ctx, e, diags);
                }
                if let Some(b) = body {
                    check_hir_stmts_misc(ctx, b, diags);
                }
            }
            TypedStmtKind::Match { scrutinee, cases } => {
                check_hir_expr_misc(ctx, scrutinee, diags);
                for c in cases {
                    check_hir_pattern(ctx, &c.pattern, diags);
                    check_hir_stmts_misc(ctx, &c.body, diags);
                }
            }
            TypedStmtKind::Expect { expr, msg, .. } => {
                check_hir_expr_misc(ctx, expr, diags);
                if let Some(m) = msg {
                    check_hir_expr_misc(ctx, m, diags);
                }
            }
            TypedStmtKind::Assert { expr, by_block, .. } => {
                check_hir_expr_misc(ctx, expr, diags);
                if let Some(b) = by_block {
                    check_hir_stmts_misc(ctx, b, diags);
                }
            }
            TypedStmtKind::Label { stmt: inner, .. } => {
                check_hir_stmts_misc(ctx, std::slice::from_ref(inner.as_ref()), diags);
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_lines)]
fn check_ast_stmts_flow(
    stmts: &[Stmt],
    loop_depth: usize,
    labels: &mut HashSet<String>,
    has_out_params: bool,
    in_ghost: bool,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) {
    let mut local_assert_labels = Vec::new();
    for s in stmts {
        match s {
            Stmt::Block(b) => check_ast_stmts_flow(
                &b.stmts,
                loop_depth,
                labels,
                has_out_params,
                in_ghost,
                opts,
                diags,
            ),
            Stmt::Break {
                label: None, span, ..
            } => {
                if loop_depth == 0 {
                    diags.push((
                        *span,
                        "a non-labeled 'break' statement is allowed only in loops".to_owned(),
                    ));
                }
            }
            Stmt::Break {
                label: Some(lbl),
                span,
                ..
            } => {
                if !labels.contains(&lbl.name) {
                    diags.push((
                        *span,
                        format!("break label is undefined or not in scope: {}", lbl.name),
                    ));
                }
            }
            Stmt::Label { label, stmt, span } => {
                if labels.insert(label.name.clone()) {
                    check_ast_stmts_flow(
                        std::slice::from_ref(stmt.as_ref()),
                        loop_depth,
                        labels,
                        has_out_params,
                        in_ghost,
                        opts,
                        diags,
                    );
                    labels.remove(&label.name);
                } else {
                    diags.push((
                        *span,
                        format!("label shadows a dominating label: {}", label.name),
                    ));
                    check_ast_stmts_flow(
                        std::slice::from_ref(stmt.as_ref()),
                        loop_depth,
                        labels,
                        has_out_params,
                        in_ghost,
                        opts,
                        diags,
                    );
                }
            }
            Stmt::Assert {
                label: Some(lbl),
                by_block,
                span,
                ..
            } => {
                if labels.insert(lbl.name.clone()) {
                    local_assert_labels.push(lbl.name.clone());
                } else {
                    diags.push((
                        *span,
                        format!("assert label shadows a dominating label: {}", lbl.name),
                    ));
                }
                if let Some(b) = by_block {
                    check_ast_stmts_flow(
                        &b.stmts,
                        loop_depth,
                        labels,
                        has_out_params,
                        true,
                        opts,
                        diags,
                    );
                }
            }
            Stmt::While { body: Some(b), .. } | Stmt::For { body: Some(b), .. } => {
                check_ast_stmts_flow(
                    &b.stmts,
                    loop_depth + 1,
                    labels,
                    has_out_params,
                    in_ghost,
                    opts,
                    diags,
                );
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                span,
                ..
            } => {
                if opts.enforce_determinism && !in_ghost && cond.is_none() {
                    diags.push((*span, "nondeterministic if statement forbidden by the --enforce-determinism option".to_owned()));
                }
                check_ast_stmts_flow(
                    &then_branch.stmts,
                    loop_depth,
                    labels,
                    has_out_params,
                    in_ghost,
                    opts,
                    diags,
                );
                if let Some(eb) = else_branch {
                    check_ast_stmts_flow(
                        std::slice::from_ref(eb.as_ref()),
                        loop_depth,
                        labels,
                        has_out_params,
                        in_ghost,
                        opts,
                        diags,
                    );
                }
            }
            Stmt::IfCase { cases, .. } => {
                for (_, _, body, _) in cases {
                    check_ast_stmts_flow(
                        body,
                        loop_depth + 1,
                        labels,
                        has_out_params,
                        in_ghost,
                        opts,
                        diags,
                    );
                }
            }
            Stmt::CallOrExpr {
                by_block: Some(b), ..
            } => {
                check_ast_stmts_flow(&b.stmts, 0, labels, has_out_params, true, opts, diags);
            }
            Stmt::Match { cases, .. } => {
                for c in cases {
                    check_ast_stmts_flow(
                        &c.body,
                        loop_depth,
                        labels,
                        has_out_params,
                        in_ghost,
                        opts,
                        diags,
                    );
                }
            }
            Stmt::VarDecl {
                is_ghost,
                init,
                span,
                ..
            } => {
                let eff_ghost = in_ghost || *is_ghost;
                if let Some(init) = init {
                    match init {
                        VarInit::SuchThat { .. } => {
                            if opts.enforce_determinism && !eff_ghost {
                                diags.push((*span, "nondeterministic assignment forbidden by the --enforce-determinism option".to_owned()));
                            }
                        }
                        VarInit::Assign(rhs) => {
                            for r in rhs {
                                match r {
                                    AssignRhs::Havoc(sp)
                                        if opts.enforce_determinism && !eff_ghost =>
                                    {
                                        diags.push((*sp, "nondeterministic assignment forbidden by the --enforce-determinism option".to_owned()));
                                    }
                                    AssignRhs::BindOrReturn(_) if !has_out_params => {
                                        diags.push((*span, "A method containing a :- statement must have an out-parameter".to_owned()));
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                }
            }
            Stmt::Assign { rhs, span, .. } => {
                for r in rhs {
                    match r {
                        AssignRhs::Havoc(sp) if opts.enforce_determinism && !in_ghost => {
                            diags.push((*sp, "nondeterministic assignment forbidden by the --enforce-determinism option".to_owned()));
                        }
                        AssignRhs::BindOrReturn(_) if !has_out_params => {
                            diags.push((
                                *span,
                                "A method containing a :- statement must have an out-parameter"
                                    .to_owned(),
                            ));
                        }
                        _ => {}
                    }
                }
            }
            Stmt::AssignSuchThat { span, .. } if opts.enforce_determinism && !in_ghost => {
                diags.push((
                    *span,
                    "nondeterministic assignment forbidden by the --enforce-determinism option"
                        .to_owned(),
                ));
            }
            _ => {}
        }
    }
    for l in local_assert_labels {
        labels.remove(&l);
    }
}

#[allow(clippy::too_many_lines)]
fn check_ast_expr_assert_labels(
    expr: &Expr,
    labels: &mut HashSet<String>,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) {
    match expr {
        Expr::StmtExpr {
            stmt, expr: inner, ..
        } => {
            let mut added_lbl = None;
            match stmt.as_ref() {
                Stmt::Assert {
                    label: Some(lbl),
                    by_block,
                    span,
                    ..
                } => {
                    if labels.insert(lbl.name.clone()) {
                        added_lbl = Some(lbl.name.clone());
                    } else {
                        diags.push((
                            *span,
                            format!("assert label shadows a dominating label: {}", lbl.name),
                        ));
                    }
                    if let Some(b) = by_block {
                        check_ast_stmts_flow(&b.stmts, 0, labels, true, true, opts, diags);
                    }
                }
                Stmt::Block(b) => {
                    check_ast_stmts_flow(&b.stmts, 0, labels, true, true, opts, diags);
                }
                other => {
                    check_ast_stmts_flow(
                        std::slice::from_ref(other),
                        0,
                        labels,
                        true,
                        true,
                        opts,
                        diags,
                    );
                }
            }
            check_ast_expr_assert_labels(inner, labels, opts, diags);
            if let Some(l) = added_lbl {
                labels.remove(&l);
            }
        }
        Expr::Paren(e, _)
        | Expr::Ghost(e, _)
        | Expr::Cardinality(e, _)
        | Expr::Unary { expr: e, .. }
        | Expr::As { expr: e, .. }
        | Expr::Is { expr: e, .. }
        | Expr::Member { receiver: e, .. }
        | Expr::TupleIndex { receiver: e, .. }
        | Expr::Old { expr: e, .. }
        | Expr::Fresh { expr: e, .. }
        | Expr::Allocated(e, _)
        | Expr::NamedArg { value: e, .. } => {
            check_ast_expr_assert_labels(e, labels, opts, diags);
        }
        Expr::Binary { left, right, .. } => {
            check_ast_expr_assert_labels(left, labels, opts, diags);
            check_ast_expr_assert_labels(right, labels, opts, diags);
        }
        Expr::ChainedRel { first, ops, .. } => {
            check_ast_expr_assert_labels(first, labels, opts, diags);
            for (_, e) in ops {
                check_ast_expr_assert_labels(e, labels, opts, diags);
            }
        }
        Expr::Tuple(es, _)
        | Expr::SeqDisplay(es, _)
        | Expr::SetDisplay { elems: es, .. }
        | Expr::MultisetDisplay { elems: es, .. } => {
            for e in es {
                check_ast_expr_assert_labels(e, labels, opts, diags);
            }
        }
        Expr::SeqComprehension { len, init, .. } => {
            check_ast_expr_assert_labels(len, labels, opts, diags);
            check_ast_expr_assert_labels(init, labels, opts, diags);
        }
        Expr::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                check_ast_expr_assert_labels(k, labels, opts, diags);
                check_ast_expr_assert_labels(v, labels, opts, diags);
            }
        }
        Expr::SetComprehension {
            range,
            term,
            map_val,
            ..
        } => {
            if let Some(r) = range {
                check_ast_expr_assert_labels(r, labels, opts, diags);
            }
            if let Some(t) = term {
                check_ast_expr_assert_labels(t, labels, opts, diags);
            }
            if let Some(v) = map_val {
                check_ast_expr_assert_labels(v, labels, opts, diags);
            }
        }
        Expr::Call { callee, args, .. } | Expr::Apply { callee, args, .. } => {
            check_ast_expr_assert_labels(callee, labels, opts, diags);
            for a in args {
                check_ast_expr_assert_labels(a, labels, opts, diags);
            }
        }
        Expr::Index {
            receiver, indices, ..
        } => {
            check_ast_expr_assert_labels(receiver, labels, opts, diags);
            for idx in indices {
                check_ast_expr_assert_labels(idx, labels, opts, diags);
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            check_ast_expr_assert_labels(cond, labels, opts, diags);
            check_ast_expr_assert_labels(then_branch, labels, opts, diags);
            check_ast_expr_assert_labels(else_branch, labels, opts, diags);
        }
        Expr::Let { rhs, body, .. } => {
            for r in rhs {
                check_ast_expr_assert_labels(r, labels, opts, diags);
            }
            check_ast_expr_assert_labels(body, labels, opts, diags);
        }
        Expr::Match {
            scrutinee, cases, ..
        } => {
            check_ast_expr_assert_labels(scrutinee, labels, opts, diags);
            for c in cases {
                check_ast_expr_assert_labels(&c.body, labels, opts, diags);
            }
        }
        Expr::Quantifier { range, body, .. } => {
            if let Some(r) = range {
                check_ast_expr_assert_labels(r, labels, opts, diags);
            }
            check_ast_expr_assert_labels(body, labels, opts, diags);
        }
        Expr::Lambda { body, .. } => {
            check_ast_expr_assert_labels(body, labels, opts, diags);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_lines)]
fn check_patterns_casts_and_stmts(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) {
    // Datatype shared destructors must have compatible types across constructors.
    for dt in &ctx.program.datatypes {
        if is_inc(pending, dt.span) {
            continue;
        }
        let mut field_tys: HashMap<&str, &Ty> = HashMap::new();
        for c in &dt.ctors {
            for p in &c.params {
                if !p.name.is_empty() && !p.name.starts_with('_') {
                    if let Some(&prev) = field_tys.get(p.name.as_str()) {
                        if prev != &p.ty && !has_proxy_or_error(prev) && !has_proxy_or_error(&p.ty)
                        {
                            diags.push((
                                dt.span,
                                format!(
                                    "shared destructors must have the same type for '{}'",
                                    p.name
                                ),
                            ));
                        }
                    } else {
                        field_tys.insert(p.name.as_str(), &p.ty);
                    }
                }
            }
        }
    }

    // `:test` attribute cannot have inputs; constructor-less classes with fields under --enforce-determinism.
    if opts.enforce_determinism {
        for pc in &pending.classes {
            if is_inc(pending, pc.decl.span) || pc.fields.is_empty() {
                continue;
            }
            let has_ctor = ctx.class_decl(pc.id).is_some_and(|c| {
                c.methods.iter().any(|&mid| {
                    ctx.method(mid)
                        .is_some_and(|m| m.kind == bayleaf_syntax::MethodKind::Constructor)
                })
            });
            if !has_ctor {
                diags.push((
                    pc.decl.span,
                    "since fields are initialized arbitrarily, constructor-less classes are forbidden by the --enforce-determinism option".to_owned(),
                ));
            }
        }
    }

    for pm in &pending.methods {
        if is_inc(pending, pm.decl.span) {
            continue;
        }
        if has_attr(&pm.decl.attrs, "test") && !pm.decl.params.is_empty() {
            diags.push((
                pm.decl.span,
                "Methods with the :test attribute may not have input arguments".to_owned(),
            ));
        }
        if let Some(body) = &pm.decl.body {
            let mut labels = HashSet::new();
            check_ast_stmts_flow(
                &body.stmts,
                0,
                &mut labels,
                !pm.decl.returns.is_empty(),
                pm.decl.is_ghost,
                opts,
                diags,
            );
        }
    }
    for pf in &pending.functions {
        if !is_inc(pending, pf.decl.span) {
            if let Some(body) = &pf.decl.body {
                let mut labels: HashSet<String> = pf
                    .decl
                    .specs
                    .iter()
                    .filter_map(|s| match s {
                        bayleaf_syntax::SpecClause::Requires { label: Some(l), .. } => {
                            Some(l.name.clone())
                        }
                        _ => None,
                    })
                    .collect();
                check_ast_expr_assert_labels(body, &mut labels, opts, diags);
            }
            if let Some(bm) = &pf.decl.by_method {
                let mut labels = HashSet::new();
                check_ast_stmts_flow(&bm.stmts, 0, &mut labels, true, false, opts, diags);
            }
        }
    }

    for f in &ctx.program.functions {
        if !is_inc(pending, f.span) {
            if let Some(b) = &f.body {
                check_hir_expr_misc(ctx, b, diags);
            }
            if let Some(bm) = &f.by_method {
                check_hir_stmts_misc(ctx, bm, diags);
            }
        }
    }
    for m in &ctx.program.methods {
        if !is_inc(pending, m.span)
            && let Some(b) = &m.body
        {
            check_hir_stmts_misc(ctx, b, diags);
        }
    }

    validate_at_attributes(pending, diags);
    validate_newtype_native_types(ctx, pending, diags);
    validate_print_effects(ctx, pending, opts, diags);
    validate_skeleton_and_loop_decreases(ctx, pending, diags);
    validate_refinement_modifications(ctx, diags);
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AttrTarget {
    Function,
    Method,
    TypeDecl,
    ClassOrTrait,
    ValueMember,
}

fn validate_at_attributes(pending: &PendingUnits, diags: &mut Vec<(Span, String)>) {
    for pf in &pending.functions {
        if !is_inc(pending, pf.decl.span) {
            check_at_attrs_on(&pf.decl.attrs, AttrTarget::Function, diags);
        }
    }
    for pm in &pending.methods {
        if !is_inc(pending, pm.decl.span) {
            check_at_attrs_on(&pm.decl.attrs, AttrTarget::Method, diags);
        }
    }
    for pd in &pending.datatypes {
        if !is_inc(pending, pd.decl.span) {
            check_at_attrs_on(&pd.decl.attrs, AttrTarget::TypeDecl, diags);
        }
    }
    for pt in &pending.types {
        if !is_inc(pending, pt.decl.span) {
            check_at_attrs_on(&pt.decl.attrs, AttrTarget::TypeDecl, diags);
        }
    }
    for ps in &pending.subsets {
        if !is_inc(pending, ps.decl.span) {
            check_at_attrs_on(&ps.decl.attrs, AttrTarget::TypeDecl, diags);
        }
    }
    for pn in &pending.newtypes {
        if !is_inc(pending, pn.decl.span) {
            check_at_attrs_on(&pn.decl.attrs, AttrTarget::TypeDecl, diags);
        }
    }
    for po in &pending.opaques {
        if !is_inc(pending, po.decl.span) {
            check_at_attrs_on(&po.decl.attrs, AttrTarget::TypeDecl, diags);
        }
    }
    for pc in &pending.classes {
        if !is_inc(pending, pc.decl.span) {
            check_at_attrs_on(&pc.decl.attrs, AttrTarget::ClassOrTrait, diags);
        }
    }
    for pt in &pending.traits {
        if !is_inc(pending, pt.decl.span) {
            check_at_attrs_on(&pt.decl.attrs, AttrTarget::ClassOrTrait, diags);
        }
    }
    for pc in &pending.consts {
        if !is_inc(pending, pc.decl.span) {
            check_at_attrs_on(&pc.decl.attrs, AttrTarget::ValueMember, diags);
        }
    }
}

fn check_at_attrs_on(
    attrs: &[bayleaf_syntax::Attribute],
    target: AttrTarget,
    diags: &mut Vec<(Span, String)>,
) {
    for attr in attrs {
        if !attr.is_at_attr {
            continue;
        }
        let name = attr.name.as_str();
        let valid_for_target = match name {
            "AutoContracts" | "NativeIntOrReal" | "NativeInt" | "NativeNone" | "NativeUInt8"
            | "NativeInt8" | "NativeUInt16" | "NativeInt16" | "NativeUInt32" | "NativeInt32"
            | "NativeInt53" | "NativeUInt64" | "NativeInt64" | "NativeUInt128" | "NativeInt128" => {
                !matches!(target, AttrTarget::Function)
            }
            "DisableNonlinearArithmetic"
            | "Print"
            | "Test"
            | "TestInline"
            | "TestEntry"
            | "Synthesize"
            | "Concurrent" => matches!(target, AttrTarget::Method),
            "Fuel"
            | "Transparent"
            | "Opaque"
            | "AutoRequires"
            | "AutoRevealDependenciesAll"
            | "AutoRevealDependencies" => {
                matches!(target, AttrTarget::Function)
            }
            "VerifyOnly"
            | "Priority"
            | "ResourceLimit"
            | "TimeLimit"
            | "TimeLimitMultiplier"
            | "Verify"
            | "VcsMaxCost"
            | "VcsMaxKeepGoingSplits"
            | "VcsMaxSplits"
            | "IsolateAssertions"
            | "TailRecursion"
            | "Axiom" => {
                matches!(target, AttrTarget::Function | AttrTarget::Method)
            }
            "AssumeCrossModuleTermination" => matches!(target, AttrTarget::ClassOrTrait),
            "Compile" | "Options" | "Extern" => true,
            other => {
                diags.push((attr.span, format!("unresolved identifier: {other}")));
                continue;
            }
        };
        if !valid_for_target {
            diags.push((
                attr.span,
                format!("@{name} attribute cannot be applied to declaration"),
            ));
        }
        if name == "IsolateAssertions" && !attr.args.is_empty() {
            diags.push((
                attr.span,
                format!(
                    "wrong number of arguments (got {}, but attribute 'IsolateAssertions' expects 0)",
                    attr.args.len()
                ),
            ));
        }
        if name == "Compile" {
            if attr.args.len() > 1 {
                diags.push((
                    attr.span,
                    format!(
                        "wrong number of arguments (got {}, but attribute 'Compile' expects at most 1)",
                        attr.args.len()
                    ),
                ));
            }
            if let Some(a) = attr.args.first()
                && !matches!(a, Expr::BoolLit(..))
            {
                diags.push((
                    attr.span,
                    "Argument to attribute Compile must be a literal boolean".to_owned(),
                ));
            }
        }
        let mut saw_named = false;
        let mut pos_count = 0_usize;
        for arg in &attr.args {
            if let Expr::NamedArg { name: n, .. } = arg {
                saw_named = true;
                if name == "Fuel" && n.name == "low" && pos_count >= 1 {
                    diags.push((
                        n.span,
                        "the parameter named 'low' is already given positionally".to_owned(),
                    ));
                }
            } else if !saw_named {
                pos_count += 1;
            }
        }
    }
}

fn validate_newtype_native_types(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    diags: &mut Vec<(Span, String)>,
) {
    for pn in &pending.newtypes {
        if is_inc(pending, pn.decl.span) {
            continue;
        }
        let Some(nh) = ctx.newtype(pn.id) else {
            continue;
        };
        for attr in &pn.decl.attrs {
            if attr.name != "nativeType" {
                continue;
            }
            if !matches!(
                nh.base.unwrap_newtype_and_subset_base(),
                Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Proxy(_) | Ty::Error
            ) {
                diags.push((
                    attr.span,
                    "Dafny's nativeType attribute only applies to integer-based newtypes"
                        .to_owned(),
                ));
                continue;
            }
            if attr.args.len() == 1 && matches!(attr.args.first(), Some(Expr::BoolLit(false, _))) {
                continue;
            }
            let (lo, hi) = newtype_const_bounds(ctx, nh);
            let fits = |min_b: i128, max_b: i128| -> bool {
                lo.is_some_and(|l| l >= min_b) && hi.is_some_and(|h| h <= max_b)
            };
            if attr.args.is_empty()
                || (attr.args.len() == 1
                    && matches!(attr.args.first(), Some(Expr::BoolLit(true, _))))
            {
                if !(fits(0, i128::from(u8::MAX))
                    || fits(i128::from(i8::MIN), i128::from(i8::MAX))
                    || fits(0, i128::from(u16::MAX))
                    || fits(i128::from(i16::MIN), i128::from(i16::MAX))
                    || fits(0, i128::from(u32::MAX))
                    || fits(i128::from(i32::MIN), i128::from(i32::MAX))
                    || fits(0, i128::from(u64::MAX))
                    || fits(i128::from(i64::MIN), i128::from(i64::MAX)))
                {
                    diags.push((
                        attr.span,
                        "no native type applies, even though one was requested".to_owned(),
                    ));
                }
                continue;
            }
            let mut bad = false;
            for arg in &attr.args {
                let Expr::StringLit(nt_name, _, _) = arg else {
                    diags.push((attr.span, "bad nativeType argument".to_owned()));
                    bad = true;
                    break;
                };
                let ok = match nt_name.as_str() {
                    "byte" | "uint8" => fits(0, i128::from(u8::MAX)),
                    "sbyte" | "int8" => fits(i128::from(i8::MIN), i128::from(i8::MAX)),
                    "ushort" | "uint16" => fits(0, i128::from(u16::MAX)),
                    "short" | "int16" => fits(i128::from(i16::MIN), i128::from(i16::MAX)),
                    "uint" | "uint32" => fits(0, i128::from(u32::MAX)),
                    "int" | "int32" => fits(i128::from(i32::MIN), i128::from(i32::MAX)),
                    "int53" => fits(-(1_i128 << 53), (1_i128 << 53) - 1),
                    "ulong" | "uint64" => fits(0, i128::from(u64::MAX)),
                    "long" | "int64" => fits(i128::from(i64::MIN), i128::from(i64::MAX)),
                    "uint128" | "int128" => lo.is_some() && hi.is_some(),
                    "number" => true,
                    other => {
                        diags.push((attr.span, format!("unknown nativeType '{other}'")));
                        bad = true;
                        break;
                    }
                };
                if !ok {
                    diags.push((
                        attr.span,
                        format!("Dafny's heuristics failed to confirm '{nt_name}' to be a compatible native type"),
                    ));
                    bad = true;
                    break;
                }
            }
            let _ = bad;
        }
    }
}

fn newtype_const_bounds(
    ctx: &ResolverCtx,
    nh: &crate::hir::NewtypeHir,
) -> (Option<i128>, Option<i128>) {
    let mut lo: Option<i128> = None;
    let mut hi: Option<i128> = None;
    if let Ty::Newtype { id: parent_id, .. } = &nh.base
        && let Some(pnh) = ctx.newtype(*parent_id)
    {
        (lo, hi) = newtype_const_bounds(ctx, pnh);
    } else if matches!(nh.base.unwrap_subset_base(), Ty::Nat) {
        lo = Some(0);
    }
    if let (Some(b), Some(c)) = (&nh.binder, &nh.constraint) {
        collect_var_bounds(b.id, c, &mut lo, &mut hi);
    }
    (lo, hi)
}

#[allow(clippy::too_many_lines)]
fn collect_var_bounds(
    vid: crate::LocalId,
    expr: &TypedExpr,
    lo: &mut Option<i128>,
    hi: &mut Option<i128>,
) {
    use bayleaf_syntax::BinOp;
    fn eval_const_i128(e: &TypedExpr) -> Option<i128> {
        let parse_int_lit = |s: &str| -> Option<i128> {
            let clean = s.replace('_', "");
            clean
                .strip_prefix("0x")
                .or_else(|| clean.strip_prefix("0X"))
                .map_or_else(
                    || clean.parse::<i128>().ok(),
                    |hex| i128::from_str_radix(hex, 16).ok(),
                )
        };
        match &e.kind {
            TypedExprKind::IntLit(s) => parse_int_lit(s),
            TypedExprKind::Unary {
                op: UnOp::Neg,
                expr: inner,
            } => {
                let v = eval_const_i128(inner)?;
                if let Ty::BitVec(w) = e.ty.unwrap_newtype_and_subset_base()
                    && *w > 0
                    && *w < 128
                {
                    let modulus = 1_i128 << *w;
                    Some((-v).rem_euclid(modulus))
                } else {
                    Some(-v)
                }
            }
            TypedExprKind::Cast { expr: inner, to } => {
                let v = eval_const_i128(inner)?;
                if let Ty::BitVec(w) = to.unwrap_newtype_and_subset_base()
                    && *w > 0
                    && *w < 128
                {
                    let modulus = 1_i128 << *w;
                    Some(v.rem_euclid(modulus))
                } else {
                    Some(v)
                }
            }
            _ => None,
        }
    }
    let as_lit = eval_const_i128;
    let is_var = |e: &TypedExpr| matches!(&e.kind, TypedExprKind::Local(id, _) if *id == vid);
    let update_lo = |lo: &mut Option<i128>, v: i128| {
        *lo = Some(lo.map_or(v, |c| c.max(v)));
    };
    let update_hi = |hi: &mut Option<i128>, v: i128| {
        *hi = Some(hi.map_or(v, |c| c.min(v)));
    };
    let apply_rel =
        |op: BinOp, l: &TypedExpr, r: &TypedExpr, lo: &mut Option<i128>, hi: &mut Option<i128>| {
            if is_var(l)
                && let Some(v) = as_lit(r)
            {
                match op {
                    BinOp::Eq => {
                        update_lo(lo, v);
                        update_hi(hi, v);
                    }
                    BinOp::Ge => update_lo(lo, v),
                    BinOp::Gt => update_lo(lo, v + 1),
                    BinOp::Le => update_hi(hi, v),
                    BinOp::Lt => update_hi(hi, v - 1),
                    _ => {}
                }
            } else if is_var(r)
                && let Some(v) = as_lit(l)
            {
                match op {
                    BinOp::Eq => {
                        update_lo(lo, v);
                        update_hi(hi, v);
                    }
                    BinOp::Le => update_lo(lo, v),
                    BinOp::Lt => update_lo(lo, v + 1),
                    BinOp::Ge => update_hi(hi, v),
                    BinOp::Gt => update_hi(hi, v - 1),
                    _ => {}
                }
            }
        };
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            collect_var_bounds(vid, left, lo, hi);
            collect_var_bounds(vid, right, lo, hi);
        }
        TypedExprKind::Binary { op, left, right } => apply_rel(*op, left, right, lo, hi),
        TypedExprKind::ChainedRel { first, ops } => {
            let mut prev = first.as_ref();
            for (op, rhs) in ops {
                apply_rel(*op, prev, rhs, lo, hi);
                prev = rhs;
            }
        }
        _ => {}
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

#[allow(clippy::literal_string_with_formatting_args)]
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
                init: Some(crate::hir::TypedVarInit::Assign(rhs)),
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
                        std::slice::from_ref(eb.as_ref()),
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
                    std::slice::from_ref(stmt.as_ref()),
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

fn validate_skeleton_and_loop_decreases(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    diags: &mut Vec<(Span, String)>,
) {
    for pm in &pending.methods {
        if !is_inc(pending, pm.decl.span)
            && !pm.decl.is_refining
            && let Some(body) = &pm.decl.body
        {
            check_unmerged_skeletons(&body.stmts, diags);
        }
    }
    for m in &ctx.program.methods {
        if is_inc(pending, m.span) {
            continue;
        }
        let method_has_star = m
            .decreases
            .iter()
            .any(|d| matches!(d, TypedDecreases::Star(_)));
        if !method_has_star && let Some(body) = &m.body {
            check_loop_decreases_star(body, diags);
        }
    }
}

fn check_unmerged_skeletons(stmts: &[Stmt], diags: &mut Vec<(Span, String)>) {
    for s in stmts {
        match s {
            Stmt::Skeleton(sp) => {
                diags.push((
                    *sp,
                    "skeleton statements are allowed only in refining methods".to_owned(),
                ));
            }
            Stmt::Block(b)
            | Stmt::While { body: Some(b), .. }
            | Stmt::For { body: Some(b), .. } => {
                check_unmerged_skeletons(&b.stmts, diags);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                check_unmerged_skeletons(&then_branch.stmts, diags);
                if let Some(eb) = else_branch {
                    check_unmerged_skeletons(std::slice::from_ref(eb.as_ref()), diags);
                }
            }
            _ => {}
        }
    }
}

fn check_loop_decreases_star(stmts: &[TypedStmt], diags: &mut Vec<(Span, String)>) {
    for s in stmts {
        match &s.kind {
            TypedStmtKind::While {
                decreases, body, ..
            }
            | TypedStmtKind::For {
                decreases, body, ..
            } => {
                for d in decreases {
                    if let TypedDecreases::Star(sp) = d {
                        diags.push((
                            *sp,
                            "a possibly infinite loop is allowed only if the enclosing method is declared (with 'decreases *') to be possibly non-terminating".to_owned(),
                        ));
                    }
                }
                if let Some(b) = body {
                    check_loop_decreases_star(b, diags);
                }
            }
            TypedStmtKind::Block(b) | TypedStmtKind::Opaque { body: b, .. } => {
                check_loop_decreases_star(b, diags);
            }
            TypedStmtKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                check_loop_decreases_star(then_branch, diags);
                if let Some(eb) = else_branch {
                    check_loop_decreases_star(std::slice::from_ref(eb.as_ref()), diags);
                }
            }
            TypedStmtKind::Label { stmt, .. } => {
                check_loop_decreases_star(std::slice::from_ref(stmt.as_ref()), diags);
            }
            _ => {}
        }
    }
}

fn validate_refinement_modifications(ctx: &ResolverCtx, diags: &mut Vec<(Span, String)>) {
    if ctx.refined_method_info.is_empty() {
        return;
    }
    for m in &ctx.program.methods {
        let Some(info) = ctx.refined_method_info.get(&m.id) else {
            continue;
        };
        let Some(body) = &m.body else {
            continue;
        };
        check_refinement_stmts(ctx, info, body, diags);
    }
}

fn span_within(inner: Span, outer: Span) -> bool {
    inner.file == outer.file && inner.start >= outer.start && inner.end <= outer.end
}

fn check_refinement_lhs(
    info: &crate::scope::RefinedMethodInfo,
    lhs: &[TypedAssignLhs],
    diags: &mut Vec<(Span, String)>,
) {
    for l in lhs {
        match l {
            TypedAssignLhs::Local(_, name, _, sp) => {
                if info.parent_vars.contains(name) {
                    diags.push((
                        *sp,
                        format!(
                            "refinement method cannot assign to variable defined in parent module ('{name}')"
                        ),
                    ));
                }
            }
            TypedAssignLhs::Field {
                receiver,
                field,
                span,
                ..
            } => {
                if matches!(receiver.kind, TypedExprKind::This)
                    && info.parent_fields.contains(field)
                {
                    diags.push((
                        *span,
                        format!(
                            "refinement method cannot assign to a field defined in parent module ('{field}')"
                        ),
                    ));
                }
            }
            TypedAssignLhs::Index { span, .. } => {
                diags.push((
                    *span,
                    "new assignments in a refinement method can only assign to state that the module defines (which never includes array elements)".to_owned(),
                ));
            }
        }
    }
}

fn check_refinement_rhs_side_effects(
    ctx: &ResolverCtx,
    rhs: &[TypedAssignRhs],
    diags: &mut Vec<(Span, String)>,
) {
    for r in rhs {
        if let TypedAssignRhs::Expr(e) = r
            && let TypedExprKind::NewObject {
                ctor_id: Some(cid), ..
            } = &e.kind
            && let Some(ctor) = ctx.method(*cid)
            && ctor
                .modifies
                .iter()
                .any(|me| !matches!(me.kind, TypedExprKind::This))
        {
            diags.push((
                e.span,
                "assignment RHS in refinement method is not allowed to affect previously defined state"
                    .to_owned(),
            ));
        }
    }
}

fn check_refinement_stmts(
    ctx: &ResolverCtx,
    info: &crate::scope::RefinedMethodInfo,
    stmts: &[TypedStmt],
    diags: &mut Vec<(Span, String)>,
) {
    for stmt in stmts {
        let in_child = span_within(stmt.span, info.child_own_body_span);
        match &stmt.kind {
            TypedStmtKind::While { body: Some(b), .. }
            | TypedStmtKind::For { body: Some(b), .. }
            | TypedStmtKind::Block(b)
            | TypedStmtKind::Opaque { body: b, .. } => {
                check_refinement_stmts(ctx, info, b, diags);
            }
            TypedStmtKind::Assign { lhs, rhs } if in_child => {
                check_refinement_lhs(info, lhs, diags);
                check_refinement_rhs_side_effects(ctx, rhs, diags);
            }
            TypedStmtKind::VarDecl {
                init: Some(TypedVarInit::Assign(rhs)),
                ..
            } if in_child => {
                check_refinement_rhs_side_effects(ctx, rhs, diags);
            }
            TypedStmtKind::MethodCall { outs, .. } if in_child => {
                check_refinement_lhs(info, outs, diags);
            }
            TypedStmtKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                check_refinement_stmts(ctx, info, then_branch, diags);
                if let Some(eb) = else_branch {
                    check_refinement_stmts(ctx, info, std::slice::from_ref(eb.as_ref()), diags);
                }
            }
            TypedStmtKind::IfCase { cases } => {
                for (_, b, _) in cases {
                    check_refinement_stmts(ctx, info, b, diags);
                }
            }
            TypedStmtKind::Match { cases, .. } => {
                for c in cases {
                    check_refinement_stmts(ctx, info, &c.body, diags);
                }
            }
            TypedStmtKind::Label { stmt: inner, .. } => {
                check_refinement_stmts(ctx, info, std::slice::from_ref(inner.as_ref()), diags);
            }
            _ => {}
        }
    }
}
