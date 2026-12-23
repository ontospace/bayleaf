use std::collections::HashSet;

use bayleaf_core::{DafnyOptions, Span};
use bayleaf_syntax::{ArrowKind, BinOp, Expr, UnOp};

use crate::model::hir::{
    NewtypeHir, TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind,
};
use crate::model::scope::ResolverCtx;
use crate::model::types::{DefId, LocalId, Ty};
use crate::model::unify::TypeUnifier;
use crate::passes::decl_resolve::PendingUnits;

use super::meta::{ValidationMeta, WitnessKind, is_inc};
use super::visitor::{HirVisitor, walk_expr, walk_pattern, walk_stmt};

/// Pre-finalization check flagging remaining unsolved non-numeric type proxies.
#[allow(clippy::too_many_lines)]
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

    for f in &ctx.program.functions {
        if f.is_included || is_inc(pending, f.span) {
            continue;
        }
        let mut param_proxies = HashSet::new();
        for p in &f.params {
            collect_ty_proxies(&ctx.unifier, &p.ty, &mut param_proxies);
        }
        collect_ty_proxies(&ctx.unifier, &f.return_ty, &mut param_proxies);
        let mut checker = PreFinalizeChecker {
            unifier: &ctx.unifier,
            param_proxies: &param_proxies,
            diags: &mut diags,
        };
        for cl in f.requires.iter().chain(&f.ensures) {
            checker.visit_expr(&cl.expr);
        }
        for r in &f.reads {
            checker.visit_expr(r);
        }
        if let Some(b) = &f.body {
            checker.visit_expr(b);
        }
        if let Some(bm) = &f.by_method {
            for s in bm {
                checker.visit_stmt(s);
            }
        }
    }

    for m in &ctx.program.methods {
        if m.is_included || is_inc(pending, m.span) {
            continue;
        }
        let mut param_proxies = HashSet::new();
        for p in &m.params {
            collect_ty_proxies(&ctx.unifier, &p.ty, &mut param_proxies);
        }
        for r in &m.returns {
            collect_ty_proxies(&ctx.unifier, &r.ty, &mut param_proxies);
        }
        let mut checker = PreFinalizeChecker {
            unifier: &ctx.unifier,
            param_proxies: &param_proxies,
            diags: &mut diags,
        };
        for cl in m.requires.iter().chain(&m.ensures) {
            checker.visit_expr(&cl.expr);
        }
        if let Some(b) = &m.body {
            for s in b {
                checker.visit_stmt(s);
            }
        }
    }

    let empty = HashSet::new();
    for c in &ctx.program.consts {
        if c.is_included || is_inc(pending, c.span) {
            continue;
        }
        if let Some(init) = &c.init {
            let mut checker = PreFinalizeChecker {
                unifier: &ctx.unifier,
                param_proxies: &empty,
                diags: &mut diags,
            };
            checker.visit_expr(init);
        }
    }

    for (sp, msg) in diags {
        ctx.error(sp, msg);
    }
}

struct PreFinalizeChecker<'a> {
    unifier: &'a TypeUnifier,
    param_proxies: &'a HashSet<u32>,
    diags: &'a mut Vec<(Span, String)>,
}

impl HirVisitor for PreFinalizeChecker<'_> {
    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        match &stmt.kind {
            TypedStmtKind::VarDecl { vars, .. } => {
                for v in vars {
                    if vars.len() == 1 && v.name == "_" {
                        check_pre_finalize_ty(
                            self.unifier,
                            &v.ty,
                            v.span,
                            self.param_proxies,
                            self.diags,
                        );
                    } else {
                        check_pre_finalize_subset_args(
                            self.unifier,
                            &v.ty,
                            v.span,
                            self.param_proxies,
                            self.diags,
                        );
                    }
                }
            }
            TypedStmtKind::For { var, .. } => {
                check_pre_finalize_ty(
                    self.unifier,
                    &var.ty,
                    var.span,
                    self.param_proxies,
                    self.diags,
                );
            }
            TypedStmtKind::Forall { binders, .. } => {
                for b in binders {
                    check_pre_finalize_ty(
                        self.unifier,
                        &b.ty,
                        b.span,
                        self.param_proxies,
                        self.diags,
                    );
                }
            }
            _ => {}
        }
        walk_stmt(self, stmt);
    }

    fn visit_pattern(&mut self, pat: &TypedPattern) {
        match pat {
            TypedPattern::Var(v) => check_pre_finalize_subset_args(
                self.unifier,
                &v.ty,
                v.span,
                self.param_proxies,
                self.diags,
            ),
            TypedPattern::Wildcard(ty, span) => check_pre_finalize_subset_args(
                self.unifier,
                ty,
                *span,
                self.param_proxies,
                self.diags,
            ),
            _ => {}
        }
        walk_pattern(self, pat);
    }

    fn visit_expr(&mut self, expr: &TypedExpr) {
        match &expr.kind {
            TypedExprKind::Lambda { params, .. } => {
                for p in params {
                    check_pre_finalize_ty(
                        self.unifier,
                        &p.ty,
                        p.span,
                        self.param_proxies,
                        self.diags,
                    );
                }
            }
            TypedExprKind::Quantifier { binders, .. } => {
                for b in binders {
                    let resolved = self.unifier.resolve(&b.ty);
                    if matches!(
                        resolved.unwrap_subset_base(),
                        Ty::Map(_, _) | Ty::IMap(_, _)
                    ) && has_non_numeric_proxy_excluding(
                        self.unifier,
                        &resolved,
                        self.param_proxies,
                    ) && !has_error_ty(&resolved)
                    {
                        self.diags.push((
                            b.span,
                            format!(
                                "the type ('{resolved}') of this variable or expression is underspecified"
                            ),
                        ));
                    }
                }
            }
            TypedExprKind::SetComprehension { binders, .. } => {
                for b in binders {
                    check_pre_finalize_ty(
                        self.unifier,
                        &b.ty,
                        b.span,
                        self.param_proxies,
                        self.diags,
                    );
                }
            }
            TypedExprKind::ConstRef(..) => {
                if matches!(
                    self.unifier.resolve(&expr.ty),
                    Ty::Proxy(id) if !self.unifier.is_numeric_proxy(id) && !self.param_proxies.contains(&id)
                ) {
                    self.diags.push((
                        expr.span,
                        "the type of this variable or expression is underspecified".to_owned(),
                    ));
                }
            }
            TypedExprKind::Binary { op, left, right }
                if matches!(op, BinOp::Eq | BinOp::Neq)
                    && is_pure_empty_collection_expr(left)
                    && is_pure_empty_collection_expr(right) =>
            {
                check_pre_finalize_ty(
                    self.unifier,
                    &left.ty,
                    left.span,
                    self.param_proxies,
                    self.diags,
                );
            }
            _ => {}
        }
        walk_expr(self, expr);
    }
}

fn has_non_numeric_proxy(unifier: &TypeUnifier, ty: &Ty) -> bool {
    let r = unifier.resolve(ty);
    match r {
        Ty::Proxy(id) => !unifier.is_numeric_proxy(id),
        Ty::Seq(t)
        | Ty::Set(t)
        | Ty::ISet(t)
        | Ty::MultiSet(t)
        | Ty::Newtype { base: t, .. }
        | Ty::Ghost(t)
        | Ty::Array { elem: t, .. } => has_non_numeric_proxy(unifier, &t),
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

fn collect_ty_proxies(unifier: &TypeUnifier, ty: &Ty, out: &mut HashSet<u32>) {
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
    unifier: &TypeUnifier,
    ty: &Ty,
    excluded: &HashSet<u32>,
) -> bool {
    match unifier.resolve(ty) {
        Ty::Proxy(id) => !unifier.is_numeric_proxy(id) && !excluded.contains(&id),
        Ty::Seq(t)
        | Ty::Set(t)
        | Ty::ISet(t)
        | Ty::MultiSet(t)
        | Ty::Newtype { base: t, .. }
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

fn check_pre_finalize_ty(
    unifier: &TypeUnifier,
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

fn has_subset_arg_proxy(unifier: &TypeUnifier, ty: &Ty, param_proxies: &HashSet<u32>) -> bool {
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
    unifier: &TypeUnifier,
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

pub(super) fn validate_types(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    diags: &mut Vec<(Span, String)>,
) {
    check_datatype_positivity(ctx, pending, diags);
    check_datatype_shared_destructors(ctx, pending, diags);
    validate_newtype_native_types(ctx, pending, diags);
}

fn check_datatype_positivity(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    diags: &mut Vec<(Span, String)>,
) {
    for dt in &ctx.program.datatypes {
        if is_inc(pending, dt.span) {
            continue;
        }
        for ctor in &dt.ctors {
            for p in &ctor.params {
                if ty_has_non_strict_self_ref(&p.ty, dt.id, false) {
                    diags.push((
                        p.span,
                        format!(
                            "using the type being defined ('{}') here violates strict positivity",
                            dt.name
                        ),
                    ));
                }
            }
        }
    }
}

fn ty_has_non_strict_self_ref(ty: &Ty, self_id: DefId, non_strict: bool) -> bool {
    match ty {
        Ty::Datatype { id, args, .. } => {
            if *id == self_id && non_strict {
                return true;
            }
            args.iter()
                .any(|a| ty_has_non_strict_self_ref(a, self_id, non_strict))
        }
        Ty::ISet(inner) => ty_has_non_strict_self_ref(inner, self_id, true),
        Ty::IMap(k, v) => {
            ty_has_non_strict_self_ref(k, self_id, true)
                || ty_has_non_strict_self_ref(v, self_id, non_strict)
        }
        Ty::Arrow { params, ret, .. } => {
            params
                .iter()
                .any(|p| ty_has_non_strict_self_ref(p, self_id, true))
                || ty_has_non_strict_self_ref(ret, self_id, non_strict)
        }
        Ty::Seq(t) | Ty::Set(t) | Ty::MultiSet(t) => {
            ty_has_non_strict_self_ref(t, self_id, non_strict)
        }
        Ty::Map(k, v) => {
            ty_has_non_strict_self_ref(k, self_id, non_strict)
                || ty_has_non_strict_self_ref(v, self_id, non_strict)
        }
        Ty::Tuple(elems) => elems
            .iter()
            .any(|e| ty_has_non_strict_self_ref(e, self_id, non_strict)),
        Ty::Subset { base, args, .. } => {
            ty_has_non_strict_self_ref(base, self_id, non_strict)
                || args
                    .iter()
                    .any(|a| ty_has_non_strict_self_ref(a, self_id, non_strict))
        }
        Ty::Opaque { args, .. } | Ty::Class { args, .. } | Ty::Trait { args, .. } => args
            .iter()
            .any(|a| ty_has_non_strict_self_ref(a, self_id, non_strict)),
        _ => false,
    }
}

fn check_datatype_shared_destructors(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    diags: &mut Vec<(Span, String)>,
) {
    for dt in &ctx.program.datatypes {
        if is_inc(pending, dt.span) {
            continue;
        }
        let mut field_tys: std::collections::HashMap<&str, &Ty> = std::collections::HashMap::new();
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
}

#[must_use]
pub(super) fn has_proxy_or_error(ty: &Ty) -> bool {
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
            let mut visited = HashSet::new();
            let (lo, hi) = newtype_const_bounds(ctx, nh, &mut visited);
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
            for arg in &attr.args {
                let Expr::StringLit(nt_name, _, _) = arg else {
                    diags.push((attr.span, "bad nativeType argument".to_owned()));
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
                    "uint128" => lo.is_some_and(|l| l >= 0) && hi.is_some(),
                    "int128" => lo.is_some() && hi.is_some(),
                    "number" => true,
                    other => {
                        diags.push((attr.span, format!("unknown nativeType '{other}'")));
                        break;
                    }
                };
                if !ok {
                    diags.push((
                        attr.span,
                        format!(
                            "Dafny's heuristics failed to confirm '{nt_name}' to be a compatible native type"
                        ),
                    ));
                    break;
                }
            }
        }
    }
}

fn newtype_const_bounds(
    ctx: &ResolverCtx,
    nh: &NewtypeHir,
    visited: &mut HashSet<DefId>,
) -> (Option<i128>, Option<i128>) {
    if !visited.insert(nh.id) {
        return (None, None);
    }
    let mut lo: Option<i128> = None;
    let mut hi: Option<i128> = None;
    if let Ty::Newtype { id: parent_id, .. } = &nh.base
        && let Some(pnh) = ctx.newtype(*parent_id)
    {
        (lo, hi) = newtype_const_bounds(ctx, pnh, visited);
    } else if matches!(nh.base.unwrap_subset_base(), Ty::Nat) {
        lo = Some(0);
    }
    visited.remove(&nh.id);
    if let (Some(b), Some(c)) = (&nh.binder, &nh.constraint) {
        collect_var_bounds(b.id, c, &mut lo, &mut hi);
    }
    (lo, hi)
}

#[allow(clippy::too_many_lines)]
fn collect_var_bounds(
    vid: LocalId,
    expr: &TypedExpr,
    lo: &mut Option<i128>,
    hi: &mut Option<i128>,
) {
    fn parse_u128_lit(s: &str) -> Option<u128> {
        let clean = s.replace('_', "");
        clean
            .strip_prefix("0x")
            .or_else(|| clean.strip_prefix("0X"))
            .map_or_else(
                || clean.parse::<u128>().ok(),
                |hex| u128::from_str_radix(hex, 16).ok(),
            )
    }

    fn eval_const_i128(e: &TypedExpr) -> Option<i128> {
        match &e.kind {
            TypedExprKind::IntLit(s) => parse_u128_lit(s).and_then(|u| i128::try_from(u).ok()),
            TypedExprKind::Unary {
                op: UnOp::Neg,
                expr: inner,
            } => {
                if !matches!(e.ty.unwrap_newtype_and_subset_base(), Ty::BitVec(_))
                    && let TypedExprKind::IntLit(s) = &inner.kind
                    && parse_u128_lit(s) == Some(1_u128 << 127)
                {
                    return Some(i128::MIN);
                }
                let v = eval_const_i128(inner)?;
                if let Ty::BitVec(w) = e.ty.unwrap_newtype_and_subset_base()
                    && *w > 0
                    && *w < 128
                {
                    let modulus = 1_i128 << *w;
                    Some((-v.rem_euclid(modulus)).rem_euclid(modulus))
                } else {
                    v.checked_neg()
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
                && let Some(v) = eval_const_i128(r)
            {
                match op {
                    BinOp::Eq => {
                        update_lo(lo, v);
                        update_hi(hi, v);
                    }
                    BinOp::Ge => update_lo(lo, v),
                    BinOp::Gt => {
                        if let Some(v1) = v.checked_add(1) {
                            update_lo(lo, v1);
                        }
                    }
                    BinOp::Le => update_hi(hi, v),
                    BinOp::Lt => {
                        if let Some(v1) = v.checked_sub(1) {
                            update_hi(hi, v1);
                        }
                    }
                    _ => {}
                }
            } else if is_var(r)
                && let Some(v) = eval_const_i128(l)
            {
                match op {
                    BinOp::Eq => {
                        update_lo(lo, v);
                        update_hi(hi, v);
                    }
                    BinOp::Le => update_lo(lo, v),
                    BinOp::Lt => {
                        if let Some(v1) = v.checked_add(1) {
                            update_lo(lo, v1);
                        }
                    }
                    BinOp::Ge => update_hi(hi, v),
                    BinOp::Gt => {
                        if let Some(v1) = v.checked_sub(1) {
                            update_hi(hi, v1);
                        }
                    }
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

pub(super) fn ty_mentions_def_id(ty: &Ty, target: DefId) -> bool {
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

fn supports_equality_rec(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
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
                || meta.has_tp_char(*id, |c| c.eq)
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

pub(super) fn supports_equality(ctx: &ResolverCtx, meta: &ValidationMeta, ty: &Ty) -> bool {
    let mut visited = HashSet::new();
    supports_equality_rec(ctx, meta, ty, false, false, &mut visited)
}

pub(super) fn supports_equality_tp_arg(ctx: &ResolverCtx, meta: &ValidationMeta, ty: &Ty) -> bool {
    let mut visited = HashSet::new();
    supports_equality_rec(ctx, meta, ty, false, true, &mut visited)
}

pub(super) fn supports_equality_concrete(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ty: &Ty,
) -> bool {
    let mut visited = HashSet::new();
    supports_equality_rec(ctx, meta, ty, true, false, &mut visited)
}

pub(super) fn supports_auto_init(ctx: &ResolverCtx, meta: &ValidationMeta, ty: &Ty) -> bool {
    let mut visited = HashSet::new();
    supports_auto_init_rec(ctx, meta, None, ty, &mut visited)
}

pub(super) fn supports_auto_init_in_mod(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    viewer_mod: Option<usize>,
    ty: &Ty,
) -> bool {
    let mut visited = HashSet::new();
    supports_auto_init_rec(ctx, meta, viewer_mod, ty, &mut visited)
}

fn supports_auto_init_rec(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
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
            match meta.subset_witness.get(id).copied().unwrap_or_default() {
                WitnessKind::Star | WitnessKind::Ghost => false,
                WitnessKind::Compiled => true,
                WitnessKind::Default => {
                    supports_auto_init_rec(ctx, meta, viewer_mod, base, visited)
                }
            }
        }
        Ty::Newtype { id, base, .. } => {
            match meta.newtype_witness.get(id).copied().unwrap_or_default() {
                WitnessKind::Star | WitnessKind::Ghost => false,
                WitnessKind::Compiled => true,
                WitnessKind::Default => {
                    supports_auto_init_rec(ctx, meta, viewer_mod, base, visited)
                }
            }
        }
        Ty::Opaque { id, .. } => meta.opaque_chars.get(id).is_some_and(|c| c.auto_init),
        Ty::TypeParam { id, .. } => meta.has_tp_char(*id, |c| c.auto_init),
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
            *kind != ArrowKind::Pure || supports_auto_init_rec(ctx, meta, viewer_mod, ret, visited)
        }
        Ty::Ghost(t) => supports_auto_init_rec(ctx, meta, viewer_mod, t, visited),
    }
}

pub(super) fn supports_nonempty(ctx: &ResolverCtx, meta: &ValidationMeta, ty: &Ty) -> bool {
    let mut visited = HashSet::new();
    supports_nonempty_rec(ctx, meta, ty, &mut visited)
}

fn supports_nonempty_rec(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ty: &Ty,
    visited: &mut HashSet<String>,
) -> bool {
    match ty {
        Ty::Opaque { id, .. } => meta
            .opaque_chars
            .get(id)
            .is_some_and(|c| c.nonempty || c.auto_init),
        Ty::TypeParam { id, .. } => meta.has_tp_char(*id, |c| c.nonempty || c.auto_init),
        Ty::Subset { id, base, .. } => {
            match meta.subset_witness.get(id).copied().unwrap_or_default() {
                WitnessKind::Star => false,
                WitnessKind::Compiled | WitnessKind::Ghost => true,
                WitnessKind::Default => supports_nonempty_rec(ctx, meta, base, visited),
            }
        }
        Ty::Newtype { id, base, .. } => {
            match meta.newtype_witness.get(id).copied().unwrap_or_default() {
                WitnessKind::Star => false,
                WitnessKind::Compiled | WitnessKind::Ghost => true,
                WitnessKind::Default => supports_nonempty_rec(ctx, meta, base, visited),
            }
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

pub(super) fn contains_no_references(ctx: &ResolverCtx, meta: &ValidationMeta, ty: &Ty) -> bool {
    let mut visited = HashSet::new();
    contains_no_refs_rec(ctx, meta, ty, &mut visited)
}

fn contains_no_refs_rec(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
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
        Ty::TypeParam { id, .. } => meta.has_tp_char(*id, |c| c.no_ref),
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
            *kind == ArrowKind::Pure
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

pub(super) fn is_finite_ty(ctx: &ResolverCtx, ty: &Ty) -> bool {
    let mut visited = HashSet::new();
    is_finite_ty_rec(ctx, ty, &mut visited)
}

fn is_finite_ty_rec(ctx: &ResolverCtx, ty: &Ty, visited: &mut HashSet<DefId>) -> bool {
    match ty.unwrap_subset_base() {
        Ty::Bool | Ty::Char | Ty::BitVec(_) => true,
        Ty::Newtype { base, .. } if matches!(base.as_ref(), Ty::BitVec(_)) => true,
        Ty::Datatype { id, args, .. } => {
            let Some(dt) = ctx.datatype(*id) else {
                return false;
            };
            if dt.is_codatatype || !visited.insert(*id) {
                return false;
            }
            let mapping: Vec<(u32, Ty)> = dt
                .type_params
                .iter()
                .map(|tp| tp.id)
                .zip(args.iter().cloned())
                .collect();
            let ok = dt.ctors.iter().all(|c| {
                c.params.iter().all(|p| {
                    let pt = p.ty.substitute_params(&mapping);
                    !ty_mentions_def_id(&pt, *id) && is_finite_ty_rec(ctx, &pt, visited)
                })
            });
            visited.remove(id);
            ok
        }
        _ => false,
    }
}

pub(super) fn ty_satisfies_trait(
    meta: &ValidationMeta,
    ty: &Ty,
    bound_trait: DefId,
    bound_nullable: bool,
) -> bool {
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

fn trait_extends_rec(meta: &ValidationMeta, start: DefId, target: DefId) -> bool {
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

pub(super) fn check_ty_args_constraints(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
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
pub(super) fn check_def_type_args(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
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
                    format!(
                        "type parameter passed to '{def_name}' must meet type bound '{bname}' (got '{arg}')"
                    ),
                ));
            }
        }
    }
}

pub(super) fn is_static_subset_of(got: &Ty, target: &Ty) -> bool {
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

pub(super) fn is_cast_or_is_compatible(ctx: &ResolverCtx, src: &Ty, dst: &Ty) -> bool {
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
            Ty::Int | Ty::Nat | Ty::Real | Ty::Char | Ty::Ordinal | Ty::BitVec(_),
            Ty::Int | Ty::Nat | Ty::Real | Ty::Char | Ty::Ordinal | Ty::BitVec(_),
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
