use std::collections::{HashMap, HashSet};

use bayleaf_core::{DafnyOptions, Span};
use bayleaf_syntax::{BinOp, Expr, UnOp};

use crate::model::datatypes::{
    DatatypeRules, DefaultValue, DefaultValues, EqualitySupport, has_default,
};
use crate::model::hir::{
    DatatypeHir, NewtypeHir, TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind,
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
            if has_non_numeric_proxy_excluding(&ctx.unifier, &base, &HashSet::new())
                && !has_error_ty(&base)
            {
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

impl PreFinalizeChecker<'_> {
    fn check_ty(&mut self, ty: &Ty, span: Span) {
        let resolved = self.unifier.resolve(ty);
        if has_non_numeric_proxy_excluding(self.unifier, &resolved, self.param_proxies)
            && !has_error_ty(&resolved)
        {
            self.diags.push((
                span,
                format!("the type ('{resolved}') of this variable or expression is underspecified"),
            ));
        }
    }

    fn check_subset_args(&mut self, ty: &Ty, span: Span) {
        let resolved = self.unifier.resolve(ty);
        if has_subset_arg_proxy(self.unifier, &resolved, self.param_proxies)
            && !has_error_ty(&resolved)
        {
            self.diags.push((
                span,
                format!("the type ('{resolved}') of this variable is underspecified"),
            ));
        }
    }
}

impl HirVisitor for PreFinalizeChecker<'_> {
    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        match &stmt.kind {
            TypedStmtKind::VarDecl { vars, .. } => {
                for v in vars {
                    if vars.len() == 1 && v.name == "_" {
                        self.check_ty(&v.ty, v.span);
                    } else {
                        self.check_subset_args(&v.ty, v.span);
                    }
                }
            }
            TypedStmtKind::For { var, .. } => {
                self.check_ty(&var.ty, var.span);
            }
            TypedStmtKind::Forall { binders, .. } => {
                for b in binders {
                    self.check_ty(&b.ty, b.span);
                }
            }
            _ => {}
        }
        walk_stmt(self, stmt);
    }

    fn visit_pattern(&mut self, pat: &TypedPattern) {
        match pat {
            TypedPattern::Var(v) => self.check_subset_args(&v.ty, v.span),
            TypedPattern::Wildcard(ty, span) => self.check_subset_args(ty, *span),
            _ => {}
        }
        walk_pattern(self, pat);
    }

    fn visit_expr(&mut self, expr: &TypedExpr) {
        match &expr.kind {
            TypedExprKind::Lambda { params, .. } => {
                for p in params {
                    self.check_ty(&p.ty, p.span);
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
                    self.check_ty(&b.ty, b.span);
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
                self.check_ty(&left.ty, left.span);
            }
            _ => {}
        }
        walk_expr(self, expr);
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

fn type_param_mapping(dt: &DatatypeHir, args: &[Ty]) -> Vec<(u32, Ty)> {
    dt.type_params
        .iter()
        .map(|tp| tp.id)
        .zip(args.iter().cloned())
        .collect()
}

fn supports_equality_with(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ty: &Ty,
    allow_unbounded_tp: bool,
    allow_iset_imap: bool,
) -> bool {
    let supports = |t| supports_equality_with(ctx, meta, t, allow_unbounded_tp, allow_iset_imap);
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
        Ty::Seq(t) | Ty::Set(t) | Ty::MultiSet(t) => supports(t),
        Ty::Map(k, v) => supports(k) && supports(v),
        Ty::Tuple(es) => es.iter().all(supports),
        Ty::Newtype { base, .. } | Ty::Subset { base, .. } => supports(base),
        Ty::Opaque { id, .. } => meta.opaque_chars.get(id).is_some_and(|c| c.eq),
        Ty::TypeParam { id, name } => {
            allow_unbounded_tp
                || !meta.explicit_tp_ids.contains(id)
                || name.starts_with("_T")
                || meta.inferred_eq_tps.contains(id)
                || meta.has_tp_char(*id, |c| c.eq)
        }
        Ty::Datatype { id, args, .. } => match meta.datatype_rules.equality(*id) {
            Some(EqualitySupport::Never) => false,
            Some(EqualitySupport::IfArgs(needed)) => {
                needed.iter().zip(args).all(|(&n, a)| !n || supports(a))
            }
            None => true,
        },
    }
}

/// Whether `==` is allowed in compiled code. Unlike other uses of equality, it also accepts a
/// datatype with ghost constructors; the check that the values are not ghost is separate.
pub(super) fn supports_equality_operator(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ty: &Ty,
) -> bool {
    if supports_equality_tp_arg(ctx, meta, ty) {
        return true;
    }
    let Ty::Datatype { id, .. } = ty.unwrap_subset_base() else {
        return false;
    };
    let Some(dt) = ctx.datatype(*id).filter(|dt| !dt.is_codatatype) else {
        return false;
    };
    // As in Dafny, the type arguments do not count: a field of type `T` needs `T(==)`.
    let mut compiled_ctors = dt.ctors.iter().filter(|c| !c.is_ghost).peekable();
    compiled_ctors.peek().is_some()
        && compiled_ctors
            .flat_map(|c| &c.params)
            .all(|p| !p.is_ghost && supports_equality_tp_arg(ctx, meta, &p.ty))
}

pub(super) fn supports_equality(ctx: &ResolverCtx, meta: &ValidationMeta, ty: &Ty) -> bool {
    supports_equality_with(ctx, meta, ty, false, false)
}

pub(super) fn supports_equality_tp_arg(ctx: &ResolverCtx, meta: &ValidationMeta, ty: &Ty) -> bool {
    supports_equality_with(ctx, meta, ty, false, true)
}

pub(super) fn supports_equality_concrete(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ty: &Ty,
) -> bool {
    supports_equality_with(ctx, meta, ty, true, false)
}

pub(super) fn supports_auto_init(ctx: &ResolverCtx, meta: &ValidationMeta, ty: &Ty) -> bool {
    supports_auto_init_in_mod(ctx, meta, None, ty)
}

pub(super) fn supports_auto_init_in_mod(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    viewer_mod: Option<usize>,
    ty: &Ty,
) -> bool {
    let decls = Declarations {
        ctx,
        meta,
        viewer_mod,
    };
    has_default(&decls, ty, DefaultValue::Compiled)
}

pub(super) fn supports_nonempty(ctx: &ResolverCtx, meta: &ValidationMeta, ty: &Ty) -> bool {
    let decls = Declarations {
        ctx,
        meta,
        viewer_mod: None,
    };
    has_default(&decls, ty, DefaultValue::Ghost)
}

struct Declarations<'a> {
    ctx: &'a ResolverCtx,
    meta: &'a ValidationMeta,
    viewer_mod: Option<usize>,
}

impl DefaultValues for Declarations<'_> {
    fn rules(&self) -> &DatatypeRules {
        &self.meta.datatype_rules
    }

    fn datatype(&self, id: DefId) -> Option<&DatatypeHir> {
        let is_visible = self
            .viewer_mod
            .is_none_or(|m| self.ctx.module_reveals_datatype(m, id));
        self.ctx.datatype(id).filter(|_| is_visible)
    }

    fn declared(&self, ty: &Ty) -> DefaultValue {
        let from_flags = |auto_init: bool, nonempty: bool| match (auto_init, nonempty) {
            (true, _) => DefaultValue::Compiled,
            (_, true) => DefaultValue::Ghost,
            _ => DefaultValue::None,
        };
        let witness = match ty {
            Ty::Opaque { id, .. } => {
                let chars = self.meta.opaque_chars.get(id);
                return from_flags(
                    chars.is_some_and(|c| c.auto_init),
                    chars.is_some_and(|c| c.nonempty),
                );
            }
            Ty::TypeParam { id, .. } => {
                return from_flags(
                    self.meta.has_tp_char(*id, |c| c.auto_init),
                    self.meta.has_tp_char(*id, |c| c.nonempty),
                );
            }
            Ty::Subset { id, .. } => self.meta.subset_witness.get(id),
            Ty::Newtype { id, .. } => self.meta.newtype_witness.get(id),
            _ => None,
        };
        match witness.copied().unwrap_or_default() {
            WitnessKind::Star => DefaultValue::None,
            WitnessKind::Ghost => DefaultValue::Ghost,
            // Without a clause, the verifier checks that the default of the base type fits.
            WitnessKind::Compiled | WitnessKind::Default => DefaultValue::Compiled,
        }
    }
}

pub(super) fn contains_no_references(ctx: &ResolverCtx, meta: &ValidationMeta, ty: &Ty) -> bool {
    contains_no_refs_rec(ctx, meta, ty, false, &mut HashSet::new())
}

/// `visited` has the datatypes whose fields were or are examined. `in_field` is true for the type
/// of a datatype field.
///
/// Dafny examines the type arguments of each instance, also of parameters that are not used, and
/// the fields of each declaration once. So a type parameter in a field needs no answer.
fn contains_no_refs_rec(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ty: &Ty,
    in_field: bool,
    visited: &mut HashSet<DefId>,
) -> bool {
    match ty {
        Ty::Class { .. } | Ty::Trait { .. } | Ty::Array { .. } | Ty::Object { .. } => false,
        Ty::Opaque { id, args, .. } => {
            meta.opaque_chars.get(id).is_some_and(|c| c.no_ref)
                && args
                    .iter()
                    .all(|a| contains_no_refs_rec(ctx, meta, a, in_field, visited))
        }
        Ty::TypeParam { id, .. } => in_field || meta.has_tp_char(*id, |c| c.no_ref),
        Ty::Seq(t)
        | Ty::Set(t)
        | Ty::ISet(t)
        | Ty::MultiSet(t)
        | Ty::Newtype { base: t, .. }
        | Ty::Subset { base: t, .. } => contains_no_refs_rec(ctx, meta, t, in_field, visited),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            contains_no_refs_rec(ctx, meta, k, in_field, visited)
                && contains_no_refs_rec(ctx, meta, v, in_field, visited)
        }
        Ty::Tuple(es) => es
            .iter()
            .all(|e| contains_no_refs_rec(ctx, meta, e, in_field, visited)),
        Ty::Arrow { params, ret, .. } => {
            params
                .iter()
                .all(|p| contains_no_refs_rec(ctx, meta, p, in_field, visited))
                && contains_no_refs_rec(ctx, meta, ret, in_field, visited)
        }
        Ty::Datatype { id, args, .. } => {
            args.iter()
                .all(|a| contains_no_refs_rec(ctx, meta, a, in_field, visited))
                && (!visited.insert(*id)
                    || ctx.datatype(*id).is_none_or(|dt| {
                        dt.ctors
                            .iter()
                            .flat_map(|c| &c.params)
                            .all(|p| contains_no_refs_rec(ctx, meta, &p.ty, true, visited))
                    }))
        }
        _ => true,
    }
}

/// Datatype instances of a finiteness query. Each instance is expanded once.
#[derive(Default)]
struct FiniteWalk {
    on_path: HashSet<DefId>,
    done: HashMap<DefId, HashSet<Vec<Ty>>>,
}

/// Whether `ty` is finite. A datatype id that repeats on a path makes the type infinite, also if
/// the arguments differ.
pub(super) fn is_finite_ty(ctx: &ResolverCtx, ty: &Ty) -> bool {
    let mut walk = FiniteWalk::default();
    if !is_finite_ty_rec(ctx, ty, &mut walk) {
        return false;
    }
    // All reachable instances were expanded, and none is on a cycle. A path can still go from one
    // instance of an id to another through an instance that was not expanded again. A walk that
    // starts at the first of the two keeps the id on the path, so it finds the repeat.
    walk.done
        .into_iter()
        .filter(|(_, arg_lists)| arg_lists.len() > 1)
        .flat_map(|(id, arg_lists)| arg_lists.into_iter().map(move |args| (id, args)))
        .all(|(id, args)| {
            let name = String::new();
            let instance = Ty::Datatype { id, name, args };
            is_finite_ty_rec(ctx, &instance, &mut FiniteWalk::default())
        })
}

fn is_finite_ty_rec(ctx: &ResolverCtx, ty: &Ty, walk: &mut FiniteWalk) -> bool {
    let ty = ty.unwrap_subset_base();
    match ty {
        Ty::Bool | Ty::Char | Ty::BitVec(_) => true,
        Ty::Newtype { base, .. } if matches!(base.as_ref(), Ty::BitVec(_)) => true,
        Ty::Datatype { id, args, .. } => {
            let Some(dt) = ctx.datatype(*id) else {
                return false;
            };
            if dt.is_codatatype || walk.on_path.contains(id) {
                return false;
            }
            if !walk.done.entry(*id).or_default().insert(args.clone()) {
                return true;
            }
            walk.on_path.insert(*id);
            let mapping = type_param_mapping(dt, args);
            let ok = dt.ctors.iter().all(|c| {
                c.params.iter().all(|p| {
                    let pt = p.ty.substitute_params(&mapping);
                    !ty_mentions_def_id(&pt, *id) && is_finite_ty_rec(ctx, &pt, walk)
                })
            });
            walk.on_path.remove(id);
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
    let any_extends = |exts: Option<&Vec<DefId>>| {
        exts.is_some_and(|exts| {
            exts.iter()
                .any(|&t| trait_extends_rec(meta, t, bound_trait))
        })
    };
    match ty.unwrap_subset_base() {
        Ty::Trait { id, nullable, .. } => {
            (!*nullable || bound_nullable) && trait_extends_rec(meta, *id, bound_trait)
        }
        Ty::Class { id, nullable, .. } => {
            (!*nullable || bound_nullable) && any_extends(meta.class_extends.get(id))
        }
        Ty::Datatype { id, .. } => any_extends(meta.datatype_extends.get(id)),
        Ty::Newtype { id, .. } => any_extends(meta.newtype_extends.get(id)),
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
        if req.eq && !in_ghost && !supports_equality_tp_arg(ctx, meta, arg) {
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
        let has_default = if in_ghost {
            supports_nonempty
        } else {
            supports_auto_init
        };
        if req.auto_init && !has_default(ctx, meta, arg) {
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

#[cfg(test)]
mod tests {
    use std::fmt::Write as _;

    use bayleaf_core::SourceMap;
    use bayleaf_syntax::{ArrowKind, load_program_with_includes};

    use super::*;
    use crate::passes::decl_resolve::{
        populate_signatures, register_declarations, resolve_type_synonyms_and_subsets,
    };

    fn with_types(src: &str, check: impl FnOnce(&ResolverCtx, &ValidationMeta)) {
        let opts = DafnyOptions::default();
        let mut sm = SourceMap::new();
        let loaded = load_program_with_includes(&mut sm, &[], Some(src.to_owned()), &opts);
        assert_eq!(loaded.diagnostics, Vec::new());
        let mut ctx = ResolverCtx::new();
        let mut pending = PendingUnits::new();
        for unit in &loaded.units {
            register_declarations(
                &mut ctx,
                &unit.program.decls,
                0,
                unit.file_id,
                false,
                &opts,
                &mut pending,
            );
        }
        resolve_type_synonyms_and_subsets(&mut ctx, &pending);
        populate_signatures(&mut ctx, &pending);
        assert_eq!(ctx.diagnostics, Vec::new());
        let meta = ValidationMeta::collect(&ctx, &pending, &opts);
        check(&ctx, &meta);
    }

    fn datatype_ty(ctx: &ResolverCtx, name: &str, args: Vec<Ty>) -> Ty {
        let dt = ctx.program.datatypes.iter().find(|d| d.name == name);
        Ty::Datatype {
            id: dt.expect("datatype must exist").id,
            name: name.to_owned(),
            args,
        }
    }

    /// `layers` datatypes that each have eight fields of the next one; the last has `leaf`.
    fn layered(layers: usize, wrap: &str, leaf: &str) -> String {
        let mut src = "datatype Box<T> = Box(t: T) | NoBox\n".to_owned();
        for l in 0..layers {
            let next = if l + 1 == layers {
                leaf.to_owned()
            } else if wrap.is_empty() {
                format!("L{}", l + 1)
            } else {
                format!("{wrap}<L{}>", l + 1)
            };
            let fields: Vec<String> = (0..8).map(|i| format!("f{l}_{i}: {next}")).collect();
            let _ = writeln!(src, "datatype L{l} = C{l}({})", fields.join(", "));
        }
        src
    }

    /// Every datatype has a field of every datatype.
    fn dense(n: usize, leaf: &str) -> String {
        let mut src = String::new();
        for d in 0..n {
            let fields: Vec<String> = (0..n).map(|i| format!("g{d}_{i}: E{i}")).collect();
            let _ = writeln!(
                src,
                "datatype E{d} = N{d}(v{d}: {leaf}) | M{d}({})",
                fields.join(", ")
            );
        }
        src
    }

    type Query = fn(&ResolverCtx, &ValidationMeta, &Ty) -> bool;

    /// `cases` has a type name, its arguments and the verdict of Dafny 4.11.0.
    fn assert_verdicts(src: &str, query: Query, cases: &[(&str, &[&str], bool)]) {
        with_types(src, |ctx, meta| {
            for (name, args, expected) in cases {
                let args = args.iter().map(|a| match *a {
                    "int" => Ty::Int,
                    "fn" => Ty::Arrow {
                        kind: ArrowKind::Pure,
                        params: vec![Ty::Int],
                        ret: Box::new(Ty::Int),
                    },
                    "object" => Ty::Object { nullable: false },
                    other => datatype_ty(ctx, other, Vec::new()),
                });
                let ty = datatype_ty(ctx, name, args.collect());
                assert_eq!(query(ctx, meta, &ty), *expected, "{ty} in:{src}");
            }
        });
    }

    #[test]
    fn queries_end_on_layered_and_dense_types() {
        for (leaf, eq, default, no_refs, finite) in [
            ("bool", true, true, true, true),
            ("int", true, true, true, false),
            ("int -> int", false, true, true, false),
            ("object", true, false, false, false),
        ] {
            for wrap in ["", "Box"] {
                with_types(&layered(40, wrap, leaf), |ctx, meta| {
                    let ty = datatype_ty(ctx, "L0", Vec::new());
                    assert_eq!(supports_equality(ctx, meta, &ty), eq);
                    assert_eq!(supports_equality_tp_arg(ctx, meta, &ty), eq);
                    assert_eq!(supports_equality_concrete(ctx, meta, &ty), eq);
                    // `Box` has a constructor without fields.
                    let has_default = default || !wrap.is_empty();
                    assert_eq!(supports_auto_init(ctx, meta, &ty), has_default);
                    assert_eq!(contains_no_references(ctx, meta, &ty), no_refs);
                    assert_eq!(supports_nonempty(ctx, meta, &ty), has_default);
                    if wrap.is_empty() {
                        assert_eq!(is_finite_ty(ctx, &ty), finite);
                    }
                });
            }
            with_types(&dense(40, leaf), |ctx, meta| {
                let ty = datatype_ty(ctx, "E0", Vec::new());
                assert_eq!(supports_equality(ctx, meta, &ty), eq);
                assert_eq!(supports_auto_init(ctx, meta, &ty), default);
                assert_eq!(contains_no_references(ctx, meta, &ty), no_refs);
                assert!(!is_finite_ty(ctx, &ty));
            });
        }
        // `Box` has two instances, so the finite walk also starts at each of them.
        let src = format!(
            "{}datatype Top = Top(a: Box<bool>, b: Box<char>, c: L0)\n",
            layered(40, "", "bool")
        );
        with_types(&src, |ctx, _| {
            assert!(is_finite_ty(ctx, &datatype_ty(ctx, "Top", Vec::new())));
        });
    }

    #[test]
    fn equality_support_is_decided_per_declaration() {
        let src = "
datatype Box<T> = Box(t: T)
datatype A = A(b: Box<B>)
datatype B = B(c: Box<C>)
datatype C = C(f: int -> int)
datatype Phantom<T> = Phantom(n: int)
datatype Pair<T> = Leaf(T) | Node(Pair<(T, T)>)
datatype Bare<T> = BLeaf | BNode(Bare<(T, T)>)
datatype Grow<T> = GLeaf(T) | GNode(Grow<Box<T>>)
datatype Odd<T> = OLeaf | ONode(Odd<int -> int>, T)
datatype M1<T> = M1(T) | M1b(M2<T>)
datatype M2<T> = M2(M1<int -> int>) | M2b
datatype Seqs<T> = SLeaf | SNode(seq<Seqs<T>>, map<int, T>)
datatype Pairs<T> = Pairs((T, int))
datatype Infinite = Infinite(s: iset<int>, m: imap<int, int>)
datatype GhostField = GhostField(ghost g: int, n: int)
datatype GhostCtor = Plain(int) | ghost Ghostly(int)
codatatype Co = Co(x: int)
datatype HasCo = HasCo(c: Co)
";
        let cases: &[(&str, &[&str], bool)] = &[
            ("A", &[], false),
            ("B", &[], false),
            ("Phantom", &["fn"], true),
            ("Pair", &["int"], true),
            ("Pair", &["fn"], false),
            ("Bare", &["fn"], true),
            ("Grow", &["int"], true),
            ("Grow", &["fn"], false),
            // Type arguments of a use inside the own recursion do not count.
            ("Odd", &["int"], true),
            ("Odd", &["fn"], false),
            ("M1", &["int"], true),
            ("M2", &["int"], true),
            ("Seqs", &["int"], true),
            ("Seqs", &["fn"], false),
            ("Pairs", &["fn"], false),
            ("Infinite", &[], true),
            ("GhostField", &[], false),
            ("GhostCtor", &[], false),
            ("Co", &[], false),
            ("HasCo", &[], false),
        ];
        assert_verdicts(src, supports_equality, cases);
        assert_verdicts(
            src,
            supports_equality_operator,
            &[
                ("GhostField", &[], false),
                ("GhostCtor", &[], true),
                ("Co", &[], false),
            ],
        );
    }

    #[test]
    fn default_values_use_the_grounding_constructor() {
        let src = "
datatype First = F1(o: object) | F2(n: int)
datatype Second = S1(n: int) | S2(o: object)
datatype Fewer<T> = Fewer1(T) | Fewer2(int)
datatype Both<T> = Both1(T, int) | Both2(T)
datatype List<T> = Cons(T, List<T>) | Nil
datatype UsesList<T> = UsesList(List<T>, List<object>)
datatype GhostCtor = GC1(int) | ghost GC2(o: object)
codatatype Stream<T> = More(T, Stream<T>)
datatype InCo = InCo(c: CoIn)
codatatype CoIn = CoIn(d: InCo)
codatatype Mix<T> = Mix(T, MixIn<T>) | MixEnd
datatype MixIn<T> = MixIn(Mix<T>)
codatatype Grow<T> = Grow(Grow<(T, T)>)
codatatype Args<T> = Args(ArgsIn<T>)
datatype ArgsIn<T> = ArgsIn(Args<int>, Args<bool>)
codatatype Lone<T> = Lone(int)
datatype TwoLones = TwoLones(Lone<int>, Lone<bool>, Lone<int>)
";
        let cases: &[(&str, &[&str], bool)] = &[
            ("First", &[], false),
            ("Second", &[], true),
            ("Fewer", &["object"], true),
            ("Both", &["object"], false),
            ("Both", &["int"], true),
            ("UsesList", &["object"], true),
            ("Stream", &["int"], true),
            ("Stream", &["object"], false),
            ("InCo", &[], true),
            ("CoIn", &[], true),
            ("Mix", &["int"], true),
            ("MixIn", &["int"], true),
            // Dafny gives up when a codatatype contains itself with other type arguments.
            ("Grow", &["int"], false),
            ("ArgsIn", &["int"], false),
            ("TwoLones", &[], true),
        ];
        assert_verdicts(src, supports_auto_init, cases);

        let src = "
type Empty = x: int | x > 5 witness *
type Ghostly = x: int | x > 5 ghost witness 6
datatype InGhost = InGhost(ghost g: Ghostly)
datatype InCompiled = InCompiled(g: Ghostly)
datatype HasEmpty = HasEmpty(e: Empty)
";
        let auto_init: &[(&str, &[&str], bool)] = &[
            ("InGhost", &[], true),
            ("InCompiled", &[], false),
            ("HasEmpty", &[], false),
        ];
        assert_verdicts(src, supports_auto_init, auto_init);
        let nonempty: &[(&str, &[&str], bool)] = &[
            ("InGhost", &[], true),
            ("InCompiled", &[], true),
            ("HasEmpty", &[], false),
        ];
        assert_verdicts(src, supports_nonempty, nonempty);
    }

    #[test]
    fn default_values_agree_with_dafny_on_special_types() {
        let src = "
class C {}
type NoClause = c: C | true
datatype FromArray = A1(a: array<int>) | A2(n: int)
datatype FromNoClause = N1(s: NoClause) | N2(n: int)
datatype GhostClass = GhostClass(ghost c: C, n: int)
datatype Endless = Endless(d: Endless)
datatype EndlessGrow<T> = EndlessGrow(g: EndlessGrow<(T, T)>)
codatatype V = V(a: S<int>, b: S<bool>)
codatatype S<T> = S(t: T, v: V)
codatatype Nats<T> = Nats(t: T, s: Nats<nat>)
";
        let auto_init: &[(&str, &[&str], bool)] = &[
            ("FromArray", &[], true),
            ("FromNoClause", &[], true),
            ("GhostClass", &[], false),
            ("Endless", &[], false),
            ("EndlessGrow", &["int"], false),
            ("V", &[], true),
            ("S", &["int"], false),
            ("Nats", &["int"], true),
        ];
        assert_verdicts(src, supports_auto_init, auto_init);
    }

    #[test]
    fn declaration_order_decides_as_in_dafny() {
        let first = "datatype A = A1(b: B) | A2(c: C)\n";
        let second = "datatype B = B1(a: A) | B2\n";
        for (src, expected) in [
            (format!("class C {{}}\n{first}{second}"), true),
            (format!("class C {{}}\n{second}{first}"), false),
        ] {
            assert_verdicts(&src, supports_auto_init, &[("A", &[], expected)]);
        }

        // A sequence is no dependency, so its elements count only if they are declared before.
        let user = "datatype A = A(s: seq<B>, n: int)\n";
        let element = "datatype B = B(ghost g: int)\n";
        for (src, expected) in [
            (format!("{user}{element}"), true),
            (format!("{element}{user}"), false),
        ] {
            assert_verdicts(&src, supports_equality, &[("A", &[], expected)]);
        }
        let src = "
datatype Expr = Call(f: int, args: seq<Arg>) | Lit(n: int)
datatype Arg = Arg(e: Expr, ghost ty: int)
";
        let cases: &[(&str, &[&str], bool)] = &[("Expr", &[], true), ("Arg", &[], false)];
        assert_verdicts(src, supports_equality, cases);
    }

    #[test]
    fn default_value_of_a_type_that_doubles_ends() {
        let mut src = String::new();
        for i in 0..40 {
            let _ = writeln!(src, "datatype D{i}<T> = D{i}(d: D{}<(T, T)>)", i + 1);
        }
        src.push_str("datatype D40<T> = D40(t: T)\n");
        assert_verdicts(&src, supports_auto_init, &[("D0", &["int"], false)]);
    }

    #[test]
    fn references_in_type_arguments_always_count() {
        let src = "
datatype Phantom<T> = Phantom(n: int)
datatype Hidden<T> = Hidden1(T) | Hidden2(Hidden<object>)
datatype Pair<T> = Leaf(T) | Node(Pair<(T, T)>)
datatype GhostField = GhostField(ghost o: object)
codatatype Stream = Stream(int, Stream) | Stop(o: object)
datatype Function = Function(object -> int)
";
        let cases: &[(&str, &[&str], bool)] = &[
            ("Phantom", &["int"], true),
            ("Phantom", &["object"], false),
            ("Hidden", &["int"], false),
            ("Pair", &["int"], true),
            ("Pair", &["object"], false),
            ("GhostField", &[], false),
            ("Stream", &[], false),
            ("Function", &[], false),
        ];
        assert_verdicts(src, contains_no_references, cases);
        with_types("datatype Box<T> = Box(t: T)\n", |ctx, meta| {
            let param = Ty::TypeParam {
                id: u32::MAX,
                name: "U".to_owned(),
            };
            let known = datatype_ty(ctx, "Box", vec![Ty::Int]);
            assert!(!contains_no_references(
                ctx,
                meta,
                &Ty::Tuple(vec![known, param.clone()])
            ));
            assert!(!contains_no_references(
                ctx,
                meta,
                &datatype_ty(ctx, "Box", vec![param])
            ));
        });
    }

    #[test]
    fn finite_walk_finds_a_repeated_generic_id() {
        let src = "
datatype Box<T> = Box(t: T)
datatype N = N(b: Box<bool>)
datatype Twice = Twice(n1: N, n2: N, b: Box<bool>, c: Box<char>)
datatype Late = Late(n: N, b: Box<N>)
datatype Early = Early(b: Box<N>, n: N)
";
        with_types(src, |ctx, _| {
            let is_finite = |name: &str| is_finite_ty(ctx, &datatype_ty(ctx, name, vec![]));
            assert!(is_finite("Twice"));
            // `N` is finite alone, but below `Box<N>` it repeats the id of `Box`.
            assert!(!is_finite("Late"));
            assert!(!is_finite("Early"));
        });
    }

    /// The finiteness walk over every path.
    fn plain_is_finite(ctx: &ResolverCtx, ty: &Ty, path: &mut Vec<DefId>) -> bool {
        let Ty::Datatype { id, args, .. } = ty else {
            return matches!(ty, Ty::Bool);
        };
        let dt = ctx.datatype(*id).expect("datatype must exist");
        if dt.is_codatatype || path.contains(id) {
            return false;
        }
        path.push(*id);
        let mapping = type_param_mapping(dt, args);
        let ok = dt.ctors.iter().flat_map(|c| &c.params).all(|p| {
            let pt = p.ty.substitute_params(&mapping);
            !ty_mentions_def_id(&pt, *id) && plain_is_finite(ctx, &pt, path)
        });
        path.pop();
        ok
    }

    #[test]
    fn finite_walk_agrees_with_the_walk_over_every_path() {
        const LEAVES: [&str; 7] = [
            "bool",
            "bool",
            "bool",
            "bool",
            "bool",
            "object",
            "int -> int",
        ];
        let mut seed = 11_u32;
        let mut next = |n: u32| {
            seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
            (seed >> 16) % n
        };
        let mut verdicts = [0_usize; 2];
        for round in 0..300 {
            let n = 7_u32;
            let mut src = "datatype Box<T> = Box(t: T)\n\
                           datatype Two<T> = Two(t: Box<T>, u: T)\n"
                .to_owned();
            for d in 0..n {
                let mut fields = Vec::new();
                for i in 0..=next(3) {
                    // Mostly forward edges, and sometimes a back edge.
                    let to = if next(12) == 0 {
                        next(n)
                    } else {
                        d + 1 + next(3)
                    };
                    let ty = if to < n {
                        match next(4) {
                            0 => format!("Box<T{to}>"),
                            1 => format!("Two<T{to}>"),
                            _ => format!("T{to}"),
                        }
                    } else {
                        LEAVES[next(7) as usize].to_owned()
                    };
                    fields.push(format!("f{d}_{i}: {ty}"));
                }
                let _ = writeln!(src, "datatype T{d} = K{d}({})", fields.join(", "));
            }
            with_types(&src, |ctx, _| {
                for d in 0..n {
                    let ty = datatype_ty(ctx, &format!("T{d}"), Vec::new());
                    let expected = plain_is_finite(ctx, &ty, &mut Vec::new());
                    assert_eq!(
                        is_finite_ty(ctx, &ty),
                        expected,
                        "round {round}, T{d}:\n{src}"
                    );
                    verdicts[usize::from(expected)] += 1;
                }
            });
        }
        assert!(verdicts.iter().all(|&count| count > 0));
    }
}
