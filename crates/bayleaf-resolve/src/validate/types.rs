use std::collections::HashSet;

use bayleaf_core::{DafnyOptions, Span};
use bayleaf_syntax::{BinOp, Expr, UnOp};

use crate::model::datatypes::{
    DatatypeRules, DefaultValue, DefaultValues, EqualitySupport, has_default,
};
use crate::model::hir::TypeParamHir;
use crate::model::hir::{
    DatatypeHir, NewtypeHir, TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind,
    TypedWitness,
};
use crate::model::scope::{ResolverCtx, TypeDef};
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
            type_system_refresh: ctx.type_system_refresh,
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
            type_system_refresh: ctx.type_system_refresh,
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
    let mut checker = PreFinalizeChecker {
        unifier: &ctx.unifier,
        type_system_refresh: ctx.type_system_refresh,
        param_proxies: &empty,
        diags: &mut diags,
    };
    let subsets = ctx.program.subsets.iter();
    let newtypes = ctx.program.newtypes.iter();
    let constraints = subsets
        .map(|s| (s.span, Some(&s.constraint), &s.witness))
        .chain(newtypes.map(|n| (n.span, n.constraint.as_ref(), &n.witness)));
    for (span, constraint, witness) in constraints {
        if is_inc(pending, span) {
            continue;
        }
        let witness = match witness {
            TypedWitness::Expr(e) | TypedWitness::Ghost(e) => Some(e),
            TypedWitness::Default | TypedWitness::Star => None,
        };
        for e in constraint.into_iter().chain(witness) {
            checker.visit_expr(e);
        }
    }
    for d in &ctx.program.datatypes {
        if is_inc(pending, d.span) {
            continue;
        }
        for default in (d.ctors.iter())
            .flat_map(|c| &c.params)
            .filter_map(|p| p.default.as_ref())
        {
            checker.visit_expr(default);
        }
    }
    for c in &ctx.program.classes {
        if !is_inc(pending, c.span) {
            for s in c.iterator_body.iter().flatten() {
                checker.visit_stmt(s);
            }
        }
    }

    for c in &ctx.program.consts {
        if c.is_included || is_inc(pending, c.span) {
            continue;
        }
        if let Some(init) = &c.init {
            let mut checker = PreFinalizeChecker {
                unifier: &ctx.unifier,
                type_system_refresh: ctx.type_system_refresh,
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
    type_system_refresh: bool,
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

    /// Checks that the type `to` in `e as to` or `e is to` has all its type arguments.
    fn check_cast(&mut self, from: &Ty, to: &Ty, is_test: bool, span: Span) {
        let to = self.unifier.resolve(to);
        if !has_non_numeric_proxy_excluding(self.unifier, &to, self.param_proxies)
            || has_error_ty(&to)
        {
            return;
        }
        // Another error tells that this type is not allowed.
        let is_reference = matches!(
            to.unwrap_subset_base(),
            Ty::Class { .. } | Ty::Trait { .. } | Ty::Array { .. }
        );
        if !is_reference && !is_test {
            return;
        }
        let mut name = String::new();
        for c in to.to_string().chars() {
            if !(c.is_ascii_digit() && name.ends_with('?')) {
                name.push(c);
            }
        }
        let from = self.unifier.resolve(from);
        let message = match (self.type_system_refresh, is_test) {
            (true, true) => "the type of this is-expression is underspecified".to_owned(),
            (true, false) => {
                format!("the type ('{name}') of this variable or expression is underspecified")
            }
            (false, true) => format!(
                "type test for type '{name}' must be from an expression assignable to it (got '{from}')"
            ),
            (false, false) => format!(
                "type cast to reference type '{name}' must be from an expression assignable to it (got '{from}')"
            ),
        };
        self.diags.push((span, message));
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
            TypedExprKind::Cast { expr: from, to } => {
                self.check_cast(&from.ty, to, false, expr.span);
            }
            TypedExprKind::IsType { expr: from, target } => {
                self.check_cast(&from.ty, target, true, expr.span);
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

pub(super) fn has_error_ty(ty: &Ty) -> bool {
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
    meta: &ValidationMeta,
    diags: &mut Vec<(Span, String)>,
) {
    check_declared_types(ctx, pending, meta, diags);
    check_datatype_positivity(ctx, pending, diags);
    check_datatype_shared_destructors(ctx, pending, diags);
    validate_newtype_native_types(ctx, pending, diags);
}

/// Checks the types that a type declaration uses. The check of the bodies does the other types.
fn check_declared_types(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
    diags: &mut Vec<(Span, String)>,
) {
    let program = &ctx.program;
    let mut check = |ty: &Ty, is_ghost: bool, span: Span| {
        if !is_inc(pending, span) {
            check_ty_args_constraints(ctx, meta, ty, is_ghost, span, diags);
        }
    };
    for datatype in &program.datatypes {
        for field in datatype.ctors.iter().flat_map(|c| &c.params) {
            check(&field.ty, field.is_ghost, field.span);
        }
        for parent in &datatype.extends {
            check(parent, false, datatype.span);
        }
    }
    let classes = program
        .classes
        .iter()
        .map(|c| (&c.fields, &c.extends, c.span));
    let traits = program
        .traits
        .iter()
        .map(|t| (&t.fields, &t.extends, t.span));
    for (fields, extends, span) in classes.chain(traits) {
        for field in fields {
            check(&field.ty, field.is_ghost, field.span);
        }
        for parent in extends {
            check(parent, false, span);
        }
    }
    for synonym in &pending.types {
        let types = &ctx.modules[synonym.mod_idx].types;
        if let Some(TypeDef::Synonym { rhs, .. }) = types.get(&synonym.decl.name.name) {
            check(rhs, false, synonym.decl.name.span);
        }
    }
    for subset in &pending.subsets {
        if let Some(decl) = ctx.subset(subset.id) {
            check(&decl.base, false, subset.decl.name.span);
        }
    }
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
    for declared in &pending.datatypes {
        let Some(dt) = ctx.datatype(declared.id) else {
            continue;
        };
        if is_inc(pending, dt.span) {
            continue;
        }
        let mut first_uses = std::collections::HashMap::new();
        for (ctor, declared) in dt.ctors.iter().zip(&declared.decl.ctors) {
            for (param, declared) in ctor.params.iter().zip(&declared.params) {
                let Some(name) = &declared.name else {
                    continue;
                };
                let Some((first_ctor, first)) = first_uses.get(name.name.as_str()).copied() else {
                    first_uses.insert(name.name.as_str(), (ctor, param));
                    continue;
                };
                if first_ctor.name == ctor.name {
                    continue;
                }
                let kind = |is_ghost: bool| if is_ghost { "ghost" } else { "non-ghost" };
                if first.is_declared_ghost != param.is_declared_ghost {
                    let message = format!(
                        "shared destructors must agree on whether or not they are ghost, but '{}' is {} in constructor '{}' and {} in constructor '{}'",
                        name.name,
                        kind(first.is_declared_ghost),
                        first_ctor.name,
                        kind(param.is_declared_ghost),
                        ctor.name
                    );
                    diags.push((name.span, message));
                }
                if first.ty != param.ty
                    && !has_proxy_or_error(&first.ty)
                    && !has_proxy_or_error(&param.ty)
                {
                    let message = format!(
                        "shared destructors must have the same type, but '{}' has type '{}' in constructor '{}' and type '{}' in constructor '{}'",
                        name.name, first.ty, first_ctor.name, param.ty, ctor.name
                    );
                    diags.push((name.span, message));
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
        if !ctx.general_newtypes && !is_numeric(&nh.base) {
            let name = &pn.decl.name;
            let subject = if ctx.type_system_refresh {
                format!("a newtype ('{}')", name.name)
            } else {
                "newtypes".to_owned()
            };
            diags.push((
                name.span,
                format!(
                    "{subject} must be based on some numeric type (got {})",
                    nh.base
                ),
            ));
        }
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

pub(super) fn supports_equality(meta: &ValidationMeta, ty: &Ty) -> bool {
    let supports = |t| supports_equality(meta, t);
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
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) => supports(t),
        Ty::Map(k, v) | Ty::IMap(k, v) => supports(k) && supports(v),
        Ty::Tuple(es) => es.iter().all(supports),
        Ty::Newtype { base, .. } | Ty::Subset { base, .. } => supports(base),
        Ty::Opaque { id, .. } => meta.opaque_chars.get(id).is_some_and(|c| c.eq),
        Ty::TypeParam { id, name } => {
            !meta.explicit_tp_ids.contains(id)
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
    if supports_equality(meta, ty) {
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
            .all(|p| !p.is_ghost && supports_equality(meta, &p.ty))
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
        Ty::Opaque { id, .. } => meta.opaque_chars.get(id).is_some_and(|c| c.no_ref),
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

/// Whether compiled code can go through all values of `ty` without a constraint.
pub(super) fn is_enumerable_ty(ctx: &ResolverCtx, ty: &Ty) -> bool {
    match ty.unwrap_subset_base() {
        Ty::Bool | Ty::Char => true,
        Ty::Newtype { base, .. } => is_enumerable_ty(ctx, base),
        Ty::Tuple(es) => es.is_empty(),
        Ty::Datatype { id, .. } => ctx.datatype(*id).is_some_and(|dt| {
            dt.type_params.is_empty() && dt.ctors.iter().all(|c| c.params.is_empty())
        }),
        _ => false,
    }
}

/// Whether a set of `ty` is finite, also without a constraint on its elements. The heap has
/// finitely many allocated objects.
pub(super) fn is_finite_ty(ctx: &ResolverCtx, meta: &ValidationMeta, ty: &Ty) -> bool {
    match ty.unwrap_subset_base() {
        Ty::Class { .. } | Ty::Array { .. } | Ty::Object { .. } => true,
        Ty::Trait { id, .. } => meta.datatype_rules.is_reference_trait(*id),
        Ty::Set(t) | Ty::ISet(t) | Ty::Map(t, _) | Ty::IMap(t, _) => is_finite_ty(ctx, meta, t),
        _ => is_enumerable_ty(ctx, ty),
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
        Ty::Seq(t) | Ty::Array { elem: t, .. } | Ty::Newtype { base: t, .. } => {
            check_ty_args_constraints(ctx, meta, t, in_ghost, span, diags);
        }
        Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) => {
            if !in_ghost && !supports_equality(meta, t) {
                let kind = match ty {
                    Ty::Set(_) => "set",
                    Ty::ISet(_) => "iset",
                    _ => "multiset",
                };
                diags.push((
                    span,
                    format!("{kind} argument type must support equality (got {t})"),
                ));
            }
            check_ty_args_constraints(ctx, meta, t, in_ghost, span, diags);
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            if !in_ghost && !supports_equality(meta, k) {
                let kind = if matches!(ty, Ty::Map(..)) {
                    "map"
                } else {
                    "imap"
                };
                diags.push((
                    span,
                    format!("{kind} domain type must support equality (got {k})"),
                ));
            }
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

fn is_numeric(ty: &Ty) -> bool {
    matches!(
        ty.unwrap_newtype_and_subset_base(),
        Ty::Int | Ty::Nat | Ty::Real | Ty::Proxy(_) | Ty::Error
    )
}

fn mentions_ordinal(ty: &Ty) -> bool {
    let ty = ty.unwrap_subset_base();
    let mut found = *ty == Ty::Ordinal;
    ty.for_each_child(&mut |child| found |= mentions_ordinal(child));
    found
}

/// `ORDINAL` cannot be a type argument in the type of a local variable.
pub(super) fn check_no_ordinal_args(ty: &Ty, span: Span, diags: &mut Vec<(Span, String)>) {
    ty.unwrap_subset_base().for_each_child(&mut |arg| {
        if *arg.unwrap_subset_base() == Ty::Ordinal {
            diags.push((
                span,
                "an ORDINAL type is not allowed to be used as a type argument".to_owned(),
            ));
        }
        check_no_ordinal_args(arg, span, diags);
    });
}

/// `ORDINAL` cannot be, or be a part of, a type argument of a call. `callee` names what is called.
pub(super) fn check_no_ordinal_in_call(
    params: &[TypeParamHir],
    type_args: &[Ty],
    callee: &str,
    span: Span,
    diags: &mut Vec<(Span, String)>,
) {
    for (param, arg) in params.iter().zip(type_args) {
        if mentions_ordinal(arg) {
            diags.push((
                span,
                format!(
                    "type parameter '{}' (passed in as '{arg}') to {callee} is not allowed to use ORDINAL",
                    param.name
                ),
            ));
        }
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
        if req.eq && !in_ghost && !supports_equality(meta, arg) {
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
        for (leaf, eq, default, no_refs) in [
            ("bool", true, true, true),
            ("int", true, true, true),
            ("int -> int", false, true, true),
            ("object", true, false, false),
        ] {
            for wrap in ["", "Box"] {
                with_types(&layered(40, wrap, leaf), |ctx, meta| {
                    let ty = datatype_ty(ctx, "L0", Vec::new());
                    assert_eq!(supports_equality(meta, &ty), eq);
                    // `Box` has a constructor without fields.
                    let has_default = default || !wrap.is_empty();
                    assert_eq!(supports_auto_init(ctx, meta, &ty), has_default);
                    assert_eq!(contains_no_references(ctx, meta, &ty), no_refs);
                    assert_eq!(supports_nonempty(ctx, meta, &ty), has_default);
                });
            }
            with_types(&dense(40, leaf), |ctx, meta| {
                let ty = datatype_ty(ctx, "E0", Vec::new());
                assert_eq!(supports_equality(meta, &ty), eq);
                assert_eq!(supports_auto_init(ctx, meta, &ty), default);
                assert_eq!(contains_no_references(ctx, meta, &ty), no_refs);
            });
        }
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
        assert_verdicts(src, |_, meta, ty| supports_equality(meta, ty), cases);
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
            assert_verdicts(
                &src,
                |_, meta, ty| supports_equality(meta, ty),
                &[("A", &[], expected)],
            );
        }
        let src = "
datatype Expr = Call(f: int, args: seq<Arg>) | Lit(n: int)
datatype Arg = Arg(e: Expr, ghost ty: int)
";
        let cases: &[(&str, &[&str], bool)] = &[("Expr", &[], true), ("Arg", &[], false)];
        assert_verdicts(src, |_, meta, ty| supports_equality(meta, ty), cases);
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
    fn finite_types_agree_with_dafny() {
        let src = "
datatype E = A | B
datatype P = P(b: bool)
datatype E1<T> = X | Y
codatatype CE = CA | CB
type SE = e: E | e == A witness A
class C {}
type Op
";
        with_types(src, |ctx, meta| {
            let named = |name: &str, args| datatype_ty(ctx, name, args);
            let enumeration = || named("E", vec![]);
            for (ty, expected) in [
                (Ty::Bool, true),
                (Ty::Char, true),
                (Ty::Int, false),
                (Ty::BitVec(3), false),
                (enumeration(), true),
                (named("CE", vec![]), true),
                (named("P", vec![]), false),
                (named("E1", vec![Ty::Bool]), false),
                (Ty::Tuple(vec![]), true),
                (Ty::Tuple(vec![Ty::Bool, Ty::Bool]), false),
                (Ty::Set(Box::new(enumeration())), true),
                (Ty::Set(Box::new(Ty::Int)), false),
                (Ty::Seq(Box::new(Ty::Bool)), false),
                (Ty::Map(Box::new(Ty::Bool), Box::new(Ty::Int)), true),
                (Ty::Map(Box::new(Ty::Int), Box::new(Ty::Bool)), false),
            ] {
                assert_eq!(is_finite_ty(ctx, meta, &ty), expected, "{ty}");
            }
        });
    }
}
