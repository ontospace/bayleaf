pub mod model;
pub mod passes;
pub mod validate;

use bayleaf_core::{DafnyOptions, Diagnostic};
use bayleaf_syntax::LoadedUnit;

pub use model::hir::*;
use model::scope::ResolverCtx;
pub use model::types::{DefId, LocalId, Ty};
pub use model::{hir, scope, types, unify};
use passes::decl_resolve::{
    PendingUnits, check_extends_and_overrides, compute_recursion_sccs, populate_export_member_sigs,
    populate_signatures, refresh_cached_export_views, register_declarations,
    resolve_all_imports_and_exports, resolve_refinements, resolve_type_synonyms_and_subsets,
};
use passes::stmt_resolve::resolve_all_bodies;
pub use passes::{decl_resolve, expr_resolve, pretype, stmt_resolve};

/// Resolve parsed Dafny compilation units into a typed HIR [`ResolvedProgram`].
///
/// # Errors
/// Returns resolution or type-checking [`Diagnostic`]s when semantic checking fails.
pub fn resolve_units(
    units: &[LoadedUnit],
    opts: &DafnyOptions,
) -> Result<ResolvedProgram, Vec<Diagnostic>> {
    let mut ctx = ResolverCtx::new();
    ctx.type_system_refresh = opts.type_system_refresh;
    ctx.referrers = opts.referrers;
    ctx.allow_axioms = opts.allow_axioms;
    let mut pending = PendingUnits::new();

    for unit in units {
        let is_included = unit.is_library || !unit.is_root;
        if is_included {
            pending.included_files.insert(unit.file_id);
            ctx.included_files.insert(unit.file_id);
        }
        register_declarations(
            &mut ctx,
            &unit.program.decls,
            0,
            unit.file_id,
            is_included,
            opts,
            &mut pending,
        );
    }

    resolve_refinements(&mut ctx, &mut pending, false);
    resolve_all_imports_and_exports(&mut ctx, &mut pending);
    resolve_refinements(&mut ctx, &mut pending, true);
    resolve_type_synonyms_and_subsets(&mut ctx, &pending);
    refresh_cached_export_views(&mut ctx);
    populate_signatures(&mut ctx, &pending);
    refresh_cached_export_views(&mut ctx);
    populate_export_member_sigs(&mut ctx, &pending);
    check_extends_and_overrides(&mut ctx, &pending, opts);
    resolve_all_bodies(&mut ctx, &pending, opts);
    passes::pretype::solve_deferred_members(&mut ctx);
    compute_recursion_sccs(&mut ctx);
    ctx.program.included_files.clone_from(&ctx.included_files);
    ctx.program.next_local_id = ctx.next_local_id();
    crate::validate::validate_pre_finalize(&mut ctx, &pending, opts);
    finalize_program_types(&mut ctx);
    crate::validate::validate_program(&mut ctx, &pending, opts);
    ctx.program.next_local_id = ctx.next_local_id();
    ctx.program.warnings = ctx.warnings;

    if !ctx.diagnostics.is_empty() {
        return Err(ctx.diagnostics);
    }

    Ok(ctx.program)
}

#[allow(clippy::too_many_lines)]
fn finalize_program_types(ctx: &mut ResolverCtx) {
    let unifier = &ctx.unifier;
    for s in &mut ctx.program.subsets {
        s.base = default_proxy(&unifier.resolve(&s.base));
        s.binder.ty = default_proxy(&unifier.resolve(&s.binder.ty));
        finalize_expr_types(unifier, &mut s.constraint);
        if let TypedWitness::Expr(w) = &mut s.witness {
            finalize_expr_types(unifier, w);
        }
    }
    for n in &mut ctx.program.newtypes {
        n.base = default_proxy(&unifier.resolve(&n.base));
        n.extends = n
            .extends
            .iter()
            .map(|e| default_proxy(&unifier.resolve(e)))
            .collect();
        if let Some(b) = &mut n.binder {
            b.ty = default_proxy(&unifier.resolve(&b.ty));
        }
        if let Some(c) = &mut n.constraint {
            finalize_expr_types(unifier, c);
        }
        if let TypedWitness::Expr(w) = &mut n.witness {
            finalize_expr_types(unifier, w);
        }
    }
    for c in &mut ctx.program.classes {
        c.extends = c
            .extends
            .iter()
            .map(|e| default_proxy(&unifier.resolve(e)))
            .collect();
        for f in &mut c.fields {
            f.ty = default_proxy(&unifier.resolve(&f.ty));
        }
        if let Some(body) = &mut c.iterator_body {
            for s in body {
                finalize_stmt_types_keep(unifier, &std::collections::HashSet::new(), s);
            }
        }
    }
    for t in &mut ctx.program.traits {
        t.extends = t
            .extends
            .iter()
            .map(|e| default_proxy(&unifier.resolve(e)))
            .collect();
        for f in &mut t.fields {
            f.ty = default_proxy(&unifier.resolve(&f.ty));
        }
    }
    for c in &mut ctx.program.consts {
        c.ty = default_proxy(&unifier.resolve(&c.ty));
        if let Some(init) = &mut c.init {
            finalize_expr_types(unifier, init);
        }
    }
    for o in &mut ctx.program.opaques {
        o.extends = o
            .extends
            .iter()
            .map(|e| default_proxy(&unifier.resolve(e)))
            .collect();
    }
    for d in &mut ctx.program.datatypes {
        d.extends = d
            .extends
            .iter()
            .map(|e| default_proxy(&unifier.resolve(e)))
            .collect();
        for c in &mut d.ctors {
            for p in &mut c.params {
                p.ty = default_proxy(&unifier.resolve(&p.ty));
                if let Some(def) = &mut p.default {
                    finalize_expr_types(unifier, def);
                }
            }
        }
    }
    for f in &mut ctx.program.functions {
        let mut keep = std::collections::HashSet::new();
        for p in &f.params {
            collect_proxy_ids(&unifier.resolve(&p.ty), &mut keep);
        }
        for p in &mut f.params {
            p.ty = default_proxy_except(&unifier.resolve(&p.ty), &keep);
            if let Some(def) = &mut p.default {
                finalize_expr_types_keep(unifier, &keep, def);
            }
        }
        f.return_ty = default_proxy_except(&unifier.resolve(&f.return_ty), &keep);
        if let Some(rv) = &mut f.return_var {
            rv.ty = default_proxy_except(&unifier.resolve(&rv.ty), &keep);
        }
        if let Some(b) = &mut f.body {
            finalize_expr_types_keep(unifier, &keep, b);
        }
        for s in &mut f.requires {
            finalize_expr_types_keep(unifier, &keep, &mut s.expr);
        }
        for s in &mut f.ensures {
            finalize_expr_types_keep(unifier, &keep, &mut s.expr);
        }
        for r in &mut f.reads {
            finalize_expr_types_keep(unifier, &keep, r);
        }
        for d in &mut f.decreases {
            if let TypedDecreases::Expr(e) = d {
                finalize_expr_types_keep(unifier, &keep, e);
            }
        }
        if let Some(stmts) = &mut f.by_method {
            for s in stmts {
                finalize_stmt_types_keep(unifier, &keep, s);
            }
        }
    }
    for m in &mut ctx.program.methods {
        let mut keep = std::collections::HashSet::new();
        for p in &m.params {
            collect_proxy_ids(&unifier.resolve(&p.ty), &mut keep);
        }
        for p in &mut m.params {
            p.ty = default_proxy_except(&unifier.resolve(&p.ty), &keep);
            if let Some(def) = &mut p.default {
                finalize_expr_types_keep(unifier, &keep, def);
            }
        }
        for r in &mut m.returns {
            r.ty = default_proxy_except(&unifier.resolve(&r.ty), &keep);
        }
        for s in &mut m.requires {
            finalize_expr_types_keep(unifier, &keep, &mut s.expr);
        }
        for s in &mut m.ensures {
            finalize_expr_types_keep(unifier, &keep, &mut s.expr);
        }
        for r in &mut m.reads {
            finalize_expr_types_keep(unifier, &keep, r);
        }
        for md in &mut m.modifies {
            finalize_expr_types_keep(unifier, &keep, md);
        }
        for d in &mut m.decreases {
            if let TypedDecreases::Expr(e) = d {
                finalize_expr_types_keep(unifier, &keep, e);
            }
        }
        if let Some(stmts) = &mut m.body {
            for s in stmts {
                finalize_stmt_types_keep(unifier, &keep, s);
            }
        }
    }
}

fn collect_proxy_ids(ty: &Ty, out: &mut std::collections::HashSet<u32>) {
    match ty {
        Ty::Proxy(id) => {
            out.insert(*id);
        }
        _ => {
            let _ = ty.map_children(&mut |c| {
                collect_proxy_ids(c, out);
                c.clone()
            });
        }
    }
}

fn default_proxy_except(ty: &Ty, keep: &std::collections::HashSet<u32>) -> Ty {
    match ty {
        Ty::Proxy(id) if !keep.contains(id) => Ty::Int,
        Ty::Proxy(_) => ty.clone(),
        _ => ty.map_children(&mut |c| default_proxy_except(c, keep)),
    }
}

fn default_proxy(ty: &Ty) -> Ty {
    default_proxy_except(ty, &std::collections::HashSet::new())
}

fn finalize_expr_types(unifier: &model::unify::TypeUnifier, expr: &mut TypedExpr) {
    finalize_expr_types_keep(unifier, &std::collections::HashSet::new(), expr);
}

#[allow(clippy::too_many_lines)]
fn finalize_expr_types_keep(
    unifier: &model::unify::TypeUnifier,
    keep: &std::collections::HashSet<u32>,
    expr: &mut TypedExpr,
) {
    expr.ty = default_proxy_except(&unifier.resolve(&expr.ty), keep);
    match &mut expr.kind {
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs) => {
            for x in xs {
                finalize_expr_types_keep(unifier, keep, x);
            }
        }
        TypedExprKind::DatatypeCtor {
            type_args, args, ..
        }
        | TypedExprKind::NewObject {
            type_args, args, ..
        } => {
            for ta in type_args {
                *ta = default_proxy_except(&unifier.resolve(ta), keep);
            }
            for x in args {
                finalize_expr_types_keep(unifier, keep, x);
            }
        }
        TypedExprKind::Cast { expr: e, to } => {
            *to = default_proxy_except(&unifier.resolve(to), keep);
            finalize_expr_types_keep(unifier, keep, e);
        }
        TypedExprKind::IsType { expr: e, target } => {
            *target = default_proxy_except(&unifier.resolve(target), keep);
            finalize_expr_types_keep(unifier, keep, e);
        }
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cardinality(e)
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e) => finalize_expr_types_keep(unifier, keep, e),
        TypedExprKind::Binary { left, right, .. } => {
            finalize_expr_types_keep(unifier, keep, left);
            finalize_expr_types_keep(unifier, keep, right);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            finalize_expr_types_keep(unifier, keep, k);
            finalize_expr_types_keep(unifier, keep, left);
            finalize_expr_types_keep(unifier, keep, right);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            finalize_expr_types_keep(unifier, keep, first);
            for (_, r) in ops {
                finalize_expr_types_keep(unifier, keep, r);
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            finalize_expr_types_keep(unifier, keep, len);
            finalize_expr_types_keep(unifier, keep, init);
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                finalize_expr_types_keep(unifier, keep, k);
                finalize_expr_types_keep(unifier, keep, v);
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
                b.ty = default_proxy_except(&unifier.resolve(&b.ty), keep);
            }
            if let Some(r) = range {
                finalize_expr_types_keep(unifier, keep, r);
            }
            if let Some(t) = term {
                finalize_expr_types_keep(unifier, keep, t);
            }
            if let Some(v) = map_val {
                finalize_expr_types_keep(unifier, keep, v);
            }
            for tg in triggers {
                for t in tg {
                    finalize_expr_types_keep(unifier, keep, t);
                }
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            finalize_expr_types_keep(unifier, keep, receiver);
            for (_, v) in updates {
                finalize_expr_types_keep(unifier, keep, v);
            }
        }
        TypedExprKind::FunctionCall {
            type_args,
            receiver,
            prefix_k,
            args,
            ..
        } => {
            for t in type_args {
                *t = default_proxy_except(&unifier.resolve(t), keep);
            }
            if let Some(r) = receiver {
                finalize_expr_types_keep(unifier, keep, r);
            }
            if let Some(k) = prefix_k {
                finalize_expr_types_keep(unifier, keep, k);
            }
            for a in args {
                finalize_expr_types_keep(unifier, keep, a);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            finalize_expr_types_keep(unifier, keep, callee);
            for a in args {
                finalize_expr_types_keep(unifier, keep, a);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            finalize_expr_types_keep(unifier, keep, receiver);
            for i in indices {
                finalize_expr_types_keep(unifier, keep, i);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            finalize_expr_types_keep(unifier, keep, receiver);
            finalize_expr_types_keep(unifier, keep, index);
            finalize_expr_types_keep(unifier, keep, value);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            finalize_expr_types_keep(unifier, keep, receiver);
            if let Some(s) = start {
                finalize_expr_types_keep(unifier, keep, s);
            }
            if let Some(e) = end {
                finalize_expr_types_keep(unifier, keep, e);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            finalize_expr_types_keep(unifier, keep, cond);
            finalize_expr_types_keep(unifier, keep, then_branch);
            finalize_expr_types_keep(unifier, keep, else_branch);
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for v in vars {
                v.ty = default_proxy_except(&unifier.resolve(&v.ty), keep);
            }
            for r in rhs {
                finalize_expr_types_keep(unifier, keep, r);
            }
            finalize_expr_types_keep(unifier, keep, body);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            finalize_expr_types_keep(unifier, keep, scrutinee);
            for c in cases {
                finalize_pattern_types_keep(unifier, keep, &mut c.pattern);
                finalize_expr_types_keep(unifier, keep, &mut c.body);
            }
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            triggers,
            ..
        } => {
            for b in binders {
                b.ty = default_proxy_except(&unifier.resolve(&b.ty), keep);
            }
            if let Some(r) = range {
                finalize_expr_types_keep(unifier, keep, r);
            }
            finalize_expr_types_keep(unifier, keep, body);
            for tg in triggers {
                for t in tg {
                    finalize_expr_types_keep(unifier, keep, t);
                }
            }
        }
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            body,
            ..
        } => {
            for p in params {
                p.ty = default_proxy_except(&unifier.resolve(&p.ty), keep);
            }
            for r in requires {
                finalize_expr_types_keep(unifier, keep, r);
            }
            for r in reads {
                finalize_expr_types_keep(unifier, keep, r);
            }
            finalize_expr_types_keep(unifier, keep, body);
        }
        TypedExprKind::StmtExpr { stmt, expr } => {
            finalize_stmt_types_keep(unifier, keep, stmt);
            finalize_expr_types_keep(unifier, keep, expr);
        }
        TypedExprKind::FieldRead { receiver, .. } | TypedExprKind::ArrayLength { receiver, .. } => {
            finalize_expr_types_keep(unifier, keep, receiver);
        }
        TypedExprKind::NewArray {
            elem_ty,
            dims,
            init,
        } => {
            *elem_ty = default_proxy_except(&unifier.resolve(elem_ty), keep);
            for d in dims {
                finalize_expr_types_keep(unifier, keep, d);
            }
            if let Some(i) = init {
                finalize_expr_types_keep(unifier, keep, i);
            }
        }
        TypedExprKind::Unchanged { exprs, .. } => {
            for e in exprs {
                finalize_expr_types_keep(unifier, keep, e);
            }
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            if let Some(r) = receiver {
                finalize_expr_types_keep(unifier, keep, r);
            }
            for i in indices {
                finalize_expr_types_keep(unifier, keep, i);
            }
        }
        TypedExprKind::ConstRef(_, _, Some(r)) => finalize_expr_types_keep(unifier, keep, r),
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Local(_, _)
        | TypedExprKind::ConstRef(_, _, None)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Error
        | TypedExprKind::Unreachable => {}
    }
}

fn finalize_pattern_types_keep(
    unifier: &model::unify::TypeUnifier,
    keep: &std::collections::HashSet<u32>,
    pat: &mut TypedPattern,
) {
    match pat {
        TypedPattern::Wildcard(t, _) => *t = default_proxy_except(&unifier.resolve(t), keep),
        TypedPattern::Var(v) => v.ty = default_proxy_except(&unifier.resolve(&v.ty), keep),
        TypedPattern::Lit(e) => finalize_expr_types_keep(unifier, keep, e),
        TypedPattern::Ctor {
            type_args,
            args,
            ty,
            ..
        } => {
            *ty = default_proxy_except(&unifier.resolve(ty), keep);
            for ta in type_args {
                *ta = default_proxy_except(&unifier.resolve(ta), keep);
            }
            for a in args {
                finalize_pattern_types_keep(unifier, keep, a);
            }
        }
        TypedPattern::Tuple { elems, ty, .. } => {
            *ty = default_proxy_except(&unifier.resolve(ty), keep);
            for e in elems {
                finalize_pattern_types_keep(unifier, keep, e);
            }
        }
        TypedPattern::Or {
            left, right, ty, ..
        } => {
            *ty = default_proxy_except(&unifier.resolve(ty), keep);
            finalize_pattern_types_keep(unifier, keep, left);
            finalize_pattern_types_keep(unifier, keep, right);
        }
    }
}

fn finalize_assign_lhs_types_keep(
    unifier: &model::unify::TypeUnifier,
    keep: &std::collections::HashSet<u32>,
    lhs: &mut TypedAssignLhs,
) {
    match lhs {
        TypedAssignLhs::Local(_, _, t, _) => {
            *t = default_proxy_except(&unifier.resolve(t), keep);
        }
        TypedAssignLhs::Field { receiver, ty, .. } => {
            finalize_expr_types_keep(unifier, keep, receiver);
            *ty = default_proxy_except(&unifier.resolve(ty), keep);
        }
        TypedAssignLhs::Index {
            receiver,
            indices,
            ty,
            ..
        } => {
            finalize_expr_types_keep(unifier, keep, receiver);
            for i in indices {
                finalize_expr_types_keep(unifier, keep, i);
            }
            *ty = default_proxy_except(&unifier.resolve(ty), keep);
        }
    }
}

#[allow(clippy::too_many_lines)]
fn finalize_stmt_types_keep(
    unifier: &model::unify::TypeUnifier,
    keep: &std::collections::HashSet<u32>,
    stmt: &mut TypedStmt,
) {
    match &mut stmt.kind {
        TypedStmtKind::Block(xs) => {
            for s in xs {
                finalize_stmt_types_keep(unifier, keep, s);
            }
        }
        TypedStmtKind::Opaque { ensures, body } => {
            for s in ensures {
                finalize_expr_types_keep(unifier, keep, &mut s.expr);
            }
            for s in body {
                finalize_stmt_types_keep(unifier, keep, s);
            }
        }
        TypedStmtKind::VarDecl { vars, init } => {
            for v in vars {
                v.ty = default_proxy_except(&unifier.resolve(&v.ty), keep);
            }
            if let Some(TypedVarInit::Assign(rs)) = init {
                for r in rs {
                    if let TypedAssignRhs::Expr(e) = r {
                        finalize_expr_types_keep(unifier, keep, e);
                    }
                }
            } else if let Some(TypedVarInit::SuchThat { predicate: e, .. }) = init {
                finalize_expr_types_keep(unifier, keep, e);
            }
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            for l in lhs {
                finalize_assign_lhs_types_keep(unifier, keep, l);
            }
            for r in rhs {
                if let TypedAssignRhs::Expr(e) = r {
                    finalize_expr_types_keep(unifier, keep, e);
                }
            }
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            for l in lhs {
                finalize_assign_lhs_types_keep(unifier, keep, l);
            }
            finalize_expr_types_keep(unifier, keep, predicate);
        }
        TypedStmtKind::MethodCall {
            type_args,
            receiver,
            prefix_k,
            args,
            outs,
            ..
        } => {
            for t in type_args {
                *t = default_proxy_except(&unifier.resolve(t), keep);
            }
            if let Some(r) = receiver {
                finalize_expr_types_keep(unifier, keep, r);
            }
            if let Some(k) = prefix_k {
                finalize_expr_types_keep(unifier, keep, k);
            }
            for a in args {
                finalize_expr_types_keep(unifier, keep, a);
            }
            for o in outs {
                finalize_assign_lhs_types_keep(unifier, keep, o);
            }
        }
        TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e, .. }
        | TypedStmtKind::AssumeWf { expr: e } => {
            finalize_expr_types_keep(unifier, keep, e);
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                finalize_expr_types_keep(unifier, keep, c);
            }
            for s in then_branch {
                finalize_stmt_types_keep(unifier, keep, s);
            }
            if let Some(el) = else_branch {
                finalize_stmt_types_keep(unifier, keep, el);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                finalize_expr_types_keep(unifier, keep, g);
                for s in b {
                    finalize_stmt_types_keep(unifier, keep, s);
                }
            }
        }
        TypedStmtKind::While {
            cond,
            invariants,
            decreases,
            modifies,
            body,
        } => {
            if let Some(c) = cond {
                finalize_expr_types_keep(unifier, keep, c);
            }
            for i in invariants {
                finalize_expr_types_keep(unifier, keep, &mut i.expr);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    finalize_expr_types_keep(unifier, keep, e);
                }
            }
            for m in modifies {
                finalize_expr_types_keep(unifier, keep, m);
            }
            if let Some(b) = body {
                for s in b {
                    finalize_stmt_types_keep(unifier, keep, s);
                }
            }
        }
        TypedStmtKind::For {
            var,
            start,
            end,
            invariants,
            decreases,
            modifies,
            body,
            ..
        } => {
            var.ty = default_proxy_except(&unifier.resolve(&var.ty), keep);
            finalize_expr_types_keep(unifier, keep, start);
            if let Some(e) = end {
                finalize_expr_types_keep(unifier, keep, e);
            }
            for i in invariants {
                finalize_expr_types_keep(unifier, keep, &mut i.expr);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    finalize_expr_types_keep(unifier, keep, e);
                }
            }
            for m in modifies {
                finalize_expr_types_keep(unifier, keep, m);
            }
            if let Some(b) = body {
                for s in b {
                    finalize_stmt_types_keep(unifier, keep, s);
                }
            }
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            finalize_expr_types_keep(unifier, keep, scrutinee);
            for c in cases {
                finalize_pattern_types_keep(unifier, keep, &mut c.pattern);
                for s in &mut c.body {
                    finalize_stmt_types_keep(unifier, keep, s);
                }
            }
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            finalize_expr_types_keep(unifier, keep, expr);
            if let Some(b) = by_block {
                for s in b {
                    finalize_stmt_types_keep(unifier, keep, s);
                }
            }
        }
        TypedStmtKind::Expect { expr, msg } => {
            finalize_expr_types_keep(unifier, keep, expr);
            if let Some(m) = msg {
                finalize_expr_types_keep(unifier, keep, m);
            }
        }
        TypedStmtKind::Calc {
            default_op_k,
            lines,
            ..
        } => {
            if let Some(k) = default_op_k {
                finalize_expr_types_keep(unifier, keep, k);
            }
            for l in lines {
                finalize_expr_types_keep(unifier, keep, &mut l.expr);
                if let Some(k) = &mut l.op_k {
                    finalize_expr_types_keep(unifier, keep, k);
                }
                for h in &mut l.hints {
                    for s in h {
                        finalize_stmt_types_keep(unifier, keep, s);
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
            for b in binders {
                b.ty = default_proxy_except(&unifier.resolve(&b.ty), keep);
            }
            if let Some(r) = range {
                finalize_expr_types_keep(unifier, keep, r);
            }
            for e in ensures {
                finalize_expr_types_keep(unifier, keep, e);
            }
            if let Some(b) = body {
                for s in b {
                    finalize_stmt_types_keep(unifier, keep, s);
                }
            }
        }
        TypedStmtKind::Return { values } => {
            for v in values {
                finalize_expr_types_keep(unifier, keep, v);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            finalize_stmt_types_keep(unifier, keep, inner);
        }
        TypedStmtKind::Print(args) | TypedStmtKind::Yield(args) => {
            for a in args {
                finalize_expr_types_keep(unifier, keep, a);
            }
        }
        TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => {}
    }
}

#[cfg(test)]
mod tests {
    use bayleaf_core::SourceMap;
    use bayleaf_syntax::load_program_with_includes;

    use super::*;

    #[test]
    fn resolves_option_match_and_recursive_fn() {
        let src = r"
datatype Option<T> = None | Some(value: T)
function UnwrapOr(x: Option<int>, d: int): int {
  match x {
    case None => d
    case Some(v) => v
  }
}
lemma Test(x: Option<int>)
  ensures x.Some? ==> UnwrapOr(x, 0) == x.value
{}
";
        let opts = DafnyOptions::default();
        let mut sm = SourceMap::new();
        let loaded = load_program_with_includes(&mut sm, &[], Some(src.to_owned()), &opts);
        assert_eq!(loaded.diagnostics, Vec::new());
        let resolved = resolve_units(&loaded.units, &opts).expect("must resolve");
        assert_eq!(resolved.datatypes.len(), 1);
        assert_eq!(resolved.functions.len(), 1);
        assert_eq!(resolved.methods.len(), 1);
    }

    #[test]
    fn reports_unresolved_identifier() {
        let src = "function Foo(): int { missing_var }";
        let opts = DafnyOptions::default();
        let mut sm = SourceMap::new();
        let loaded = load_program_with_includes(&mut sm, &[], Some(src.to_owned()), &opts);
        let err = resolve_units(&loaded.units, &opts).expect_err("must fail");
        assert_ne!(err, Vec::new());
    }
}
