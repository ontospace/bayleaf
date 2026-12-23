use std::collections::HashSet;

use bayleaf_core::Span;
use bayleaf_syntax::{BinOp, CompKind, Expr, Ident, Pattern, QuantKind, TypeExpr, UnOp};

use crate::model::hir::{
    MapMemberKind, ResolvedProgram, TypeParamHir, TypedExpr, TypedExprKind, TypedMatchCaseExpr,
    TypedPattern, VarDeclHir,
};
use crate::model::scope::{
    DeferredMemberCheck, LocalBinding, LocalScope, ResolverCtx, TypeDef, ValueDef,
};
use crate::model::types::{DefId, LocalId, Ty};
use crate::passes::decl_resolve::resolve_type_expr;

fn apply_mod_opaque_substs(ctx: &ResolverCtx, mod_idx: usize, ty: &Ty) -> Ty {
    let m = &ctx.modules[mod_idx];
    let t = if m.opaque_subst.is_empty() {
        ty.clone()
    } else {
        ty.substitute_opaques(&m.opaque_subst)
    };
    if m.param_opaque_subst.is_empty() {
        t
    } else {
        t.substitute_param_opaques(&m.param_opaque_subst)
    }
}

pub fn resolve_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    expr: &Expr,
    expected: Option<&Ty>,
) -> TypedExpr {
    let mut resolved = resolve_expr_inner(ctx, scope, expr, expected);
    let has_opaque = !ctx.modules[scope.mod_idx].opaque_subst.is_empty()
        || !ctx.modules[scope.mod_idx].param_opaque_subst.is_empty();
    if has_opaque {
        resolved.ty = apply_mod_opaque_substs(ctx, scope.mod_idx, &resolved.ty);
    }
    if let Some(exp) = expected {
        let exp_subst_owned;
        let exp_subst = if has_opaque {
            exp_subst_owned = apply_mod_opaque_substs(ctx, scope.mod_idx, exp);
            &exp_subst_owned
        } else {
            exp
        };
        if !ctx.unifier.unify(&resolved.ty, exp_subst) {
            let got = ctx.unifier.resolve(&resolved.ty);
            let want = ctx.unifier.resolve(exp_subst);
            if !matches!(got, Ty::Error | Ty::Proxy(_))
                && !matches!(want, Ty::Error | Ty::Proxy(_))
                && !is_assignable_subtype_opts(ctx.type_system_refresh, &ctx.program, &got, &want)
            {
                ctx.error(
                    resolved.span,
                    format!("type mismatch: expected '{want}', got '{got}'"),
                );
            }
        }
    }
    TypedExpr {
        kind: resolved.kind,
        ty: ctx.unifier.resolve(&resolved.ty),
        span: resolved.span,
    }
}

fn is_assignable_subtype_opts(
    type_system_refresh: bool,
    program: &ResolvedProgram,
    got: &Ty,
    want: &Ty,
) -> bool {
    if !type_system_refresh
        && matches!(
            got.unwrap_subset_base(),
            Ty::Datatype { .. } | Ty::Opaque { .. }
        )
        && matches!(want.unwrap_subset_base(), Ty::Trait { .. })
    {
        return false;
    }
    if is_assignable_subtype(program, got, want) {
        return true;
    }
    if !type_system_refresh {
        match (got.unwrap_subset_base(), want.unwrap_subset_base()) {
            (Ty::Trait { .. }, Ty::Trait { .. })
            | (Ty::Object { .. }, Ty::Class { .. } | Ty::Trait { .. } | Ty::Array { .. }) => {
                return true;
            }
            (Ty::Trait { id, .. }, Ty::Class { .. }) => {
                return crate::passes::pretype::implements_trait(program, want, *id);
            }
            (Ty::Seq(a), Ty::Seq(b))
            | (Ty::Set(a), Ty::Set(b))
            | (Ty::ISet(a), Ty::ISet(b))
            | (Ty::MultiSet(a), Ty::MultiSet(b)) => {
                return is_assignable_subtype_opts(false, program, a, b)
                    || is_assignable_subtype_opts(false, program, b, a);
            }
            _ => {}
        }
    } else if let (
        Ty::Array {
            dims: d1, elem: e1, ..
        },
        Ty::Array {
            dims: d2, elem: e2, ..
        },
    ) = (got, want)
    {
        return d1 == d2
            && (e1 == e2
                || (is_assignable_subtype(program, e1, e2)
                    && is_assignable_subtype(program, e2, e1)));
    }
    false
}

fn type_args_compatible(
    program: &ResolvedProgram,
    tps: &[TypeParamHir],
    got_args: &[Ty],
    want_args: &[Ty],
) -> bool {
    got_args.len() == want_args.len()
        && got_args
            .iter()
            .zip(want_args.iter())
            .enumerate()
            .all(|(i, (x, y))| {
                if matches!(x, Ty::Proxy(_) | Ty::Error) || matches!(y, Ty::Proxy(_) | Ty::Error) {
                    return true;
                }
                let v = tps
                    .get(i)
                    .and_then(|tp| program.type_param_variances.get(&tp.id).copied())
                    .unwrap_or(bayleaf_syntax::TypeVariance::Nonvariant);
                match v {
                    bayleaf_syntax::TypeVariance::Covariant
                    | bayleaf_syntax::TypeVariance::Contravariant => {
                        is_assignable_subtype(program, x, y) || is_assignable_subtype(program, y, x)
                    }
                    bayleaf_syntax::TypeVariance::Invariant
                    | bayleaf_syntax::TypeVariance::Nonvariant => {
                        x == y
                            || (is_assignable_subtype(program, x, y)
                                && is_assignable_subtype(program, y, x))
                    }
                }
            })
}

fn same_refined_def(program: &ResolvedProgram, a: DefId, b: DefId) -> bool {
    if a == b {
        return true;
    }
    let mut cur = a;
    for _ in 0..8 {
        if let Some(&p) = program.refined_type_parents.get(&cur) {
            if p == b {
                return true;
            }
            cur = p;
        } else {
            break;
        }
    }
    let mut cur = b;
    for _ in 0..8 {
        if let Some(&p) = program.refined_type_parents.get(&cur) {
            if p == a {
                return true;
            }
            cur = p;
        } else {
            break;
        }
    }
    false
}

fn is_assignable_compound(program: &ResolvedProgram, got: &Ty, want: &Ty) -> Option<bool> {
    let res = match (got, want) {
        (Ty::Seq(a), Ty::Seq(b))
        | (Ty::Set(a), Ty::Set(b))
        | (Ty::ISet(a), Ty::ISet(b))
        | (Ty::MultiSet(a), Ty::MultiSet(b)) => {
            is_assignable_subtype(program, a, b) || is_assignable_subtype(program, b, a)
        }
        (Ty::Map(k1, v1), Ty::Map(k2, v2)) | (Ty::IMap(k1, v1), Ty::IMap(k2, v2)) => {
            (is_assignable_subtype(program, k1, k2) || is_assignable_subtype(program, k2, k1))
                && (is_assignable_subtype(program, v1, v2)
                    || is_assignable_subtype(program, v2, v1))
        }
        (
            Ty::Datatype {
                id: id1, args: a1, ..
            },
            Ty::Datatype {
                id: id2, args: a2, ..
            },
        ) if same_refined_def(program, *id1, *id2) && a1.len() == a2.len() => {
            let tps = program
                .datatypes
                .iter()
                .find(|d| d.id == *id1)
                .map_or(&[][..], |d| d.type_params.as_slice());
            type_args_compatible(program, tps, a1, a2)
        }
        (
            Ty::Arrow {
                params: p1,
                ret: r1,
                ..
            },
            Ty::Arrow {
                params: p2,
                ret: r2,
                ..
            },
        ) if p1.len() == p2.len() => {
            p1.iter().zip(p2.iter()).all(|(x, y)| {
                is_assignable_subtype(program, x, y) || is_assignable_subtype(program, y, x)
            }) && is_assignable_subtype(program, r1, r2)
        }
        (
            Ty::Class {
                id: id1, args: a1, ..
            },
            Ty::Class {
                id: id2, args: a2, ..
            },
        ) => {
            if !same_refined_def(program, *id1, *id2) {
                return Some(false);
            }
            let tps = program
                .classes
                .iter()
                .find(|c| c.id == *id1)
                .map_or(&[][..], |c| c.type_params.as_slice());
            type_args_compatible(program, tps, a1, a2)
        }
        (
            Ty::Trait {
                id: id1, args: a1, ..
            },
            Ty::Trait {
                id: id2, args: a2, ..
            },
        ) if same_refined_def(program, *id1, *id2) => {
            let tps = program
                .traits
                .iter()
                .find(|t| t.id == *id1)
                .map_or(&[][..], |t| t.type_params.as_slice());
            type_args_compatible(program, tps, a1, a2)
        }
        (Ty::Newtype { id: id1, .. }, Ty::Newtype { id: id2, .. })
            if same_refined_def(program, *id1, *id2) =>
        {
            true
        }
        (
            Ty::Array {
                dims: d1, elem: e1, ..
            },
            Ty::Array {
                dims: d2, elem: e2, ..
            },
        ) => d1 == d2 && e1 == e2,
        _ => return None,
    };
    Some(res)
}

#[must_use]
pub fn is_assignable_subtype(program: &ResolvedProgram, got: &Ty, want: &Ty) -> bool {
    if got == want || matches!(got, Ty::Error) || matches!(want, Ty::Error) {
        return true;
    }
    if let Some(res) = is_assignable_compound(program, got, want) {
        return res;
    }
    match (got, want) {
        (Ty::Nat, Ty::Int) | (Ty::Int, Ty::Nat) => true,
        (Ty::Bool, Ty::Newtype { base, .. }) | (Ty::Newtype { base, .. }, Ty::Bool)
            if matches!(base.unwrap_newtype_and_subset_base(), Ty::Bool) =>
        {
            true
        }
        (Ty::Char, Ty::Newtype { base, .. }) | (Ty::Newtype { base, .. }, Ty::Char)
            if matches!(base.unwrap_newtype_and_subset_base(), Ty::Char) =>
        {
            true
        }
        (Ty::Subset { base, .. }, _) if is_assignable_subtype(program, base, want) => true,
        (_, Ty::Subset { base, .. }) if is_assignable_subtype(program, got, base) => true,
        (Ty::TypeParam { id, .. }, _) => program.type_param_bounds.get(id).is_some_and(|bounds| {
            bounds
                .iter()
                .any(|b| is_assignable_subtype(program, b, want))
        }),
        (_, Ty::Trait { id, .. }) => crate::passes::pretype::implements_trait(program, got, *id),
        (_, Ty::Object { .. }) => matches!(
            got,
            Ty::Class { .. } | Ty::Trait { .. } | Ty::Array { .. } | Ty::Object { .. }
        ),
        _ => false,
    }
}

fn push_substituted_extends(
    tps: &[TypeParamHir],
    args: &[Ty],
    extends: &[Ty],
    work: &mut std::collections::VecDeque<Ty>,
) {
    let map: Vec<(u32, Ty)> = tps
        .iter()
        .map(|tp| tp.id)
        .zip(args.iter().cloned())
        .collect();
    for ext in extends {
        work.push_back(ext.substitute_params(&map));
    }
}

fn collect_implemented_traits(
    program: &ResolvedProgram,
    ty: &Ty,
) -> (Vec<(DefId, String, Vec<Ty>)>, bool) {
    let mut visited: std::collections::HashSet<DefId> = std::collections::HashSet::new();
    let mut work: std::collections::VecDeque<Ty> = std::collections::VecDeque::new();
    let mut out: Vec<(DefId, String, Vec<Ty>)> = Vec::new();
    let mut nullable = false;

    match ty.unwrap_subset_base() {
        Ty::Trait {
            id,
            name,
            args,
            nullable: n,
        } => {
            nullable = *n;
            work.push_back(Ty::Trait {
                id: *id,
                name: name.clone(),
                args: args.clone(),
                nullable: false,
            });
        }
        Ty::Class {
            id,
            args,
            nullable: n,
            ..
        } => {
            nullable = *n;
            if let Some(cl) = program.classes.iter().find(|c| c.id == *id) {
                push_substituted_extends(&cl.type_params, args, &cl.extends, &mut work);
            }
        }
        Ty::Datatype { id, args, .. } => {
            if let Some(d) = program.datatypes.iter().find(|d| d.id == *id) {
                push_substituted_extends(&d.type_params, args, &d.extends, &mut work);
            }
        }
        Ty::Newtype { id, .. } => {
            if let Some(n) = program.newtypes.iter().find(|n| n.id == *id) {
                for ext in &n.extends {
                    work.push_back(ext.clone());
                }
            }
        }
        Ty::Opaque { id, args, .. } => {
            if let Some(o) = program.opaques.iter().find(|o| o.id == *id) {
                push_substituted_extends(&o.type_params, args, &o.extends, &mut work);
            }
        }
        _ => {}
    }

    while let Some(cur) = work.pop_front() {
        if let Ty::Trait { id, name, args, .. } = cur.unwrap_subset_base()
            && visited.insert(*id)
        {
            out.push((*id, name.clone(), args.clone()));
            if let Some(tr) = program.traits.iter().find(|t| t.id == *id) {
                push_substituted_extends(&tr.type_params, args, &tr.extends, &mut work);
            }
        }
    }

    (out, nullable)
}

enum CommonTraitJoin {
    Unique(DefId, String, Vec<Ty>, bool),
    Ambiguous,
    None,
}

fn find_common_trait_join(program: &ResolvedProgram, a: &Ty, b: &Ty) -> CommonTraitJoin {
    let (traits_a, n1) = collect_implemented_traits(program, a);
    let common: Vec<(DefId, String, Vec<Ty>)> = traits_a
        .into_iter()
        .filter(|(tid, _, _)| crate::passes::pretype::implements_trait(program, b, *tid))
        .collect();
    if common.is_empty() {
        return CommonTraitJoin::None;
    }
    let minimal: Vec<(DefId, String, Vec<Ty>)> = common
        .iter()
        .filter(|(tid, _, _)| {
            !common.iter().any(|(other_id, other_name, other_args)| {
                other_id != tid
                    && crate::passes::pretype::implements_trait(
                        program,
                        &Ty::Trait {
                            id: *other_id,
                            name: other_name.clone(),
                            args: other_args.clone(),
                            nullable: false,
                        },
                        *tid,
                    )
            })
        })
        .cloned()
        .collect();
    match minimal.len().cmp(&1) {
        std::cmp::Ordering::Equal => {
            let mut it = minimal.into_iter();
            if let Some((tid, name, args)) = it.next() {
                return CommonTraitJoin::Unique(tid, name, args, n1);
            }
            CommonTraitJoin::None
        }
        std::cmp::Ordering::Greater => CommonTraitJoin::Ambiguous,
        std::cmp::Ordering::Less => CommonTraitJoin::None,
    }
}

#[must_use]
pub fn common_supertype(program: &ResolvedProgram, a: &Ty, b: &Ty) -> Option<Ty> {
    if is_assignable_subtype(program, a, b) {
        return Some(b.clone());
    }
    if is_assignable_subtype(program, b, a) {
        return Some(a.clone());
    }
    match find_common_trait_join(program, a, b) {
        CommonTraitJoin::Unique(tid, name, args, n1) => {
            let n2 = matches!(
                b,
                Ty::Class { nullable: true, .. }
                    | Ty::Trait { nullable: true, .. }
                    | Ty::Array { nullable: true, .. }
                    | Ty::Object { nullable: true }
            );
            return Some(Ty::Trait {
                id: tid,
                name,
                args,
                nullable: n1 || n2,
            });
        }
        CommonTraitJoin::Ambiguous => return None,
        CommonTraitJoin::None => {}
    }
    let is_ref = |t: &Ty| {
        matches!(
            t,
            Ty::Class { .. } | Ty::Trait { .. } | Ty::Array { .. } | Ty::Object { .. }
        )
    };
    if is_ref(a) && is_ref(b) {
        let null = matches!(
            a,
            Ty::Class { nullable: true, .. }
                | Ty::Trait { nullable: true, .. }
                | Ty::Array { nullable: true, .. }
                | Ty::Object { nullable: true }
        ) || matches!(
            b,
            Ty::Class { nullable: true, .. }
                | Ty::Trait { nullable: true, .. }
                | Ty::Array { nullable: true, .. }
                | Ty::Object { nullable: true }
        );
        return Some(Ty::Object { nullable: null });
    }
    match (a.unwrap_subset_base(), b.unwrap_subset_base()) {
        (Ty::Seq(x), Ty::Seq(y)) => common_supertype(program, x, y).map(|t| Ty::Seq(Box::new(t))),
        (Ty::Set(x), Ty::Set(y)) => common_supertype(program, x, y).map(|t| Ty::Set(Box::new(t))),
        (Ty::ISet(x), Ty::ISet(y)) => {
            common_supertype(program, x, y).map(|t| Ty::ISet(Box::new(t)))
        }
        (Ty::MultiSet(x), Ty::MultiSet(y)) => {
            common_supertype(program, x, y).map(|t| Ty::MultiSet(Box::new(t)))
        }
        _ => None,
    }
}

fn coerce_int_lit_ty(expected: Option<&Ty>, unifier: &mut crate::model::unify::TypeUnifier) -> Ty {
    match expected.map(|t| unifier.resolve(t)) {
        Some(Ty::Proxy(_)) | None => unifier.fresh_int_proxy(),
        Some(Ty::BitVec(w)) => Ty::BitVec(w),
        Some(Ty::Ordinal) => Ty::Ordinal,
        Some(Ty::Nat) => Ty::Nat,
        Some(ref nt @ Ty::Newtype { ref base, .. })
            if matches!(
                base.unwrap_newtype_and_subset_base(),
                Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal | Ty::Proxy(_)
            ) =>
        {
            nt.clone()
        }
        Some(ref sub @ Ty::Subset { ref base, .. })
            if matches!(
                base.unwrap_newtype_and_subset_base(),
                Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal | Ty::Proxy(_)
            ) =>
        {
            sub.clone()
        }
        _ => Ty::Int,
    }
}

fn coerce_real_lit_ty(expected: Option<&Ty>, unifier: &crate::model::unify::TypeUnifier) -> Ty {
    match expected.map(|t| unifier.resolve(t)) {
        Some(ref nt @ Ty::Newtype { ref base, .. })
            if matches!(base.unwrap_newtype_and_subset_base(), Ty::Real) =>
        {
            nt.clone()
        }
        Some(ref sub @ Ty::Subset { ref base, .. })
            if matches!(base.unwrap_newtype_and_subset_base(), Ty::Real) =>
        {
            sub.clone()
        }
        _ => Ty::Real,
    }
}

fn coerce_bool_lit_ty(expected: Option<&Ty>, unifier: &crate::model::unify::TypeUnifier) -> Ty {
    match expected.map(|t| unifier.resolve(t)) {
        Some(ref nt @ Ty::Newtype { ref base, .. })
            if matches!(base.unwrap_newtype_and_subset_base(), Ty::Bool) =>
        {
            nt.clone()
        }
        Some(ref sub @ Ty::Subset { ref base, .. })
            if matches!(base.unwrap_newtype_and_subset_base(), Ty::Bool) =>
        {
            sub.clone()
        }
        _ => Ty::Bool,
    }
}

fn coerce_char_lit_ty(expected: Option<&Ty>, unifier: &crate::model::unify::TypeUnifier) -> Ty {
    match expected.map(|t| unifier.resolve(t)) {
        Some(ref nt @ Ty::Newtype { ref base, .. })
            if matches!(base.unwrap_newtype_and_subset_base(), Ty::Char) =>
        {
            nt.clone()
        }
        Some(ref sub @ Ty::Subset { ref base, .. })
            if matches!(base.unwrap_newtype_and_subset_base(), Ty::Char) =>
        {
            sub.clone()
        }
        _ => Ty::Char,
    }
}

fn is_numeric_lit_expr(expr: &Expr) -> bool {
    match expr {
        Expr::IntLit(_, _) | Expr::RealLit(_, _) => true,
        Expr::Unary {
            op: UnOp::Neg,
            expr,
            ..
        } => is_numeric_lit_expr(expr),
        _ => false,
    }
}

fn err_expr(span: Span) -> TypedExpr {
    TypedExpr {
        kind: TypedExprKind::Error,
        ty: Ty::Error,
        span,
    }
}

fn resolve_expr_inner(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    expr: &Expr,
    expected: Option<&Ty>,
) -> TypedExpr {
    match expr {
        Expr::BoolLit(..)
        | Expr::IntLit(..)
        | Expr::RealLit(..)
        | Expr::CharLit(..)
        | Expr::StringLit(..)
        | Expr::Null(_)
        | Expr::This(_)
        | Expr::Wildcard(_) => resolve_atom_expr(ctx, scope, expr, expected),
        Expr::Paren(inner, _) | Expr::NamedArg { value: inner, .. } => {
            resolve_expr_inner(ctx, scope, inner, expected)
        }
        Expr::Ghost(inner, _) => {
            let prev_ghost = scope.in_ghost_or_spec;
            scope.in_ghost_or_spec = true;
            let mut r = resolve_expr_inner(ctx, scope, inner, expected.map(Ty::unwrap_ghost));
            scope.in_ghost_or_spec = prev_ghost;
            if !matches!(r.ty, Ty::Ghost(_)) {
                r.ty = Ty::Ghost(Box::new(r.ty));
            }
            r
        }
        Expr::Ident(ident) => {
            resolve_ident_expr(ctx, scope, &ident.name, &[], ident.span, expected)
        }
        Expr::TypeAppliedIdent {
            ident,
            type_args,
            span,
        } => {
            let targs: Vec<Ty> = type_args
                .iter()
                .map(|t| resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t))
                .collect();
            resolve_ident_expr(ctx, scope, &ident.name, &targs, *span, expected)
        }
        Expr::Tuple(..)
        | Expr::TupleIndex { .. }
        | Expr::SeqDisplay(..)
        | Expr::SeqComprehension { .. }
        | Expr::SetDisplay { .. }
        | Expr::MultisetDisplay { .. }
        | Expr::MapDisplay { .. }
        | Expr::SetComprehension { .. }
        | Expr::Cardinality(..) => resolve_collection_or_tuple_expr(ctx, scope, expr, expected),
        Expr::Unary { op, expr, span } => {
            resolve_unary_expr(ctx, scope, *op, expr, expected, *span)
        }
        Expr::Binary {
            op,
            left,
            right,
            span,
        } => resolve_binary(ctx, scope, *op, left, right, *span, expected),
        Expr::ChainedRel { first, ops, span } => {
            resolve_chained_rel_expr(ctx, scope, first, ops, *span)
        }
        Expr::As { .. }
        | Expr::Is { .. }
        | Expr::Member { .. }
        | Expr::MemLoc { .. }
        | Expr::Index { .. }
        | Expr::IndexUpdate { .. }
        | Expr::MultiIndexUpdate { .. }
        | Expr::Slice { .. }
        | Expr::SubseqLengths { .. }
        | Expr::DatatypeUpdate { .. } => resolve_access_or_cast_expr(ctx, scope, expr, expected),
        Expr::Call {
            callee,
            type_args,
            args,
            span,
        } => resolve_call_expr(ctx, scope, callee, type_args, args, *span, expected),
        Expr::Apply { callee, args, span } => {
            resolve_apply_expr(ctx, scope, callee, args, *span, expected)
        }
        Expr::If { .. }
        | Expr::Let { .. }
        | Expr::Match { .. }
        | Expr::Quantifier { .. }
        | Expr::Lambda { .. }
        | Expr::New { .. } => resolve_control_expr(ctx, scope, expr, expected),
        Expr::Old { .. }
        | Expr::Fresh { .. }
        | Expr::Allocated(..)
        | Expr::Unchanged { .. }
        | Expr::StmtExpr { .. }
        | Expr::PrefixEq { .. }
        | Expr::PrefixCall { .. } => resolve_spec_expr(ctx, scope, expr, expected),
    }
}

fn resolve_collection_or_tuple_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    expr: &Expr,
    expected: Option<&Ty>,
) -> TypedExpr {
    match expr {
        Expr::Tuple(elems, sp) => resolve_tuple_expr(ctx, scope, elems, expected, *sp),
        Expr::TupleIndex {
            receiver,
            index,
            span,
        } => resolve_tuple_index_expr(ctx, scope, receiver, index, expected, *span),
        Expr::SeqDisplay(elems, sp) => resolve_seq_display_expr(ctx, scope, elems, expected, *sp),
        Expr::SeqComprehension { len, init, span } => {
            resolve_seq_comprehension_expr(ctx, scope, len, init, expected, *span)
        }
        Expr::SetDisplay {
            is_iset,
            elems,
            span,
        } => resolve_set_display_expr(ctx, scope, *is_iset, elems, expected, *span),
        Expr::MultisetDisplay { elems, span } => {
            resolve_multiset_display_expr(ctx, scope, elems, expected, *span)
        }
        Expr::MapDisplay {
            is_imap,
            entries,
            span,
        } => resolve_map_display_expr(ctx, scope, *is_imap, entries, expected, *span),
        Expr::SetComprehension {
            kind,
            attrs,
            binders,
            range,
            term,
            map_val,
            span,
        } => resolve_comprehension(
            ctx,
            scope,
            CompSpec {
                kind: *kind,
                attrs,
                binders,
                range: range.as_deref(),
                term: term.as_deref(),
                map_val: map_val.as_deref(),
                span: *span,
            },
            expected,
        ),
        Expr::Cardinality(inner, sp) => {
            let r = resolve_expr(ctx, scope, inner, None);
            let rty = ctx.unifier.resolve(&r.ty);
            if !matches!(
                rty.unwrap_newtype_and_subset_base(),
                Ty::Seq(_)
                    | Ty::Set(_)
                    | Ty::MultiSet(_)
                    | Ty::Map(_, _)
                    | Ty::Error
                    | Ty::Proxy(_)
            ) {
                ctx.error(
                    *sp,
                    format!("size operator expects a collection argument (instead got {rty})"),
                );
            }
            TypedExpr {
                kind: TypedExprKind::Cardinality(Box::new(r)),
                ty: Ty::Nat,
                span: *sp,
            }
        }
        _ => err_expr(Span::dummy()),
    }
}

fn resolve_access_or_cast_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    expr: &Expr,
    expected: Option<&Ty>,
) -> TypedExpr {
    match expr {
        Expr::As { .. } | Expr::Is { .. } => resolve_as_or_is_expr(ctx, scope, expr),
        Expr::Member {
            receiver,
            member,
            type_args,
            span,
        } => resolve_member_expr(
            ctx,
            scope,
            receiver,
            &member.name,
            type_args,
            *span,
            expected,
        ),
        Expr::MemLoc {
            receiver,
            field,
            indices,
            span,
        } => resolve_memloc_expr(
            ctx,
            scope,
            receiver.as_deref(),
            field.as_ref(),
            indices,
            *span,
        ),
        Expr::Index {
            receiver,
            indices,
            span,
        } => resolve_index_expr(ctx, scope, receiver, indices, *span),
        Expr::IndexUpdate {
            receiver,
            index,
            value,
            span,
        } => resolve_index_update_expr(ctx, scope, receiver, index, value, expected, *span),
        Expr::MultiIndexUpdate {
            receiver,
            indices,
            value,
            span,
        } => resolve_multi_index_update_expr(ctx, scope, receiver, indices, value, expected, *span),
        Expr::Slice {
            receiver,
            start,
            end,
            span,
        } => resolve_slice_expr(
            ctx,
            scope,
            receiver,
            start.as_deref(),
            end.as_deref(),
            expected,
            *span,
        ),
        Expr::SubseqLengths {
            receiver,
            lengths,
            span,
            ..
        } => resolve_subseq_lengths_expr(ctx, scope, receiver, lengths, *span),
        Expr::DatatypeUpdate {
            receiver,
            updates,
            span,
        } => resolve_datatype_update_expr(ctx, scope, receiver, updates, expected, *span),
        _ => err_expr(Span::dummy()),
    }
}

fn resolve_as_or_is_expr(ctx: &mut ResolverCtx, scope: &mut LocalScope, expr: &Expr) -> TypedExpr {
    match expr {
        Expr::As { expr, ty, span } => {
            let target = resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, ty);
            let r = resolve_expr(ctx, scope, expr, None);
            TypedExpr {
                kind: TypedExprKind::Cast {
                    expr: Box::new(r),
                    to: target.clone(),
                },
                ty: target,
                span: *span,
            }
        }
        Expr::Is { expr, ty, span } => {
            let target = resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, ty);
            let r = resolve_expr(ctx, scope, expr, None);
            TypedExpr {
                kind: TypedExprKind::IsType {
                    expr: Box::new(r),
                    target,
                },
                ty: Ty::Bool,
                span: *span,
            }
        }
        _ => err_expr(Span::dummy()),
    }
}

fn resolve_control_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    expr: &Expr,
    expected: Option<&Ty>,
) -> TypedExpr {
    match expr {
        Expr::If {
            guard_vars,
            cond,
            then_branch,
            else_branch,
            span,
        } => resolve_if_expr(
            ctx,
            scope,
            IfExprSpec {
                guard_vars,
                cond,
                then_branch,
                else_branch,
                span: *span,
            },
            expected,
        ),
        Expr::Let {
            is_ghost,
            vars,
            is_such_that,
            is_bind,
            rhs,
            body,
            span,
            ..
        } => resolve_let_expr(
            ctx,
            scope,
            LetExprSpec {
                is_ghost: *is_ghost,
                vars,
                is_such_that: *is_such_that,
                is_bind: *is_bind,
                rhs,
                body,
                span: *span,
            },
            expected,
        ),
        Expr::Match {
            scrutinee,
            cases,
            span,
        } => resolve_match_expr(ctx, scope, scrutinee, cases, expected, *span),
        Expr::Quantifier {
            kind,
            attrs,
            binders,
            range,
            body,
            span,
        } => resolve_quantifier(
            ctx,
            scope,
            QuantSpec {
                kind: *kind,
                attrs,
                binders,
                range: range.as_deref(),
                body,
                span: *span,
            },
        ),
        Expr::Lambda {
            params,
            specs,
            body,
            span,
        } => resolve_lambda_expr(ctx, scope, params, specs, body, *span),
        Expr::New {
            ty,
            ctor,
            dims,
            init,
            span,
            ..
        } => resolve_new_expr(
            ctx,
            scope,
            ty.as_ref(),
            ctor.as_ref(),
            dims,
            init.as_deref(),
            expected,
            *span,
        ),
        _ => err_expr(Span::dummy()),
    }
}

fn resolve_spec_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    expr: &Expr,
    expected: Option<&Ty>,
) -> TypedExpr {
    match expr {
        Expr::Old {
            at_label,
            expr,
            span,
        } => {
            let r = resolve_expr(ctx, scope, expr, expected);
            let ty = r.ty.clone();
            TypedExpr {
                kind: TypedExprKind::Old {
                    at_label: at_label.as_ref().map(|i| i.name.clone()),
                    expr: Box::new(r),
                },
                ty,
                span: *span,
            }
        }
        Expr::Fresh {
            at_label,
            expr,
            span,
        } => {
            let r = resolve_expr(ctx, scope, expr, None);
            TypedExpr {
                kind: TypedExprKind::Fresh {
                    at_label: at_label.as_ref().map(|i| i.name.clone()),
                    expr: Box::new(r),
                },
                ty: Ty::Bool,
                span: *span,
            }
        }
        Expr::Allocated(inner, sp) => resolve_allocated_expr(ctx, scope, inner, *sp),
        Expr::Unchanged {
            at_label,
            frames,
            span,
        } => {
            let mut exprs = Vec::new();
            for fr in frames {
                if let bayleaf_syntax::FrameExpr::Expr(e) = fr {
                    exprs.push(resolve_expr(ctx, scope, e, None));
                }
            }
            TypedExpr {
                kind: TypedExprKind::Unchanged {
                    at_label: at_label.as_ref().map(|id| id.name.clone()),
                    exprs,
                },
                ty: Ty::Bool,
                span: *span,
            }
        }
        Expr::StmtExpr { stmt, expr, span } => {
            let r_stmt = crate::passes::stmt_resolve::resolve_stmt(ctx, scope, stmt);
            let r_expr = resolve_expr(ctx, scope, expr, expected);
            let ty = r_expr.ty.clone();
            TypedExpr {
                kind: TypedExprKind::StmtExpr {
                    stmt: Box::new(r_stmt),
                    expr: Box::new(r_expr),
                },
                ty,
                span: *span,
            }
        }
        Expr::PrefixEq {
            is_neq,
            k,
            left,
            right,
            span,
        } => resolve_prefix_eq_expr(ctx, scope, *is_neq, k, left, right, *span),
        Expr::PrefixCall {
            callee,
            type_args,
            k,
            args,
            span,
        } => {
            let rk = resolve_prefix_bound(ctx, scope, k);
            let mut res = resolve_call_expr(ctx, scope, callee, type_args, args, *span, expected);
            if let TypedExprKind::FunctionCall {
                ref mut prefix_k, ..
            } = res.kind
            {
                *prefix_k = Some(Box::new(rk));
            }
            res
        }
        _ => err_expr(Span::dummy()),
    }
}

fn resolve_atom_expr(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    expr: &Expr,
    expected: Option<&Ty>,
) -> TypedExpr {
    match expr {
        Expr::BoolLit(b, sp) => TypedExpr {
            kind: TypedExprKind::BoolLit(*b),
            ty: coerce_bool_lit_ty(expected, &ctx.unifier),
            span: *sp,
        },
        Expr::IntLit(s, sp) => TypedExpr {
            kind: TypedExprKind::IntLit(s.clone()),
            ty: coerce_int_lit_ty(expected, &mut ctx.unifier),
            span: *sp,
        },
        Expr::RealLit(s, sp) => TypedExpr {
            kind: TypedExprKind::RealLit(s.clone()),
            ty: coerce_real_lit_ty(expected, &ctx.unifier),
            span: *sp,
        },
        Expr::CharLit(s, raw_unit, sp) => TypedExpr {
            kind: TypedExprKind::CharLit(s.clone(), *raw_unit),
            ty: coerce_char_lit_ty(expected, &ctx.unifier),
            span: *sp,
        },
        Expr::StringLit(s, raw_units, sp) => {
            let ty = match expected.map(|t| ctx.unifier.resolve(t)) {
                Some(ref t)
                    if matches!(
                        t.unwrap_newtype_and_subset_base(),
                        Ty::Seq(inner)
                            if matches!(inner.unwrap_newtype_and_subset_base(), Ty::Char)
                    ) =>
                {
                    t.clone()
                }
                _ => Ty::string(),
            };
            TypedExpr {
                kind: TypedExprKind::StringLit(s.clone(), raw_units.clone()),
                ty,
                span: *sp,
            }
        }
        Expr::Null(sp) => TypedExpr {
            kind: TypedExprKind::Null,
            ty: expected.cloned().unwrap_or(Ty::Object { nullable: true }),
            span: *sp,
        },
        Expr::This(sp) => {
            let ty = scope
                .this_binding
                .as_ref()
                .map_or(Ty::Error, |(t, _)| t.clone());
            TypedExpr {
                kind: TypedExprKind::This,
                ty,
                span: *sp,
            }
        }
        Expr::Wildcard(sp) => TypedExpr {
            kind: TypedExprKind::Error,
            ty: ctx.unifier.fresh_proxy(),
            span: *sp,
        },
        _ => err_expr(Span::dummy()),
    }
}

fn check_named_tuple_bindings(ctx: &mut ResolverCtx, elems: &[Expr], sp: Span) {
    if ctx.included_files.contains(&sp.file) {
        return;
    }
    let mut seen_indices = HashSet::new();
    for (pos, e) in elems.iter().enumerate() {
        let inner = match e {
            Expr::Ghost(g, _) => g.as_ref(),
            other => other,
        };
        if let Expr::NamedArg { name, span, .. } = inner {
            match name.name.parse::<usize>() {
                Ok(tidx) if tidx < elems.len() => {
                    if !seen_indices.insert(tidx) {
                        ctx.error(
                            *span,
                            format!("duplicate tuple component binding '{}'", name.name),
                        );
                    }
                }
                _ => {
                    ctx.error(
                        name.span,
                        format!(
                            "the binding named '{}' does not correspond to any formal parameter",
                            name.name
                        ),
                    );
                }
            }
        } else if !seen_indices.insert(pos) {
            ctx.error(
                sp,
                format!("duplicate tuple component binding at index '{pos}'"),
            );
        }
    }
}

fn resolve_tuple_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    elems: &[Expr],
    expected: Option<&Ty>,
    sp: Span,
) -> TypedExpr {
    let has_named = elems.iter().any(|e| {
        matches!(e, Expr::NamedArg { .. })
            || matches!(e, Expr::Ghost(inner, _) if matches!(inner.as_ref(), Expr::NamedArg { .. }))
    });
    if has_named {
        check_named_tuple_bindings(ctx, elems, sp);
    }
    let exp_elems = match expected.map(|t| ctx.unifier.resolve(t)) {
        Some(Ty::Tuple(ts)) if ts.len() == elems.len() => Some(ts),
        _ => None,
    };
    let mut reordered: Option<Vec<Option<TypedExpr>>> = has_named.then(|| vec![None; elems.len()]);
    let mut resolved = Vec::with_capacity(elems.len());
    for (idx, e) in elems.iter().enumerate() {
        let target_idx = match e {
            Expr::Ghost(g, _) => match g.as_ref() {
                Expr::NamedArg { name, .. } => name.name.parse::<usize>().ok(),
                _ => Some(idx),
            },
            Expr::NamedArg { name, .. } => name.name.parse::<usize>().ok(),
            _ => Some(idx),
        }
        .filter(|&ti| ti < elems.len())
        .unwrap_or(idx);
        let exp_i = exp_elems.as_ref().and_then(|v| v.get(target_idx));
        let mut re = resolve_expr(ctx, scope, e, exp_i.map(Ty::unwrap_ghost));
        if matches!(exp_i, Some(Ty::Ghost(_))) {
            re.ty = Ty::Ghost(Box::new(re.ty));
        }
        if let Some(ref mut slots) = reordered
            && slots[target_idx].is_none()
        {
            slots[target_idx] = Some(re.clone());
        }
        resolved.push(re);
    }
    if let Some(slots) = reordered
        && slots.iter().all(Option::is_some)
    {
        resolved = slots.into_iter().flatten().collect();
    }
    let ty = if resolved.is_empty() {
        Ty::Tuple(Vec::new())
    } else {
        Ty::Tuple(resolved.iter().map(|e| e.ty.clone()).collect())
    };
    TypedExpr {
        kind: TypedExprKind::Tuple(resolved),
        ty,
        span: sp,
    }
}

fn resolve_tuple_index_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    receiver: &Expr,
    index: &str,
    expected: Option<&Ty>,
    span: Span,
) -> TypedExpr {
    if let Some(mod_path) = try_extract_module_path(receiver) {
        let shadowed_by_local = mod_path.len() == 1 && scope.lookup(&mod_path[0]).is_some();
        if !shadowed_by_local
            && (ctx.lookup_type_def(scope.mod_idx, &mod_path).is_some()
                || ctx.lookup_module_path(scope.mod_idx, &mod_path).is_some())
        {
            return resolve_member_expr(ctx, scope, receiver, index, &[], span, expected);
        }
    }
    let rec = resolve_expr(ctx, scope, receiver, None);
    let rec_ty = ctx.unifier.resolve(&rec.ty);
    let idx = index.parse::<usize>().unwrap_or(0);
    if let Ty::Tuple(elems) = rec_ty.unwrap_subset_base() {
        let ty = elems
            .get(idx)
            .map_or(Ty::Error, |t| t.unwrap_ghost().clone());
        return TypedExpr {
            kind: TypedExprKind::TupleIndex {
                receiver: Box::new(rec),
                index: idx,
            },
            ty,
            span,
        };
    }
    if !matches!(rec_ty, Ty::Proxy(_) | Ty::Error) {
        return resolve_member_on_resolved_rec(ctx, scope, rec, index, span);
    }
    if matches!(rec_ty, Ty::Proxy(_)) {
        let res = ctx.unifier.fresh_proxy();
        ctx.deferred_members.push(DeferredMemberCheck {
            rec_ty,
            member: index.to_owned(),
            result_ty: res.clone(),
            is_call: false,
            span,
        });
        return TypedExpr {
            kind: TypedExprKind::TupleIndex {
                receiver: Box::new(rec),
                index: idx,
            },
            ty: res,
            span,
        };
    }
    ctx.error(
        span,
        format!("tuple index '.{index}' on non-tuple type '{rec_ty}'"),
    );
    TypedExpr {
        kind: TypedExprKind::TupleIndex {
            receiver: Box::new(rec),
            index: idx,
        },
        ty: Ty::Error,
        span,
    }
}

fn resolve_seq_display_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    elems: &[Expr],
    expected: Option<&Ty>,
    sp: Span,
) -> TypedExpr {
    let resolved_exp = expected.map(|t| ctx.unifier.resolve(t));
    let exp_elem = resolved_exp
        .as_ref()
        .and_then(|t| match t.unwrap_newtype_and_subset_base() {
            Ty::Seq(inner) => Some((**inner).clone()),
            _ => None,
        });
    let (out, final_elem) = resolve_display_elements(ctx, scope, elems, exp_elem.as_ref());
    let out_ty = match resolved_exp {
        Some(ref nt @ Ty::Newtype { ref base, .. })
            if matches!(base.unwrap_newtype_and_subset_base(), Ty::Seq(_)) =>
        {
            nt.clone()
        }
        _ => Ty::Seq(Box::new(final_elem)),
    };
    TypedExpr {
        kind: TypedExprKind::SeqDisplay(out),
        ty: out_ty,
        span: sp,
    }
}

fn resolve_seq_comprehension_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    len: &Expr,
    init: &Expr,
    expected: Option<&Ty>,
    span: Span,
) -> TypedExpr {
    let r_len = resolve_expr(ctx, scope, len, None);
    let len_ty = ctx.unifier.resolve(&r_len.ty);
    if !len_ty.is_int_family() && !matches!(len_ty, Ty::Proxy(_) | Ty::Error | Ty::TypeParam { .. })
    {
        let _ = ctx.unifier.unify(&r_len.ty, &Ty::Int);
    }
    let resolved_exp = expected.map(|t| ctx.unifier.resolve(t));
    let exp_elem = resolved_exp
        .as_ref()
        .and_then(|t| match t.unwrap_newtype_and_subset_base() {
            Ty::Seq(inner) => Some((**inner).clone()),
            _ => None,
        });
    let ret_exp = exp_elem
        .clone()
        .unwrap_or_else(|| ctx.unifier.fresh_proxy());
    let exp_init = Ty::Arrow {
        kind: bayleaf_syntax::ArrowKind::Total,
        params: vec![Ty::Int],
        ret: Box::new(ret_exp),
    };
    let r_init = resolve_expr(ctx, scope, init, Some(&exp_init));
    let elem_ty = match ctx.unifier.resolve(&r_init.ty) {
        Ty::Arrow { ret, .. } => *ret,
        _ => exp_elem.unwrap_or_else(|| ctx.unifier.fresh_proxy()),
    };
    let out_ty = match resolved_exp {
        Some(ref nt @ Ty::Newtype { ref base, .. })
            if matches!(base.unwrap_newtype_and_subset_base(), Ty::Seq(_)) =>
        {
            nt.clone()
        }
        _ => Ty::Seq(Box::new(elem_ty)),
    };
    TypedExpr {
        kind: TypedExprKind::SeqComprehension {
            len: Box::new(r_len),
            init: Box::new(r_init),
        },
        ty: out_ty,
        span,
    }
}

fn resolve_set_display_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    is_iset: bool,
    elems: &[Expr],
    expected: Option<&Ty>,
    span: Span,
) -> TypedExpr {
    let resolved_exp = expected.map(|t| ctx.unifier.resolve(t));
    let exp_elem = resolved_exp
        .as_ref()
        .and_then(|t| match t.unwrap_newtype_and_subset_base() {
            Ty::Set(inner) | Ty::ISet(inner) => Some((**inner).clone()),
            _ => None,
        });
    let (out, final_elem) = resolve_display_elements(ctx, scope, elems, exp_elem.as_ref());
    let ty = match resolved_exp {
        Some(ref nt @ Ty::Newtype { ref base, .. })
            if matches!(
                base.unwrap_newtype_and_subset_base(),
                Ty::Set(_) | Ty::ISet(_)
            ) =>
        {
            nt.clone()
        }
        _ if is_iset => Ty::ISet(Box::new(final_elem)),
        _ => Ty::Set(Box::new(final_elem)),
    };
    TypedExpr {
        kind: TypedExprKind::SetDisplay {
            is_iset,
            elems: out,
        },
        ty,
        span,
    }
}

fn resolve_multiset_display_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    elems: &[Expr],
    expected: Option<&Ty>,
    span: Span,
) -> TypedExpr {
    let resolved_exp = expected.map(|t| ctx.unifier.resolve(t));
    let exp_elem = resolved_exp
        .as_ref()
        .and_then(|t| match t.unwrap_newtype_and_subset_base() {
            Ty::MultiSet(inner) => Some((**inner).clone()),
            _ => None,
        });
    let (out, final_elem) = resolve_display_elements(ctx, scope, elems, exp_elem.as_ref());
    let ty = match resolved_exp {
        Some(ref nt @ Ty::Newtype { ref base, .. })
            if matches!(base.unwrap_newtype_and_subset_base(), Ty::MultiSet(_)) =>
        {
            nt.clone()
        }
        _ => Ty::MultiSet(Box::new(final_elem)),
    };
    TypedExpr {
        kind: TypedExprKind::MultiSetDisplay(out),
        ty,
        span,
    }
}

fn resolve_map_display_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    is_imap: bool,
    entries: &[(Expr, Expr)],
    expected: Option<&Ty>,
    span: Span,
) -> TypedExpr {
    let resolved_exp = expected.map(|t| ctx.unifier.resolve(t));
    let (exp_k, exp_v) = match resolved_exp
        .as_ref()
        .map(Ty::unwrap_newtype_and_subset_base)
    {
        Some(Ty::Map(k, v) | Ty::IMap(k, v)) => (Some((**k).clone()), Some((**v).clone())),
        _ => (None, None),
    };
    let key_ty = exp_k.unwrap_or_else(|| ctx.unifier.fresh_proxy());
    let val_ty = exp_v.unwrap_or_else(|| ctx.unifier.fresh_proxy());
    let mut out = Vec::with_capacity(entries.len());
    for (k, v) in entries {
        let rk = resolve_expr(ctx, scope, k, Some(&key_ty));
        let rv = resolve_expr(ctx, scope, v, Some(&val_ty));
        out.push((rk, rv));
    }
    let k_res = ctx.unifier.resolve(&key_ty);
    let v_res = ctx.unifier.resolve(&val_ty);
    let ty = match resolved_exp {
        Some(ref nt @ Ty::Newtype { ref base, .. })
            if matches!(
                base.unwrap_newtype_and_subset_base(),
                Ty::Map(_, _) | Ty::IMap(_, _)
            ) =>
        {
            nt.clone()
        }
        _ if is_imap => Ty::IMap(Box::new(k_res), Box::new(v_res)),
        _ => Ty::Map(Box::new(k_res), Box::new(v_res)),
    };
    TypedExpr {
        kind: TypedExprKind::MapDisplay {
            is_imap,
            entries: out,
        },
        ty,
        span,
    }
}

fn resolve_unary_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    op: UnOp,
    expr: &Expr,
    expected: Option<&Ty>,
    span: Span,
) -> TypedExpr {
    let r = resolve_expr(ctx, scope, expr, expected);
    let ty = match op {
        UnOp::Not => {
            let rt = ctx.unifier.resolve(&r.ty);
            match rt.unwrap_newtype_and_subset_base() {
                Ty::BitVec(_) | Ty::Bool => rt,
                _ => {
                    let _ = ctx.unifier.unify(&r.ty, &Ty::Bool);
                    Ty::Bool
                }
            }
        }
        UnOp::Neg => {
            let rt = ctx.unifier.resolve(&r.ty);
            if matches!(rt, Ty::Nat) { Ty::Int } else { rt }
        }
        UnOp::BitNot => ctx.unifier.resolve(&r.ty),
    };
    TypedExpr {
        kind: TypedExprKind::Unary {
            op,
            expr: Box::new(r),
        },
        ty,
        span,
    }
}

fn resolve_chained_rel_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    first: &Expr,
    ops: &[(BinOp, Expr)],
    span: Span,
) -> TypedExpr {
    let mut first_hint: Option<Ty> = None;
    let mut peek_cached: Option<(usize, TypedExpr)> = None;
    if is_numeric_lit_expr(first) {
        for (idx, (op, rhs)) in ops.iter().enumerate() {
            if matches!(op, BinOp::In | BinOp::NotIn) {
                break;
            }
            if !is_numeric_lit_expr(rhs) {
                let peek = resolve_expr(ctx, scope, rhs, None);
                first_hint = Some(ctx.unifier.resolve(&peek.ty));
                peek_cached = Some((idx, peek));
                break;
            }
        }
    }
    let mut r_first = resolve_expr(ctx, scope, first, first_hint.as_ref());
    let mut resolved_ops = Vec::with_capacity(ops.len());
    let mut prev_ty = r_first.ty.clone();
    for (idx, (op, rhs)) in ops.iter().enumerate() {
        let r_rhs = if peek_cached.as_ref().is_some_and(|(pi, _)| *pi == idx) {
            peek_cached
                .take()
                .map_or_else(|| resolve_expr(ctx, scope, rhs, None), |(_, e)| e)
        } else {
            let exp_rhs = if matches!(op, BinOp::In | BinOp::NotIn)
                || (!needs_expected_context(rhs) && !is_numeric_lit_expr(rhs))
            {
                None
            } else {
                Some(&prev_ty)
            };
            resolve_expr(ctx, scope, rhs, exp_rhs)
        };
        check_rel_binary_operands(ctx, *op, &prev_ty, &r_rhs.ty, span);
        prev_ty = ctx.unifier.resolve(&r_rhs.ty);
        resolved_ops.push((*op, r_rhs));
    }
    r_first.ty = ctx.unifier.resolve(&r_first.ty);
    TypedExpr {
        kind: TypedExprKind::ChainedRel {
            first: Box::new(r_first),
            ops: resolved_ops,
        },
        ty: Ty::Bool,
        span,
    }
}

fn resolve_index_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    receiver: &Expr,
    indices: &[Expr],
    span: Span,
) -> TypedExpr {
    let rec = resolve_expr(ctx, scope, receiver, None);
    let rec_ty = ctx.unifier.resolve(&rec.ty);
    let mut r_indices = Vec::with_capacity(indices.len());
    let elem_ty = match rec_ty.unwrap_newtype_and_subset_base() {
        Ty::Seq(inner) => {
            for idx in indices {
                let r_idx = resolve_expr(ctx, scope, idx, None);
                if !r_idx.ty.is_int_family()
                    && !matches!(r_idx.ty, Ty::Error | Ty::TypeParam { .. })
                {
                    let _ = ctx.unifier.unify(&r_idx.ty, &Ty::Int);
                }
                r_indices.push(r_idx);
            }
            (**inner).clone()
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            for idx in indices {
                r_indices.push(resolve_expr(ctx, scope, idx, Some(k)));
            }
            (**v).clone()
        }
        Ty::MultiSet(elem) => {
            for idx in indices {
                r_indices.push(resolve_expr(ctx, scope, idx, Some(elem)));
            }
            Ty::Nat
        }
        Ty::Array { elem, .. } => {
            for idx in indices {
                let r_idx = resolve_expr(ctx, scope, idx, None);
                if !r_idx.ty.is_int_family()
                    && !matches!(r_idx.ty, Ty::Error | Ty::TypeParam { .. })
                {
                    let _ = ctx.unifier.unify(&r_idx.ty, &Ty::Int);
                }
                r_indices.push(r_idx);
            }
            (**elem).clone()
        }
        _ => {
            for idx in indices {
                r_indices.push(resolve_expr(ctx, scope, idx, None));
            }
            ctx.unifier.fresh_proxy()
        }
    };
    TypedExpr {
        kind: TypedExprKind::Index {
            receiver: Box::new(rec),
            indices: r_indices,
        },
        ty: elem_ty,
        span,
    }
}

fn resolve_index_update_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    receiver: &Expr,
    index: &Expr,
    value: &Expr,
    expected: Option<&Ty>,
    span: Span,
) -> TypedExpr {
    let rec = resolve_expr(ctx, scope, receiver, expected);
    let rec_ty = ctx.unifier.resolve(&rec.ty);
    let (exp_idx, exp_val, int_idx, int_val) = match rec_ty.unwrap_newtype_and_subset_base() {
        Ty::Seq(v) => (None, Some((**v).clone()), true, false),
        Ty::Map(k, v) | Ty::IMap(k, v) => (Some((**k).clone()), Some((**v).clone()), false, false),
        Ty::MultiSet(k) => (Some((**k).clone()), None, false, true),
        _ => (None, None, false, false),
    };
    let r_idx = resolve_expr(ctx, scope, index, exp_idx.as_ref());
    if int_idx {
        let it = ctx.unifier.resolve(&r_idx.ty);
        if !it.is_int_family() && !matches!(it, Ty::Proxy(_) | Ty::Error | Ty::TypeParam { .. }) {
            let _ = ctx.unifier.unify(&r_idx.ty, &Ty::Int);
        }
    }
    let r_val = resolve_expr(ctx, scope, value, exp_val.as_ref());
    if int_val {
        let vt = ctx.unifier.resolve(&r_val.ty);
        if !vt.is_int_family() && !matches!(vt, Ty::Proxy(_) | Ty::Error | Ty::TypeParam { .. }) {
            let _ = ctx.unifier.unify(&r_val.ty, &Ty::Nat);
        }
    }
    TypedExpr {
        kind: TypedExprKind::IndexUpdate {
            receiver: Box::new(rec),
            index: Box::new(r_idx),
            value: Box::new(r_val),
        },
        ty: rec_ty,
        span,
    }
}

fn resolve_multi_index_update_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    receiver: &Expr,
    indices: &[Expr],
    value: &Expr,
    expected: Option<&Ty>,
    span: Span,
) -> TypedExpr {
    let rec = resolve_expr(ctx, scope, receiver, expected);
    let rec_ty = ctx.unifier.resolve(&rec.ty);
    let idx = indices
        .first()
        .map_or_else(|| err_expr(span), |i| resolve_expr(ctx, scope, i, None));
    let val = resolve_expr(ctx, scope, value, None);
    TypedExpr {
        kind: TypedExprKind::IndexUpdate {
            receiver: Box::new(rec),
            index: Box::new(idx),
            value: Box::new(val),
        },
        ty: rec_ty,
        span,
    }
}

fn resolve_slice_bound(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    bound: &Expr,
    label: &str,
) -> Box<TypedExpr> {
    let rb = resolve_expr(ctx, scope, bound, None);
    let resolved_ty = ctx.unifier.resolve(&rb.ty);
    let base_ty = resolved_ty.unwrap_newtype_and_subset_base();
    if !base_ty.is_int_family()
        && !matches!(
            base_ty,
            Ty::BitVec(_) | Ty::Proxy(_) | Ty::Error | Ty::TypeParam { .. }
        )
        && !ctx.unifier.unify(&rb.ty, &Ty::Int)
    {
        ctx.error(
            rb.span,
            format!(
                "slice {label} bound must have integer or bitvector type (got '{resolved_ty}')"
            ),
        );
    }
    Box::new(rb)
}

fn resolve_slice_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    receiver: &Expr,
    start: Option<&Expr>,
    end: Option<&Expr>,
    expected: Option<&Ty>,
    span: Span,
) -> TypedExpr {
    let rec = resolve_expr(ctx, scope, receiver, None);
    let rec_ty = ctx.unifier.resolve(&rec.ty);
    let base_slice = match rec_ty.unwrap_newtype_and_subset_base() {
        Ty::Array { elem, .. } | Ty::Seq(elem) => Ty::Seq(elem.clone()),
        _ => rec_ty,
    };
    let slice_ty = match expected.map(|t| ctx.unifier.resolve(t)) {
        Some(ref nt @ Ty::Newtype { ref base, .. })
            if is_assignable_subtype(&ctx.program, &base_slice, base)
                || ctx.unifier.unify(&base_slice, base) =>
        {
            ctx.unifier.resolve(nt)
        }
        _ => base_slice,
    };
    let r_start = start.map(|s| resolve_slice_bound(ctx, scope, s, "lower"));
    let r_end = end.map(|e| resolve_slice_bound(ctx, scope, e, "upper"));
    TypedExpr {
        kind: TypedExprKind::Slice {
            receiver: Box::new(rec),
            start: r_start,
            end: r_end,
        },
        ty: slice_ty,
        span,
    }
}

fn resolve_subseq_lengths_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    receiver: &Expr,
    lengths: &[Expr],
    span: Span,
) -> TypedExpr {
    let rec = resolve_expr(ctx, scope, receiver, None);
    let rec_resolved = ctx.unifier.resolve(&rec.ty);
    let elem_ty = match rec_resolved.unwrap_newtype_and_subset_base() {
        Ty::Seq(t) | Ty::Array { elem: t, .. } => (**t).clone(),
        _ => ctx.unifier.fresh_proxy(),
    };
    for l in lengths {
        let rl = resolve_expr(ctx, scope, l, None);
        let lt = ctx.unifier.resolve(&rl.ty);
        if !lt.is_int_family() && !matches!(lt, Ty::Proxy(_) | Ty::Error | Ty::TypeParam { .. }) {
            let _ = ctx.unifier.unify(&rl.ty, &Ty::Int);
        }
    }
    TypedExpr {
        kind: TypedExprKind::Slice {
            receiver: Box::new(rec),
            start: None,
            end: None,
        },
        ty: Ty::Seq(Box::new(Ty::Seq(Box::new(elem_ty)))),
        span,
    }
}

fn resolve_tuple_update_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    rec: TypedExpr,
    rec_ty: Ty,
    elems: &[Ty],
    updates: &[(Ident, Expr)],
    span: Span,
) -> TypedExpr {
    let mut updates_map = std::collections::HashMap::with_capacity(updates.len());
    let mut seen = std::collections::HashSet::with_capacity(updates.len());
    for (field_ident, rhs) in updates {
        if !seen.insert(field_ident.name.as_str()) {
            ctx.error(
                field_ident.span,
                format!("duplicate update member '{}'", field_ident.name),
            );
        }
        if let Ok(idx) = field_ident.name.parse::<usize>()
            && idx < elems.len()
        {
            let exp_ty = match &elems[idx] {
                Ty::Ghost(inner) => inner.as_ref(),
                other => other,
            };
            let r_rhs = resolve_expr(ctx, scope, rhs, Some(exp_ty));
            updates_map.insert(idx, r_rhs);
        } else {
            ctx.error(
                field_ident.span,
                format!(
                    "member '{}' does not exist in tuple of arity {}",
                    field_ident.name,
                    elems.len()
                ),
            );
            let _ = resolve_expr(ctx, scope, rhs, None);
        }
    }
    let tmp_id = ctx.alloc_local();
    let tmp_name = "_tup_upd".to_owned();
    let tmp_var = VarDeclHir {
        id: tmp_id,
        name: tmp_name.clone(),
        ty: rec_ty.clone(),
        is_ghost: false,
        is_assumption: false,
        is_new: false,
        is_older: false,
        default: None,
        span,
    };
    let mut new_elems = Vec::with_capacity(elems.len());
    for (idx, elem_ty) in elems.iter().enumerate() {
        if let Some(rhs_expr) = updates_map.remove(&idx) {
            new_elems.push(rhs_expr);
        } else {
            new_elems.push(TypedExpr {
                kind: TypedExprKind::TupleIndex {
                    receiver: Box::new(TypedExpr {
                        kind: TypedExprKind::Local(tmp_id, tmp_name.clone()),
                        ty: rec_ty.clone(),
                        span,
                    }),
                    index: idx,
                },
                ty: elem_ty.clone(),
                span,
            });
        }
    }
    TypedExpr {
        kind: TypedExprKind::Let {
            is_ghost: false,
            vars: vec![tmp_var],
            is_such_that: false,
            rhs: vec![rec],
            body: Box::new(TypedExpr {
                kind: TypedExprKind::Tuple(new_elems),
                ty: rec_ty.clone(),
                span,
            }),
        },
        ty: rec_ty,
        span,
    }
}

fn resolve_datatype_update_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    receiver: &Expr,
    updates: &[(Ident, Expr)],
    expected: Option<&Ty>,
    span: Span,
) -> TypedExpr {
    let rec = resolve_expr(ctx, scope, receiver, expected);
    let rec_ty = ctx.unifier.resolve(&rec.ty);
    let rec_base = rec_ty.unwrap_subset_base().clone();
    if let Ty::Datatype { id, args, .. } = &rec_base {
        let mut r_updates = Vec::with_capacity(updates.len());
        let dt = ctx.datatype(*id).cloned();
        let mut seen = std::collections::HashSet::with_capacity(updates.len());
        for (field_ident, rhs) in updates {
            if !seen.insert(field_ident.name.as_str()) {
                ctx.error(
                    field_ident.span,
                    format!("duplicate update member '{}'", field_ident.name),
                );
            }
            let field_ty = dt.as_ref().and_then(|d| {
                let map: Vec<(u32, Ty)> = d
                    .type_params
                    .iter()
                    .map(|tp| tp.id)
                    .zip(args.iter().cloned())
                    .collect();
                d.ctors
                    .iter()
                    .flat_map(|c| c.params.iter())
                    .find(|p| p.name == field_ident.name)
                    .map(|p| p.ty.substitute_params(&map))
            });
            if let Some(d) = dt.as_ref()
                && field_ty.is_none()
            {
                ctx.error(
                    field_ident.span,
                    format!(
                        "member '{}' does not exist in datatype '{}'",
                        field_ident.name, d.name
                    ),
                );
            }
            let r_rhs = resolve_expr(ctx, scope, rhs, field_ty.as_ref());
            r_updates.push((field_ident.name.clone(), r_rhs));
        }
        return TypedExpr {
            kind: TypedExprKind::DatatypeUpdate {
                receiver: Box::new(rec),
                datatype: *id,
                updates: r_updates,
            },
            ty: rec_ty,
            span,
        };
    }
    if let Ty::Tuple(elems) = &rec_base {
        return resolve_tuple_update_expr(ctx, scope, rec, rec_ty, elems, updates, span);
    }
    for (_, rhs) in updates {
        let _ = resolve_expr(ctx, scope, rhs, None);
    }
    if !matches!(rec_base, Ty::Error | Ty::Proxy(_)) {
        ctx.error(
            span,
            format!(
                "datatype update expression requires a root expression of a datatype (got {rec_ty})"
            ),
        );
    }
    err_expr(span)
}

#[derive(Clone, Copy)]
struct IfExprSpec<'a> {
    guard_vars: &'a [bayleaf_syntax::BoundVar],
    cond: &'a Expr,
    then_branch: &'a Expr,
    else_branch: &'a Expr,
    span: Span,
}

fn join_if_branch_tys(
    ctx: &mut ResolverCtx,
    then_ty: &Ty,
    else_ty: &Ty,
    expected: Option<&Ty>,
    span: Span,
) -> Ty {
    if ctx.unifier.unify(then_ty, else_ty) {
        return ctx.unifier.resolve(then_ty);
    }
    let lt = ctx.unifier.resolve(then_ty);
    let rt = ctx.unifier.resolve(else_ty);
    if let Some(sup) = common_supertype(&ctx.program, &lt, &rt) {
        return sup;
    }
    if let Some(exp) = expected.map(|e| ctx.unifier.resolve(e))
        && is_assignable_subtype(&ctx.program, &lt, &exp)
        && is_assignable_subtype(&ctx.program, &rt, &exp)
    {
        return exp;
    }
    if !matches!(lt, Ty::Error | Ty::Proxy(_))
        && !matches!(rt, Ty::Error | Ty::Proxy(_))
        && !ctx.included_files.contains(&span.file)
    {
        ctx.error(
            span,
            format!(
                "the two branches of an if-then-else expression must have compatible types (got '{lt}' and '{rt}')"
            ),
        );
    }
    lt
}

fn wrap_if_guard_vars(
    ctx: &ResolverCtx,
    in_ghost_or_spec: bool,
    mut binders: Vec<VarDeclHir>,
    r_cond: TypedExpr,
    r_then: TypedExpr,
) -> (TypedExpr, TypedExpr) {
    for b in &mut binders {
        b.ty = ctx.unifier.resolve(&b.ty);
    }
    let cond_span = r_cond.span;
    let then_span = r_then.span;
    let then_ty = ctx.unifier.resolve(&r_then.ty);
    let exists_cond = TypedExpr {
        kind: TypedExprKind::Quantifier {
            kind: QuantKind::Exists,
            binders: binders.clone(),
            range: None,
            body: Box::new(r_cond.clone()),
            triggers: Vec::new(),
            has_induction: false,
            induction_disabled: false,
            no_split: false,
            allow_matching_loop: false,
            no_matching_loop_rewrite: false,
        },
        ty: Ty::Bool,
        span: cond_span,
    };
    let bound_then = TypedExpr {
        kind: TypedExprKind::Let {
            is_ghost: in_ghost_or_spec,
            vars: binders,
            is_such_that: true,
            rhs: vec![r_cond],
            body: Box::new(r_then),
        },
        ty: then_ty,
        span: then_span,
    };
    (exists_cond, bound_then)
}

fn resolve_if_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    spec: IfExprSpec<'_>,
    expected: Option<&Ty>,
) -> TypedExpr {
    let has_guards = !spec.guard_vars.is_empty();
    let (r_binders, r_cond, r_then) = if has_guards {
        let in_start = ctx.deferred_in_bounds.len();
        scope.push_frame();
        let (mut bs, dom_preds) = resolve_bound_vars_with_domains(ctx, scope, spec.guard_vars);
        if !scope.in_ghost_or_spec {
            for b in &mut bs {
                b.is_ghost = false;
            }
            if let Some(frame) = scope.frames.last_mut() {
                for lb in frame.values_mut() {
                    lb.is_ghost = false;
                }
            }
        }
        let cond_expr = conjoin_binder_ranges(
            ctx,
            scope,
            spec.guard_vars,
            dom_preds,
            Some(spec.cond),
            spec.span,
        )
        .unwrap_or_else(|| resolve_expr(ctx, scope, spec.cond, Some(&Ty::Bool)));
        flush_deferred_in_bounds(ctx, in_start);
        let then_expr = resolve_expr(ctx, scope, spec.then_branch, expected);
        scope.pop_frame();
        (bs, cond_expr, then_expr)
    } else {
        let cond_expr = resolve_expr(ctx, scope, spec.cond, Some(&Ty::Bool));
        let then_expr = resolve_expr(ctx, scope, spec.then_branch, expected);
        (Vec::new(), cond_expr, then_expr)
    };
    let else_exp = expected.or_else(|| {
        (!matches!(spec.else_branch, Expr::As { .. }) && needs_expected_context(spec.else_branch))
            .then_some(&r_then.ty)
    });
    let r_else = resolve_expr(ctx, scope, spec.else_branch, else_exp);
    let ty = join_if_branch_tys(ctx, &r_then.ty, &r_else.ty, expected, spec.span);
    let (final_cond, final_then) = if has_guards {
        wrap_if_guard_vars(ctx, scope.in_ghost_or_spec, r_binders, r_cond, r_then)
    } else {
        (r_cond, r_then)
    };
    TypedExpr {
        kind: TypedExprKind::If {
            cond: Box::new(final_cond),
            then_branch: Box::new(final_then),
            else_branch: Box::new(r_else),
        },
        ty,
        span: spec.span,
    }
}

#[derive(Clone, Copy)]
struct LetExprSpec<'a> {
    is_ghost: bool,
    vars: &'a [bayleaf_syntax::BoundVar],
    is_such_that: bool,
    is_bind: bool,
    rhs: &'a [Expr],
    body: &'a Expr,
    span: Span,
}

fn resolve_let_var_ty(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    spec: &LetExprSpec<'_>,
    bv: &bayleaf_syntax::BoundVar,
    idx: usize,
    r_rhs: &[TypedExpr],
) -> Ty {
    match &bv.ty {
        Some(te) => resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, te),
        None if !spec.is_such_that => {
            let base_rhs = |ridx: usize| -> Option<Ty> {
                r_rhs.get(ridx).map(|e| {
                    let rt = ctx.unifier.resolve(&e.ty);
                    if spec.is_bind
                        && let Some(ext_ty) = crate::passes::pretype::lookup_member_type_on_ty(
                            &ctx.program,
                            &rt,
                            "Extract",
                        )
                    {
                        match ext_ty {
                            Ty::Arrow { ret, .. } => *ret,
                            other => other,
                        }
                    } else {
                        rt
                    }
                })
            };
            if let Some((rhs_idx, path)) = &bv.destruct_path {
                base_rhs(*rhs_idx)
                    .and_then(|t| {
                        crate::passes::stmt_resolve::resolve_destructured_ty(ctx, &t, path)
                    })
                    .unwrap_or_else(|| ctx.unifier.fresh_proxy())
            } else if spec.vars.len() > 1 && r_rhs.len() == 1 {
                base_rhs(0)
                    .and_then(|bt| {
                        crate::passes::stmt_resolve::resolve_destructured_ty(
                            ctx,
                            &bt,
                            &[(None, idx)],
                        )
                    })
                    .unwrap_or_else(|| ctx.unifier.fresh_proxy())
            } else {
                base_rhs(idx).unwrap_or_else(|| ctx.unifier.fresh_proxy())
            }
        }
        None => ctx.unifier.fresh_proxy(),
    }
}

fn is_let_var_field_ghost(
    ctx: &ResolverCtx,
    spec: &LetExprSpec<'_>,
    bv: &bayleaf_syntax::BoundVar,
    idx: usize,
    r_rhs: &[TypedExpr],
) -> bool {
    if spec.is_such_that {
        return false;
    }
    if let Some((rhs_idx, path)) = &bv.destruct_path {
        r_rhs.get(*rhs_idx).is_some_and(|re| {
            crate::passes::stmt_resolve::is_destructured_ghost(
                ctx,
                &ctx.unifier.resolve(&re.ty),
                path,
            )
        })
    } else if spec.vars.len() > 1 && r_rhs.len() == 1 {
        r_rhs.first().is_some_and(|re| {
            crate::passes::stmt_resolve::is_destructured_ghost(
                ctx,
                &ctx.unifier.resolve(&re.ty),
                &[(None, idx)],
            )
        })
    } else {
        false
    }
}

fn resolve_let_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    spec: LetExprSpec<'_>,
    expected: Option<&Ty>,
) -> TypedExpr {
    let mut r_rhs = Vec::with_capacity(spec.rhs.len());
    if !spec.is_such_that {
        for (idx, r) in spec.rhs.iter().enumerate() {
            let ann = if spec.is_bind {
                None
            } else {
                spec.vars
                    .get(idx)
                    .filter(|bv| bv.destruct_path.is_none())
                    .and_then(|bv| bv.ty.as_ref())
                    .map(|t| resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t))
            };
            r_rhs.push(resolve_expr(ctx, scope, r, ann.as_ref()));
        }
    }
    if spec.is_bind && !spec.is_such_that && r_rhs.len() == 1 && {
        let rhs0_ty = ctx.unifier.resolve(&r_rhs[0].ty);
        crate::passes::stmt_resolve::has_failure_member(ctx, &rhs0_ty, "IsFailure")
            && crate::passes::stmt_resolve::has_failure_member(ctx, &rhs0_ty, "PropagateFailure")
    } {
        return resolve_bind_let_expr(ctx, scope, spec, r_rhs.remove(0), expected);
    }
    scope.push_frame();
    let mut r_vars = Vec::with_capacity(spec.vars.len());
    for (idx, bv) in spec.vars.iter().enumerate() {
        let id = ctx.alloc_local();
        let ty = resolve_let_var_ty(ctx, scope, &spec, bv, idx, &r_rhs);
        let eff_ghost = spec.is_ghost || is_let_var_field_ghost(ctx, &spec, bv, idx, &r_rhs);
        let zero_ctor = if !spec.is_such_that && bv.destruct_path.is_some() && bv.ty.is_none() {
            let rty = ctx.unifier.resolve(&ty);
            crate::passes::stmt_resolve::is_zero_arg_destruct_ctor(ctx, &rty, &bv.name.name)
        } else {
            None
        };
        if zero_ctor.is_none() {
            scope.insert(
                bv.name.name.clone(),
                LocalBinding {
                    id,
                    ty: ty.clone(),
                    is_ghost: eff_ghost,
                    is_mutable: false,
                },
            );
        }
        r_vars.push(VarDeclHir {
            id,
            name: bv.name.name.clone(),
            ty,
            is_ghost: eff_ghost,
            is_assumption: false,
            is_new: false,
            is_older: false,
            default: None,
            span: bv.span,
        });
    }
    let in_start = ctx.deferred_in_bounds.len();
    if spec.is_such_that {
        for r in spec.rhs {
            r_rhs.push(resolve_expr(ctx, scope, r, Some(&Ty::Bool)));
        }
    }
    flush_deferred_in_bounds(ctx, in_start);
    let r_body = resolve_expr(ctx, scope, spec.body, expected);
    let out_ty = r_body.ty.clone();
    scope.pop_frame();
    if !spec.is_such_that && spec.vars.iter().any(|bv| bv.destruct_path.is_some()) {
        return wrap_destructured_let(ctx, &spec, r_vars, r_rhs, r_body, &out_ty);
    }
    TypedExpr {
        kind: TypedExprKind::Let {
            is_ghost: spec.is_ghost,
            vars: r_vars,
            is_such_that: spec.is_such_that,
            rhs: r_rhs,
            body: Box::new(r_body),
        },
        ty: out_ty,
        span: spec.span,
    }
}

#[allow(clippy::too_many_lines)]
fn resolve_bind_let_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    spec: LetExprSpec<'_>,
    mut rhs0: TypedExpr,
    expected: Option<&Ty>,
) -> TypedExpr {
    let tmp_id = ctx.alloc_local();
    let tmp_name = format!("_bind_tmp_{}", tmp_id.0);
    let tmp_ty = ctx.unifier.resolve(&rhs0.ty);
    scope.push_frame();
    scope.insert(
        tmp_name.clone(),
        LocalBinding {
            id: tmp_id,
            ty: tmp_ty.clone(),
            is_ghost: spec.is_ghost,
            is_mutable: false,
        },
    );
    let err_expr = |ty: Ty| TypedExpr {
        kind: TypedExprKind::BoolLit(false),
        ty,
        span: spec.span,
    };
    let fail_expr = match crate::passes::stmt_resolve::resolve_tmp_member(
        ctx,
        scope,
        &tmp_name,
        &tmp_ty,
        "IsFailure",
        Some(&Ty::Bool),
        spec.span,
    ) {
        crate::passes::stmt_resolve::TmpMemberResolved::Expr(e) => e,
        crate::passes::stmt_resolve::TmpMemberResolved::Method(..) => err_expr(Ty::Bool),
    };
    let prop_expr = match crate::passes::stmt_resolve::resolve_tmp_member(
        ctx,
        scope,
        &tmp_name,
        &tmp_ty,
        "PropagateFailure",
        expected,
        spec.span,
    ) {
        crate::passes::stmt_resolve::TmpMemberResolved::Expr(e) => e,
        crate::passes::stmt_resolve::TmpMemberResolved::Method(..) => {
            err_expr(expected.cloned().unwrap_or(Ty::Error))
        }
    };
    let else_expr = if crate::passes::stmt_resolve::has_failure_member(ctx, &tmp_ty, "Extract") {
        let ext_expr = match crate::passes::stmt_resolve::resolve_tmp_member(
            ctx, scope, &tmp_name, &tmp_ty, "Extract", None, spec.span,
        ) {
            crate::passes::stmt_resolve::TmpMemberResolved::Expr(e) => e,
            crate::passes::stmt_resolve::TmpMemberResolved::Method(..) => err_expr(Ty::Error),
        };
        let else_rhs = vec![ext_expr];
        let inner_spec = LetExprSpec {
            is_bind: false,
            ..spec
        };
        scope.push_frame();
        let mut r_vars = Vec::with_capacity(spec.vars.len());
        for (idx, bv) in spec.vars.iter().enumerate() {
            let id = ctx.alloc_local();
            let ty = resolve_let_var_ty(ctx, scope, &inner_spec, bv, idx, &else_rhs);
            let eff_ghost =
                spec.is_ghost || is_let_var_field_ghost(ctx, &inner_spec, bv, idx, &else_rhs);
            let zero_ctor = if bv.destruct_path.is_some() && bv.ty.is_none() {
                let rty = ctx.unifier.resolve(&ty);
                crate::passes::stmt_resolve::is_zero_arg_destruct_ctor(ctx, &rty, &bv.name.name)
            } else {
                None
            };
            if zero_ctor.is_none() {
                scope.insert(
                    bv.name.name.clone(),
                    LocalBinding {
                        id,
                        ty: ty.clone(),
                        is_ghost: eff_ghost,
                        is_mutable: false,
                    },
                );
            }
            r_vars.push(VarDeclHir {
                id,
                name: bv.name.name.clone(),
                ty,
                is_ghost: eff_ghost,
                is_assumption: false,
                is_new: false,
                is_older: false,
                default: None,
                span: bv.span,
            });
        }
        let r_body = resolve_expr(ctx, scope, spec.body, expected);
        let out_ty = r_body.ty.clone();
        scope.pop_frame();
        if spec.vars.iter().any(|bv| bv.destruct_path.is_some()) || spec.vars.len() > 1 {
            wrap_destructured_let(ctx, &inner_spec, r_vars, else_rhs, r_body, &out_ty)
        } else {
            if let Some(rv0) = r_vars.first()
                && let Some(er0) = else_rhs.first()
            {
                let _ = ctx.unifier.unify(&rv0.ty, &er0.ty);
            }
            TypedExpr {
                kind: TypedExprKind::Let {
                    is_ghost: spec.is_ghost,
                    vars: r_vars,
                    is_such_that: false,
                    rhs: else_rhs,
                    body: Box::new(r_body),
                },
                ty: out_ty,
                span: spec.span,
            }
        }
    } else {
        resolve_expr(ctx, scope, spec.body, expected)
    };
    scope.pop_frame();
    let tmp_ty = ctx.unifier.resolve(&tmp_ty);
    rhs0.ty = ctx.unifier.resolve(&rhs0.ty);
    let out_ty = else_expr.ty.clone();
    let if_expr = TypedExpr {
        kind: TypedExprKind::If {
            cond: Box::new(fail_expr),
            then_branch: Box::new(prop_expr),
            else_branch: Box::new(else_expr),
        },
        ty: out_ty.clone(),
        span: spec.span,
    };
    let tmp_var = VarDeclHir {
        id: tmp_id,
        name: tmp_name,
        ty: tmp_ty,
        is_ghost: spec.is_ghost,
        is_assumption: false,
        is_new: false,
        is_older: false,
        default: None,
        span: rhs0.span,
    };
    TypedExpr {
        kind: TypedExprKind::Let {
            is_ghost: spec.is_ghost,
            vars: vec![tmp_var],
            is_such_that: false,
            rhs: vec![rhs0],
            body: Box::new(if_expr),
        },
        ty: out_ty,
        span: spec.span,
    }
}

fn wrap_destructured_let(
    ctx: &mut ResolverCtx,
    spec: &LetExprSpec<'_>,
    r_vars: Vec<VarDeclHir>,
    r_rhs: Vec<TypedExpr>,
    r_body: TypedExpr,
    out_ty: &Ty,
) -> TypedExpr {
    let destruct =
        build_destruct_bindings(ctx, spec.vars, r_vars, &r_rhs, "_let_pat_", spec.is_ghost);
    let mut inner_body = r_body;
    for astmt in destruct.ctor_asserts.into_iter().rev() {
        let asp = astmt.span;
        inner_body = TypedExpr {
            kind: TypedExprKind::StmtExpr {
                stmt: Box::new(astmt),
                expr: Box::new(inner_body),
            },
            ty: out_ty.clone(),
            span: asp,
        };
    }
    let outer_body = if destruct.kept_vars.is_empty() {
        inner_body
    } else {
        TypedExpr {
            kind: TypedExprKind::Let {
                is_ghost: spec.is_ghost,
                vars: destruct.kept_vars,
                is_such_that: false,
                rhs: destruct.extracted_rhs,
                body: Box::new(inner_body),
            },
            ty: out_ty.clone(),
            span: spec.span,
        }
    };
    TypedExpr {
        kind: TypedExprKind::Let {
            is_ghost: spec.is_ghost,
            vars: destruct.tmp_vars,
            is_such_that: false,
            rhs: r_rhs,
            body: Box::new(outer_body),
        },
        ty: out_ty.clone(),
        span: spec.span,
    }
}

pub(crate) struct DestructuredBindings {
    pub(crate) tmp_vars: Vec<VarDeclHir>,
    pub(crate) ctor_asserts: Vec<crate::model::hir::TypedStmt>,
    pub(crate) kept_vars: Vec<VarDeclHir>,
    pub(crate) extracted_rhs: Vec<TypedExpr>,
}

pub(crate) fn build_destruct_bindings(
    ctx: &mut ResolverCtx,
    vars: &[bayleaf_syntax::BoundVar],
    r_vars: Vec<VarDeclHir>,
    rhs_exprs: &[TypedExpr],
    tmp_prefix: &str,
    is_ghost: bool,
) -> DestructuredBindings {
    let mut tmp_vars = Vec::with_capacity(rhs_exprs.len());
    let mut tmp_exprs = Vec::with_capacity(rhs_exprs.len());
    for rhs_e in rhs_exprs {
        let tid = ctx.alloc_local();
        let tname = format!("{tmp_prefix}{}", tid.0);
        let tty = ctx.unifier.resolve(&rhs_e.ty);
        tmp_vars.push(VarDeclHir {
            id: tid,
            name: tname.clone(),
            ty: tty.clone(),
            is_ghost,
            is_assumption: false,
            is_new: false,
            is_older: false,
            default: None,
            span: rhs_e.span,
        });
        tmp_exprs.push(TypedExpr {
            kind: TypedExprKind::Local(tid, tname),
            ty: tty,
            span: rhs_e.span,
        });
    }
    let mut kept_vars = Vec::with_capacity(r_vars.len());
    let mut extracted_rhs = Vec::with_capacity(r_vars.len());
    let mut ctor_asserts = Vec::new();
    for (idx, (bv, mut rv)) in vars.iter().zip(r_vars).enumerate() {
        let fallback = TypedExpr {
            kind: TypedExprKind::BoolLit(false),
            ty: Ty::Error,
            span: bv.span,
        };
        let ext = if let Some((rhs_idx, path)) = &bv.destruct_path {
            let base = tmp_exprs.get(*rhs_idx).cloned().unwrap_or(fallback);
            build_destructured_expr(ctx, base, path, bv.span)
        } else if vars.len() > 1 && tmp_exprs.len() == 1 {
            let base = tmp_exprs.first().cloned().unwrap_or(fallback);
            build_destructured_expr(ctx, base, &[(None, idx)], bv.span)
        } else {
            tmp_exprs.get(idx).cloned().unwrap_or(fallback)
        };
        if bv.destruct_path.is_some()
            && bv.ty.is_none()
            && let Some((dt_id, ctor_idx)) =
                crate::passes::stmt_resolve::is_zero_arg_destruct_ctor(ctx, &ext.ty, &bv.name.name)
        {
            ctor_asserts.push(crate::model::hir::TypedStmt {
                kind: crate::model::hir::TypedStmtKind::Assert {
                    label: None,
                    expr: TypedExpr {
                        kind: TypedExprKind::DatatypeDiscriminator {
                            receiver: Box::new(ext),
                            datatype: dt_id,
                            ctor_idx,
                        },
                        ty: Ty::Bool,
                        span: bv.span,
                    },
                    by_block: None,
                    is_split_here: false,
                    is_focus: false,
                },
                span: bv.span,
            });
        } else {
            let _ = ctx.unifier.unify(&rv.ty, &ext.ty);
            rv.ty = ctx.unifier.resolve(&rv.ty);
            kept_vars.push(rv);
            extracted_rhs.push(ext);
        }
    }
    DestructuredBindings {
        tmp_vars,
        ctor_asserts,
        kept_vars,
        extracted_rhs,
    }
}

fn resolve_match_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    scrutinee: &Expr,
    cases: &[bayleaf_syntax::MatchCaseExpr],
    expected: Option<&Ty>,
    span: Span,
) -> TypedExpr {
    let r_scrut = resolve_expr(ctx, scope, scrutinee, None);
    let scrut_ty = ctx.unifier.resolve(&r_scrut.ty);
    if !ctx.type_system_refresh
        && matches!(scrut_ty, Ty::Proxy(_))
        && matches!(
            r_scrut.kind,
            TypedExprKind::Local(id, _) if scope.unannotated_locals.contains(&id)
        )
        && !ctx.included_files.contains(&span.file)
    {
        ctx.error(
            r_scrut.span,
            "the type of the match expression scrutinee is underspecified",
        );
    }
    let mut r_cases = Vec::with_capacity(cases.len());
    let mut result_ty = expected.cloned();
    for case in cases {
        scope.push_frame();
        let pat = resolve_pattern(ctx, scope, &case.pattern, &scrut_ty);
        let body = resolve_expr(ctx, scope, &case.body, result_ty.as_ref());
        if let Some(rt) = &result_ty {
            let _ = ctx.unifier.unify(rt, &body.ty);
        } else {
            result_ty = Some(body.ty.clone());
        }
        scope.pop_frame();
        r_cases.push(TypedMatchCaseExpr {
            pattern: pat,
            body,
            span: case.span,
        });
    }
    let ty = if let Some(t) = result_ty {
        ctx.unifier.resolve(&t)
    } else {
        ctx.unifier.fresh_proxy()
    };
    TypedExpr {
        kind: TypedExprKind::Match {
            scrutinee: Box::new(r_scrut),
            cases: r_cases,
        },
        ty,
        span,
    }
}

fn resolve_lambda_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    params: &[bayleaf_syntax::BoundVar],
    specs: &[bayleaf_syntax::SpecClause],
    body: &Expr,
    span: Span,
) -> TypedExpr {
    scope.push_frame();
    let mut r_params = Vec::with_capacity(params.len());
    for p in params {
        let id = ctx.alloc_local();
        let ty = if let Some(te) = p.ty.as_ref() {
            resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, te)
        } else {
            ctx.unifier.fresh_proxy()
        };
        scope.insert(
            p.name.name.clone(),
            LocalBinding {
                id,
                ty: ty.clone(),
                is_ghost: false,
                is_mutable: false,
            },
        );
        r_params.push(VarDeclHir {
            id,
            name: p.name.name.clone(),
            ty,
            is_ghost: false,
            is_assumption: false,
            is_new: false,
            is_older: false,
            default: None,
            span: p.span,
        });
    }
    let prev_ghost = scope.in_ghost_or_spec;
    scope.in_ghost_or_spec = true;
    let mut reqs = Vec::new();
    let mut reads = Vec::new();
    let mut reads_star = false;
    for s in specs {
        match s {
            bayleaf_syntax::SpecClause::Requires { expr, .. } => {
                reqs.push(resolve_expr(ctx, scope, expr, Some(&Ty::Bool)));
            }
            bayleaf_syntax::SpecClause::Reads { frames, .. } => {
                for fr in frames {
                    match fr {
                        bayleaf_syntax::FrameExpr::Expr(e) => {
                            reads.push(resolve_expr(ctx, scope, e, None));
                        }
                        bayleaf_syntax::FrameExpr::Star(_) => reads_star = true,
                        bayleaf_syntax::FrameExpr::Backtick(id) => {
                            if let Some((this_ty, _)) = &scope.this_binding {
                                reads.push(TypedExpr {
                                    kind: TypedExprKind::This,
                                    ty: this_ty.clone(),
                                    span: id.span,
                                });
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    scope.in_ghost_or_spec = prev_ghost;
    let r_body = resolve_expr(ctx, scope, body, None);
    let arrow_ty = Ty::Arrow {
        kind: bayleaf_syntax::ArrowKind::Total,
        params: r_params.iter().map(|p| p.ty.clone()).collect(),
        ret: Box::new(r_body.ty.clone()),
    };
    scope.pop_frame();
    TypedExpr {
        kind: TypedExprKind::Lambda {
            params: r_params,
            requires: reqs,
            reads,
            reads_star,
            body: Box::new(r_body),
        },
        ty: arrow_ty,
        span,
    }
}

fn resolve_allocated_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    inner: &Expr,
    span: Span,
) -> TypedExpr {
    let prev_ghost = scope.in_ghost_or_spec;
    scope.in_ghost_or_spec = true;
    let r_inner = resolve_expr(ctx, scope, inner, None);
    scope.in_ghost_or_spec = prev_ghost;
    TypedExpr {
        kind: TypedExprKind::Allocated(Box::new(r_inner)),
        ty: Ty::Bool,
        span,
    }
}

fn resolve_prefix_bound(ctx: &mut ResolverCtx, scope: &mut LocalScope, k: &Expr) -> TypedExpr {
    let exp = (is_numeric_lit_expr(k) || needs_expected_context(k)).then_some(&Ty::Ordinal);
    let rk = resolve_expr(ctx, scope, k, exp);
    let kt = ctx.unifier.resolve(&rk.ty);
    if matches!(kt, Ty::Proxy(_)) {
        let _ = ctx.unifier.unify(&rk.ty, &Ty::Ordinal);
    } else if !matches!(
        kt.unwrap_subset_base(),
        Ty::Ordinal | Ty::Int | Ty::Nat | Ty::Error
    ) {
        ctx.error(
            rk.span,
            format!("prefix bound must have ORDINAL or nat type (got '{kt}')"),
        );
    }
    rk
}

fn resolve_prefix_eq_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    is_neq: bool,
    k: &Expr,
    left: &Expr,
    right: &Expr,
    span: Span,
) -> TypedExpr {
    let prev_ghost = scope.in_ghost_or_spec;
    scope.in_ghost_or_spec = true;
    let rk = resolve_prefix_bound(ctx, scope, k);
    let (rl, rr) = if needs_expected_context(left) && !needs_expected_context(right) {
        let rr = resolve_expr(ctx, scope, right, None);
        let rl = resolve_expr(ctx, scope, left, Some(&rr.ty));
        (rl, rr)
    } else {
        let rl = resolve_expr(ctx, scope, left, None);
        let rr = resolve_expr(ctx, scope, right, Some(&rl.ty));
        (rl, rr)
    };
    scope.in_ghost_or_spec = prev_ghost;
    let lt = ctx.unifier.resolve(&rl.ty);
    let rt = ctx.unifier.resolve(&rr.ty);
    if !matches!(lt, Ty::Proxy(_) | Ty::Error) && !matches!(rt, Ty::Proxy(_) | Ty::Error) {
        let is_codata = matches!(
            lt.unwrap_subset_base(),
            Ty::Datatype { id, .. } if ctx.datatype(*id).is_some_and(|d| d.is_codatatype)
        );
        if !is_codata && !ctx.included_files.contains(&span.file) {
            ctx.error(
                span,
                format!("prefix equality can only be applied to codatatypes (got '{lt}')"),
            );
        }
    }
    TypedExpr {
        kind: TypedExprKind::PrefixEq {
            k: Box::new(rk),
            left: Box::new(rl),
            right: Box::new(rr),
            is_neq,
        },
        ty: Ty::Bool,
        span,
    }
}

#[allow(clippy::too_many_arguments)]
pub fn resolve_new_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    ty: Option<&TypeExpr>,
    ctor: Option<&Ident>,
    dims: &[Expr],
    init: Option<&Expr>,
    expected: Option<&Ty>,
    span: Span,
) -> TypedExpr {
    let mut r_dims = Vec::with_capacity(dims.len());
    for d in dims {
        let rd = resolve_expr(ctx, scope, d, None);
        if !rd.ty.is_int_family()
            && !matches!(rd.ty, Ty::Proxy(_) | Ty::Error | Ty::TypeParam { .. })
        {
            let _ = ctx.unifier.unify(&rd.ty, &Ty::Int);
        }
        r_dims.push(rd);
    }
    if !dims.is_empty() {
        return resolve_new_array_with_dims(ctx, scope, ty, r_dims, init, expected, span);
    }
    if matches!(init, Some(Expr::SeqDisplay(_, _))) {
        let elem_ty = match ty {
            Some(t) => resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t),
            None => match expected.map(|e| ctx.unifier.resolve(e)) {
                Some(Ty::Array { elem, .. }) => *elem,
                _ => ctx.unifier.fresh_proxy(),
            },
        };
        let r_init = init.map(|init_expr| {
            let seq_exp = Ty::Seq(Box::new(elem_ty.clone()));
            Box::new(resolve_expr(ctx, scope, init_expr, Some(&seq_exp)))
        });
        let elem_resolved = ctx.unifier.resolve(&elem_ty);
        return TypedExpr {
            kind: TypedExprKind::NewArray {
                elem_ty: elem_resolved.clone(),
                dims: Vec::new(),
                init: r_init,
            },
            ty: Ty::Array {
                dims: 1,
                elem: Box::new(elem_resolved),
                nullable: false,
            },
            span,
        };
    }
    resolve_new_object_expr(ctx, scope, ty, ctor, init, expected, span)
}

fn resolve_new_array_with_dims(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    ty: Option<&TypeExpr>,
    r_dims: Vec<TypedExpr>,
    init: Option<&Expr>,
    expected: Option<&Ty>,
    span: Span,
) -> TypedExpr {
    let elem_ty = match ty {
        Some(t) => resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t),
        None => match expected.map(|e| ctx.unifier.resolve(e)) {
            Some(Ty::Array { elem, .. }) => *elem,
            _ => ctx.unifier.fresh_proxy(),
        },
    };
    let r_init = init.map(|init_expr| {
        if matches!(init_expr, Expr::SeqDisplay(..)) {
            let seq_exp = Ty::Seq(Box::new(elem_ty.clone()));
            Box::new(resolve_expr(ctx, scope, init_expr, Some(&seq_exp)))
        } else if !ctx.type_system_refresh
            && ty.is_none()
            && !matches!(init_expr, Expr::Lambda { .. })
        {
            let r = resolve_expr(ctx, scope, init_expr, None);
            let r_ty = ctx.unifier.resolve(&r.ty);
            let elem_res = ctx.unifier.resolve(&elem_ty);
            if let Ty::Arrow { ret, .. } = &r_ty {
                let ret_res = ctx.unifier.resolve(ret);
                if matches!(elem_res, Ty::Proxy(_)) {
                    let _ = ctx.unifier.unify(&elem_ty, &ret_res);
                } else if ret_res != elem_res
                    && !matches!(ret_res, Ty::Error | Ty::Proxy(_))
                    && !matches!(elem_res, Ty::Error)
                {
                    ctx.error(
                        r.span,
                        format!("type mismatch: expected '{elem_res}', got '{ret_res}'"),
                    );
                }
            }
            Box::new(r)
        } else {
            let arrow_exp = Ty::Arrow {
                kind: bayleaf_syntax::ArrowKind::Total,
                params: vec![Ty::Int; r_dims.len()],
                ret: Box::new(elem_ty.clone()),
            };
            let r = resolve_expr(ctx, scope, init_expr, Some(&arrow_exp));
            let _ = ctx.unifier.unify(&r.ty, &arrow_exp);
            Box::new(r)
        }
    });
    let elem_resolved = ctx.unifier.resolve(&elem_ty);
    let arr_ty = Ty::Array {
        dims: r_dims.len(),
        elem: Box::new(elem_resolved.clone()),
        nullable: false,
    };
    if ty.is_some()
        && let Some(exp) = expected
    {
        let want = ctx.unifier.resolve(exp);
        if !ctx.unifier.unify(&arr_ty, &want)
            && !is_assignable_subtype_opts(ctx.type_system_refresh, &ctx.program, &arr_ty, &want)
            && !matches!(want, Ty::Error | Ty::Proxy(_))
        {
            ctx.error(
                span,
                format!("type mismatch: expected '{want}', got '{arr_ty}'"),
            );
        }
    }
    TypedExpr {
        kind: TypedExprKind::NewArray {
            elem_ty: elem_resolved,
            dims: r_dims,
            init: r_init,
        },
        ty: arr_ty,
        span,
    }
}

fn resolve_new_object_ty(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    ty: Option<&TypeExpr>,
    expected: Option<&Ty>,
) -> (Ty, Option<String>) {
    let mut stripped_ctor_name: Option<String> = None;
    let mut out = match ty {
        Some(t) => {
            let mut resolved = if let TypeExpr::Named {
                path,
                args,
                span: tspan,
            } = t
                && path.len() >= 2
            {
                let prev = ctx.report_unresolved_types;
                ctx.report_unresolved_types = false;
                let attempt = resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t);
                ctx.report_unresolved_types = prev;
                if matches!(attempt, Ty::Error) {
                    stripped_ctor_name = path.last().map(|id| id.name.clone());
                    let stripped = TypeExpr::Named {
                        path: path[..path.len() - 1].to_vec(),
                        args: args.clone(),
                        span: *tspan,
                    };
                    resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, &stripped)
                } else {
                    attempt
                }
            } else {
                resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t)
            };
            if let Ty::Class {
                id,
                name,
                args,
                nullable,
            } = &resolved
                && args.is_empty()
                && let Some(cl) = ctx.class_decl(*id).cloned()
                && !cl.type_params.is_empty()
            {
                let proxies = cl
                    .type_params
                    .iter()
                    .map(|_| ctx.unifier.fresh_proxy())
                    .collect();
                resolved = Ty::Class {
                    id: *id,
                    name: name.clone(),
                    args: proxies,
                    nullable: *nullable,
                };
            }
            resolved
        }
        None => expected.map_or(Ty::Object { nullable: false }, |e| ctx.unifier.resolve(e)),
    };
    if let Some(exp) = expected {
        let _ = ctx.unifier.unify(&out, exp);
        out = ctx.unifier.resolve(&out);
    }
    (out, stripped_ctor_name)
}

fn find_new_object_ctor(
    ctx: &ResolverCtx,
    out: &Ty,
    wanted_ctor: Option<&str>,
    has_init: bool,
) -> (Option<DefId>, Vec<Ty>) {
    let Ty::Class { id, args, .. } = out else {
        return (None, Vec::new());
    };
    let Some(cl) = ctx.class_decl(*id) else {
        return (None, Vec::new());
    };
    let mapping: Vec<(u32, Ty)> = cl
        .type_params
        .iter()
        .map(|tp| tp.id)
        .zip(args.iter().cloned())
        .collect();
    let mut fallback_ctor = None;
    let mut fallback_init_method = None;
    let mut found = None;
    for &mid in &cl.methods {
        let Some(m) = ctx.method(mid) else {
            continue;
        };
        if m.kind != bayleaf_syntax::MethodKind::Constructor {
            if let Some(cname) = wanted_ctor
                && m.kind == bayleaf_syntax::MethodKind::Method
                && !m.is_static
                && m.returns.is_empty()
                && m.name == cname
                && fallback_init_method.is_none()
            {
                fallback_init_method = Some(m);
            }
            continue;
        }
        if let Some(cname) = wanted_ctor {
            if m.name == cname {
                found = Some(m);
                break;
            }
        } else if has_init {
            if m.name == "constructor" {
                found = Some(m);
                break;
            }
            if fallback_ctor.is_none() {
                fallback_ctor = Some(m);
            }
        } else if m.name == "constructor" && m.params.is_empty() {
            found = Some(m);
            break;
        }
    }
    found
        .or(fallback_ctor)
        .or(fallback_init_method)
        .map_or_else(
            || (None, Vec::new()),
            |m| {
                (
                    Some(m.id),
                    m.params
                        .iter()
                        .map(|p| p.ty.substitute_params(&mapping))
                        .collect(),
                )
            },
        )
}

fn resolve_new_object_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    ty: Option<&TypeExpr>,
    ctor: Option<&Ident>,
    init: Option<&Expr>,
    expected: Option<&Ty>,
    span: Span,
) -> TypedExpr {
    let (out, stripped_ctor_name) = resolve_new_object_ty(ctx, scope, ty, expected);
    let wanted_ctor = ctor
        .map(|c| c.name.as_str())
        .or(stripped_ctor_name.as_deref());
    let (resolved_ctor_id, param_exps) =
        find_new_object_ctor(ctx, &out, wanted_ctor, init.is_some());
    let mut resolved_args: Vec<TypedExpr> = Vec::new();
    if let Some(init_expr) = init {
        match init_expr {
            Expr::Tuple(elems, _) => {
                for (idx, elem) in elems.iter().enumerate() {
                    resolved_args.push(resolve_expr(ctx, scope, elem, param_exps.get(idx)));
                }
            }
            Expr::Paren(inner, _) => {
                resolved_args.push(resolve_expr(ctx, scope, inner, param_exps.first()));
            }
            other => {
                resolved_args.push(resolve_expr(ctx, scope, other, param_exps.first()));
            }
        }
    }
    let out_ty = ctx.unifier.resolve(&out);
    match &out_ty {
        Ty::Class { id, args, .. } => TypedExpr {
            kind: TypedExprKind::NewObject {
                class_id: Some(*id),
                ctor_id: resolved_ctor_id,
                type_args: args.clone(),
                args: resolved_args,
            },
            ty: out_ty,
            span,
        },
        _ => TypedExpr {
            kind: TypedExprKind::NewObject {
                class_id: None,
                ctor_id: None,
                type_args: Vec::new(),
                args: resolved_args,
            },
            ty: out_ty,
            span,
        },
    }
}

fn resolve_ident_on_this(
    ctx: &ResolverCtx,
    this_ty: &Ty,
    name: &str,
    span: Span,
) -> Option<TypedExpr> {
    let base_this_ty = this_ty.unwrap_newtype_and_subset_base().clone();
    let this_expr = TypedExpr {
        kind: TypedExprKind::This,
        ty: this_ty.clone(),
        span,
    };
    if let Some(builtin) = resolve_builtin_member(&this_expr, &base_this_ty, name, span) {
        return Some(builtin);
    }
    let mut visited = HashSet::new();
    if let Some((fid, _)) = lookup_fn_on_ty(ctx, this_ty, name, &mut visited)
        && let Some(f) = ctx.function(fid)
    {
        let arrow = Ty::Arrow {
            kind: bayleaf_syntax::ArrowKind::Pure,
            params: f.params.iter().map(|p| p.ty.clone()).collect(),
            ret: Box::new(f.return_ty.clone()),
        };
        return Some(TypedExpr {
            kind: TypedExprKind::FunctionCall {
                func: fid,
                type_args: Vec::new(),
                receiver: Some(Box::new(this_expr)),
                prefix_k: None,
                args: Vec::new(),
            },
            ty: arrow,
            span,
        });
    }
    if let Some(resolved) = resolve_non_heap_member(ctx, &this_expr, this_ty, name, span) {
        return Some(resolved);
    }
    if let Some(member_ty) =
        crate::passes::pretype::lookup_member_type_on_ty(&ctx.program, this_ty, name)
    {
        let owner = lookup_field_owner_on_ty(ctx, this_ty, name);
        return Some(TypedExpr {
            kind: TypedExprKind::FieldRead {
                receiver: Box::new(this_expr),
                owner,
                field: name.to_owned(),
            },
            ty: member_ty,
            span,
        });
    }
    None
}

fn resolve_ident_expr(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    name: &str,
    type_args: &[Ty],
    span: Span,
    expected: Option<&Ty>,
) -> TypedExpr {
    if let Some(local) = scope.lookup(name) {
        return TypedExpr {
            kind: TypedExprKind::Local(local.id, name.to_owned()),
            ty: local.ty.clone(),
            span,
        };
    }
    if let Some((this_ty, _)) = &scope.this_binding
        && let Some(resolved) = resolve_ident_on_this(ctx, this_ty, name, span)
    {
        return resolved;
    }
    if let Some(val) = ctx.lookup_value_in_mod(scope.mod_idx, name) {
        ctx.check_value_ambiguity(scope.mod_idx, name, span);
        return resolve_value_def(ctx, &val, type_args, span, expected);
    }
    if let Some(owner_id) = scope.enclosing_datatype {
        if let Some(cid) = lookup_const_by_owner(ctx, owner_id, name)
            && let Some(c) = ctx.const_decl(cid)
        {
            let owner_ty =
                crate::passes::stmt_resolve::owner_self_ty_public(&ctx.program, owner_id);
            let ty = owner_ty
                .as_ref()
                .and_then(|ot| {
                    crate::passes::pretype::lookup_member_type_on_ty(&ctx.program, ot, name)
                })
                .unwrap_or_else(|| c.ty.clone());
            return TypedExpr {
                kind: TypedExprKind::ConstRef(cid, c.name.clone(), None),
                ty,
                span,
            };
        }
        if let Some(fid) = lookup_fn_by_owner(ctx, owner_id, name) {
            return resolve_value_def(ctx, &ValueDef::Function(fid), type_args, span, expected);
        }
        if let Some(dt) = ctx.datatype(owner_id).cloned()
            && let Some(cidx) = dt.ctors.iter().position(|c| c.name == name)
            && dt.ctors[cidx].params.is_empty()
        {
            let targs = choose_ctor_type_args(ctx, &dt, type_args, expected);
            return instantiate_ctor(ctx, &dt, cidx, &targs, Vec::new(), span);
        }
    }
    if let Some(exp) = expected
        && let Ty::Datatype { id, args, .. } = ctx.unifier.resolve(exp)
        && (ctx.module_reveals_datatype(scope.mod_idx, id)
            || ctx.included_files.contains(&span.file))
        && let Some(dt) = ctx.datatype(id).cloned()
        && let Some(cidx) = dt.ctors.iter().position(|c| c.name == name)
        && dt.ctors[cidx].params.is_empty()
    {
        return instantiate_ctor(ctx, &dt, cidx, &args, Vec::new(), span);
    }
    if name == "locals" && ctx.referrers && scope.in_method {
        return TypedExpr {
            kind: TypedExprKind::MemLoc {
                receiver: None,
                field: None,
                indices: Vec::new(),
            },
            ty: Ty::Object { nullable: false },
            span,
        };
    }
    ctx.error(span, format!("unresolved identifier: {name}"));
    err_expr(span)
}

fn resolve_non_heap_member(
    ctx: &ResolverCtx,
    rec: &TypedExpr,
    rec_ty: &Ty,
    name: &str,
    span: Span,
) -> Option<TypedExpr> {
    let base_rec = rec_ty.unwrap_newtype_and_subset_base();
    if let Ty::Datatype { id, args, .. } = base_rec
        && let Some(dt) = ctx.datatype(*id)
    {
        if let Some(cname) = name.strip_suffix('?')
            && let Some(cidx) = dt.ctors.iter().position(|c| c.name == cname)
        {
            return Some(TypedExpr {
                kind: TypedExprKind::DatatypeDiscriminator {
                    receiver: Box::new(rec.clone()),
                    datatype: *id,
                    ctor_idx: cidx,
                },
                ty: Ty::Bool,
                span,
            });
        }
        let mapping: Vec<(u32, Ty)> = dt
            .type_params
            .iter()
            .zip(args.iter())
            .map(|(tp, a)| (tp.id, a.clone()))
            .collect();
        for ctor in &dt.ctors {
            if let Some(field) = ctor.params.iter().find(|p| p.name == name) {
                let field_ty = if mapping.is_empty() {
                    field.ty.clone()
                } else {
                    field.ty.substitute_params(&mapping)
                };
                return Some(TypedExpr {
                    kind: TypedExprKind::DatatypeDestructor {
                        receiver: Box::new(rec.clone()),
                        datatype: *id,
                        field_name: name.to_owned(),
                    },
                    ty: field_ty,
                    span,
                });
            }
        }
    }
    if let Ty::Datatype { id, .. } | Ty::Newtype { id, .. } | Ty::Opaque { id, .. } =
        rec_ty.unwrap_subset_base()
        && let Some(cid) = lookup_const_by_owner(ctx, *id, name)
        && let Some(c) = ctx.const_decl(cid)
    {
        return Some(TypedExpr {
            kind: TypedExprKind::ConstRef(
                cid,
                c.name.clone(),
                (!c.is_static).then(|| Box::new(rec.clone())),
            ),
            ty: c.ty.clone(),
            span,
        });
    }
    None
}

fn resolve_value_def(
    ctx: &mut ResolverCtx,
    val: &ValueDef,
    type_args: &[Ty],
    span: Span,
    expected: Option<&Ty>,
) -> TypedExpr {
    resolve_value_def_in_mod(ctx, None, val, type_args, span, expected)
}

fn resolve_fn_value_def_in_mod(
    ctx: &mut ResolverCtx,
    target_mod: Option<usize>,
    fid: DefId,
    type_args: &[Ty],
    span: Span,
) -> TypedExpr {
    let Some(f) = ctx.function(fid).cloned() else {
        return err_expr(span);
    };
    let mut mapping: Vec<(u32, Ty)> = Vec::new();
    if let Some(owner_id) = f.enclosing_datatype {
        let owner_tps: Vec<u32> = ctx
            .datatype(owner_id)
            .map(|d| &d.type_params)
            .or_else(|| ctx.class_decl(owner_id).map(|c| &c.type_params))
            .or_else(|| ctx.trait_decl(owner_id).map(|t| &t.type_params))
            .or_else(|| ctx.opaque(owner_id).map(|o| &o.type_params))
            .map_or_else(Vec::new, |tps| tps.iter().map(|tp| tp.id).collect());
        for tp_id in owner_tps {
            mapping.push((tp_id, ctx.unifier.fresh_proxy()));
        }
    }
    let targs = if type_args.is_empty() {
        f.type_params
            .iter()
            .map(|_| ctx.unifier.fresh_proxy())
            .collect()
    } else {
        type_args.to_vec()
    };
    mapping.extend(f.type_params.iter().map(|tp| tp.id).zip(targs.clone()));
    let kind = fn_arrow_kind(&f);
    let export_sig = target_mod.and_then(|tm| ctx.export_fn_sigs.get(&(tm, fid)).cloned());
    let (raw_params, raw_ret): (Vec<Ty>, Ty) = export_sig
        .unwrap_or_else(|| (f.params.iter().map(|p| p.ty.clone()).collect(), f.return_ty));
    let arrow = Ty::Arrow {
        kind,
        params: raw_params
            .iter()
            .map(|ty| ty.substitute_params(&mapping))
            .collect(),
        ret: Box::new(raw_ret.substitute_params(&mapping)),
    };
    TypedExpr {
        kind: TypedExprKind::FunctionCall {
            func: fid,
            type_args: targs,
            receiver: None,
            prefix_k: None,
            args: Vec::new(),
        },
        ty: arrow,
        span,
    }
}

fn resolve_value_def_in_mod(
    ctx: &mut ResolverCtx,
    target_mod: Option<usize>,
    val: &ValueDef,
    type_args: &[Ty],
    span: Span,
    expected: Option<&Ty>,
) -> TypedExpr {
    match val {
        ValueDef::Const(id) => {
            let ty = target_mod
                .and_then(|tm| ctx.export_const_tys.get(&(tm, *id)).cloned())
                .or_else(|| ctx.const_decl(*id).map(|c| c.ty.clone()))
                .unwrap_or(Ty::Error);
            let name = ctx
                .const_decl(*id)
                .map_or_else(|| "const".to_owned(), |c| c.name.clone());
            TypedExpr {
                kind: TypedExprKind::ConstRef(*id, name, None),
                ty,
                span,
            }
        }
        ValueDef::DatatypeCtor {
            datatype, ctor_idx, ..
        } => {
            let Some(dt) = ctx.datatype(*datatype).cloned() else {
                return err_expr(span);
            };
            let targs = choose_ctor_type_args(ctx, &dt, type_args, expected);
            instantiate_ctor(ctx, &dt, *ctor_idx, &targs, Vec::new(), span)
        }
        ValueDef::Function(fid) => {
            resolve_fn_value_def_in_mod(ctx, target_mod, *fid, type_args, span)
        }
        ValueDef::Overloaded(candidates) => {
            if let Some(Ty::Datatype { id, .. }) = expected.map(|t| ctx.unifier.resolve(t))
                && let Some(c) = candidates.iter().find(
                    |v| matches!(v, ValueDef::DatatypeCtor { datatype, .. } if *datatype == id),
                )
            {
                return resolve_value_def(ctx, c, type_args, span, expected);
            }
            if let Some(c) = candidates.iter().find(|v| {
                matches!(
                    v,
                    ValueDef::Const(_) | ValueDef::DatatypeCtor { .. } | ValueDef::Function(_)
                )
            }) {
                return resolve_value_def(ctx, c, type_args, span, expected);
            }
            err_expr(span)
        }
        ValueDef::Field { ty, .. } => TypedExpr {
            kind: TypedExprKind::Error,
            ty: ty.clone(),
            span,
        },
        ValueDef::Method(_) | ValueDef::Module(_) => err_expr(span),
    }
}

fn choose_ctor_type_args(
    ctx: &mut ResolverCtx,
    dt: &crate::model::hir::DatatypeHir,
    explicit: &[Ty],
    expected: Option<&Ty>,
) -> Vec<Ty> {
    if !explicit.is_empty() {
        return explicit.to_vec();
    }
    if let Some(exp) = expected
        && let Ty::Datatype { id, args, .. } = ctx.unifier.resolve(exp)
        && id == dt.id
        && args.len() == dt.type_params.len()
    {
        return args;
    }
    dt.type_params
        .iter()
        .map(|_| ctx.unifier.fresh_proxy())
        .collect()
}

fn instantiate_ctor(
    ctx: &ResolverCtx,
    dt: &crate::model::hir::DatatypeHir,
    ctor_idx: usize,
    type_args: &[Ty],
    args: Vec<TypedExpr>,
    span: Span,
) -> TypedExpr {
    let resolved_targs: Vec<Ty> = type_args.iter().map(|t| ctx.unifier.resolve(t)).collect();
    TypedExpr {
        kind: TypedExprKind::DatatypeCtor {
            datatype: dt.id,
            ctor_idx,
            type_args: resolved_targs.clone(),
            args,
        },
        ty: Ty::Datatype {
            id: dt.id,
            name: dt.name.clone(),
            args: resolved_targs,
        },
        span,
    }
}

fn typedef_datatype_id(ctx: &ResolverCtx, tdef: &TypeDef) -> Option<DefId> {
    match tdef {
        TypeDef::Datatype(id) => Some(*id),
        TypeDef::Subset(id) => match ctx.subset(*id)?.base.unwrap_subset_base() {
            Ty::Datatype { id: dt_id, .. } => Some(*dt_id),
            _ => None,
        },
        TypeDef::Synonym { rhs, .. } => match rhs.unwrap_subset_base() {
            Ty::Datatype { id: dt_id, .. } => Some(*dt_id),
            _ => None,
        },
        _ => None,
    }
}

pub(crate) fn lookup_const_in_typedef(
    ctx: &ResolverCtx,
    tdef: &TypeDef,
    name: &str,
) -> Option<DefId> {
    let owner_id = match *tdef {
        TypeDef::Datatype(id)
        | TypeDef::Class { id, .. }
        | TypeDef::Trait { id, .. }
        | TypeDef::Newtype { id, .. }
        | TypeDef::Opaque(id) => id,
        TypeDef::Subset(_) | TypeDef::Synonym { .. } => typedef_datatype_id(ctx, tdef)?,
    };
    lookup_const_by_owner(ctx, owner_id, name)
}

pub(crate) fn lookup_fn_in_typedef(ctx: &ResolverCtx, tdef: &TypeDef, name: &str) -> Option<DefId> {
    let owner_id = match *tdef {
        TypeDef::Datatype(id)
        | TypeDef::Class { id, .. }
        | TypeDef::Trait { id, .. }
        | TypeDef::Newtype { id, .. }
        | TypeDef::Opaque(id) => id,
        TypeDef::Subset(_) | TypeDef::Synonym { .. } => typedef_datatype_id(ctx, tdef)?,
    };
    lookup_fn_by_owner(ctx, owner_id, name)
}

fn lookup_const_by_owner(ctx: &ResolverCtx, owner_id: DefId, name: &str) -> Option<DefId> {
    let mut visited = HashSet::new();
    lookup_const_by_owner_inner(ctx, owner_id, name, &mut visited)
}

fn lookup_const_by_owner_inner(
    ctx: &ResolverCtx,
    owner_id: DefId,
    name: &str,
    visited: &mut HashSet<DefId>,
) -> Option<DefId> {
    if !visited.insert(owner_id) {
        return None;
    }
    let (const_ids, extends): (&[DefId], &[Ty]) = if let Some(d) = ctx.datatype(owner_id) {
        (&d.consts, &d.extends)
    } else if let Some(c) = ctx.class_decl(owner_id) {
        (&c.consts, &c.extends)
    } else if let Some(t) = ctx.trait_decl(owner_id) {
        (&t.consts, &t.extends)
    } else if let Some(n) = ctx.newtype(owner_id) {
        (&n.consts, &n.extends)
    } else {
        let o = ctx.opaque(owner_id)?;
        (&o.consts, &o.extends)
    };
    if let Some(cid) = const_ids
        .iter()
        .copied()
        .find(|cid| ctx.const_decl(*cid).is_some_and(|c| c.name == name))
    {
        return Some(cid);
    }
    extends.iter().find_map(|ext| {
        if let Ty::Trait { id: tid, .. } = ext {
            lookup_const_by_owner_inner(ctx, *tid, name, visited)
        } else {
            None
        }
    })
}

fn lookup_fn_by_owner(ctx: &ResolverCtx, owner_id: DefId, name: &str) -> Option<DefId> {
    let mut visited = HashSet::new();
    lookup_fn_by_owner_inner(ctx, owner_id, name, &mut visited)
}

fn lookup_fn_by_owner_inner(
    ctx: &ResolverCtx,
    owner_id: DefId,
    name: &str,
    visited: &mut HashSet<DefId>,
) -> Option<DefId> {
    if !visited.insert(owner_id) {
        return None;
    }
    let (fn_ids, extends): (&[DefId], &[Ty]) = if let Some(d) = ctx.datatype(owner_id) {
        (&d.functions, &d.extends)
    } else if let Some(c) = ctx.class_decl(owner_id) {
        (&c.functions, &c.extends)
    } else if let Some(t) = ctx.trait_decl(owner_id) {
        (&t.functions, &t.extends)
    } else if let Some(n) = ctx.newtype(owner_id) {
        (&n.functions, &n.extends)
    } else {
        let o = ctx.opaque(owner_id)?;
        (&o.functions, &o.extends)
    };
    if let Some(fid) = fn_ids
        .iter()
        .copied()
        .find(|fid| ctx.function(*fid).is_some_and(|f| f.name == name))
    {
        return Some(fid);
    }
    extends.iter().find_map(|ext| {
        if let Ty::Trait { id: tid, .. } = ext {
            lookup_fn_by_owner_inner(ctx, *tid, name, visited)
        } else {
            None
        }
    })
}

fn lookup_const_on_ty(ctx: &ResolverCtx, ty: &Ty, name: &str) -> Option<DefId> {
    let base = ty.unwrap_subset_base();
    let owner_id = match base {
        Ty::Datatype { id, .. }
        | Ty::Class { id, .. }
        | Ty::Trait { id, .. }
        | Ty::Newtype { id, .. }
        | Ty::Opaque { id, .. } => *id,
        _ => return None,
    };
    lookup_const_by_owner(ctx, owner_id, name)
}

fn lookup_fn_on_ty(
    ctx: &ResolverCtx,
    ty: &Ty,
    name: &str,
    visited: &mut HashSet<DefId>,
) -> Option<(DefId, Vec<Ty>)> {
    let base = ty.unwrap_subset_base();
    let (fn_ids, extends, tps, args): (&[DefId], &[Ty], &[TypeParamHir], &[Ty]) = match base {
        Ty::Datatype { id, args, .. } => {
            let d = ctx.datatype(*id)?;
            (&d.functions, &d.extends, &d.type_params, args)
        }
        Ty::Class { id, args, .. } => {
            let c = ctx.class_decl(*id)?;
            (&c.functions, &c.extends, &c.type_params, args)
        }
        Ty::Trait { id, args, .. } => {
            if !visited.insert(*id) {
                return None;
            }
            let t = ctx.trait_decl(*id)?;
            (&t.functions, &t.extends, &t.type_params, args)
        }
        Ty::Newtype { id, .. } => {
            let n = ctx.newtype(*id)?;
            (&n.functions, &n.extends, &[][..], &[][..])
        }
        Ty::Opaque { id, args, .. } => {
            let o = ctx.opaque(*id)?;
            (&o.functions, &o.extends, &o.type_params, args)
        }
        _ => return None,
    };
    for &fid in fn_ids {
        if let Some(f) = ctx.function(fid)
            && f.name == name
        {
            return Some((fid, args.to_vec()));
        }
    }
    let mapping: Vec<(u32, Ty)> = tps
        .iter()
        .map(|tp| tp.id)
        .zip(args.iter().cloned())
        .collect();
    for ext in extends {
        let sub_ext = ext.substitute_params(&mapping);
        if let Some(found) = lookup_fn_on_ty(ctx, &sub_ext, name, visited) {
            return Some(found);
        }
    }
    if let Ty::Newtype { id, .. } = base
        && let Some(n) = ctx.newtype(*id).cloned()
    {
        return lookup_fn_on_ty(ctx, &n.base, name, visited);
    }
    None
}

fn extract_receiver_type_path(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    receiver: &Expr,
    allow_nested_member_ta: bool,
) -> (Option<Vec<String>>, Vec<Ty>) {
    match receiver {
        Expr::TypeAppliedIdent {
            ident, type_args, ..
        } => (
            Some(vec![ident.name.clone()]),
            type_args
                .iter()
                .map(|t| resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t))
                .collect(),
        ),
        Expr::Member {
            receiver: inner_rec,
            member,
            type_args,
            ..
        } if allow_nested_member_ta && !type_args.is_empty() => (
            try_extract_module_path(inner_rec).map(|mut p| {
                p.push(member.name.clone());
                p
            }),
            type_args
                .iter()
                .map(|t| resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t))
                .collect(),
        ),
        _ => (try_extract_module_path(receiver), Vec::new()),
    }
}

struct MemberLookupSpec<'a> {
    mod_path: &'a [String],
    receiver_ta: Vec<Ty>,
    member_name: &'a str,
    type_args: &'a [TypeExpr],
    span: Span,
    expected: Option<&'a Ty>,
}

fn resolve_typedef_const_ty(
    ctx: &mut ResolverCtx,
    tdef: &TypeDef,
    c: &crate::model::hir::ConstHir,
    receiver_ta: &[Ty],
    span: Span,
) -> Ty {
    let tps = match tdef {
        TypeDef::Datatype(id) => ctx.datatype(*id).map(|d| d.type_params.clone()),
        TypeDef::Class { id, .. } => ctx.class_decl(*id).map(|cl| cl.type_params.clone()),
        TypeDef::Trait { id, .. } => ctx.trait_decl(*id).map(|tr| tr.type_params.clone()),
        TypeDef::Newtype { id, .. } => ctx.newtype(*id).map(|n| n.type_params.clone()),
        TypeDef::Opaque(id) => ctx.opaque(*id).map(|o| o.type_params.clone()),
        _ => None,
    }
    .unwrap_or_default();
    if tps.is_empty() {
        return c.ty.clone();
    }
    if receiver_ta.is_empty() && !ctx.included_files.contains(&span.file) {
        let any_unmentioned = tps.iter().any(|tp| !ty_mentions_tp(&c.ty, tp.id));
        if any_unmentioned {
            ctx.error(
                span,
                "type of type parameter could not be determined; please specify the type explicitly",
            );
        }
    }
    let mut actual = receiver_ta.to_vec();
    while actual.len() < tps.len() {
        actual.push(ctx.unifier.fresh_proxy());
    }
    let mapping: Vec<(u32, Ty)> = tps.iter().map(|tp| tp.id).zip(actual.clone()).collect();
    let owner_ty = match tdef {
        TypeDef::Datatype(id) => Some(Ty::Datatype {
            id: *id,
            name: String::new(),
            args: actual,
        }),
        TypeDef::Class { id, .. } => Some(Ty::Class {
            id: *id,
            name: String::new(),
            args: actual,
            nullable: false,
        }),
        TypeDef::Trait { id, .. } => Some(Ty::Trait {
            id: *id,
            name: String::new(),
            args: actual,
            nullable: false,
        }),
        _ => None,
    };
    owner_ty
        .and_then(|oty| {
            crate::passes::pretype::lookup_member_type_on_ty(&ctx.program, &oty, &c.name)
        })
        .unwrap_or_else(|| c.ty.substitute_params(&mapping))
}

fn resolve_typedef_member(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    tdef: &TypeDef,
    spec: MemberLookupSpec<'_>,
) -> Option<TypedExpr> {
    if let Some(dt_id) = typedef_datatype_id(ctx, tdef)
        && (ctx.module_reveals_datatype(scope.mod_idx, dt_id)
            || ctx.included_files.contains(&spec.span.file))
        && let Some(dt) = ctx.datatype(dt_id).cloned()
        && let Some(cidx) = dt.ctors.iter().position(|c| c.name == spec.member_name)
    {
        let mut resolved_ta: Vec<Ty> = spec
            .type_args
            .iter()
            .map(|t| resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t))
            .collect();
        if resolved_ta.is_empty() && !spec.receiver_ta.is_empty() {
            resolved_ta = spec.receiver_ta;
        }
        let targs = choose_ctor_type_args(ctx, &dt, &resolved_ta, spec.expected);
        let mapping: Vec<(u32, Ty)> = dt
            .type_params
            .iter()
            .map(|tp| tp.id)
            .zip(targs.iter().cloned())
            .collect();
        let params_info: Vec<(LocalId, Option<&TypedExpr>)> = dt.ctors[cidx]
            .params
            .iter()
            .map(|p| (p.id, p.default.as_deref()))
            .collect();
        let mut slots: Vec<Option<TypedExpr>> = vec![None; params_info.len()];
        fill_default_arg_slots(ctx, None, None, &params_info, &mapping, &mut slots);
        let ctor_args: Vec<TypedExpr> = slots.into_iter().map_while(|s| s).collect();
        return Some(instantiate_ctor(
            ctx, &dt, cidx, &targs, ctor_args, spec.span,
        ));
    }
    if let Some(cid) = lookup_const_in_typedef(ctx, tdef, spec.member_name)
        && let Some(c) = ctx.const_decl(cid).cloned()
    {
        let ty = resolve_typedef_const_ty(ctx, tdef, &c, &spec.receiver_ta, spec.span);
        return Some(TypedExpr {
            kind: TypedExprKind::ConstRef(cid, c.name, None),
            ty,
            span: spec.span,
        });
    }
    if let Some(fid) = lookup_fn_in_typedef(ctx, tdef, spec.member_name) {
        let resolved_ta: Vec<Ty> = spec
            .type_args
            .iter()
            .map(|t| resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t))
            .collect();
        return Some(resolve_value_def(
            ctx,
            &ValueDef::Function(fid),
            &resolved_ta,
            spec.span,
            spec.expected,
        ));
    }
    None
}

fn resolve_module_member(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    raw_target_mod: usize,
    spec: &MemberLookupSpec<'_>,
) -> Option<TypedExpr> {
    let target_mod = ctx.effective_mod_view(scope.mod_idx, raw_target_mod);
    if let Some(val) = ctx.lookup_value_in_mod(target_mod, spec.member_name) {
        let resolved_ta: Vec<Ty> = spec
            .type_args
            .iter()
            .map(|t| resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t))
            .collect();
        let mut res = resolve_value_def_in_mod(
            ctx,
            Some(target_mod),
            &val,
            &resolved_ta,
            spec.span,
            spec.expected,
        );
        res.ty = apply_mod_opaque_substs(ctx, target_mod, &res.ty);
        if scope.mod_idx != target_mod {
            res.ty = apply_mod_opaque_substs(ctx, scope.mod_idx, &res.ty);
        }
        return Some(res);
    }
    if ctx.lookup_type_def(scope.mod_idx, spec.mod_path).is_none()
        && !ctx.modules[target_mod]
            .submodules
            .contains_key(spec.member_name)
        && !ctx.modules[target_mod]
            .alias_imports
            .contains_key(spec.member_name)
        && !ctx.included_files.contains(&spec.span.file)
    {
        ctx.error(
            spec.span,
            format!("unresolved identifier: {}", spec.member_name),
        );
        return Some(err_expr(spec.span));
    }
    None
}

fn fn_arrow_kind(f: &crate::model::hir::FunctionHir) -> bayleaf_syntax::ArrowKind {
    if !f.reads.is_empty() {
        bayleaf_syntax::ArrowKind::Total
    } else if !f.requires.is_empty() {
        bayleaf_syntax::ArrowKind::Partial
    } else {
        bayleaf_syntax::ArrowKind::Pure
    }
}

fn resolve_fn_member_on_rec(
    ctx: &mut ResolverCtx,
    rec: TypedExpr,
    fid: DefId,
    rec_ta: &[Ty],
    span: Span,
) -> Option<TypedExpr> {
    let f = ctx.function(fid).cloned()?;
    let mut mapping: Vec<(u32, Ty)> = Vec::new();
    if let Some(owner_id) = f.enclosing_datatype {
        let owner_tps: Vec<u32> = ctx
            .datatype(owner_id)
            .map(|d| &d.type_params)
            .or_else(|| ctx.class_decl(owner_id).map(|c| &c.type_params))
            .or_else(|| ctx.trait_decl(owner_id).map(|t| &t.type_params))
            .or_else(|| ctx.opaque(owner_id).map(|o| &o.type_params))
            .map_or_else(Vec::new, |tps| tps.iter().map(|tp| tp.id).collect());
        for (idx, tp_id) in owner_tps.into_iter().enumerate() {
            let arg = rec_ta
                .get(idx)
                .cloned()
                .unwrap_or_else(|| ctx.unifier.fresh_proxy());
            mapping.push((tp_id, arg));
        }
    }
    for tp in &f.type_params {
        mapping.push((tp.id, ctx.unifier.fresh_proxy()));
    }
    let arrow = Ty::Arrow {
        kind: fn_arrow_kind(&f),
        params: f
            .params
            .iter()
            .map(|p| p.ty.substitute_params(&mapping))
            .collect(),
        ret: Box::new(f.return_ty.substitute_params(&mapping)),
    };
    Some(TypedExpr {
        kind: TypedExprKind::FunctionCall {
            func: fid,
            type_args: Vec::new(),
            receiver: Some(Box::new(rec)),
            prefix_k: None,
            args: Vec::new(),
        },
        ty: arrow,
        span,
    })
}

fn resolve_dt_member_on_rec(
    ctx: &ResolverCtx,
    scope: &LocalScope,
    rec: &TypedExpr,
    base_rec_ty: &Ty,
    member_name: &str,
    span: Span,
) -> Option<TypedExpr> {
    let Ty::Datatype { id, args, .. } = base_rec_ty else {
        return None;
    };
    if !ctx.module_reveals_datatype(scope.mod_idx, *id) && !ctx.included_files.contains(&span.file)
    {
        return None;
    }
    let dt = ctx.datatype(*id)?;
    if let Some(ctor_name) = member_name.strip_suffix('?')
        && let Some(cidx) = dt.ctors.iter().position(|c| c.name == ctor_name)
    {
        return Some(TypedExpr {
            kind: TypedExprKind::DatatypeDiscriminator {
                receiver: Box::new(rec.clone()),
                datatype: *id,
                ctor_idx: cidx,
            },
            ty: Ty::Bool,
            span,
        });
    }
    let map: Vec<(u32, Ty)> = dt
        .type_params
        .iter()
        .map(|tp| tp.id)
        .zip(args.iter().cloned())
        .collect();
    for ctor in &dt.ctors {
        if let Some(field) = ctor.params.iter().find(|p| p.name == member_name) {
            return Some(TypedExpr {
                kind: TypedExprKind::DatatypeDestructor {
                    receiver: Box::new(rec.clone()),
                    datatype: *id,
                    field_name: member_name.to_owned(),
                },
                ty: field.ty.substitute_params(&map),
                span,
            });
        }
    }
    None
}

fn resolve_member_on_resolved_rec(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    rec: TypedExpr,
    member_name: &str,
    span: Span,
) -> TypedExpr {
    let rec_ty = ctx.unifier.resolve(&rec.ty);
    let base_rec_ty = rec_ty.unwrap_newtype_and_subset_base().clone();

    if let Some(res) = resolve_builtin_member(&rec, &base_rec_ty, member_name, span) {
        return res;
    }
    if let Some(res) = resolve_dt_member_on_rec(ctx, scope, &rec, &base_rec_ty, member_name, span) {
        return res;
    }
    if let Some(cid) = lookup_const_on_ty(ctx, &rec_ty, member_name)
        && let Some(c) = ctx.const_decl(cid)
    {
        let member_ty =
            crate::passes::pretype::lookup_member_type_on_ty(&ctx.program, &rec_ty, member_name)
                .unwrap_or_else(|| c.ty.clone());
        return TypedExpr {
            kind: TypedExprKind::ConstRef(
                cid,
                c.name.clone(),
                (!c.is_static).then(|| Box::new(rec)),
            ),
            ty: member_ty,
            span,
        };
    }

    let mut visited = HashSet::new();
    if let Some((fid, rec_ta)) = lookup_fn_on_ty(ctx, &rec_ty, member_name, &mut visited)
        && let Some(res) = resolve_fn_member_on_rec(ctx, rec.clone(), fid, &rec_ta, span)
    {
        return res;
    }
    if let Some(resolved) = resolve_non_heap_member(ctx, &rec, &rec_ty, member_name, span) {
        return resolved;
    }
    if let Some(member_ty) =
        crate::passes::pretype::lookup_member_type_on_ty(&ctx.program, &rec_ty, member_name)
    {
        let owner = lookup_field_owner_on_ty(ctx, &rec_ty, member_name);
        return TypedExpr {
            kind: TypedExprKind::FieldRead {
                receiver: Box::new(rec),
                owner,
                field: member_name.to_owned(),
            },
            ty: member_ty,
            span,
        };
    }
    if matches!(rec_ty, Ty::Proxy(_)) {
        let res = ctx.unifier.fresh_proxy();
        ctx.deferred_members.push(DeferredMemberCheck {
            rec_ty,
            member: member_name.to_owned(),
            result_ty: res.clone(),
            is_call: false,
            span,
        });
        return TypedExpr {
            kind: TypedExprKind::FieldRead {
                receiver: Box::new(rec),
                owner: None,
                field: member_name.to_owned(),
            },
            ty: res,
            span,
        };
    }
    if !matches!(rec_ty, Ty::Error) {
        ctx.error(
            span,
            format!("unresolved member '{member_name}' on type '{rec_ty}'"),
        );
    }
    err_expr(span)
}

fn resolve_member_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    receiver: &Expr,
    member_name: &str,
    type_args: &[TypeExpr],
    span: Span,
    expected: Option<&Ty>,
) -> TypedExpr {
    let (type_path_opt, receiver_ta) = extract_receiver_type_path(ctx, scope, receiver, true);
    if let Some(mod_path) = type_path_opt {
        let shadowed_by_local = mod_path.len() == 1 && scope.lookup(&mod_path[0]).is_some();
        if !shadowed_by_local {
            let spec = MemberLookupSpec {
                mod_path: &mod_path,
                receiver_ta,
                member_name,
                type_args,
                span,
                expected,
            };
            if let Some(tdef) = ctx.lookup_type_def(scope.mod_idx, &mod_path)
                && let Some(res) = resolve_typedef_member(ctx, scope, &tdef, spec)
            {
                return res;
            }
            if let Some(raw_target_mod) = ctx.lookup_module_path(scope.mod_idx, &mod_path) {
                let mod_spec = MemberLookupSpec {
                    mod_path: &mod_path,
                    receiver_ta: Vec::new(),
                    member_name,
                    type_args,
                    span,
                    expected,
                };
                if let Some(res) = resolve_module_member(ctx, scope, raw_target_mod, &mod_spec) {
                    return res;
                }
            }
        }
    }

    let rec = resolve_expr(ctx, scope, receiver, None);
    resolve_member_on_resolved_rec(ctx, scope, rec, member_name, span)
}

fn obj_field_ty() -> Ty {
    Ty::Tuple(vec![Ty::Object { nullable: false }, Ty::Field])
}

fn resolve_memloc_bare_field(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    field: Option<&Ident>,
    span: Span,
) -> TypedExpr {
    let Some(fid) = field else {
        return err_expr(span);
    };
    if let Some((this_ty, _)) = scope.this_binding.clone() {
        if let Some(err) = check_memloc_field_on_ty(ctx, &this_ty, &fid.name) {
            ctx.error(span, err);
            return err_expr(span);
        }
        return TypedExpr {
            kind: TypedExprKind::MemLoc {
                receiver: None,
                field: Some(fid.name.clone()),
                indices: Vec::new(),
            },
            ty: obj_field_ty(),
            span,
        };
    }
    ctx.error(
        span,
        format!("'this' is required for field location '`{}'", fid.name),
    );
    err_expr(span)
}

fn resolve_memloc_locals_or_method(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    rec: &Expr,
    field: Option<&Ident>,
    span: Span,
) -> Option<TypedExpr> {
    let Expr::Ident(id) = rec else {
        return None;
    };
    if !ctx.referrers || scope.lookup(&id.name).is_some() {
        return None;
    }
    if id.name == "locals" {
        if !scope.in_method {
            ctx.error(
                span,
                "field location expressions on 'locals' cannot be used outside of a method",
            );
            return Some(err_expr(span));
        }
        let Some(fid) = field else {
            ctx.error(span, "expected field name after locals`");
            return Some(err_expr(span));
        };
        let in_locals = scope.lookup(&fid.name).is_some_and(|b| {
            !(scope.in_requires && scope.return_vars.iter().any(|r| r.id == b.id))
        });
        if !in_locals {
            ctx.error(
                span,
                format!("locals`{} is not defined in this scope", fid.name),
            );
            return Some(err_expr(span));
        }
        return Some(TypedExpr {
            kind: TypedExprKind::MemLoc {
                receiver: None,
                field: Some(format!("locals`{}", fid.name)),
                indices: Vec::new(),
            },
            ty: obj_field_ty(),
            span,
        });
    }
    if let Some(ValueDef::Method(mid)) = ctx.lookup_value_in_mod(scope.mod_idx, &id.name) {
        let Some(fid) = field else {
            ctx.error(span, "expected parameter name after method`");
            return Some(err_expr(span));
        };
        let has_param = ctx
            .method(mid)
            .is_some_and(|m| m.params.iter().any(|p| p.name == fid.name));
        if !has_param {
            ctx.error(span, format!("{}`{} is not defined", id.name, fid.name));
            return Some(err_expr(span));
        }
        if scope.current_method_id == Some(mid) && !scope.in_call_args {
            ctx.error(
                span,
                format!(
                    "To designate the input parameter memory location, use locals`{}",
                    fid.name
                ),
            );
            return Some(err_expr(span));
        }
        return Some(TypedExpr {
            kind: TypedExprKind::MemLoc {
                receiver: None,
                field: Some(format!("{}`{}", id.name, fid.name)),
                indices: Vec::new(),
            },
            ty: obj_field_ty(),
            span,
        });
    }
    None
}

fn resolve_memloc_indices(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    r_rec: TypedExpr,
    inner_base: &Ty,
    is_coll: bool,
    indices: &[Expr],
    span: Span,
) -> TypedExpr {
    let r_indices: Vec<TypedExpr> = indices
        .iter()
        .map(|idx| resolve_expr(ctx, scope, idx, Some(&Ty::Int)))
        .collect();
    match inner_base {
        Ty::Array { dims, .. } if r_indices.len() != *dims => {
            ctx.error(
                span,
                format!("Expected {dims} index, but got {}", r_indices.len()),
            );
        }
        Ty::Array { .. } | Ty::Error | Ty::Proxy(_) => {}
        _ => ctx.error(
            span,
            "Expected array memory location to be applied to an array",
        ),
    }
    let ty = if is_coll {
        Ty::Set(Box::new(obj_field_ty()))
    } else {
        obj_field_ty()
    };
    TypedExpr {
        kind: TypedExprKind::MemLoc {
            receiver: Some(Box::new(r_rec)),
            field: None,
            indices: r_indices,
        },
        ty,
        span,
    }
}

fn resolve_memloc_field(
    ctx: &mut ResolverCtx,
    r_rec: TypedExpr,
    inner_ty: &Ty,
    is_coll: bool,
    fid: &Ident,
    span: Span,
) -> TypedExpr {
    match inner_ty.unwrap_newtype_and_subset_base() {
        Ty::Array { .. } => ctx.error(span, "expected array index like `[i]"),
        Ty::Class { .. } | Ty::Trait { .. } | Ty::Object { .. } => {
            if let Some(err) = check_memloc_field_on_ty(ctx, inner_ty, &fid.name) {
                ctx.error(span, err);
            }
        }
        Ty::Error | Ty::Proxy(_) => {}
        other => ctx.error(
            span,
            format!(
                "only references, sets of objects and sequences of objects accepted before a backtick, got {other}"
            ),
        ),
    }
    let ty = if is_coll {
        Ty::Set(Box::new(obj_field_ty()))
    } else {
        obj_field_ty()
    };
    TypedExpr {
        kind: TypedExprKind::MemLoc {
            receiver: Some(Box::new(r_rec)),
            field: Some(fid.name.clone()),
            indices: Vec::new(),
        },
        ty,
        span,
    }
}

fn resolve_memloc_on_resolved_rec(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    r_rec: TypedExpr,
    field: Option<&Ident>,
    indices: &[Expr],
    span: Span,
) -> TypedExpr {
    let rec_ty = ctx.unifier.resolve(&r_rec.ty);
    if !ctx.referrers {
        return TypedExpr {
            kind: TypedExprKind::MemLoc {
                receiver: Some(Box::new(r_rec)),
                field: field.map(|f| f.name.clone()),
                indices: Vec::new(),
            },
            ty: rec_ty,
            span,
        };
    }
    let unwrapped_arrow_ret = match rec_ty.unwrap_newtype_and_subset_base() {
        Ty::Arrow { ret, .. } => ctx.unifier.resolve(ret),
        _ => rec_ty,
    };
    let (is_coll, inner_ty) = match unwrapped_arrow_ret.unwrap_newtype_and_subset_base() {
        Ty::Set(e) | Ty::ISet(e) | Ty::Seq(e) | Ty::MultiSet(e) => (true, ctx.unifier.resolve(e)),
        other => (false, other.clone()),
    };
    let inner_base = inner_ty.unwrap_newtype_and_subset_base();
    if !indices.is_empty() {
        return resolve_memloc_indices(ctx, scope, r_rec, inner_base, is_coll, indices, span);
    }
    if let Some(fid) = field {
        return resolve_memloc_field(ctx, r_rec, &inner_ty, is_coll, fid, span);
    }
    let ty = if is_coll {
        Ty::Set(Box::new(Ty::Object { nullable: true }))
    } else {
        Ty::Object { nullable: true }
    };
    TypedExpr {
        kind: TypedExprKind::MemLoc {
            receiver: Some(Box::new(r_rec)),
            field: None,
            indices: Vec::new(),
        },
        ty,
        span,
    }
}

fn resolve_memloc_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    receiver: Option<&Expr>,
    field: Option<&Ident>,
    indices: &[Expr],
    span: Span,
) -> TypedExpr {
    let Some(rec) = receiver else {
        return resolve_memloc_bare_field(ctx, scope, field, span);
    };
    if let Some(special) = resolve_memloc_locals_or_method(ctx, scope, rec, field, span) {
        return special;
    }
    let r_rec = resolve_expr(ctx, scope, rec, None);
    resolve_memloc_on_resolved_rec(ctx, scope, r_rec, field, indices, span)
}

fn check_memloc_field_on_ty(ctx: &ResolverCtx, ty: &Ty, name: &str) -> Option<String> {
    let base = ty.unwrap_newtype_and_subset_base();
    match base {
        Ty::Class { id, .. } => {
            let cl = ctx.class_decl(*id)?;
            if cl.fields.iter().any(|f| f.name == name) {
                return None;
            }
            for &cid in &cl.consts {
                if let Some(c) = ctx.const_decl(cid)
                    && c.name == name
                {
                    return if c.is_static {
                        Some("static fields are not memory locations".to_owned())
                    } else {
                        None
                    };
                }
            }
            if cl
                .functions
                .iter()
                .any(|fid| ctx.function(*fid).is_some_and(|f| f.name == name))
            {
                return Some(
                    "Expected constant or mutable field reference, but got function".to_owned(),
                );
            }
            if cl
                .extends
                .iter()
                .any(|ext| check_memloc_field_on_ty(ctx, ext, name).is_none())
            {
                return None;
            }
            Some(format!(
                "member '{name}' does not exist in class '{}'",
                cl.name
            ))
        }
        Ty::Trait { id, .. } => {
            let tr = ctx.trait_decl(*id)?;
            if tr.fields.iter().any(|f| f.name == name) {
                return None;
            }
            for &cid in &tr.consts {
                if let Some(c) = ctx.const_decl(cid)
                    && c.name == name
                {
                    return if c.is_static {
                        Some("static fields are not memory locations".to_owned())
                    } else {
                        None
                    };
                }
            }
            if tr
                .functions
                .iter()
                .any(|fid| ctx.function(*fid).is_some_and(|f| f.name == name))
            {
                return Some(
                    "Expected constant or mutable field reference, but got function".to_owned(),
                );
            }
            if tr
                .extends
                .iter()
                .any(|ext| check_memloc_field_on_ty(ctx, ext, name).is_none())
            {
                return None;
            }
            Some(format!(
                "member '{name}' does not exist in trait '{}'",
                tr.name
            ))
        }
        _ => None,
    }
}

fn resolve_builtin_member(
    rec: &TypedExpr,
    base_rec_ty: &Ty,
    member_name: &str,
    span: Span,
) -> Option<TypedExpr> {
    match (base_rec_ty, member_name) {
        (Ty::Real, "Floor") => Some(TypedExpr {
            kind: TypedExprKind::RealFloor(Box::new(rec.clone())),
            ty: Ty::Int,
            span,
        }),
        (Ty::Map(k, _) | Ty::IMap(k, _), "Keys") => {
            let set_ty = if matches!(base_rec_ty, Ty::Map(_, _)) {
                Ty::Set(k.clone())
            } else {
                Ty::ISet(k.clone())
            };
            Some(TypedExpr {
                kind: TypedExprKind::MapMember {
                    receiver: Box::new(rec.clone()),
                    member: MapMemberKind::Keys,
                },
                ty: set_ty,
                span,
            })
        }
        (Ty::Map(_, v) | Ty::IMap(_, v), "Values") => {
            let set_ty = if matches!(base_rec_ty, Ty::Map(_, _)) {
                Ty::Set(v.clone())
            } else {
                Ty::ISet(v.clone())
            };
            Some(TypedExpr {
                kind: TypedExprKind::MapMember {
                    receiver: Box::new(rec.clone()),
                    member: MapMemberKind::Values,
                },
                ty: set_ty,
                span,
            })
        }
        (Ty::Map(k, v) | Ty::IMap(k, v), "Items") => {
            let elem = Ty::Tuple(vec![(**k).clone(), (**v).clone()]);
            let set_ty = if matches!(base_rec_ty, Ty::Map(_, _)) {
                Ty::Set(Box::new(elem))
            } else {
                Ty::ISet(Box::new(elem))
            };
            Some(TypedExpr {
                kind: TypedExprKind::MapMember {
                    receiver: Box::new(rec.clone()),
                    member: MapMemberKind::Items,
                },
                ty: set_ty,
                span,
            })
        }
        (Ty::Array { dims, .. }, "Length") if *dims == 1 => Some(TypedExpr {
            kind: TypedExprKind::ArrayLength {
                receiver: Box::new(rec.clone()),
                dim: 0,
            },
            ty: Ty::Int,
            span,
        }),
        (Ty::Array { dims, .. }, name) if *dims > 1 && name.starts_with("Length") => name
            .strip_prefix("Length")
            .and_then(|rest| rest.parse::<usize>().ok())
            .filter(|&d| d < *dims)
            .map(|dim| TypedExpr {
                kind: TypedExprKind::ArrayLength {
                    receiver: Box::new(rec.clone()),
                    dim,
                },
                ty: Ty::Int,
                span,
            }),
        _ => None,
    }
}

fn lookup_field_in_traits(
    ctx: &ResolverCtx,
    traits: &[Ty],
    name: &str,
    visited: &mut HashSet<DefId>,
) -> Option<DefId> {
    for ext in traits {
        if let Ty::Trait { id, .. } = ext
            && visited.insert(*id)
            && let Some(tr) = ctx.trait_decl(*id)
        {
            if tr.fields.iter().any(|f| f.name == name) {
                return Some(*id);
            }
            if let Some(found) = lookup_field_in_traits(ctx, &tr.extends, name, visited) {
                return Some(found);
            }
        }
    }
    None
}

#[must_use]
pub fn lookup_field_owner_on_ty(ctx: &ResolverCtx, rec_ty: &Ty, name: &str) -> Option<DefId> {
    let base = rec_ty.unwrap_newtype_and_subset_base();
    let mut visited = HashSet::new();
    match base {
        Ty::Class { id, .. } => {
            let cl = ctx.class_decl(*id)?;
            if let Some(tid) = lookup_field_in_traits(ctx, &cl.extends, name, &mut visited) {
                return Some(tid);
            }
            cl.fields.iter().any(|f| f.name == name).then_some(*id)
        }
        Ty::Trait { id, .. } => {
            let tr = ctx.trait_decl(*id)?;
            if tr.fields.iter().any(|f| f.name == name) {
                return Some(*id);
            }
            lookup_field_in_traits(ctx, &tr.extends, name, &mut visited)
        }
        _ => None,
    }
}

fn resolve_call_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    callee: &Expr,
    type_args: &[TypeExpr],
    args: &[Expr],
    span: Span,
    expected: Option<&Ty>,
) -> TypedExpr {
    let resolved_ta: Vec<Ty> = type_args
        .iter()
        .map(|t| resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t))
        .collect();

    match callee {
        Expr::Ident(id) if id.name == "multiset" && args.len() == 1 => {
            let inner = resolve_expr(ctx, scope, &args[0], None);
            let elem_ty = collection_elem_ty(ctx, &inner.ty);
            let out_ty = match expected.map(|t| ctx.unifier.resolve(t)) {
                Some(ref nt @ Ty::Newtype { ref base, .. })
                    if matches!(base.unwrap_newtype_and_subset_base(), Ty::MultiSet(_)) =>
                {
                    nt.clone()
                }
                _ => Ty::MultiSet(Box::new(elem_ty)),
            };
            TypedExpr {
                kind: TypedExprKind::MultiSetFrom(Box::new(inner)),
                ty: out_ty,
                span,
            }
        }
        Expr::Ident(id)
            if id.name == "assigned"
                && scope.lookup(&id.name).is_none()
                && ctx.lookup_value_in_mod(scope.mod_idx, &id.name).is_none() =>
        {
            for a in args {
                let _ = resolve_expr(ctx, scope, a, None);
            }
            TypedExpr {
                kind: TypedExprKind::BoolLit(true),
                ty: Ty::Bool,
                span,
            }
        }
        Expr::Ident(id) => resolve_ident_call_expr(
            ctx,
            scope,
            callee,
            id,
            CallTargetSpec {
                target_mod: None,
                receiver: None,
                type_args: &resolved_ta,
                args,
                span,
                expected,
            },
        )
        .unwrap_or_else(|| resolve_apply_expr(ctx, scope, callee, args, span, expected)),
        Expr::Member {
            receiver,
            member,
            span: callee_span,
            ..
        } => resolve_member_call_expr(
            ctx,
            scope,
            receiver,
            member,
            *callee_span,
            CallTargetSpec {
                target_mod: None,
                receiver: None,
                type_args: &resolved_ta,
                args,
                span,
                expected,
            },
        ),
        _ => resolve_apply_expr(ctx, scope, callee, args, span, expected),
    }
}

fn resolve_ident_call_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    callee: &Expr,
    id: &Ident,
    spec: CallTargetSpec<'_>,
) -> Option<TypedExpr> {
    if scope.lookup(&id.name).is_some() {
        return Some(resolve_apply_expr(
            ctx,
            scope,
            callee,
            spec.args,
            spec.span,
            spec.expected,
        ));
    }
    if let Some((this_ty, _)) = scope.this_binding.clone()
        && let Some(res) = resolve_this_ident_call(ctx, scope, &this_ty, id, &spec)
    {
        return Some(res);
    }
    if let Some(owner_id) = scope.enclosing_datatype {
        if let Some(fid) = lookup_fn_by_owner(ctx, owner_id, &id.name) {
            return Some(resolve_call_target(
                ctx,
                scope,
                &ValueDef::Function(fid),
                spec,
            ));
        }
        if let Some(dt) = ctx.datatype(owner_id)
            && let Some(cidx) = dt.ctors.iter().position(|c| c.name == id.name)
        {
            let val = ValueDef::DatatypeCtor {
                datatype: owner_id,
                ctor_idx: cidx,
                ambiguous: false,
            };
            return Some(resolve_call_target(ctx, scope, &val, spec));
        }
    }
    if let Some(val) = ctx.lookup_value_in_mod(scope.mod_idx, &id.name)
        && !matches!(val, ValueDef::Module(_))
    {
        ctx.check_value_ambiguity(scope.mod_idx, &id.name, spec.span);
        return Some(resolve_call_target(ctx, scope, &val, spec));
    }
    None
}

fn resolve_this_ident_call(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    this_ty: &Ty,
    id: &Ident,
    spec: &CallTargetSpec<'_>,
) -> Option<TypedExpr> {
    let base_this_ty = this_ty.unwrap_newtype_and_subset_base().clone();
    if matches!(base_this_ty, Ty::BitVec(_))
        && matches!(id.name.as_str(), "RotateLeft" | "RotateRight")
    {
        if spec.args.len() != 1 {
            ctx.error(spec.span, format!("`{}` expects 1 argument", id.name));
            return Some(err_expr(spec.span));
        }
        let r_arg = resolve_expr(ctx, scope, &spec.args[0], None);
        let op = if id.name == "RotateLeft" {
            BinOp::BvRotateLeft
        } else {
            BinOp::BvRotateRight
        };
        return Some(TypedExpr {
            kind: TypedExprKind::Binary {
                op,
                left: Box::new(TypedExpr {
                    kind: TypedExprKind::This,
                    ty: this_ty.clone(),
                    span: spec.span,
                }),
                right: Box::new(r_arg),
            },
            ty: base_this_ty,
            span: spec.span,
        });
    }
    let mut visited = HashSet::new();
    if let Some((fid, _)) = lookup_fn_on_ty(ctx, this_ty, &id.name, &mut visited) {
        return Some(resolve_call_target(
            ctx,
            scope,
            &ValueDef::Function(fid),
            CallTargetSpec {
                target_mod: None,
                receiver: Some(TypedExpr {
                    kind: TypedExprKind::This,
                    ty: this_ty.clone(),
                    span: spec.span,
                }),
                type_args: spec.type_args,
                args: spec.args,
                span: spec.span,
                expected: spec.expected,
            },
        ));
    }
    if let Some(raw_member_ty) =
        crate::passes::pretype::lookup_member_type_on_ty(&ctx.program, this_ty, &id.name)
    {
        let member_ty =
            apply_mod_opaque_substs(ctx, scope.mod_idx, &ctx.unifier.resolve(&raw_member_ty));
        if let Ty::Arrow { params, ret, .. } = member_ty.unwrap_subset_base().clone() {
            let owner = lookup_field_owner_on_ty(ctx, this_ty, &id.name);
            let field_callee = TypedExpr {
                kind: TypedExprKind::FieldRead {
                    receiver: Box::new(TypedExpr {
                        kind: TypedExprKind::This,
                        ty: this_ty.clone(),
                        span: spec.span,
                    }),
                    owner,
                    field: id.name.clone(),
                },
                ty: member_ty,
                span: spec.span,
            };
            let r_args: Vec<TypedExpr> = spec
                .args
                .iter()
                .enumerate()
                .map(|(idx, a)| resolve_expr(ctx, scope, a, params.get(idx)))
                .collect();
            return Some(TypedExpr {
                kind: TypedExprKind::Apply {
                    callee: Box::new(field_callee),
                    args: r_args,
                },
                ty: ctx.unifier.resolve(&ret),
                span: spec.span,
            });
        }
    }
    None
}

fn resolve_member_call_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    receiver: &Expr,
    member: &Ident,
    callee_span: Span,
    spec: CallTargetSpec<'_>,
) -> TypedExpr {
    let (type_path_opt, receiver_ta) = extract_receiver_type_path(ctx, scope, receiver, false);
    if let Some(mod_path) = type_path_opt {
        let shadowed_by_local = mod_path.len() == 1 && scope.lookup(&mod_path[0]).is_some();
        if !shadowed_by_local && let Some(tdef) = ctx.lookup_type_def(scope.mod_idx, &mod_path) {
            if let Some(dt_id) = typedef_datatype_id(ctx, &tdef)
                && let Some(dt) = ctx.datatype(dt_id).cloned()
                && let Some(cidx) = dt.ctors.iter().position(|c| c.name == member.name)
            {
                let val = ValueDef::DatatypeCtor {
                    datatype: dt_id,
                    ctor_idx: cidx,
                    ambiguous: false,
                };
                let call_ta = if receiver_ta.is_empty() {
                    spec.type_args
                } else {
                    &receiver_ta
                };
                return resolve_call_target(
                    ctx,
                    scope,
                    &val,
                    CallTargetSpec {
                        type_args: call_ta,
                        ..spec
                    },
                );
            }
            if let Some(fid) = lookup_fn_in_typedef(ctx, &tdef, &member.name) {
                return resolve_call_target(ctx, scope, &ValueDef::Function(fid), spec);
            }
        }
        if !shadowed_by_local
            && let Some(raw_target_mod) = ctx.lookup_module_path(scope.mod_idx, &mod_path)
        {
            let target_mod = ctx.effective_mod_view(scope.mod_idx, raw_target_mod);
            if let Some(val) = ctx.lookup_value_in_mod(target_mod, &member.name) {
                let mut res = resolve_call_target_in_mod(
                    ctx,
                    scope,
                    &val,
                    CallTargetSpec {
                        target_mod: Some(target_mod),
                        ..spec
                    },
                );
                res.ty = apply_mod_opaque_substs(ctx, target_mod, &res.ty);
                if scope.mod_idx != target_mod {
                    res.ty = apply_mod_opaque_substs(ctx, scope.mod_idx, &res.ty);
                }
                return res;
            }
            if ctx.lookup_type_def(scope.mod_idx, &mod_path).is_none()
                && !ctx.modules[target_mod]
                    .submodules
                    .contains_key(&member.name)
                && !ctx.modules[target_mod]
                    .alias_imports
                    .contains_key(&member.name)
                && !ctx.included_files.contains(&spec.span.file)
            {
                ctx.error(spec.span, format!("unresolved identifier: {}", member.name));
                return err_expr(spec.span);
            }
        }
    }
    let rec = resolve_expr(ctx, scope, receiver, None);
    resolve_member_call_on_resolved_rec(ctx, scope, rec, member, callee_span, &spec)
}

fn resolve_arrow_or_bv_member_call(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    rec: &TypedExpr,
    rec_ty: &Ty,
    member_name: &str,
    args: &[Expr],
    span: Span,
) -> Option<TypedExpr> {
    let base_rec_ty = rec_ty.unwrap_subset_base().clone();
    if let Ty::Arrow { params, .. } = &base_rec_ty
        && (member_name == "requires" || member_name == "reads")
    {
        let r_args: Vec<TypedExpr> = args
            .iter()
            .enumerate()
            .map(|(idx, a)| resolve_expr(ctx, scope, a, params.get(idx)))
            .collect();
        let (kind, out_ty) = if member_name == "requires" {
            (
                TypedExprKind::ArrowRequires {
                    callee: Box::new(rec.clone()),
                    args: r_args,
                },
                Ty::Bool,
            )
        } else {
            (
                TypedExprKind::ArrowReads {
                    callee: Box::new(rec.clone()),
                    args: r_args,
                },
                Ty::Set(Box::new(Ty::Object { nullable: true })),
            )
        };
        return Some(TypedExpr {
            kind,
            ty: out_ty,
            span,
        });
    }
    if let Ty::BitVec(w) = rec_ty.unwrap_newtype_and_subset_base().clone()
        && (member_name == "RotateLeft" || member_name == "RotateRight")
    {
        let mut r_args = Vec::with_capacity(args.len());
        for a in args {
            let r_a = resolve_expr(ctx, scope, a, None);
            let at = ctx.unifier.resolve(&r_a.ty);
            if !at.is_int_family()
                && !matches!(at.unwrap_newtype_and_subset_base(), Ty::BitVec(_))
                && !matches!(at, Ty::Proxy(_) | Ty::Error)
            {
                ctx.error(
                    r_a.span,
                    format!("type mismatch: expected 'nat', got '{at}'"),
                );
            }
            r_args.push(r_a);
        }
        if r_args.len() != 1 {
            ctx.error(span, format!("`{member_name}` expects 1 argument"));
            return Some(err_expr(span));
        }
        let op = if member_name == "RotateLeft" {
            BinOp::BvRotateLeft
        } else {
            BinOp::BvRotateRight
        };
        return Some(TypedExpr {
            kind: TypedExprKind::Binary {
                op,
                left: Box::new(rec.clone()),
                right: Box::new(r_args.remove(0)),
            },
            ty: Ty::BitVec(w),
            span,
        });
    }
    None
}

fn resolve_member_call_on_resolved_rec(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    rec: TypedExpr,
    member: &Ident,
    callee_span: Span,
    spec: &CallTargetSpec<'_>,
) -> TypedExpr {
    let rec_ty = ctx.unifier.resolve(&rec.ty);
    if let Some(res) = resolve_arrow_or_bv_member_call(
        ctx,
        scope,
        &rec,
        &rec_ty,
        &member.name,
        spec.args,
        spec.span,
    ) {
        return res;
    }
    let base_rec_ty = rec_ty.unwrap_subset_base().clone();
    let mut visited = HashSet::new();
    if let Some((fid, _)) = lookup_fn_on_ty(ctx, &base_rec_ty, &member.name, &mut visited) {
        return resolve_call_target(
            ctx,
            scope,
            &ValueDef::Function(fid),
            CallTargetSpec {
                target_mod: spec.target_mod,
                receiver: Some(rec),
                type_args: spec.type_args,
                args: spec.args,
                span: spec.span,
                expected: spec.expected,
            },
        );
    }
    if let Some(raw_member_ty) =
        crate::passes::pretype::lookup_member_type_on_ty(&ctx.program, &rec_ty, &member.name)
    {
        let member_ty =
            apply_mod_opaque_substs(ctx, scope.mod_idx, &ctx.unifier.resolve(&raw_member_ty));
        if let Ty::Arrow { params, ret, .. } = member_ty.unwrap_subset_base().clone() {
            let member_callee =
                resolve_member_on_resolved_rec(ctx, scope, rec, &member.name, callee_span);
            let r_args: Vec<TypedExpr> = spec
                .args
                .iter()
                .enumerate()
                .map(|(idx, a)| resolve_expr(ctx, scope, a, params.get(idx)))
                .collect();
            return TypedExpr {
                kind: TypedExprKind::Apply {
                    callee: Box::new(member_callee),
                    args: r_args,
                },
                ty: ctx.unifier.resolve(&ret),
                span: spec.span,
            };
        }
    }
    if matches!(rec_ty, Ty::Proxy(_)) {
        return defer_proxy_member_call(
            ctx,
            scope,
            rec,
            &member.name,
            callee_span,
            spec.args,
            spec.span,
        );
    }
    if !matches!(rec_ty, Ty::Error) {
        ctx.error(
            spec.span,
            format!("unresolved method/function '{}' on '{rec_ty}'", member.name),
        );
    }
    err_expr(spec.span)
}

fn defer_proxy_member_call(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    rec: TypedExpr,
    member_name: &str,
    callee_span: Span,
    args: &[Expr],
    span: Span,
) -> TypedExpr {
    let rec_ty = ctx.unifier.resolve(&rec.ty);
    let r_args: Vec<TypedExpr> = args
        .iter()
        .map(|a| resolve_expr(ctx, scope, a, None))
        .collect();
    let res = ctx.unifier.fresh_proxy();
    ctx.deferred_members.push(DeferredMemberCheck {
        rec_ty,
        member: member_name.to_owned(),
        result_ty: res.clone(),
        is_call: true,
        span,
    });
    if member_name == "requires" {
        return TypedExpr {
            kind: TypedExprKind::ArrowRequires {
                callee: Box::new(rec),
                args: r_args,
            },
            ty: res,
            span,
        };
    }
    if member_name == "reads" {
        return TypedExpr {
            kind: TypedExprKind::ArrowReads {
                callee: Box::new(rec),
                args: r_args,
            },
            ty: res,
            span,
        };
    }
    let callee_ty = Ty::Arrow {
        kind: bayleaf_syntax::ArrowKind::Pure,
        params: r_args.iter().map(|a| a.ty.clone()).collect(),
        ret: Box::new(res.clone()),
    };
    TypedExpr {
        kind: TypedExprKind::Apply {
            callee: Box::new(TypedExpr {
                kind: TypedExprKind::FieldRead {
                    receiver: Box::new(rec),
                    owner: None,
                    field: member_name.to_owned(),
                },
                ty: callee_ty,
                span: callee_span,
            }),
            args: r_args,
        },
        ty: res,
        span,
    }
}

#[must_use]
pub fn project_owner_type_args(ctx: &ResolverCtx, ty: &Ty, target_id: DefId) -> Option<Vec<Ty>> {
    let mut visited = HashSet::new();
    project_owner_type_args_inner(ctx, ty, target_id, &mut visited)
}

fn project_owner_type_args_inner(
    ctx: &ResolverCtx,
    ty: &Ty,
    target_id: DefId,
    visited: &mut HashSet<DefId>,
) -> Option<Vec<Ty>> {
    let (id, args, tps, extends) = match ty.unwrap_subset_base() {
        Ty::Datatype { id, args, .. } => {
            if *id == target_id {
                return Some(args.clone());
            }
            let d = ctx.datatype(*id)?;
            (*id, args, &d.type_params, &d.extends)
        }
        Ty::Class { id, args, .. } => {
            if *id == target_id {
                return Some(args.clone());
            }
            let c = ctx.class_decl(*id)?;
            (*id, args, &c.type_params, &c.extends)
        }
        Ty::Trait { id, args, .. } => {
            if *id == target_id {
                return Some(args.clone());
            }
            if !visited.insert(*id) {
                return None;
            }
            let t = ctx.trait_decl(*id)?;
            (*id, args, &t.type_params, &t.extends)
        }
        Ty::Opaque { id, args, .. } => {
            if *id == target_id {
                return Some(args.clone());
            }
            let o = ctx.opaque(*id)?;
            (*id, args, &o.type_params, &o.extends)
        }
        _ => return None,
    };
    let _ = id;
    let map: Vec<(u32, Ty)> = tps
        .iter()
        .map(|tp| tp.id)
        .zip(args.iter().cloned())
        .collect();
    for ext in extends {
        if let Some(res) =
            project_owner_type_args_inner(ctx, &ext.substitute_params(&map), target_id, visited)
        {
            return Some(res);
        }
    }
    None
}

struct CallTargetSpec<'a> {
    target_mod: Option<usize>,
    receiver: Option<TypedExpr>,
    type_args: &'a [Ty],
    args: &'a [Expr],
    span: Span,
    expected: Option<&'a Ty>,
}

type OpaqueSubstPair = (Vec<(DefId, Ty)>, Vec<(DefId, Vec<u32>, Ty)>);

fn collect_mod_opaque_substs(
    ctx: &ResolverCtx,
    target_mod: Option<usize>,
    scope_mod: usize,
) -> OpaqueSubstPair {
    let mut osubst: Vec<(DefId, Ty)> =
        target_mod.map_or_else(Vec::new, |tm| ctx.modules[tm].opaque_subst.clone());
    if target_mod != Some(scope_mod) {
        osubst.extend(ctx.modules[scope_mod].opaque_subst.iter().cloned());
    }
    let mut p_osubst: Vec<(DefId, Vec<u32>, Ty)> =
        target_mod.map_or_else(Vec::new, |tm| ctx.modules[tm].param_opaque_subst.clone());
    if target_mod != Some(scope_mod) {
        p_osubst.extend(ctx.modules[scope_mod].param_opaque_subst.iter().cloned());
    }
    (osubst, p_osubst)
}

fn build_fn_call_type_mapping(
    ctx: &mut ResolverCtx,
    f: &crate::model::hir::FunctionHir,
    receiver: Option<&TypedExpr>,
    targs: &[Ty],
) -> Vec<(u32, Ty)> {
    let mut mapping: Vec<(u32, Ty)> = Vec::new();
    if let Some(owner_id) = f.enclosing_datatype {
        let owner_tps: Vec<u32> = ctx
            .datatype(owner_id)
            .map(|d| &d.type_params)
            .or_else(|| ctx.class_decl(owner_id).map(|c| &c.type_params))
            .or_else(|| ctx.trait_decl(owner_id).map(|t| &t.type_params))
            .or_else(|| ctx.opaque(owner_id).map(|o| &o.type_params))
            .map_or_else(Vec::new, |tps| tps.iter().map(|tp| tp.id).collect());
        let rec_args: Vec<Ty> = receiver.map_or_else(Vec::new, |rec| {
            let rty = ctx.unifier.resolve(&rec.ty);
            project_owner_type_args(ctx, &rty, owner_id).unwrap_or_default()
        });
        for (idx, tp_id) in owner_tps.into_iter().enumerate() {
            let arg_ty = rec_args
                .get(idx)
                .cloned()
                .unwrap_or_else(|| ctx.unifier.fresh_proxy());
            mapping.push((tp_id, arg_ty));
        }
    }
    mapping.extend(
        f.type_params
            .iter()
            .map(|tp| tp.id)
            .zip(targs.iter().cloned()),
    );
    mapping
}

fn resolve_fn_call_target_in_mod(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    fid: DefId,
    spec: CallTargetSpec<'_>,
) -> TypedExpr {
    let Some(f) = ctx.function(fid).cloned() else {
        return err_expr(spec.span);
    };
    let targs: Vec<Ty> = if spec.type_args.is_empty() {
        f.type_params
            .iter()
            .map(|_| ctx.unifier.fresh_proxy())
            .collect()
    } else {
        spec.type_args.to_vec()
    };
    let mapping = build_fn_call_type_mapping(ctx, &f, spec.receiver.as_ref(), &targs);
    let (osubst, p_osubst) = collect_mod_opaque_substs(ctx, spec.target_mod, scope.mod_idx);
    let sig_mod = spec.target_mod.unwrap_or(scope.mod_idx);
    let export_sig = ctx.export_fn_sigs.get(&(sig_mod, fid)).cloned();
    let subst_params: Vec<VarDeclHir> = f
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let mut cp = p.clone();
            if let Some((ep, _)) = &export_sig
                && let Some(et) = ep.get(i)
            {
                cp.ty = et.clone();
            }
            cp.ty = ctx.unifier.resolve(&cp.ty);
            if !osubst.is_empty() {
                cp.ty = cp.ty.substitute_opaques(&osubst);
            }
            if !p_osubst.is_empty() {
                cp.ty = cp.ty.substitute_param_opaques(&p_osubst);
            }
            cp
        })
        .collect();
    let raw_ret = export_sig.map_or(f.return_ty, |(_, er)| er);
    let mut ret_ty = ctx.unifier.resolve(&raw_ret).substitute_params(&mapping);
    if !osubst.is_empty() {
        ret_ty = ret_ty.substitute_opaques(&osubst);
    }
    if !p_osubst.is_empty() {
        ret_ty = ret_ty.substitute_param_opaques(&p_osubst);
    }
    if let Some(exp) = spec.expected {
        let _ = ctx.unifier.unify(&ret_ty, exp);
    }
    let r_args = resolve_positional_or_named_args_in_mod(
        ctx,
        scope,
        spec.target_mod,
        spec.receiver.as_ref(),
        &subst_params,
        &mapping,
        spec.args,
    );
    let final_targs: Vec<Ty> = targs.iter().map(|t| ctx.unifier.resolve(t)).collect();
    let final_ret = ctx.unifier.resolve(&ret_ty);
    TypedExpr {
        kind: TypedExprKind::FunctionCall {
            func: fid,
            type_args: final_targs,
            receiver: spec.receiver.map(Box::new),
            prefix_k: None,
            args: r_args,
        },
        ty: final_ret,
        span: spec.span,
    }
}

fn resolve_call_target_in_mod(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    val: &ValueDef,
    spec: CallTargetSpec<'_>,
) -> TypedExpr {
    match val {
        ValueDef::Function(fid) => resolve_fn_call_target_in_mod(ctx, scope, *fid, spec),
        ValueDef::Overloaded(candidates) => {
            if let Some(tm) = spec.target_mod
                && let Some(c) = candidates.iter().find(|v| {
                    matches!(v, ValueDef::Function(fid) if ctx.function(*fid).is_some_and(|f| f.params.len() == spec.args.len()))
                })
            {
                return resolve_call_target_in_mod(
                    ctx,
                    scope,
                    c,
                    CallTargetSpec {
                        target_mod: Some(tm),
                        ..spec
                    },
                );
            }
            resolve_call_target(ctx, scope, val, spec)
        }
        other => resolve_call_target(ctx, scope, other, spec),
    }
}

fn resolve_ctor_call_target(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    datatype: DefId,
    ctor_idx: usize,
    spec: &CallTargetSpec<'_>,
) -> TypedExpr {
    let Some(dt) = ctx.datatype(datatype).cloned() else {
        return err_expr(spec.span);
    };
    let has_opaque = !ctx.modules[scope.mod_idx].opaque_subst.is_empty()
        || !ctx.modules[scope.mod_idx].param_opaque_subst.is_empty();
    let exp_subst_owned;
    let eff_expected = match spec.expected {
        Some(e) if has_opaque => {
            exp_subst_owned = apply_mod_opaque_substs(ctx, scope.mod_idx, e);
            Some(&exp_subst_owned)
        }
        other => other,
    };
    let mut targs = choose_ctor_type_args(ctx, &dt, spec.type_args, eff_expected);
    if has_opaque {
        for ta in &mut targs {
            *ta = apply_mod_opaque_substs(ctx, scope.mod_idx, ta);
        }
    }
    let mapping: Vec<(u32, Ty)> = dt
        .type_params
        .iter()
        .map(|tp| tp.id)
        .zip(targs.clone())
        .collect();
    let ctor_params: Vec<VarDeclHir> = dt.ctors[ctor_idx]
        .params
        .iter()
        .map(|p| VarDeclHir {
            id: p.id,
            name: p.name.clone(),
            ty: p.ty.clone(),
            is_ghost: false,
            is_assumption: false,
            is_new: false,
            is_older: false,
            default: p.default.clone(),
            span: p.span,
        })
        .collect();
    let r_args = resolve_positional_or_named_args(ctx, scope, &ctor_params, &mapping, spec.args);
    let final_targs: Vec<Ty> = targs.iter().map(|t| ctx.unifier.resolve(t)).collect();
    instantiate_ctor(ctx, &dt, ctor_idx, &final_targs, r_args, spec.span)
}

fn resolve_overloaded_call_target(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    candidates: &[ValueDef],
    spec: CallTargetSpec<'_>,
) -> TypedExpr {
    if let Some(Ty::Datatype { id, .. }) = spec.expected.map(|t| ctx.unifier.resolve(t))
        && let Some(c) = candidates
            .iter()
            .find(|v| matches!(v, ValueDef::DatatypeCtor { datatype, .. } if *datatype == id))
    {
        return resolve_call_target(ctx, scope, c, spec);
    }
    if let Some(c) = candidates.iter().find(|v| match v {
        ValueDef::Function(fid) => ctx
            .function(*fid)
            .is_some_and(|f| f.params.len() == spec.args.len()),
        ValueDef::DatatypeCtor {
            datatype, ctor_idx, ..
        } => ctx
            .datatype(*datatype)
            .and_then(|d| d.ctors.get(*ctor_idx))
            .is_some_and(|c| c.params.len() == spec.args.len()),
        _ => false,
    }) {
        return resolve_call_target(ctx, scope, c, spec);
    }
    if let Some(c) = candidates
        .iter()
        .find(|v| matches!(v, ValueDef::Function(_) | ValueDef::DatatypeCtor { .. }))
    {
        return resolve_call_target(ctx, scope, c, spec);
    }
    ctx.error(spec.span, "target is not a callable function");
    err_expr(spec.span)
}

fn resolve_call_target(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    val: &ValueDef,
    spec: CallTargetSpec<'_>,
) -> TypedExpr {
    match val {
        ValueDef::Function(fid) => resolve_fn_call_target_in_mod(
            ctx,
            scope,
            *fid,
            CallTargetSpec {
                target_mod: None,
                ..spec
            },
        ),
        ValueDef::DatatypeCtor {
            datatype, ctor_idx, ..
        } => resolve_ctor_call_target(ctx, scope, *datatype, *ctor_idx, &spec),
        ValueDef::Overloaded(candidates) => {
            resolve_overloaded_call_target(ctx, scope, candidates, spec)
        }
        ValueDef::Field { ty, .. } => {
            let resolved_ty = apply_mod_opaque_substs(ctx, scope.mod_idx, &ctx.unifier.resolve(ty));
            if let Ty::Arrow { params, ret, .. } = resolved_ty.unwrap_subset_base().clone() {
                for (idx, a) in spec.args.iter().enumerate() {
                    let _ = resolve_expr(ctx, scope, a, params.get(idx));
                }
                TypedExpr {
                    kind: TypedExprKind::Error,
                    ty: ctx.unifier.resolve(&ret),
                    span: spec.span,
                }
            } else {
                ctx.error(spec.span, "target is not a callable function");
                err_expr(spec.span)
            }
        }
        ValueDef::Const(cid) => {
            if let Some(ch) = ctx.const_decl(*cid).cloned()
                && let Ty::Arrow { params, ret, .. } = ch.ty.unwrap_subset_base().clone()
            {
                let r_args: Vec<TypedExpr> = spec
                    .args
                    .iter()
                    .enumerate()
                    .map(|(idx, a)| resolve_expr(ctx, scope, a, params.get(idx)))
                    .collect();
                TypedExpr {
                    kind: TypedExprKind::Apply {
                        callee: Box::new(TypedExpr {
                            kind: TypedExprKind::ConstRef(*cid, ch.name.clone(), None),
                            ty: ch.ty,
                            span: spec.span,
                        }),
                        args: r_args,
                    },
                    ty: *ret,
                    span: spec.span,
                }
            } else {
                ctx.error(spec.span, "target is not a callable function");
                err_expr(spec.span)
            }
        }
        ValueDef::Method(_) | ValueDef::Module(_) => {
            ctx.error(spec.span, "target is not a callable function");
            err_expr(spec.span)
        }
    }
}

struct DefaultInstCtx<'a> {
    resolver: &'a ResolverCtx,
    target_mod: Option<usize>,
    mapping: &'a [(u32, Ty)],
    param_subst: &'a [(LocalId, TypedExpr)],
    this_subst: Option<&'a TypedExpr>,
}

fn rewrite_default_compound(inst: &DefaultInstCtx<'_>, kind: &mut TypedExprKind) {
    let rw = |e: &TypedExpr| rewrite_default_expr(inst, e);
    match kind {
        TypedExprKind::ChainedRel { first, ops } => {
            **first = rw(first);
            for (_, r) in ops {
                *r = rw(r);
            }
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::Unchanged { exprs: xs, .. } => {
            for x in xs {
                *x = rw(x);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                *k = rw(k);
                *v = rw(v);
            }
        }
        TypedExprKind::DatatypeCtor {
            type_args, args, ..
        } => {
            for t in type_args {
                *t = inst
                    .resolver
                    .unifier
                    .resolve(t)
                    .substitute_params(inst.mapping);
            }
            for a in args {
                *a = rw(a);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            **callee = rw(callee);
            for a in args {
                *a = rw(a);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            **cond = rw(cond);
            **then_branch = rw(then_branch);
            **else_branch = rw(else_branch);
        }
        TypedExprKind::Let { rhs, body, .. } => {
            for r in rhs {
                *r = rw(r);
            }
            **body = rw(body);
        }
        _ => {}
    }
}

fn rewrite_default_kind(inst: &DefaultInstCtx<'_>, kind: &mut TypedExprKind) {
    let rw = |e: &TypedExpr| rewrite_default_expr(inst, e);
    match kind {
        TypedExprKind::FunctionCall {
            func,
            type_args,
            receiver,
            prefix_k,
            args,
        } => {
            if let Some(tm) = inst.target_mod
                && let Some(orig_f) = inst.resolver.function(*func)
                && let Some(ValueDef::Function(rf)) =
                    inst.resolver.lookup_value_in_mod(tm, &orig_f.name)
            {
                *func = rf;
            }
            for t in type_args {
                *t = inst
                    .resolver
                    .unifier
                    .resolve(t)
                    .substitute_params(inst.mapping);
            }
            if let Some(r) = receiver {
                **r = rw(r);
            }
            if let Some(k) = prefix_k {
                **k = rw(k);
            }
            for a in args {
                *a = rw(a);
            }
        }
        TypedExprKind::ConstRef(cid, name, receiver) => {
            if let Some(rec) = receiver {
                **rec = rw(rec);
            }
            if let Some(tm) = inst.target_mod
                && let Some(ValueDef::Const(rc)) = inst.resolver.lookup_value_in_mod(tm, name)
            {
                *cid = rc;
            }
        }
        TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::Cardinality(inner)
        | TypedExprKind::TupleIndex {
            receiver: inner, ..
        }
        | TypedExprKind::DatatypeDiscriminator {
            receiver: inner, ..
        }
        | TypedExprKind::DatatypeDestructor {
            receiver: inner, ..
        }
        | TypedExprKind::MultiSetFrom(inner)
        | TypedExprKind::MapMember {
            receiver: inner, ..
        }
        | TypedExprKind::RealFloor(inner)
        | TypedExprKind::Old { expr: inner, .. }
        | TypedExprKind::Fresh { expr: inner, .. }
        | TypedExprKind::Allocated(inner)
        | TypedExprKind::FieldRead {
            receiver: inner, ..
        }
        | TypedExprKind::ArrayLength {
            receiver: inner, ..
        } => **inner = rw(inner),
        TypedExprKind::Cast { expr: inner, to } => {
            **inner = rw(inner);
            *to = inst
                .resolver
                .unifier
                .resolve(to)
                .substitute_params(inst.mapping);
        }
        TypedExprKind::IsType {
            expr: inner,
            target,
        } => {
            **inner = rw(inner);
            *target = inst
                .resolver
                .unifier
                .resolve(target)
                .substitute_params(inst.mapping);
        }
        TypedExprKind::Binary { left, right, .. } => {
            **left = rw(left);
            **right = rw(right);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            **k = rw(k);
            **left = rw(left);
            **right = rw(right);
        }
        _ => rewrite_default_compound(inst, kind),
    }
}

fn rewrite_default_expr(inst: &DefaultInstCtx<'_>, expr: &TypedExpr) -> TypedExpr {
    match &expr.kind {
        TypedExprKind::Local(id, _) => {
            if let Some((_, sub)) = inst.param_subst.iter().find(|(pid, _)| pid == id) {
                return sub.clone();
            }
        }
        TypedExprKind::This => {
            if let Some(this_e) = inst.this_subst {
                return this_e.clone();
            }
        }
        _ => {}
    }
    let mut out = expr.clone();
    out.ty = inst
        .resolver
        .unifier
        .resolve(&out.ty)
        .substitute_params(inst.mapping);
    rewrite_default_kind(inst, &mut out.kind);
    out
}

pub(crate) fn instantiate_default_expr(
    ctx: &ResolverCtx,
    target_mod: Option<usize>,
    expr: &TypedExpr,
    mapping: &[(u32, Ty)],
    param_subst: &[(LocalId, TypedExpr)],
    this_subst: Option<&TypedExpr>,
) -> TypedExpr {
    let inst = DefaultInstCtx {
        resolver: ctx,
        target_mod,
        mapping,
        param_subst,
        this_subst,
    };
    rewrite_default_expr(&inst, expr)
}

fn slice_mentions_any_local(xs: &[TypedExpr], ids: &HashSet<LocalId>) -> bool {
    xs.iter().any(|x| expr_mentions_any_local(x, ids))
}

fn compound_mentions_any_local(kind: &TypedExprKind, ids: &HashSet<LocalId>) -> bool {
    match kind {
        TypedExprKind::MapDisplay { entries, .. } => entries
            .iter()
            .any(|(k, v)| expr_mentions_any_local(k, ids) || expr_mentions_any_local(v, ids)),
        TypedExprKind::FunctionCall {
            receiver,
            prefix_k,
            args,
            ..
        } => {
            receiver
                .as_deref()
                .is_some_and(|r| expr_mentions_any_local(r, ids))
                || prefix_k
                    .as_deref()
                    .is_some_and(|k| expr_mentions_any_local(k, ids))
                || slice_mentions_any_local(args, ids)
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            expr_mentions_any_local(k, ids)
                || expr_mentions_any_local(left, ids)
                || expr_mentions_any_local(right, ids)
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            expr_mentions_any_local(callee, ids) || slice_mentions_any_local(args, ids)
        }
        TypedExprKind::ConstRef(_, _, Some(rec)) => expr_mentions_any_local(rec, ids),
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_mentions_any_local(cond, ids)
                || expr_mentions_any_local(then_branch, ids)
                || expr_mentions_any_local(else_branch, ids)
        }
        TypedExprKind::Let { rhs, body, .. } => {
            slice_mentions_any_local(rhs, ids) || expr_mentions_any_local(body, ids)
        }
        TypedExprKind::Index { receiver, indices } => {
            expr_mentions_any_local(receiver, ids) || slice_mentions_any_local(indices, ids)
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            expr_mentions_any_local(receiver, ids)
                || expr_mentions_any_local(index, ids)
                || expr_mentions_any_local(value, ids)
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            expr_mentions_any_local(receiver, ids)
                || start
                    .as_deref()
                    .is_some_and(|s| expr_mentions_any_local(s, ids))
                || end
                    .as_deref()
                    .is_some_and(|e| expr_mentions_any_local(e, ids))
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            expr_mentions_any_local(receiver, ids)
                || updates.iter().any(|(_, v)| expr_mentions_any_local(v, ids))
        }
        TypedExprKind::Match { scrutinee, cases } => {
            expr_mentions_any_local(scrutinee, ids)
                || cases.iter().any(|c| expr_mentions_any_local(&c.body, ids))
        }
        TypedExprKind::Quantifier { range, body, .. } => {
            range
                .as_deref()
                .is_some_and(|r| expr_mentions_any_local(r, ids))
                || expr_mentions_any_local(body, ids)
        }
        TypedExprKind::Lambda {
            requires,
            reads,
            body,
            ..
        } => {
            slice_mentions_any_local(requires, ids)
                || slice_mentions_any_local(reads, ids)
                || expr_mentions_any_local(body, ids)
        }
        _ => false,
    }
}

fn expr_mentions_any_local(e: &TypedExpr, ids: &HashSet<LocalId>) -> bool {
    if ids.is_empty() {
        return false;
    }
    match &e.kind {
        TypedExprKind::Local(id, _) => ids.contains(id),
        TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::Cardinality(inner)
        | TypedExprKind::TupleIndex {
            receiver: inner, ..
        }
        | TypedExprKind::DatatypeDiscriminator {
            receiver: inner, ..
        }
        | TypedExprKind::DatatypeDestructor {
            receiver: inner, ..
        }
        | TypedExprKind::MultiSetFrom(inner)
        | TypedExprKind::MapMember {
            receiver: inner, ..
        }
        | TypedExprKind::RealFloor(inner)
        | TypedExprKind::Old { expr: inner, .. }
        | TypedExprKind::Fresh { expr: inner, .. }
        | TypedExprKind::Allocated(inner)
        | TypedExprKind::FieldRead {
            receiver: inner, ..
        }
        | TypedExprKind::ArrayLength {
            receiver: inner, ..
        }
        | TypedExprKind::Cast { expr: inner, .. }
        | TypedExprKind::IsType { expr: inner, .. } => expr_mentions_any_local(inner, ids),
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => expr_mentions_any_local(left, ids) || expr_mentions_any_local(right, ids),
        TypedExprKind::ChainedRel { first, ops } => {
            expr_mentions_any_local(first, ids)
                || ops.iter().any(|(_, r)| expr_mentions_any_local(r, ids))
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::Unchanged { exprs: xs, .. }
        | TypedExprKind::DatatypeCtor { args: xs, .. } => slice_mentions_any_local(xs, ids),
        other => compound_mentions_any_local(other, ids),
    }
}

pub(crate) fn fill_default_arg_slots(
    ctx: &ResolverCtx,
    target_mod: Option<usize>,
    receiver: Option<&TypedExpr>,
    param_defaults: &[(LocalId, Option<&TypedExpr>)],
    mapping: &[(u32, Ty)],
    ordered: &mut [Option<TypedExpr>],
) {
    let mut unresolved: HashSet<LocalId> = param_defaults
        .iter()
        .zip(ordered.iter())
        .filter(|(_, opt)| opt.is_none())
        .map(|((id, _), _)| *id)
        .collect();
    if unresolved.is_empty() {
        return;
    }
    loop {
        let mut progress = false;
        let mut subst: Vec<(LocalId, TypedExpr)> = param_defaults
            .iter()
            .zip(ordered.iter())
            .filter_map(|((id, _), opt)| opt.as_ref().map(|e| (*id, e.clone())))
            .collect();
        for (i, (pid, def_opt)) in param_defaults.iter().enumerate() {
            if ordered[i].is_none()
                && let Some(def) = def_opt
                && !expr_mentions_any_local(def, &unresolved)
            {
                let inst =
                    instantiate_default_expr(ctx, target_mod, def, mapping, &subst, receiver);
                subst.push((*pid, inst.clone()));
                ordered[i] = Some(inst);
                unresolved.remove(pid);
                progress = true;
            }
        }
        if !progress {
            break;
        }
    }
    if ordered.iter().any(Option::is_none) {
        let subst: Vec<(LocalId, TypedExpr)> = param_defaults
            .iter()
            .zip(ordered.iter())
            .filter_map(|((id, _), opt)| opt.as_ref().map(|e| (*id, e.clone())))
            .collect();
        for (i, (_, def_opt)) in param_defaults.iter().enumerate() {
            if ordered[i].is_none()
                && let Some(def) = def_opt
            {
                ordered[i] = Some(instantiate_default_expr(
                    ctx, target_mod, def, mapping, &subst, receiver,
                ));
            }
        }
    }
}

fn resolve_positional_or_named_args(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    params: &[VarDeclHir],
    mapping: &[(u32, Ty)],
    args: &[Expr],
) -> Vec<TypedExpr> {
    resolve_positional_or_named_args_in_mod(ctx, scope, None, None, params, mapping, args)
}

fn resolve_named_args_in_mod(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    target_mod: Option<usize>,
    receiver: Option<&TypedExpr>,
    params: &[VarDeclHir],
    mapping: &[(u32, Ty)],
    args: &[Expr],
) -> Vec<TypedExpr> {
    let has_opaque = !ctx.modules[scope.mod_idx].opaque_subst.is_empty()
        || !ctx.modules[scope.mod_idx].param_opaque_subst.is_empty();
    let mut ordered: Vec<Option<TypedExpr>> = vec![None; params.len()];
    for (pos, arg) in args.iter().enumerate() {
        match arg {
            Expr::NamedArg { name, value, span } => {
                if let Some(pidx) = params.iter().position(|p| p.name == name.name) {
                    if ordered[pidx].is_some() {
                        ctx.error(*span, format!("duplicate binding named '{}'", name.name));
                    }
                    let sub = params[pidx].ty.substitute_params(mapping);
                    let exp = if has_opaque {
                        apply_mod_opaque_substs(ctx, scope.mod_idx, &sub)
                    } else {
                        sub
                    };
                    ordered[pidx] = Some(resolve_expr(ctx, scope, value, Some(&exp)));
                } else {
                    ctx.error(
                        name.span,
                        format!(
                            "the binding named '{}' does not correspond to any formal parameter",
                            name.name
                        ),
                    );
                    let _ = resolve_expr(ctx, scope, value, None);
                }
            }
            other => {
                if pos < params.len() {
                    let sub = params[pos].ty.substitute_params(mapping);
                    let exp = if has_opaque {
                        apply_mod_opaque_substs(ctx, scope.mod_idx, &sub)
                    } else {
                        sub
                    };
                    ordered[pos] = Some(resolve_expr(ctx, scope, other, Some(&exp)));
                }
            }
        }
    }
    let param_defaults: Vec<(LocalId, Option<&TypedExpr>)> = params
        .iter()
        .map(|p| (p.id, p.default.as_deref()))
        .collect();
    fill_default_arg_slots(
        ctx,
        target_mod,
        receiver,
        &param_defaults,
        mapping,
        &mut ordered,
    );
    ordered
        .into_iter()
        .map(|opt| opt.unwrap_or_else(|| err_expr(Span::dummy())))
        .collect()
}

fn resolve_positional_or_named_args_in_mod(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    target_mod: Option<usize>,
    receiver: Option<&TypedExpr>,
    params: &[VarDeclHir],
    mapping: &[(u32, Ty)],
    args: &[Expr],
) -> Vec<TypedExpr> {
    if args.iter().any(|a| matches!(a, Expr::NamedArg { .. })) {
        return resolve_named_args_in_mod(ctx, scope, target_mod, receiver, params, mapping, args);
    }
    let has_opaque = !ctx.modules[scope.mod_idx].opaque_subst.is_empty()
        || !ctx.modules[scope.mod_idx].param_opaque_subst.is_empty();
    let mut out = Vec::with_capacity(args.len().max(params.len()));
    for (idx, a) in args.iter().enumerate() {
        let exp_opt = params.get(idx).map(|p| {
            let sub = p.ty.substitute_params(mapping);
            if has_opaque {
                apply_mod_opaque_substs(ctx, scope.mod_idx, &sub)
            } else {
                sub
            }
        });
        let is_tp_param = params
            .get(idx)
            .is_some_and(|p| matches!(p.ty, Ty::TypeParam { .. }));
        if is_tp_param && !needs_expected_context(a) {
            let ra = resolve_expr(ctx, scope, a, None);
            if let Some(ref exp) = exp_opt
                && !ctx.unifier.unify(&ra.ty, exp)
            {
                let got = ctx.unifier.resolve(&ra.ty);
                let want = ctx.unifier.resolve(exp);
                if !matches!(got, Ty::Error | Ty::Proxy(_))
                    && !matches!(want, Ty::Error | Ty::Proxy(_))
                    && !is_assignable_subtype_opts(
                        ctx.type_system_refresh,
                        &ctx.program,
                        &got,
                        &want,
                    )
                    && common_supertype(&ctx.program, &got, &want).is_none()
                {
                    ctx.error(
                        ra.span,
                        format!("type mismatch: expected '{want}', got '{got}'"),
                    );
                }
            }
            out.push(ra);
        } else {
            out.push(resolve_expr(ctx, scope, a, exp_opt.as_ref()));
        }
    }
    if out.len() < params.len() {
        let mut slots: Vec<Option<TypedExpr>> = vec![None; params.len()];
        for (i, e) in out.into_iter().enumerate() {
            slots[i] = Some(e);
        }
        let param_defaults: Vec<(LocalId, Option<&TypedExpr>)> = params
            .iter()
            .map(|p| (p.id, p.default.as_deref()))
            .collect();
        fill_default_arg_slots(
            ctx,
            target_mod,
            receiver,
            &param_defaults,
            mapping,
            &mut slots,
        );
        let mut filled = Vec::with_capacity(slots.len());
        for s in slots {
            if let Some(e) = s {
                filled.push(e);
            } else {
                break;
            }
        }
        return filled;
    }
    out
}

fn resolve_apply_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    callee: &Expr,
    args: &[Expr],
    span: Span,
    expected: Option<&Ty>,
) -> TypedExpr {
    if let Expr::Ident(id) = callee
        && scope.lookup(&id.name).is_none()
        && (id.name == "assigned"
            || (id.name == "multiset" && args.len() == 1)
            || ctx.lookup_value_in_mod(scope.mod_idx, &id.name).is_some()
            || scope
                .enclosing_datatype
                .is_some_and(|oid| lookup_fn_by_owner(ctx, oid, &id.name).is_some())
            || scope.this_binding.as_ref().is_some_and(|(t, _)| {
                let base = t.unwrap_newtype_and_subset_base();
                (matches!(base, Ty::BitVec(_))
                    && matches!(id.name.as_str(), "RotateLeft" | "RotateRight"))
                    || {
                        let mut v = HashSet::new();
                        lookup_fn_on_ty(ctx, t, &id.name, &mut v).is_some()
                    }
            }))
    {
        return resolve_call_expr(ctx, scope, callee, &[], args, span, expected);
    }
    let r_callee = resolve_expr(ctx, scope, callee, None);
    let callee_ty = apply_mod_opaque_substs(ctx, scope.mod_idx, &ctx.unifier.resolve(&r_callee.ty));
    let mut r_args = Vec::with_capacity(args.len());
    if let Ty::Arrow { params, ret, .. } = callee_ty.unwrap_subset_base().clone() {
        for (idx, a) in args.iter().enumerate() {
            r_args.push(resolve_expr(ctx, scope, a, params.get(idx)));
        }
        TypedExpr {
            kind: TypedExprKind::Apply {
                callee: Box::new(r_callee),
                args: r_args,
            },
            ty: ctx.unifier.resolve(&ret),
            span,
        }
    } else {
        for a in args {
            r_args.push(resolve_expr(ctx, scope, a, None));
        }
        TypedExpr {
            kind: TypedExprKind::Apply {
                callee: Box::new(r_callee),
                args: r_args,
            },
            ty: ctx.unifier.fresh_proxy(),
            span,
        }
    }
}

fn tys_arr_tp_compat(a: &Ty, b: &Ty) -> bool {
    if a == b {
        return true;
    }
    let is_imp_arr_tp =
        |t: &Ty| matches!(t, Ty::TypeParam { name, .. } if name.starts_with("_T_arr_"));
    if is_imp_arr_tp(a) || is_imp_arr_tp(b) {
        return true;
    }
    match (a.unwrap_subset_base(), b.unwrap_subset_base()) {
        (
            Ty::Array {
                dims: d1, elem: e1, ..
            },
            Ty::Array {
                dims: d2, elem: e2, ..
            },
        ) => d1 == d2 && tys_arr_tp_compat(e1, e2),
        (Ty::Seq(x), Ty::Seq(y))
        | (Ty::Set(x), Ty::Set(y))
        | (Ty::ISet(x), Ty::ISet(y))
        | (Ty::MultiSet(x), Ty::MultiSet(y)) => tys_arr_tp_compat(x, y),
        (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => xs
            .iter()
            .zip(ys.iter())
            .all(|(x, y)| tys_arr_tp_compat(x, y)),
        _ => false,
    }
}

fn binary_expected_hint(ctx: &ResolverCtx, op: BinOp, expected: Option<&Ty>) -> Option<Ty> {
    match op {
        BinOp::And | BinOp::Or | BinOp::Implies | BinOp::Explies | BinOp::Equiv => {
            match expected.map(|t| ctx.unifier.resolve(t)) {
                Some(ref nt @ Ty::Newtype { ref base, .. })
                    if matches!(base.unwrap_newtype_and_subset_base(), Ty::Bool) =>
                {
                    Some(nt.clone())
                }
                _ => Some(Ty::Bool),
            }
        }
        BinOp::Add
        | BinOp::Sub
        | BinOp::Mul
        | BinOp::Div
        | BinOp::Mod
        | BinOp::ShiftLeft
        | BinOp::ShiftRight
        | BinOp::BvRotateLeft
        | BinOp::BvRotateRight
        | BinOp::BitAnd
        | BinOp::BitOr
        | BinOp::BitXor => expected.cloned(),
        _ => None,
    }
}

fn resolve_binary_operands(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    op: BinOp,
    left: &Expr,
    right: &Expr,
    hint: Option<&Ty>,
) -> (TypedExpr, TypedExpr) {
    let resolve_rhs_first = hint.is_none()
        && !matches!(
            op,
            BinOp::In
                | BinOp::NotIn
                | BinOp::DecreasesTo
                | BinOp::NonincreasesTo
                | BinOp::ShiftLeft
                | BinOp::ShiftRight
                | BinOp::BvRotateLeft
                | BinOp::BvRotateRight
        )
        && is_numeric_lit_expr(left)
        && !is_numeric_lit_expr(right);

    if resolve_rhs_first {
        let rr = resolve_expr(ctx, scope, right, None);
        let exp_left = ctx.unifier.resolve(&rr.ty);
        let rl = resolve_expr(ctx, scope, left, Some(&exp_left));
        return (rl, rr);
    }

    let rl = resolve_expr(ctx, scope, left, hint);
    let rl_resolved = ctx.unifier.resolve(&rl.ty);
    let is_dt_cmp = matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
        && matches!(
            rl_resolved.unwrap_subset_base(),
            Ty::Datatype { .. } | Ty::Proxy(_)
        );
    let right_has_known_elems = match right {
        Expr::SetDisplay { elems, .. }
        | Expr::MultisetDisplay { elems, .. }
        | Expr::SeqDisplay(elems, _) => {
            !elems.is_empty() && !elems.iter().any(needs_expected_context)
        }
        _ => false,
    };
    let skip_exp_right = (!needs_expected_context(right) || right_has_known_elems)
        && !matches!(rl_resolved.unwrap_subset_base(), Ty::Newtype { .. })
        && matches!(
            op,
            BinOp::Eq
                | BinOp::Neq
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::Disjoint
                | BinOp::Add
                | BinOp::Sub
                | BinOp::Mul
        );
    let exp_right = if skip_exp_right {
        None
    } else {
        match op {
            BinOp::In
            | BinOp::NotIn
            | BinOp::DecreasesTo
            | BinOp::NonincreasesTo
            | BinOp::ShiftLeft
            | BinOp::ShiftRight
            | BinOp::BvRotateLeft
            | BinOp::BvRotateRight => None,
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge if is_dt_cmp => None,
            BinOp::Sub
                if matches!(
                    rl_resolved.unwrap_newtype_and_subset_base(),
                    Ty::Map(_, _) | Ty::IMap(_, _)
                ) =>
            {
                None
            }
            BinOp::Add | BinOp::Sub | BinOp::Mul
                if matches!(
                    rl_resolved.unwrap_newtype_and_subset_base(),
                    Ty::Set(_) | Ty::ISet(_) | Ty::Seq(_) | Ty::MultiSet(_)
                ) && hint.is_some_and(|h| {
                    matches!(
                        ctx.unifier.resolve(h).unwrap_newtype_and_subset_base(),
                        Ty::Set(_) | Ty::ISet(_) | Ty::Seq(_) | Ty::MultiSet(_)
                    )
                }) =>
            {
                hint.cloned()
            }
            _ => Some(rl.ty.clone()),
        }
    };
    let rr = resolve_expr(ctx, scope, right, exp_right.as_ref());
    (rl, rr)
}

fn is_bool_newtype(ty: &Ty) -> bool {
    matches!(
        ty.unwrap_subset_base(),
        Ty::Newtype { base, .. } if matches!(base.unwrap_newtype_and_subset_base(), Ty::Bool)
    )
}

fn resolve_logical_binary_ty(
    ctx: &mut ResolverCtx,
    lhs: &Ty,
    rhs: &Ty,
    expected: Option<&Ty>,
) -> Ty {
    let lt = ctx.unifier.resolve(lhs);
    let rt = ctx.unifier.resolve(rhs);
    let l_is_bool_nt = is_bool_newtype(&lt);
    let r_is_bool_nt = is_bool_newtype(&rt);
    let expected_bool_nt = expected
        .map(|e| ctx.unifier.resolve(e))
        .filter(is_bool_newtype);
    if l_is_bool_nt && (lt == rt || expected_bool_nt.as_ref() == Some(&lt)) {
        let _ = ctx.unifier.unify(lhs, rhs);
        lt
    } else if l_is_bool_nt || r_is_bool_nt {
        Ty::Bool
    } else if let Some(bnt) = expected_bool_nt {
        bnt
    } else {
        let _ = ctx.unifier.unify(lhs, &Ty::Bool);
        let _ = ctx.unifier.unify(rhs, &Ty::Bool);
        Ty::Bool
    }
}

fn is_non_codata_cmp_pair(ctx: &ResolverCtx, lt: &Ty, rt: &Ty) -> bool {
    let is_non_codata_dt_or_tp = |t: &Ty| match t.unwrap_subset_base() {
        Ty::Datatype { id, .. } => ctx.datatype(*id).is_some_and(|d| !d.is_codatatype),
        Ty::TypeParam { .. } => true,
        _ => false,
    };
    is_non_codata_dt_or_tp(rt)
        && (is_non_codata_dt_or_tp(lt) || matches!(lt.unwrap_subset_base(), Ty::Proxy(_)))
        && (matches!(rt.unwrap_subset_base(), Ty::Datatype { .. })
            || matches!(lt.unwrap_subset_base(), Ty::Datatype { .. })
            || matches!(
                (lt.unwrap_subset_base(), rt.unwrap_subset_base()),
                (Ty::TypeParam { .. }, Ty::TypeParam { .. })
            ))
}

fn is_orderable_operand(ctx: &ResolverCtx, op: BinOp, ty: &Ty) -> bool {
    match ty.unwrap_newtype_and_subset_base() {
        Ty::Int
        | Ty::Nat
        | Ty::Real
        | Ty::BitVec(_)
        | Ty::Ordinal
        | Ty::Char
        | Ty::Set(_)
        | Ty::ISet(_)
        | Ty::MultiSet(_)
        | Ty::Error
        | Ty::Proxy(_) => true,
        Ty::Seq(_) => matches!(op, BinOp::Lt | BinOp::Le),
        Ty::Datatype { id, .. } => {
            matches!(op, BinOp::Lt | BinOp::Gt)
                && ctx.datatype(*id).is_some_and(|d| !d.is_codatatype)
        }
        Ty::Tuple(_) => matches!(op, BinOp::Lt | BinOp::Gt),
        _ => false,
    }
}

fn check_ordering_operands(ctx: &mut ResolverCtx, op: BinOp, lhs: &Ty, rhs: &Ty, span: Span) {
    let lt = ctx.unifier.resolve(lhs);
    let rt = ctx.unifier.resolve(rhs);
    if !is_orderable_operand(ctx, op, &lt) || !is_orderable_operand(ctx, op, &rt) {
        let op_str = match op {
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            _ => "",
        };
        let seq_clause = if matches!(op, BinOp::Lt | BinOp::Le) {
            "a sequence type, "
        } else {
            ""
        };
        ctx.error(
            span,
            format!(
                "arguments to {op_str} must be of a numeric type, bitvector type, ORDINAL, char, {seq_clause}or a set-like type (instead got {lt} and {rt})"
            ),
        );
    }
}

fn check_rel_binary_operands(ctx: &mut ResolverCtx, op: BinOp, lhs: &Ty, rhs: &Ty, span: Span) {
    match op {
        BinOp::In | BinOp::NotIn => {
            let elem = collection_elem_ty(ctx, rhs);
            let lt_pre = ctx.unifier.resolve(lhs);
            let rt_pre = ctx.unifier.resolve(&elem);
            if matches!(lt_pre, Ty::Proxy(_))
                && matches!(
                    rt_pre.unwrap_subset_base(),
                    Ty::Object { .. } | Ty::Trait { .. }
                )
            {
                ctx.deferred_in_bounds.push((lhs.clone(), elem, span));
            } else if !ctx.unifier.unify(lhs, &elem) {
                let lt = ctx.unifier.resolve(lhs);
                let rt = ctx.unifier.resolve(&elem);
                if !is_assignable_subtype(&ctx.program, &lt, &rt)
                    && !is_assignable_subtype(&ctx.program, &rt, &lt)
                    && !matches!(lt, Ty::Error | Ty::Proxy(_))
                    && !matches!(rt, Ty::Error | Ty::Proxy(_))
                {
                    ctx.error(span, format!("type mismatch: expected '{rt}', got '{lt}'"));
                }
            }
        }
        BinOp::Lt | BinOp::Gt
            if is_non_codata_cmp_pair(
                ctx,
                &ctx.unifier.resolve(lhs),
                &ctx.unifier.resolve(rhs),
            ) => {}
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
            if {
                let lt = ctx.unifier.resolve(lhs);
                let rt = ctx.unifier.resolve(rhs);
                let is_codata = |t: &Ty| match t.unwrap_subset_base() {
                    Ty::Datatype { id, .. } => ctx.datatype(*id).is_some_and(|d| d.is_codatatype),
                    _ => false,
                };
                is_codata(&lt) || is_codata(&rt)
            } =>
        {
            let lt = ctx.unifier.resolve(lhs);
            let rt = ctx.unifier.resolve(rhs);
            ctx.error(
                span,
                format!("comparison operator cannot be applied to codatatype '{lt}' and '{rt}'"),
            );
        }
        BinOp::Eq
        | BinOp::Neq
        | BinOp::Lt
        | BinOp::Le
        | BinOp::Gt
        | BinOp::Ge
        | BinOp::Disjoint
            if !unify_bin_operands(ctx, lhs, rhs) =>
        {
            let lt = ctx.unifier.resolve(lhs);
            let rt = ctx.unifier.resolve(rhs);
            let real_newtype_cmp = matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
                && matches!(
                    (lt.unwrap_subset_base(), rt.unwrap_subset_base()),
                    (Ty::Real, _) | (_, Ty::Real)
                )
                && matches!(
                    (
                        lt.unwrap_newtype_and_subset_base(),
                        rt.unwrap_newtype_and_subset_base()
                    ),
                    (Ty::Real, Ty::Real)
                );
            let arr_tp_ok = matches!(op, BinOp::Eq | BinOp::Neq) && tys_arr_tp_compat(&lt, &rt);
            let legacy_nonref_trait = !ctx.type_system_refresh
                && (matches!(
                    lt.unwrap_subset_base(),
                    Ty::Datatype { .. } | Ty::Opaque { .. }
                ) && matches!(rt.unwrap_subset_base(), Ty::Trait { .. })
                    || matches!(
                        rt.unwrap_subset_base(),
                        Ty::Datatype { .. } | Ty::Opaque { .. }
                    ) && matches!(lt.unwrap_subset_base(), Ty::Trait { .. }));
            if legacy_nonref_trait
                || (!real_newtype_cmp
                    && !arr_tp_ok
                    && !is_assignable_subtype(&ctx.program, &lt, &rt)
                    && !is_assignable_subtype(&ctx.program, &rt, &lt)
                    && common_supertype(&ctx.program, &lt, &rt).is_none()
                    && !matches!(lt, Ty::Error | Ty::Proxy(_))
                    && !matches!(rt, Ty::Error | Ty::Proxy(_)))
            {
                ctx.error(span, format!("type mismatch: expected '{lt}', got '{rt}'"));
            }
        }
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            check_ordering_operands(ctx, op, lhs, rhs, span);
        }
        _ => {}
    }
}

fn resolve_arith_binary_ty(ctx: &mut ResolverCtx, op: BinOp, lhs: &Ty, rhs: &Ty, span: Span) -> Ty {
    if !unify_bin_operands(ctx, lhs, rhs) {
        let lt = ctx.unifier.resolve(lhs);
        let rt = ctx.unifier.resolve(rhs);
        if let Some(sup) = common_supertype(&ctx.program, &lt, &rt) {
            return sup;
        }
        if !matches!(lt, Ty::Error | Ty::Proxy(_)) && !matches!(rt, Ty::Error | Ty::Proxy(_)) {
            ctx.error(span, format!("type mismatch: expected '{lt}', got '{rt}'"));
        }
    }
    let res = ctx.unifier.resolve(lhs);
    let rhs_res = ctx.unifier.resolve(rhs);
    if matches!(res, Ty::Nat) && (matches!(op, BinOp::Sub) || matches!(rhs_res, Ty::Int)) {
        Ty::Int
    } else {
        res
    }
}

fn resolve_binary(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    op: BinOp,
    left: &Expr,
    right: &Expr,
    span: Span,
    expected: Option<&Ty>,
) -> TypedExpr {
    let hint = binary_expected_hint(ctx, op, expected);
    let (mut r_left, mut r_right) =
        resolve_binary_operands(ctx, scope, op, left, right, hint.as_ref());

    let out_ty = match op {
        BinOp::And | BinOp::Or | BinOp::Implies | BinOp::Explies | BinOp::Equiv => {
            resolve_logical_binary_ty(ctx, &r_left.ty, &r_right.ty, expected)
        }
        BinOp::Eq
        | BinOp::Neq
        | BinOp::Lt
        | BinOp::Le
        | BinOp::Gt
        | BinOp::Ge
        | BinOp::Disjoint
        | BinOp::In
        | BinOp::NotIn => {
            check_rel_binary_operands(ctx, op, &r_left.ty, &r_right.ty, span);
            Ty::Bool
        }
        BinOp::DecreasesTo | BinOp::NonincreasesTo => Ty::Bool,
        BinOp::ShiftLeft | BinOp::ShiftRight | BinOp::BvRotateLeft | BinOp::BvRotateRight => {
            ctx.unifier.resolve(&r_left.ty)
        }
        BinOp::Sub
            if matches!(
                ctx.unifier
                    .resolve(&r_left.ty)
                    .unwrap_newtype_and_subset_base(),
                Ty::Map(_, _) | Ty::IMap(_, _)
            ) =>
        {
            ctx.unifier.resolve(&r_left.ty)
        }
        BinOp::Add
        | BinOp::Sub
        | BinOp::Mul
        | BinOp::Div
        | BinOp::Mod
        | BinOp::BitAnd
        | BinOp::BitOr
        | BinOp::BitXor => resolve_arith_binary_ty(ctx, op, &r_left.ty, &r_right.ty, span),
    };

    r_left.ty = ctx.unifier.resolve(&r_left.ty);
    r_right.ty = ctx.unifier.resolve(&r_right.ty);
    TypedExpr {
        kind: TypedExprKind::Binary {
            op,
            left: Box::new(r_left),
            right: Box::new(r_right),
        },
        ty: ctx.unifier.resolve(&out_ty),
        span,
    }
}

fn unify_bin_operands(ctx: &mut ResolverCtx, lhs: &Ty, rhs: &Ty) -> bool {
    let l_pre = ctx.unifier.resolve(lhs);
    let r_pre = ctx.unifier.resolve(rhs);
    match (&l_pre, &r_pre) {
        (Ty::Proxy(id), Ty::Nat) | (Ty::Nat, Ty::Proxy(id)) => {
            ctx.unifier.unify(&Ty::Proxy(*id), &Ty::Int)
        }
        _ => ctx.unifier.unify(lhs, rhs),
    }
}

fn widen_ref_nullable(ty: &Ty) -> Ty {
    match ty {
        Ty::Class { id, name, args, .. } => Ty::Class {
            id: *id,
            name: name.clone(),
            args: args.clone(),
            nullable: true,
        },
        Ty::Trait { id, name, args, .. } => Ty::Trait {
            id: *id,
            name: name.clone(),
            args: args.clone(),
            nullable: true,
        },
        Ty::Array { dims, elem, .. } => Ty::Array {
            dims: *dims,
            elem: elem.clone(),
            nullable: true,
        },
        Ty::Object { .. } => Ty::Object { nullable: true },
        other => other.clone(),
    }
}

fn resolve_display_elements(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    elems: &[Expr],
    exp_elem: Option<&Ty>,
) -> (Vec<TypedExpr>, Ty) {
    let mut cur_elem = exp_elem
        .cloned()
        .unwrap_or_else(|| ctx.unifier.fresh_proxy());
    let mut out = Vec::with_capacity(elems.len());
    for e in elems {
        if exp_elem.is_some() {
            out.push(resolve_expr(ctx, scope, e, Some(&cur_elem)));
        } else if matches!(e, Expr::Null(_)) {
            let cur_res = ctx.unifier.resolve(&cur_elem);
            if matches!(cur_res, Ty::Proxy(_) | Ty::Error) {
                let re = resolve_expr(ctx, scope, e, None);
                cur_elem = re.ty.clone();
                out.push(re);
            } else {
                cur_elem = widen_ref_nullable(&cur_res);
                out.push(resolve_expr(ctx, scope, e, Some(&cur_elem)));
            }
        } else if needs_expected_context(e) || is_numeric_lit_expr(e) {
            out.push(resolve_expr(ctx, scope, e, Some(&cur_elem)));
        } else {
            let re = resolve_expr(ctx, scope, e, None);
            let cur_res = ctx.unifier.resolve(&cur_elem);
            let re_res = ctx.unifier.resolve(&re.ty);
            if !ctx.unifier.unify(&cur_res, &re_res) {
                if let Some(sup) = common_supertype(&ctx.program, &cur_res, &re_res) {
                    cur_elem = sup;
                } else if !is_assignable_subtype_opts(
                    ctx.type_system_refresh,
                    &ctx.program,
                    &re_res,
                    &cur_res,
                ) && !matches!(cur_res, Ty::Error | Ty::Proxy(_))
                    && !matches!(re_res, Ty::Error | Ty::Proxy(_))
                {
                    ctx.error(
                        re.span,
                        format!("type mismatch: expected '{cur_res}', got '{re_res}'"),
                    );
                }
            }
            out.push(re);
        }
    }
    (out, ctx.unifier.resolve(&cur_elem))
}

#[derive(Clone, Copy)]
struct CompSpec<'a> {
    kind: CompKind,
    attrs: &'a [bayleaf_syntax::Attribute],
    binders: &'a [bayleaf_syntax::BoundVar],
    range: Option<&'a Expr>,
    term: Option<&'a Expr>,
    map_val: Option<&'a Expr>,
    span: Span,
}

fn resolve_comprehension(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    spec: CompSpec<'_>,
    expected: Option<&Ty>,
) -> TypedExpr {
    let in_start = ctx.deferred_in_bounds.len();
    scope.push_frame();
    let (r_binders, dom_preds) = resolve_bound_vars_with_domains(ctx, scope, spec.binders);
    let r_range = conjoin_binder_ranges(ctx, scope, spec.binders, dom_preds, spec.range, spec.span)
        .map(Box::new);
    let r_term = spec
        .term
        .map(|t| Box::new(resolve_expr(ctx, scope, t, None)));
    let r_map_val = spec
        .map_val
        .map(|v| Box::new(resolve_expr(ctx, scope, v, None)));
    let r_triggers = resolve_attr_triggers(ctx, scope, spec.attrs);
    scope.pop_frame();

    flush_deferred_in_bounds(ctx, in_start);

    let resolved_binders: Vec<_> = r_binders
        .into_iter()
        .map(|mut b| {
            b.ty = ctx.unifier.resolve(&b.ty);
            b
        })
        .collect();

    let key_ty = r_term
        .as_ref()
        .map(|t| ctx.unifier.resolve(&t.ty))
        .or_else(|| resolved_binders.first().map(|b| b.ty.clone()))
        .unwrap_or_else(|| ctx.unifier.fresh_proxy());

    let resolved_exp = expected.map(|t| ctx.unifier.resolve(t));
    let out_ty = match (&resolved_exp, spec.kind) {
        (Some(nt @ Ty::Newtype { base, .. }), CompKind::Set | CompKind::Iset)
            if matches!(
                base.unwrap_newtype_and_subset_base(),
                Ty::Set(_) | Ty::ISet(_)
            ) =>
        {
            nt.clone()
        }
        (Some(nt @ Ty::Newtype { base, .. }), CompKind::Map | CompKind::Imap)
            if matches!(
                base.unwrap_newtype_and_subset_base(),
                Ty::Map(_, _) | Ty::IMap(_, _)
            ) =>
        {
            nt.clone()
        }
        (_, CompKind::Set) => Ty::Set(Box::new(key_ty)),
        (_, CompKind::Iset) => Ty::ISet(Box::new(key_ty)),
        (_, CompKind::Map | CompKind::Imap) => {
            let val_ty = if let Some(v) = r_map_val.as_ref() {
                ctx.unifier.resolve(&v.ty)
            } else {
                ctx.unifier.fresh_proxy()
            };
            if spec.kind == CompKind::Map {
                Ty::Map(Box::new(key_ty), Box::new(val_ty))
            } else {
                Ty::IMap(Box::new(key_ty), Box::new(val_ty))
            }
        }
    };

    TypedExpr {
        kind: TypedExprKind::SetComprehension {
            kind: spec.kind,
            binders: resolved_binders,
            range: r_range,
            term: r_term,
            map_val: r_map_val,
            triggers: r_triggers,
        },
        ty: out_ty,
        span: spec.span,
    }
}

#[derive(Clone, Copy)]
struct QuantSpec<'a> {
    kind: QuantKind,
    attrs: &'a [bayleaf_syntax::Attribute],
    binders: &'a [bayleaf_syntax::BoundVar],
    range: Option<&'a Expr>,
    body: &'a Expr,
    span: Span,
}

fn resolve_quantifier(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    spec: QuantSpec<'_>,
) -> TypedExpr {
    let in_start = ctx.deferred_in_bounds.len();
    scope.push_frame();
    let (r_binders, dom_preds) = resolve_bound_vars_with_domains(ctx, scope, spec.binders);
    let r_range = conjoin_binder_ranges(ctx, scope, spec.binders, dom_preds, spec.range, spec.span)
        .map(Box::new);
    let r_body = resolve_expr(ctx, scope, spec.body, Some(&Ty::Bool));
    let r_triggers = resolve_attr_triggers(ctx, scope, spec.attrs);
    scope.pop_frame();

    flush_deferred_in_bounds(ctx, in_start);

    let resolved_binders = r_binders
        .into_iter()
        .map(|mut b| {
            b.ty = ctx.unifier.resolve(&b.ty);
            b
        })
        .collect();

    let has_induction = spec.attrs.iter().any(|attr| {
        attr.name == "induction" && !matches!(attr.args.as_slice(), [Expr::BoolLit(false, _)])
    });
    let induction_disabled = spec.attrs.iter().any(|attr| {
        attr.name == "induction" && matches!(attr.args.as_slice(), [Expr::BoolLit(false, _)])
    });
    let no_split = spec.attrs.iter().any(|attr| {
        attr.name == "split" && matches!(attr.args.as_slice(), [Expr::BoolLit(false, _)])
    });
    let allow_matching_loop = spec.attrs.iter().any(|attr| {
        attr.name == "matchingloop" && !matches!(attr.args.as_slice(), [Expr::BoolLit(false, _)])
    });
    let no_matching_loop_rewrite = spec.attrs.iter().any(|attr| {
        attr.name == "matchinglooprewrite"
            && matches!(attr.args.as_slice(), [Expr::BoolLit(false, _)])
    });

    TypedExpr {
        kind: TypedExprKind::Quantifier {
            kind: spec.kind,
            binders: resolved_binders,
            range: r_range,
            body: Box::new(r_body),
            triggers: r_triggers,
            has_induction,
            induction_disabled,
            no_split,
            allow_matching_loop,
            no_matching_loop_rewrite,
        },
        ty: Ty::Bool,
        span: spec.span,
    }
}

pub(crate) fn build_destructured_expr(
    ctx: &ResolverCtx,
    base: TypedExpr,
    path: &[(Option<String>, usize)],
    span: Span,
) -> TypedExpr {
    let mut cur = base;
    for (ctor_opt, idx) in path {
        let idx = *idx;
        let resolved_ty = ctx
            .unifier
            .resolve(&cur.ty)
            .unwrap_ghost()
            .unwrap_subset_base()
            .clone();
        match resolved_ty {
            Ty::Tuple(elems) => {
                let elem_ty = elems
                    .get(idx)
                    .map_or(Ty::Error, |t| t.unwrap_ghost().clone());
                cur = TypedExpr {
                    kind: TypedExprKind::TupleIndex {
                        receiver: Box::new(cur),
                        index: idx,
                    },
                    ty: elem_ty,
                    span,
                };
            }
            Ty::Datatype {
                id: dt_id, args, ..
            } => {
                let Some(dt) = ctx.datatype(dt_id).cloned() else {
                    break;
                };
                let Some(ctor) =
                    crate::passes::stmt_resolve::find_destruct_ctor(&dt, ctor_opt.as_deref())
                else {
                    break;
                };
                let Some(field) = ctor.params.get(idx) else {
                    break;
                };
                let map: Vec<(u32, Ty)> = dt
                    .type_params
                    .iter()
                    .map(|tp| tp.id)
                    .zip(args.iter().cloned())
                    .collect();
                let field_ty = field.ty.substitute_params(&map).unwrap_ghost().clone();
                cur = TypedExpr {
                    kind: TypedExprKind::DatatypeDestructor {
                        receiver: Box::new(cur),
                        datatype: dt_id,
                        field_name: field.name.clone(),
                    },
                    ty: field_ty,
                    span,
                };
            }
            _ => break,
        }
    }
    cur
}

pub(crate) fn flush_deferred_in_bounds(ctx: &mut ResolverCtx, start_idx: usize) {
    if start_idx >= ctx.deferred_in_bounds.len() {
        return;
    }
    let deferred: Vec<_> = ctx.deferred_in_bounds.drain(start_idx..).collect();
    for (lt, rt, sp) in deferred {
        if !ctx.unifier.unify(&lt, &rt) {
            let l_res = ctx.unifier.resolve(&lt);
            let r_res = ctx.unifier.resolve(&rt);
            if !is_assignable_subtype(&ctx.program, &l_res, &r_res)
                && !is_assignable_subtype(&ctx.program, &r_res, &l_res)
                && !matches!(l_res, Ty::Error | Ty::Proxy(_))
                && !matches!(r_res, Ty::Error | Ty::Proxy(_))
            {
                ctx.error(
                    sp,
                    format!("type mismatch: expected '{r_res}', got '{l_res}'"),
                );
            }
        }
    }
}

pub fn conjoin_binder_ranges(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    binders: &[bayleaf_syntax::BoundVar],
    domain_preds: Vec<TypedExpr>,
    range: Option<&Expr>,
    span: Span,
) -> Option<TypedExpr> {
    let mut parts = domain_preds;
    for bv in binders {
        if let Some(r) = &bv.range {
            parts.push(resolve_expr(ctx, scope, r, Some(&Ty::Bool)));
        }
    }
    if let Some(r) = range {
        parts.push(resolve_expr(ctx, scope, r, Some(&Ty::Bool)));
    }
    let mut it = parts.into_iter();
    let mut combined = it.next()?;
    for next in it {
        combined = TypedExpr {
            kind: TypedExprKind::Binary {
                op: bayleaf_syntax::BinOp::And,
                left: Box::new(combined),
                right: Box::new(next),
            },
            ty: Ty::Bool,
            span,
        };
    }
    Some(combined)
}

pub fn resolve_bound_vars_with_domains(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    binders: &[bayleaf_syntax::BoundVar],
) -> (Vec<VarDeclHir>, Vec<TypedExpr>) {
    let mut out = Vec::with_capacity(binders.len());
    let mut dom_preds = Vec::new();
    for bv in binders {
        let id = ctx.alloc_local();
        let resolved_dom = bv
            .domain
            .as_ref()
            .map(|d| resolve_expr(ctx, scope, d, None));
        let dom_ty = resolved_dom
            .as_ref()
            .map(|rd| collection_elem_ty(ctx, &rd.ty));
        let ty = match &bv.ty {
            Some(te) => resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, te),
            None => dom_ty.unwrap_or_else(|| ctx.unifier.fresh_proxy()),
        };
        scope.insert(
            bv.name.name.clone(),
            LocalBinding {
                id,
                ty: ty.clone(),
                is_ghost: true,
                is_mutable: false,
            },
        );
        if let Some(rd) = resolved_dom {
            dom_preds.push(TypedExpr {
                kind: TypedExprKind::Binary {
                    op: bayleaf_syntax::BinOp::In,
                    left: Box::new(TypedExpr {
                        kind: TypedExprKind::Local(id, bv.name.name.clone()),
                        ty: ty.clone(),
                        span: bv.span,
                    }),
                    right: Box::new(rd),
                },
                ty: Ty::Bool,
                span: bv.span,
            });
        }
        out.push(VarDeclHir {
            id,
            name: bv.name.name.clone(),
            ty,
            is_ghost: true,
            is_assumption: false,
            is_new: false,
            is_older: false,
            default: None,
            span: bv.span,
        });
    }
    (out, dom_preds)
}

pub fn resolve_bound_vars(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    binders: &[bayleaf_syntax::BoundVar],
) -> Vec<VarDeclHir> {
    resolve_bound_vars_with_domains(ctx, scope, binders).0
}

fn resolve_attr_triggers(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    attrs: &[bayleaf_syntax::Attribute],
) -> Vec<Vec<TypedExpr>> {
    let mut triggers = Vec::new();
    for attr in attrs {
        if attr.name == "trigger" && !attr.args.is_empty() {
            let group = attr
                .args
                .iter()
                .map(|a| resolve_expr(ctx, scope, a, None))
                .collect();
            triggers.push(group);
        }
    }
    triggers
}

fn is_const_pattern_literal(expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Null => true,
        TypedExprKind::Unary {
            op: bayleaf_syntax::UnOp::Neg,
            expr: inner,
        } => matches!(
            inner.kind,
            TypedExprKind::IntLit(_) | TypedExprKind::RealLit(_)
        ),
        _ => false,
    }
}

pub fn resolve_pattern(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    pat: &Pattern,
    expected_ty: &Ty,
) -> TypedPattern {
    let raw_exp = ctx.unifier.resolve(expected_ty);
    let pat_is_ghost = matches!(raw_exp, Ty::Ghost(_));
    let exp = raw_exp.unwrap_ghost().clone();
    match pat {
        Pattern::Wildcard(sp) => TypedPattern::Wildcard(exp, *sp),
        Pattern::Lit(e) => {
            let re = resolve_expr(ctx, scope, e, Some(&exp));
            let rt = ctx.unifier.resolve(&re.ty);
            let lt = ctx.unifier.resolve(&exp);
            if !ctx.unifier.unify(&re.ty, &exp)
                && !matches!(rt, Ty::Error | Ty::Proxy(_))
                && !matches!(lt, Ty::Error | Ty::Proxy(_))
                && !is_assignable_subtype(&ctx.program, &rt, &lt)
            {
                ctx.error(
                    re.span,
                    format!("type mismatch in pattern: expected '{lt}', got '{rt}'"),
                );
            }
            TypedPattern::Lit(re)
        }
        Pattern::Tuple { elems, span } => {
            resolve_tuple_pattern(ctx, scope, elems, &exp, pat_is_ghost, *span)
        }
        Pattern::Typed { inner, ty, span } => {
            resolve_typed_pattern(ctx, scope, inner, ty, &exp, pat_is_ghost, *span)
        }
        Pattern::Or { left, right, span } => {
            let rl = resolve_pattern(ctx, scope, left, expected_ty);
            let rr = resolve_pattern(ctx, scope, right, expected_ty);
            TypedPattern::Or {
                left: Box::new(rl),
                right: Box::new(rr),
                ty: exp,
                span: *span,
            }
        }
        Pattern::Ident(ident) => resolve_ident_pattern(ctx, scope, ident, &exp, pat_is_ghost),
        Pattern::Ctor {
            path, args, span, ..
        } => resolve_ctor_pattern(ctx, scope, path, args, &exp, pat_is_ghost, *span),
    }
}

fn resolve_tuple_pattern(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    elems: &[Pattern],
    exp: &Ty,
    pat_is_ghost: bool,
    span: Span,
) -> TypedPattern {
    if elems.len() == 1
        && !matches!(exp.unwrap_subset_base(), Ty::Tuple(ts) if ts.len() == 1)
        && !matches!(exp.unwrap_subset_base(), Ty::Proxy(_) | Ty::Error)
        && !ctx.included_files.contains(&span.file)
    {
        ctx.error(span, "parentheses are not allowed around a pattern");
    }
    if elems.len() > 1
        && let Ty::Tuple(ts) = exp.unwrap_subset_base()
        && ts.len() != elems.len()
        && !ctx.included_files.contains(&span.file)
    {
        ctx.error(
            span,
            format!(
                "tuple pattern length mismatch (expected {}, got {})",
                ts.len(),
                elems.len()
            ),
        );
    }
    let exp_elems = match exp.unwrap_subset_base() {
        Ty::Tuple(ts) => ts.clone(),
        _ => vec![ctx.unifier.fresh_proxy(); elems.len()],
    };
    let mut r_elems = Vec::with_capacity(elems.len());
    for (idx, p) in elems.iter().enumerate() {
        let mut ety = exp_elems
            .get(idx)
            .cloned()
            .unwrap_or_else(|| ctx.unifier.fresh_proxy());
        if pat_is_ghost && !matches!(ety, Ty::Ghost(_)) {
            ety = Ty::Ghost(Box::new(ety));
        }
        r_elems.push(resolve_pattern(ctx, scope, p, &ety));
    }
    TypedPattern::Tuple {
        elems: r_elems,
        ty: exp.clone(),
        span,
    }
}

fn resolve_typed_pattern(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    inner: &Pattern,
    ty: &TypeExpr,
    exp: &Ty,
    pat_is_ghost: bool,
    span: Span,
) -> TypedPattern {
    let explicit = resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, ty);
    let pre_got = ctx.unifier.resolve(exp);
    let pre_want = ctx.unifier.resolve(&explicit);
    if !ctx.type_system_refresh
        && matches!(
            pre_got.unwrap_subset_base(),
            Ty::Object { .. } | Ty::Trait { .. }
        )
        && matches!(pre_want.unwrap_subset_base(), Ty::Class { .. })
        && !ctx.included_files.contains(&span.file)
    {
        ctx.error(
            span,
            format!("not allowed to down-cast from '{pre_got}' to '{pre_want}' in a case pattern"),
        );
    } else if !ctx.unifier.unify(exp, &explicit) {
        let got = ctx.unifier.resolve(exp);
        let want = ctx.unifier.resolve(&explicit);
        if !matches!(got, Ty::Error | Ty::Proxy(_))
            && !matches!(want, Ty::Error | Ty::Proxy(_))
            && !is_assignable_subtype(&ctx.program, &got, &want)
            && !ctx.included_files.contains(&span.file)
        {
            ctx.error(
                span,
                format!(
                    "match source type '{got}' not assignable to bound variable (of type '{want}')"
                ),
            );
        }
    }
    let next_exp = if pat_is_ghost && !matches!(explicit, Ty::Ghost(_)) {
        Ty::Ghost(Box::new(explicit))
    } else {
        explicit
    };
    resolve_pattern(ctx, scope, inner, &next_exp)
}

fn resolve_ident_pattern(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    ident: &bayleaf_syntax::Ident,
    exp: &Ty,
    pat_is_ghost: bool,
) -> TypedPattern {
    if let Ty::Datatype {
        id: dt_id, args, ..
    } = exp
        && (ctx.module_reveals_datatype(scope.mod_idx, *dt_id)
            || ctx.included_files.contains(&ident.span.file))
        && let Some(dt) = ctx.datatype(*dt_id).cloned()
        && let Some(cidx) = dt.ctors.iter().position(|c| c.name == ident.name)
    {
        return TypedPattern::Ctor {
            datatype: *dt_id,
            ctor_idx: cidx,
            type_args: args.clone(),
            args: Vec::new(),
            ty: exp.clone(),
            span: ident.span,
        };
    }
    if let Some(crate::model::scope::ValueDef::Const(cid)) =
        ctx.lookup_value_in_mod(scope.mod_idx, &ident.name)
    {
        let (ty, valid_init) = ctx.const_decl(cid).map_or_else(
            || (exp.clone(), true),
            |c| {
                (
                    c.ty.clone(),
                    c.init.as_ref().is_some_and(is_const_pattern_literal),
                )
            },
        );
        if !valid_init && !ctx.included_files.contains(&ident.span.file) {
            ctx.error(
                ident.span,
                format!("{} is not initialized as a constant literal", ident.name),
            );
        }
        let rt = ctx.unifier.resolve(&ty);
        let lt = ctx.unifier.resolve(exp);
        if !ctx.unifier.unify(&ty, exp)
            && !matches!(rt, Ty::Error | Ty::Proxy(_))
            && !matches!(lt, Ty::Error | Ty::Proxy(_))
            && !is_assignable_subtype(&ctx.program, &rt, &lt)
        {
            ctx.error(
                ident.span,
                format!("type mismatch in pattern: expected '{lt}', got '{rt}'"),
            );
        }
        return TypedPattern::Lit(TypedExpr {
            kind: TypedExprKind::ConstRef(cid, ident.name.clone(), None),
            ty,
            span: ident.span,
        });
    }
    let id = ctx.alloc_local();
    scope.insert(
        ident.name.clone(),
        LocalBinding {
            id,
            ty: exp.clone(),
            is_ghost: pat_is_ghost,
            is_mutable: false,
        },
    );
    TypedPattern::Var(VarDeclHir {
        id,
        name: ident.name.clone(),
        ty: exp.clone(),
        is_ghost: pat_is_ghost,
        is_assumption: false,
        is_new: false,
        is_older: false,
        default: None,
        span: ident.span,
    })
}

fn resolve_ctor_pattern(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    path: &[bayleaf_syntax::Ident],
    args: &[Pattern],
    exp: &Ty,
    pat_is_ghost: bool,
    span: Span,
) -> TypedPattern {
    let ctor_name = path.last().map_or("", |i| i.name.as_str());
    if let Some((dt_id, cidx, dt_targs)) = resolve_pattern_ctor(ctx, scope, path, ctor_name, exp) {
        let dt = ctx.datatype(dt_id).cloned();
        let mut r_args = Vec::with_capacity(args.len());
        if let Some(d) = dt {
            let map: Vec<(u32, Ty)> = d
                .type_params
                .iter()
                .map(|tp| tp.id)
                .zip(dt_targs.iter().cloned())
                .collect();
            let ctor_params = &d.ctors[cidx].params;
            for (idx, sub) in args.iter().enumerate() {
                let base_sub_ty = ctor_params.get(idx).map_or_else(
                    || ctx.unifier.fresh_proxy(),
                    |p| p.ty.substitute_params(&map),
                );
                let is_sub_ghost = pat_is_ghost || ctor_params.get(idx).is_some_and(|p| p.is_ghost);
                let sub_ty = if is_sub_ghost && !matches!(base_sub_ty, Ty::Ghost(_)) {
                    Ty::Ghost(Box::new(base_sub_ty))
                } else {
                    base_sub_ty
                };
                r_args.push(resolve_pattern(ctx, scope, sub, &sub_ty));
            }
        }
        return TypedPattern::Ctor {
            datatype: dt_id,
            ctor_idx: cidx,
            type_args: dt_targs,
            args: r_args,
            ty: exp.clone(),
            span,
        };
    }
    ctx.error(
        span,
        format!("unresolved constructor pattern '{ctor_name}'"),
    );
    TypedPattern::Wildcard(exp.clone(), span)
}

fn resolve_pattern_ctor(
    ctx: &ResolverCtx,
    scope: &LocalScope,
    path: &[bayleaf_syntax::Ident],
    ctor_name: &str,
    expected: &Ty,
) -> Option<(DefId, usize, Vec<Ty>)> {
    let base_exp = expected.unwrap_subset_base();
    if let Ty::Datatype { id, args, .. } = base_exp
        && (ctx.module_reveals_datatype(scope.mod_idx, *id)
            || path
                .first()
                .is_some_and(|p| ctx.included_files.contains(&p.span.file)))
        && let Some(dt) = ctx.datatype(*id)
        && let Some(cidx) = dt.ctors.iter().position(|c| c.name == ctor_name)
    {
        return Some((*id, cidx, args.clone()));
    }
    if path.len() >= 2 {
        let type_path: Vec<String> = path[..path.len() - 1]
            .iter()
            .map(|i| i.name.clone())
            .collect();
        if let Some(tdef) = ctx.lookup_type_def(scope.mod_idx, &type_path)
            && let Some(dt_id) = typedef_datatype_id(ctx, &tdef)
            && (ctx.module_reveals_datatype(scope.mod_idx, dt_id)
                || path
                    .first()
                    .is_some_and(|p| ctx.included_files.contains(&p.span.file)))
            && let Some(dt) = ctx.datatype(dt_id)
            && let Some(cidx) = dt.ctors.iter().position(|c| c.name == ctor_name)
            && (matches!(base_exp, Ty::Datatype { id, .. } if *id == dt_id)
                || matches!(base_exp, Ty::Proxy(_) | Ty::Error))
        {
            return Some((dt_id, cidx, Vec::new()));
        }
    }
    if matches!(base_exp, Ty::Proxy(_) | Ty::Error) {
        match ctx.lookup_value_in_mod(scope.mod_idx, ctor_name) {
            Some(ValueDef::DatatypeCtor {
                datatype, ctor_idx, ..
            }) => return Some((datatype, ctor_idx, Vec::new())),
            Some(ValueDef::Overloaded(candidates)) => {
                for v in candidates {
                    if let ValueDef::DatatypeCtor {
                        datatype, ctor_idx, ..
                    } = v
                    {
                        return Some((datatype, ctor_idx, Vec::new()));
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn ty_mentions_tp(ty: &Ty, tp_id: u32) -> bool {
    match ty {
        Ty::TypeParam { id, .. } => *id == tp_id,
        Ty::Seq(t)
        | Ty::Set(t)
        | Ty::ISet(t)
        | Ty::MultiSet(t)
        | Ty::Ghost(t)
        | Ty::Newtype { base: t, .. }
        | Ty::Array { elem: t, .. } => ty_mentions_tp(t, tp_id),
        Ty::Map(k, v) | Ty::IMap(k, v) => ty_mentions_tp(k, tp_id) || ty_mentions_tp(v, tp_id),
        Ty::Tuple(es) => es.iter().any(|e| ty_mentions_tp(e, tp_id)),
        Ty::Datatype { args, .. }
        | Ty::Class { args, .. }
        | Ty::Trait { args, .. }
        | Ty::Opaque { args, .. } => args.iter().any(|a| ty_mentions_tp(a, tp_id)),
        Ty::Subset { base, args, .. } => {
            ty_mentions_tp(base, tp_id) || args.iter().any(|a| ty_mentions_tp(a, tp_id))
        }
        Ty::Arrow { params, ret, .. } => {
            params.iter().any(|p| ty_mentions_tp(p, tp_id)) || ty_mentions_tp(ret, tp_id)
        }
        _ => false,
    }
}

fn needs_expected_context(expr: &Expr) -> bool {
    match expr {
        Expr::IntLit(_, _)
        | Expr::RealLit(_, _)
        | Expr::BoolLit(_, _)
        | Expr::CharLit(..)
        | Expr::Null(_)
        | Expr::SeqDisplay(_, _)
        | Expr::SetDisplay { .. }
        | Expr::MultisetDisplay { .. }
        | Expr::MapDisplay { .. }
        | Expr::SetComprehension { .. }
        | Expr::Lambda { .. }
        | Expr::Call { .. }
        | Expr::Member { .. } => true,
        Expr::Unary { expr, .. } | Expr::Paren(expr, _) | Expr::Ghost(expr, _) => {
            needs_expected_context(expr)
        }
        _ => false,
    }
}

fn collection_elem_ty(ctx: &mut ResolverCtx, col_ty: &Ty) -> Ty {
    let resolved = ctx.unifier.resolve(col_ty);
    match resolved.unwrap_newtype_and_subset_base() {
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) => (**t).clone(),
        Ty::Map(k, _) | Ty::IMap(k, _) => (**k).clone(),
        _ => ctx.unifier.fresh_proxy(),
    }
}

#[must_use]
pub fn try_extract_module_path(expr: &Expr) -> Option<Vec<String>> {
    match expr {
        Expr::Ident(id) => Some(vec![id.name.clone()]),
        Expr::Member {
            receiver, member, ..
        } => {
            let mut path = try_extract_module_path(receiver)?;
            path.push(member.name.clone());
            Some(path)
        }
        _ => None,
    }
}
