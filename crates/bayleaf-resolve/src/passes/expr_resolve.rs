use std::collections::HashSet;
use std::fmt::Write as _;

use bayleaf_core::{Diagnostic, Span};
use bayleaf_syntax::{
    ArrowKind, BinOp, CompKind, CtorName, Expr, FrameExpr, FunctionKind, Ident, Pattern, QuantKind,
    Stmt, TypeExpr, TypeVariance, UnOp,
};

use crate::model::datatypes::without_constraints;
use crate::model::hir::{
    ClassHir, MapMemberKind, ResolvedProgram, TypeParamHir, TypedExpr, TypedExprKind,
    TypedMatchCaseExpr, TypedPattern, VarDeclHir,
};
use crate::model::scope::{
    CastTypes, DeferredMemberCheck, LocalBinding, LocalScope, OperandCheck, OrderingPhase,
    PatternPlace, ResolverCtx, TypeDef, ValueDef,
};
use crate::model::types::{DefId, LocalId, Ty, arrow_generality};
use crate::passes::decl_resolve::{check_receiver_type_args, resolve_local_type_expr};
use crate::passes::local_types::{
    check_inferred_operand, declare_open_var, deep_base_type, fixed_type_arg, flexible_number,
    function_type, has_kept_type, inferred_type, is_display_with_type, is_reference,
    join_display_elements, join_references, join_values, keep_nulls, keep_pattern_types,
    needs_downcast, resolve_call_args, supplies_lower_bound, variance_of,
};
use crate::passes::mismatch::{
    Callee, Target, literal_kind, report, report_value, resolve_value, retarget,
};
use crate::passes::operands;
use crate::passes::stmt_resolve::ty_has_proxy;
use crate::passes::subtraction::may_be_map;

pub(crate) fn apply_mod_opaque_substs(ctx: &ResolverCtx, mod_idx: usize, ty: &Ty) -> Ty {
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

/// Resolves a type that did not unify with another one. A number of an unknown type is an `int` or
/// a `real` then.
#[must_use]
pub fn resolve_failed_ty(unifier: &crate::model::unify::TypeUnifier, ty: &Ty) -> Ty {
    fn default_numbers(unifier: &crate::model::unify::TypeUnifier, ty: &Ty) -> Ty {
        match ty {
            Ty::Proxy(id) => unifier.default_number(*id).unwrap_or_else(|| ty.clone()),
            _ => ty.map_children(&mut |child| default_numbers(unifier, child)),
        }
    }
    default_numbers(unifier, &unifier.resolve(ty))
}

pub fn resolve_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    expr: &Expr,
    expected: Option<&Ty>,
) -> TypedExpr {
    resolve_assigned_expr(ctx, scope, expr, expected, None)
}

/// Resolves an expression. With `assign_span`, the value goes to a variable, and a type error is one
/// of the assignment at that location.
pub(crate) fn resolve_assigned_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    expr: &Expr,
    expected: Option<&Ty>,
    assign_span: Option<Span>,
) -> TypedExpr {
    resolve_constrained_expr(
        ctx,
        scope,
        expr,
        expected,
        ConstraintSite::Value(assign_span),
    )
}

#[derive(Clone, Copy)]
enum ConstraintSite {
    Value(Option<Span>),
    /// The context supplies a candidate type for the result of an operator,
    /// not a separate assignment target for each of its arguments.
    Operand,
}

fn resolve_constrained_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    expr: &Expr,
    expected: Option<&Ty>,
    site: ConstraintSite,
) -> TypedExpr {
    let mut resolved = resolve_expr_inner(ctx, scope, expr, expected);
    keep_nulls(ctx, &mut resolved);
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
        let is_unified = ctx.unifier.unify(&resolved.ty, exp_subst);
        // A value of a class gives the type arguments of a parent trait.
        infer_omitted_type_args(ctx, &resolved.ty, exp_subst, false);
        if !is_unified {
            let got = resolve_failed_ty(&ctx.unifier, &resolved.ty);
            let want = resolve_failed_ty(&ctx.unifier, exp_subst);
            if !matches!(got, Ty::Error | Ty::Proxy(_))
                && !matches!(want, Ty::Error | Ty::Proxy(_))
                && !is_assignable_subtype_opts(ctx.type_system_refresh, &ctx.program, &got, &want)
            {
                match site {
                    ConstraintSite::Value(Some(span)) => ctx.error(
                        span,
                        format!("RHS (of type {got}) not assignable to LHS (of type {want})"),
                    ),
                    ConstraintSite::Value(None) => report_value(ctx, &resolved, &got, &want),
                    ConstraintSite::Operand => {
                        // In refreshed inference a literal has a pre-type variable.
                        // A contextual binding wins even if the literal cannot
                        // inhabit it. Keep both the binding and the failed check.
                        // Declarations instead keep their own type, checked at
                        // the operator and its result's use.
                        if ctx.type_system_refresh
                            && let Some(kind) = literal_kind(&resolved)
                        {
                            operands::confirm_literal(ctx, kind, &want, resolved.span);
                            resolved.ty = want.clone();
                        }
                    }
                }
                if matches!(site, ConstraintSite::Value(_))
                    && ctx.unifier.resolve(exp_subst) != want
                {
                    // The caller compares the types again.
                    resolved.ty = Ty::Error;
                }
            }
        }
    }
    let ty = ctx.unifier.resolve(&resolved.ty);
    if ty != resolved.ty {
        ctx.provisional_types
            .push((resolved.span, ty.clone(), resolved.ty));
    }
    TypedExpr {
        kind: resolved.kind,
        ty,
        span: resolved.span,
    }
}

pub(crate) fn is_assignable_subtype_opts(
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

fn is_assignable_compound(program: &ResolvedProgram, got: &Ty, want: &Ty) -> Option<bool> {
    let res = match (got, want) {
        (Ty::Tuple(a), Ty::Tuple(b)) if a.len() == b.len() => a
            .iter()
            .zip(b.iter())
            .all(|(x, y)| is_assignable_subtype(program, x, y)),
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
        ) if id1 == id2 && a1.len() == a2.len() => {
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
            if id1 != id2 {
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
        ) if id1 == id2 => {
            let tps = program
                .traits
                .iter()
                .find(|t| t.id == *id1)
                .map_or(&[][..], |t| t.type_params.as_slice());
            type_args_compatible(program, tps, a1, a2)
        }
        (Ty::Newtype { id: id1, .. }, Ty::Newtype { id: id2, .. }) if id1 == id2 => true,
        (
            Ty::Array {
                dims: d1, elem: e1, ..
            },
            Ty::Array {
                dims: d2, elem: e2, ..
            },
        ) => d1 == d2 && deep_base_type(e1) == deep_base_type(e2),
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
        (Ty::Trait { id, .. }, Ty::Object { .. }) => !program.value_traits.contains(id),
        (_, Ty::Object { .. }) => matches!(
            got,
            Ty::Class { .. } | Ty::Trait { .. } | Ty::Array { .. } | Ty::Object { .. }
        ),
        _ => false,
    }
}

/// Whether the type is a trait whose values are not all references.
pub(crate) fn is_value_trait(program: &ResolvedProgram, ty: &Ty) -> bool {
    matches!(ty.unwrap_subset_base(), Ty::Trait { id, .. } if program.value_traits.contains(id))
}

fn type_param_mapping(tps: &[TypeParamHir], args: &[Ty]) -> Vec<(u32, Ty)> {
    tps.iter()
        .map(|tp| tp.id)
        .zip(args.iter().cloned())
        .collect()
}

/// The trait `ty` and all its parents with their type arguments. A trait can occur more than once.
#[must_use]
pub fn all_implemented_traits(program: &ResolvedProgram, ty: &Ty) -> Vec<Ty> {
    let mut found: Vec<Ty> = Vec::new();
    // The types to visit, with their children. A trait that is its own parent is not visited again.
    let mut work = std::collections::VecDeque::from([(ty.clone(), Vec::<DefId>::new())]);
    while let Some((current, mut path)) = work.pop_front() {
        let Ty::Trait { id, args, .. } = current.unwrap_subset_base() else {
            continue;
        };
        if path.contains(id) || found.contains(&current) {
            continue;
        }
        if let Some(decl) = program.find_trait(*id) {
            let mut parents = std::collections::VecDeque::new();
            push_substituted_extends(&decl.type_params, args, &decl.extends, &mut parents);
            path.push(*id);
            work.extend(parents.into_iter().map(|parent| (parent, path.clone())));
        }
        found.push(current);
    }
    found
}

fn push_substituted_extends(
    tps: &[TypeParamHir],
    args: &[Ty],
    extends: &[Ty],
    work: &mut std::collections::VecDeque<Ty>,
) {
    let map = type_param_mapping(tps, args);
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
            if let Some(cl) = program.find_class(*id) {
                push_substituted_extends(&cl.type_params, args, &cl.extends, &mut work);
            }
        }
        Ty::Datatype { id, args, .. } => {
            if let Some(d) = program.find_datatype(*id) {
                push_substituted_extends(&d.type_params, args, &d.extends, &mut work);
            }
        }
        Ty::Newtype { id, .. } => {
            if let Some(n) = program.find_newtype(*id) {
                work.extend(n.extends.iter().cloned());
            }
        }
        Ty::Opaque { id, args, .. } => {
            if let Some(o) = program.find_opaque(*id) {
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
            if let Some(tr) = program.find_trait(*id) {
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
    let mut minimal = common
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
        .cloned();
    match (minimal.next(), minimal.next()) {
        (Some((tid, name, args)), None) => CommonTraitJoin::Unique(tid, name, args, n1),
        (Some(_), Some(_)) => CommonTraitJoin::Ambiguous,
        (None, _) => CommonTraitJoin::None,
    }
}

const fn is_nullable_ref(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::Class { nullable: true, .. }
            | Ty::Trait { nullable: true, .. }
            | Ty::Array { nullable: true, .. }
            | Ty::Object { nullable: true }
    )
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
            return Some(Ty::Trait {
                id: tid,
                name,
                args,
                nullable: n1 || is_nullable_ref(b),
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
    if is_ref(a) && is_ref(b) && ![a, b].into_iter().any(|ty| is_value_trait(program, ty)) {
        return Some(Ty::Object {
            nullable: is_nullable_ref(a) || is_nullable_ref(b),
        });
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
        (Ty::Map(k1, v1), Ty::Map(k2, v2)) => Some(Ty::Map(
            Box::new(common_supertype(program, k1, k2)?),
            Box::new(common_supertype(program, v1, v2)?),
        )),
        _ => None,
    }
}

/// The nearest type that has all values of two subset types.
fn nearest_common_base(a: &Ty, b: &Ty) -> Option<Ty> {
    fn bases(ty: &Ty) -> Vec<&Ty> {
        let mut found = vec![ty];
        let mut current = ty;
        while let Ty::Subset { base, .. } = current {
            current = base;
            found.push(current);
        }
        if matches!(current, Ty::Nat) {
            found.push(&Ty::Int);
        }
        found
    }
    let others = bases(b);
    (bases(a).into_iter())
        .find(|ty| others.contains(ty))
        .cloned()
}

/// The type without its constraint, when it has no type arguments.
fn scalar_base(ty: &Ty) -> Option<&Ty> {
    match ty.unwrap_subset_base() {
        Ty::Nat | Ty::Int => Some(&Ty::Int),
        base @ (Ty::Bool
        | Ty::Real
        | Ty::Fp32
        | Ty::Fp64
        | Ty::Char
        | Ty::BitVec(_)
        | Ty::Newtype { .. }) => Some(base),
        _ => None,
    }
}

/// The type of a local variable that has type `first` and gets a value of type `later`, or `None` if
/// no type has both values.
#[must_use]
#[allow(clippy::too_many_lines)]
pub fn join_types(program: &ResolvedProgram, refresh: bool, first: &Ty, later: &Ty) -> Option<Ty> {
    let join = |a: &Ty, b: &Ty| join_types(program, refresh, a, b).map(Box::new);
    let join_all = |a: &[Ty], b: &[Ty]| -> Option<Vec<Ty>> {
        (a.iter().zip(b))
            .map(|(a, b)| join_types(program, refresh, a, b))
            .collect()
    };
    let accepted_by_both = |(a, b): (&Ty, &Ty)| {
        if a == b || is_assignable_subtype(program, a, b) {
            Some(a.clone())
        } else {
            is_assignable_subtype(program, b, a).then(|| b.clone())
        }
    };
    if first == later {
        return Some(first.clone());
    }
    if let (Some(a), Some(b)) = (scalar_base(first), scalar_base(later))
        && a == b
    {
        return nearest_common_base(first, later).or_else(|| Some(a.clone()));
    }
    match (first.unwrap_subset_base(), later.unwrap_subset_base()) {
        (Ty::Proxy(_) | Ty::Error, _) => Some(later.clone()),
        (_, Ty::Proxy(_) | Ty::Error) => Some(first.clone()),
        (Ty::Seq(a), Ty::Seq(b)) => join(a, b).map(Ty::Seq),
        (Ty::Set(a), Ty::Set(b)) => join(a, b).map(Ty::Set),
        (Ty::ISet(a), Ty::ISet(b)) => join(a, b).map(Ty::ISet),
        (Ty::MultiSet(a), Ty::MultiSet(b)) => join(a, b).map(Ty::MultiSet),
        (Ty::Map(k1, v1), Ty::Map(k2, v2)) => Some(Ty::Map(join(k1, k2)?, join(v1, v2)?)),
        (Ty::IMap(k1, v1), Ty::IMap(k2, v2)) => Some(Ty::IMap(join(k1, k2)?, join(v1, v2)?)),
        // The old type system keeps the first type, and the verifier checks the later values.
        (Ty::Tuple(a), Ty::Tuple(b))
            if !refresh
                && a.len() == b.len()
                && a.iter().zip(b).all(|pair| accepted_by_both(pair).is_some())
                && !mentions_proxy(first) =>
        {
            Some(first.clone())
        }
        (Ty::Tuple(a), Ty::Tuple(b)) if a.len() == b.len() => join_all(a, b).map(Ty::Tuple),
        (
            Ty::Datatype { id, name, args },
            Ty::Datatype {
                id: later_id,
                args: later_args,
                ..
            },
        ) if id == later_id && args.len() == later_args.len() => Some(Ty::Datatype {
            id: *id,
            name: name.clone(),
            args: (args.iter().zip(later_args).enumerate())
                .map(|(index, (a, b))| match variance_of(program, *id, index) {
                    TypeVariance::Covariant => join_types(program, refresh, a, b),
                    TypeVariance::Contravariant => accepted_by_both((a, b)),
                    // The verifier compares the constraints.
                    TypeVariance::Invariant | TypeVariance::Nonvariant => {
                        (!are_unrelated(&without_constraints(a), &without_constraints(b)))
                            .then(|| a.clone())
                    }
                })
                .collect::<Option<_>>()?,
        }),
        (
            Ty::Arrow { kind, params, ret },
            Ty::Arrow {
                kind: later_kind,
                params: later_params,
                ret: later_ret,
            },
        ) if params.len() == later_params.len() => {
            if !refresh
                && !mentions_proxy(first)
                && (params.iter().chain([&**ret]))
                    .zip(later_params.iter().chain([&**later_ret]))
                    .all(|pair| accepted_by_both(pair).is_some())
            {
                return Some(first.clone());
            }
            Some(Ty::Arrow {
                kind: more_general_arrow(*kind, *later_kind),
                params: (params.iter().zip(later_params))
                    .map(accepted_by_both)
                    .collect::<Option<_>>()?,
                ret: join(ret, later_ret)?,
            })
        }
        // These types are not variant, so other arguments give an unrelated type.
        (
            Ty::Class { id, args, .. },
            Ty::Class {
                id: later_id,
                args: later_args,
                ..
            },
        ) if id == later_id
            && args
                .iter()
                .zip(later_args)
                .any(|(a, b)| are_unrelated(a, b)) =>
        {
            None
        }
        (
            Ty::Array { dims, elem, .. },
            Ty::Array {
                dims: later_dims,
                elem: later_elem,
                ..
            },
        ) if dims == later_dims && are_unrelated(elem, later_elem) => None,
        _ if (is_nullable_ref(first) || !is_nullable_ref(later))
            && is_assignable_subtype(program, later, first) =>
        {
            Some(first.clone())
        }
        (a, b) if is_reference(a) && is_reference(b) => join_references(program, refresh, a, b),
        _ => common_supertype(program, first, later),
    }
}

fn are_unrelated(a: &Ty, b: &Ty) -> bool {
    a != b && !mentions_proxy(a) && !mentions_proxy(b)
}

fn mentions_proxy(ty: &Ty) -> bool {
    let mut proxies = HashSet::new();
    ty.collect_proxy_ids(&mut proxies);
    !proxies.is_empty()
}

pub(crate) const fn more_general_arrow(a: ArrowKind, b: ArrowKind) -> ArrowKind {
    match (a, b) {
        (ArrowKind::Total, _) | (_, ArrowKind::Total) => ArrowKind::Total,
        (ArrowKind::Partial, _) | (_, ArrowKind::Partial) => ArrowKind::Partial,
        (ArrowKind::Pure, ArrowKind::Pure) => ArrowKind::Pure,
    }
}

fn coerce_int_lit_ty(expected: Option<&Ty>, unifier: &mut crate::model::unify::TypeUnifier) -> Ty {
    match expected.map(|t| unifier.resolve(t)) {
        Some(Ty::Proxy(_)) | None => unifier.fresh_int_proxy(),
        Some(Ty::BitVec(w)) => Ty::BitVec(w),
        Some(Ty::Ordinal) => Ty::Ordinal,
        Some(Ty::Nat) => Ty::Nat,
        Some(ref wrapper @ (Ty::Newtype { ref base, .. } | Ty::Subset { ref base, .. }))
            if matches!(
                base.unwrap_newtype_and_subset_base(),
                Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Ordinal | Ty::Proxy(_)
            ) =>
        {
            wrapper.clone()
        }
        _ => Ty::Int,
    }
}

/// Type of a `bool`/`char`/`real` literal: keeps an expected newtype or subset over `lit`.
fn coerce_lit_ty(expected: Option<&Ty>, unifier: &crate::model::unify::TypeUnifier, lit: Ty) -> Ty {
    match expected.map(|t| unifier.resolve(t)) {
        Some(ref wrapper @ (Ty::Newtype { ref base, .. } | Ty::Subset { ref base, .. }))
            if *base.unwrap_newtype_and_subset_base() == lit =>
        {
            wrapper.clone()
        }
        _ => lit,
    }
}

/// The expected type itself, when it is a newtype whose base satisfies `is_base`.
fn newtype_over(expected: Option<&Ty>, is_base: impl Fn(&Ty) -> bool) -> Option<Ty> {
    match expected {
        Some(nt @ Ty::Newtype { base, .. }) if is_base(base.unwrap_newtype_and_subset_base()) => {
            Some(nt.clone())
        }
        _ => None,
    }
}

fn is_numeric_lit_expr(expr: &Expr) -> bool {
    match expr {
        Expr::IntLit(_, _) | Expr::RealLit(_, _) => true,
        Expr::Approximate(inner, _) => is_numeric_lit_expr(inner),
        Expr::Unary {
            op: UnOp::Neg,
            expr,
            ..
        } => is_numeric_lit_expr(expr),
        _ => false,
    }
}

/// Whether the type certainly has no `null`.
fn is_value_type(ty: &Ty) -> bool {
    matches!(
        ty.unwrap_newtype_and_subset_base(),
        Ty::Bool
            | Ty::Int
            | Ty::Nat
            | Ty::Real
            | Ty::Char
            | Ty::BitVec(_)
            | Ty::Ordinal
            | Ty::Seq(_)
            | Ty::Set(_)
            | Ty::ISet(_)
            | Ty::MultiSet(_)
            | Ty::Map(..)
            | Ty::IMap(..)
            | Ty::Tuple(_)
            | Ty::Datatype { .. }
    )
}

fn err_expr(span: Span) -> TypedExpr {
    TypedExpr {
        kind: TypedExprKind::Error,
        ty: Ty::Error,
        span,
    }
}

const fn plain_var(id: LocalId, name: String, ty: Ty, is_ghost: bool, span: Span) -> VarDeclHir {
    VarDeclHir {
        id,
        name,
        ty,
        is_ghost,
        is_assumption: false,
        is_new: false,
        is_older: false,
        default: None,
        span,
    }
}

fn resolve_type_args(ctx: &mut ResolverCtx, scope: &LocalScope, type_args: &[TypeExpr]) -> Vec<Ty> {
    type_args
        .iter()
        .map(|t| resolve_local_type_expr(ctx, scope.mod_idx, &scope.type_params, t))
        .collect()
}

/// The last name of a callee, such as `F` in `M.F`.
pub(crate) fn callee_name(callee: &Expr) -> Option<&Ident> {
    match callee {
        Expr::Ident(name)
        | Expr::Member { member: name, .. }
        | Expr::TypeAppliedIdent { ident: name, .. } => Some(name),
        _ => None,
    }
}

/// The error for a wrong number of type arguments of a function or method.
pub(crate) fn wrong_type_arg_count(
    kind: &str,
    name: &str,
    wanted: usize,
    given: usize,
) -> Option<String> {
    let s = if wanted == 1 { "" } else { "s" };
    (given != 0 && given != wanted)
        .then(|| format!("{kind} '{name}' expects {wanted} type argument{s} (got {given})"))
}

/// Reports type arguments that the member `value` does not have. The error comes before the errors
/// after the first `start` errors, which are about the arguments. `unqualified` are the arguments of
/// a name without a type or module before it.
fn check_member_type_args(
    ctx: &mut ResolverCtx,
    value: &TypedExpr,
    given: usize,
    unqualified: Option<&[Ty]>,
    span: Span,
    start: usize,
) {
    if given == 0 {
        return;
    }
    let message = match &value.kind {
        TypedExprKind::FunctionCall { func: id, .. } => ctx
            .function(*id)
            .and_then(|f| wrong_type_arg_count("function", &f.name, f.type_params.len(), given)),
        TypedExprKind::DatatypeCtor {
            datatype, ctor_idx, ..
        } => ctx.datatype(*datatype).and_then(|datatype| {
            let ctor = &datatype.ctors.get(*ctor_idx)?.name;
            let mut message =
                format!("datatype constructor does not take any type parameters ('{ctor}')");
            if let Some(given) = unqualified
                && ctx.type_system_refresh
                && !datatype.type_params.is_empty()
            {
                let given: Vec<String> = given.iter().map(ToString::to_string).collect();
                let given = given.join(", ");
                let name = &datatype.name;
                let _ = write!(
                    message,
                    "; did you perhaps mean to write '{name}<{given}>.{ctor}'?"
                );
            }
            Some(message)
        }),
        TypedExprKind::DatatypeDestructor {
            field_name: name, ..
        }
        | TypedExprKind::FieldRead { field: name, .. }
        | TypedExprKind::ConstRef(_, name, ..) => Some(format!(
            "a field ({name}) does not take any type arguments (got {given})"
        )),
        _ => None,
    };
    if let Some(message) = message {
        let error = Diagnostic::error(span, message);
        ctx.diagnostics.insert(start, error);
    }
}

/// Resolves each argument against the parameter type at the same position, if any.
fn resolve_args_against(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    callee: &Callee,
    args: &[Expr],
    params: &[Ty],
) -> Vec<TypedExpr> {
    let formals: Vec<Option<Ty>> = params.iter().cloned().map(Some).collect();
    resolve_call_args(ctx, scope, callee, &formals, args)
}

/// Unifies `ty` with `target` when `ty` is already known to be a non-integer type.
fn unify_if_not_int(ctx: &mut ResolverCtx, ty: &Ty, target: &Ty) {
    let cur = ctx.unifier.resolve(ty);
    if !cur.is_int_family() && !matches!(cur, Ty::Proxy(_) | Ty::Error | Ty::TypeParam { .. }) {
        let _ = ctx.unifier.unify(ty, target);
    }
}

#[allow(clippy::too_many_lines)]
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
        | Expr::Approximate(..)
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
            let targs = resolve_type_args(ctx, scope, type_args);
            let start = ctx.diagnostics.len();
            let value = resolve_ident_expr(ctx, scope, &ident.name, &targs, *span, expected);
            let given = type_args.len();
            ctx.member_tokens.insert(value.span, ident.span);
            check_member_type_args(ctx, &value, given, Some(&targs), ident.span, start);
            value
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
            at_label,
            callee,
            type_args,
            args,
            open,
            span,
        } => {
            let start = ctx.diagnostics.len();
            ctx.call_tokens.insert(*span, *open);
            let call = resolve_call_expr(ctx, scope, callee, type_args, args, *span, expected);
            if let Some(name) = callee_name(callee) {
                if matches!(call.kind, TypedExprKind::DatatypeCtor { .. }) {
                    ctx.member_tokens.insert(*span, name.span);
                    ctx.program.constructor_tokens.insert(call.span, name.span);
                }
                let is_unqualified = !type_args.is_empty() && matches!(&**callee, Expr::Ident(_));
                let written = is_unqualified.then(|| resolve_type_args(ctx, scope, type_args));
                let written = written.as_deref();
                check_member_type_args(ctx, &call, type_args.len(), written, name.span, start);
            }
            match at_label {
                Some(label) => call_at_label(ctx, call, label),
                None => call,
            }
        }
        Expr::Apply {
            callee,
            args,
            open,
            span,
        } => {
            if let Expr::Paren(_, at) = callee.as_ref() {
                ctx.call_tokens
                    .insert(*span, Span::new(at.file, at.start, at.start + 1));
            } else if callee_name(callee).is_some() {
                ctx.call_tokens.insert(*span, *open);
            }
            let value = resolve_apply_expr(ctx, scope, callee, args, *span, expected);
            if let (TypedExprKind::DatatypeCtor { .. }, Some(name)) =
                (&value.kind, callee_name(callee))
            {
                ctx.member_tokens.insert(*span, name.span);
                ctx.program.constructor_tokens.insert(value.span, name.span);
            }
            value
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

/// Sets the previous state of a call of a two-state function.
fn call_at_label(ctx: &mut ResolverCtx, mut call: TypedExpr, label: &Ident) -> TypedExpr {
    match &mut call.kind {
        TypedExprKind::FunctionCall { at_label, func, .. }
            if ctx.function(*func).is_some_and(|f| {
                matches!(
                    f.kind,
                    bayleaf_syntax::FunctionKind::TwostateFunction
                        | bayleaf_syntax::FunctionKind::TwostatePredicate
                )
            }) =>
        {
            *at_label = Some(label.name.as_str().into());
        }
        _ => ctx.error(
            label.span,
            "an @-label can only be applied to a two-state function",
        ),
    }
    call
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
        } => {
            let name = &member.name;
            let start = ctx.diagnostics.len();
            if !type_args.is_empty() {
                ctx.member_tokens.insert(*span, member.span);
            }
            let value = resolve_member_expr(ctx, scope, receiver, name, type_args, *span, expected);
            check_member_type_args(ctx, &value, type_args.len(), None, member.span, start);
            value
        }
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
        } => resolve_index_expr(ctx, scope, receiver, indices, expected, *span),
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
        Expr::As {
            expr, ty, op_span, ..
        } => {
            let target = resolve_local_type_expr(ctx, scope.mod_idx, &scope.type_params, ty);
            let approx_expected = (matches!(expr.as_ref(), Expr::Approximate(..))
                && matches!(target.unwrap_newtype_and_subset_base(), Ty::Fp32 | Ty::Fp64))
            .then_some(&target);
            let r = resolve_expr(ctx, scope, expr, approx_expected);
            check_inferred_operand(ctx, scope, &r, &target, *op_span, false);
            infer_cast_types(ctx, &r.ty, &target, false);
            TypedExpr {
                kind: TypedExprKind::Cast {
                    expr: Box::new(r),
                    to: target.clone(),
                },
                ty: target,
                span: *op_span,
            }
        }
        Expr::Is {
            expr, ty, op_span, ..
        } => {
            let target = resolve_local_type_expr(ctx, scope.mod_idx, &scope.type_params, ty);
            let mut r = resolve_expr(ctx, scope, expr, None);
            adapt_lambda_type(&mut r);
            if !ctx.type_system_refresh {
                adapt_literal_type(&mut r, &target);
                if matches!(r.kind, TypedExprKind::Local(id, _) if scope.unannotated_locals.contains(&id))
                    && resolve_failed_ty(&ctx.unifier, &r.ty) == Ty::Real
                    && *target.unwrap_newtype_and_subset_base() == Ty::Real
                {
                    ctx.inferred_real_tests.insert(*op_span);
                }
            }
            check_inferred_operand(ctx, scope, &r, &target, *op_span, true);
            infer_cast_types(ctx, &r.ty, &target, true);
            TypedExpr {
                kind: TypedExprKind::IsType {
                    expr: Box::new(r),
                    target,
                },
                ty: Ty::Bool,
                span: *op_span,
            }
        }
        _ => err_expr(Span::dummy()),
    }
}

/// The type that a lambda expression has without the types around it.
fn adapt_lambda_type(e: &mut TypedExpr) {
    if let TypedExprKind::Lambda {
        reads,
        reads_star: false,
        requires,
        ..
    } = &e.kind
        && reads.is_empty()
        && let Ty::Arrow { kind, .. } = &mut e.ty
    {
        *kind = if requires.is_empty() {
            bayleaf_syntax::ArrowKind::Pure
        } else {
            bayleaf_syntax::ArrowKind::Partial
        };
    }
}

/// Gives the operand `e` of `e is to` the type that the old resolver infers for `null`, a real
/// number and `|s|`.
fn adapt_literal_type(e: &mut TypedExpr, to: &Ty) {
    if matches!(e.kind, TypedExprKind::Cardinality(_)) && e.ty == Ty::Nat {
        e.ty = Ty::Int;
        return;
    }
    let mut target = to.unwrap_subset_base().clone();
    let is_adapted = match (&e.kind, &mut target) {
        (
            TypedExprKind::Null,
            Ty::Class { nullable, .. } | Ty::Trait { nullable, .. } | Ty::Array { nullable, .. },
        ) => {
            *nullable = true;
            true
        }
        (TypedExprKind::RealLit(_), Ty::Newtype { .. }) => {
            *target.unwrap_newtype_and_subset_base() == Ty::Real
        }
        _ => false,
    };
    if is_adapted {
        e.ty = target;
    }
}

/// Infers the types in `e as target` and `e is target`, and again when all bodies are resolved,
/// because the type of `e` can come from a later statement.
fn infer_cast_types(ctx: &mut ResolverCtx, operand: &Ty, target: &Ty, is_test: bool) {
    let cast = CastTypes {
        operand: operand.clone(),
        target: target.clone(),
        is_test,
    };
    infer_types_of_cast(ctx, &cast);
    ctx.casts.push(cast);
}

/// Infers the types of casts that were not known when the cast was resolved.
pub fn infer_remaining_cast_types(ctx: &mut ResolverCtx) {
    for cast in std::mem::take(&mut ctx.casts) {
        infer_types_of_cast(ctx, &cast);
        // The old resolver gives an operand without a type the type of the test.
        if cast.is_test
            && !ctx.type_system_refresh
            && let operand @ Ty::Proxy(_) = ctx.unifier.resolve(&cast.operand)
        {
            let target = match cast.target.unwrap_subset_base() {
                Ty::Nat => &Ty::Int,
                target => target,
            };
            ctx.unifier.unify(&operand, target);
        }
    }
}

fn infer_types_of_cast(ctx: &mut ResolverCtx, cast: &CastTypes) {
    let mut proxies = HashSet::new();
    if cast.is_test && ctx.type_system_refresh {
        // The new resolver wants all type arguments in a test.
        ctx.unifier
            .resolve(&cast.target)
            .collect_proxy_ids(&mut proxies);
        if !proxies.is_empty() {
            return;
        }
    } else {
        infer_omitted_type_args(ctx, &cast.operand, &cast.target, ctx.type_system_refresh);
    }
    let operand = ctx.unifier.resolve(&cast.operand);
    if matches!(operand, Ty::Proxy(_)) {
        // The old resolver gives a number the type of the test, but not one with a constraint.
        let base = cast.target.unwrap_subset_base();
        if cast.is_test
            && !ctx.type_system_refresh
            && matches!(base, Ty::BitVec(_) | Ty::Ordinal | Ty::Newtype { .. })
        {
            ctx.unifier.unify(&operand, base);
        }
        return;
    }
    operand.collect_proxy_ids(&mut proxies);
    // For the new resolver, a number in a collection is an `int`.
    if !ctx.type_system_refresh || !proxies.iter().any(|id| ctx.unifier.is_numeric_proxy(*id)) {
        infer_omitted_type_args(ctx, &cast.target, &operand, true);
    }
}

/// Takes the parts of the type `to` that are not known from the type `from`, where one of the two
/// is a parent of the other. `to` can be a child of `from` only with `from_parent`.
pub(super) fn infer_omitted_type_args(
    ctx: &mut ResolverCtx,
    from: &Ty,
    to: &Ty,
    from_parent: bool,
) {
    let (from, to) = (ctx.unifier.resolve(from), ctx.unifier.resolve(to));
    let to = to.unwrap_subset_base();
    let mut proxies = HashSet::new();
    to.collect_proxy_ids(&mut proxies);
    if proxies.is_empty() {
        return;
    }
    let decl = |ty: &Ty| match ty {
        Ty::Class { id, args, .. }
        | Ty::Trait { id, args, .. }
        | Ty::Datatype { id, args, .. }
        | Ty::Opaque { id, args, .. } => Some((*id, args.clone())),
        _ => None,
    };
    let from = from.unwrap_subset_base();
    if let Ty::TypeParam { id, .. } = from
        && *from != *to
    {
        let bounds = ctx.program.type_param_bounds.get(id).cloned();
        for bound in bounds.iter().flatten() {
            infer_omitted_type_args(ctx, bound, to, from_parent);
        }
    }
    let pairs: Vec<(Ty, Ty)> = if let Some((id, to_args)) = decl(to) {
        if let Some(args) = project_owner_type_args(ctx, from, id) {
            args.into_iter().zip(to_args).collect()
        } else if from_parent
            && let Some((id, from_args)) = decl(from)
            && let Some(args) = project_owner_type_args(ctx, to, id)
        {
            from_args.into_iter().zip(args).collect()
        } else {
            return;
        }
    } else if std::mem::discriminant(from) == std::mem::discriminant(to) {
        let children = |ty: &Ty| {
            let mut children = Vec::new();
            ty.for_each_child(&mut |child| children.push(child.clone()));
            children
        };
        for (from, to) in children(from).iter().zip(&children(to)) {
            infer_omitted_type_args(ctx, from, to, from_parent);
        }
        return;
    } else if let Ty::Newtype { base, .. } = to {
        // The type arguments of a newtype are in its base.
        infer_omitted_type_args(ctx, from, base, from_parent);
        return;
    } else if let Ty::Newtype { base, .. } = from {
        infer_omitted_type_args(ctx, base, to, from_parent);
        return;
    } else {
        if matches!(to, Ty::Proxy(_)) && !matches!(from, Ty::Proxy(_)) {
            ctx.unifier.unify(from, to);
        }
        return;
    };
    for (from, to) in pairs {
        ctx.unifier.unify(&from, &to);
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
            assign_span,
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
            *assign_span,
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
                exprs.extend(super::stmt_resolve::resolve_modified_frame(ctx, scope, fr));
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
            if matches!(stmt.as_ref(), Stmt::Assign { .. }) {
                ctx.let_or_fail_spans.insert(stmt.span());
            }
            // `:- E; F` in an expression gives its failure to the expression, not to the method.
            let method = scope.current_method_id;
            if matches!(**stmt, bayleaf_syntax::Stmt::Assign { .. }) {
                scope.current_method_id = None;
            }
            let r_stmt = crate::passes::stmt_resolve::resolve_stmt(ctx, scope, stmt);
            scope.current_method_id = method;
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
            open,
            span,
        } => {
            ctx.call_tokens.insert(*span, *open);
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

/// Dafny gives the position of the parentheses for a lambda in a frame.
/// A frame of a `reads`, `modifies` or `unchanged`, or `None` for `*`.
pub fn resolve_frame(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    frame: &FrameExpr,
) -> Option<TypedExpr> {
    let location = match frame {
        FrameExpr::Star(_) | FrameExpr::StarStar(_) => return None,
        FrameExpr::Expr(e) => resolve_frame_expr(ctx, scope, e),
        FrameExpr::Backtick(field) => {
            let Some((ty, _)) = scope.this_binding.clone() else {
                ctx.error(field.span, "'this' is not allowed in a 'static' context");
                return None;
            };
            let this = TypedExpr {
                kind: TypedExprKind::This,
                ty,
                span: field.span,
            };
            resolve_memloc_on_resolved_rec(ctx, scope, this, Some(field), &[], field.span)
        }
    };
    // With `--referrers`, a constant is a location like a variable.
    let objects = objects_of_frame(ctx, &location.ty);
    if matches!(objects, Ty::Proxy(id) if !ctx.unifier.is_numeric_proxy(id))
        && !implicit_lambda_receiver(scope, &location)
    {
        let _ = ctx.unifier.unify(&objects, &Ty::Object { nullable: true });
    }
    if let TypedExprKind::MemLoc {
        receiver,
        field: Some(field),
        ..
    } = &location.kind
        && !ctx.referrers
    {
        let owner = receiver.as_ref().map_or_else(
            || scope.this_binding.as_ref().map(|(ty, _)| ty.clone()),
            |receiver| Some(objects_of_frame(ctx, &receiver.ty)),
        );
        let member = owner.and_then(|ty| match ty.unwrap_newtype_and_subset_base() {
            Ty::Class { id, .. } | Ty::Trait { id, .. } => find_member(ctx, *id, field),
            _ => None,
        });
        if matches!(member, Some(MemberKind::Constant)) {
            let message = format!("expression is not allowed to refer to constant field {field}");
            ctx.error(location.span, message);
        }
    }
    Some(location)
}

/// The type of the objects in a frame: `receiver`, its elements, or the elements of its value if it
/// is a function without parameters.
fn objects_of_frame(ctx: &ResolverCtx, receiver: &Ty) -> Ty {
    let ty = ctx.unifier.resolve(receiver);
    let elements = |ty: &Ty| match ty.unwrap_newtype_and_subset_base() {
        Ty::Set(elem) | Ty::ISet(elem) | Ty::MultiSet(elem) | Ty::Seq(elem) => {
            Some(ctx.unifier.resolve(elem))
        }
        _ => None,
    };
    let of_function = match ty.unwrap_newtype_and_subset_base() {
        Ty::Arrow { params, ret, .. } if params.is_empty() => elements(&ctx.unifier.resolve(ret)),
        _ => None,
    };
    of_function.or_else(|| elements(&ty)).unwrap_or(ty)
}

fn resolve_frame_expr(ctx: &mut ResolverCtx, scope: &mut LocalScope, e: &Expr) -> TypedExpr {
    let mut resolved = resolve_expr(ctx, scope, e, None);
    // For these two, the position in the text comes from the end of the expression.
    let is_plain = !matches!(
        resolved.kind,
        TypedExprKind::FunctionCall { .. } | TypedExprKind::FieldRead { .. }
    );
    if let Expr::Paren(_, span) = e
        && is_plain
    {
        resolved.span = *span;
    }
    resolved
}

fn resolve_atom_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    expr: &Expr,
    expected: Option<&Ty>,
) -> TypedExpr {
    match expr {
        Expr::BoolLit(b, sp) => TypedExpr {
            kind: TypedExprKind::BoolLit(*b),
            ty: coerce_lit_ty(expected, &ctx.unifier, Ty::Bool),
            span: *sp,
        },
        Expr::IntLit(s, sp) => TypedExpr {
            kind: TypedExprKind::IntLit(s.clone()),
            ty: coerce_int_lit_ty(expected, &mut ctx.unifier),
            span: *sp,
        },
        Expr::RealLit(s, sp) => TypedExpr {
            kind: TypedExprKind::RealLit(s.clone()),
            ty: match expected.map(|ty| ctx.unifier.resolve(ty)) {
                Some(Ty::Proxy(_)) | None => ctx.unifier.fresh_real_proxy(),
                Some(t) if matches!(t.unwrap_newtype_and_subset_base(), Ty::Fp32 | Ty::Fp64) => t,
                _ => coerce_lit_ty(expected, &ctx.unifier, Ty::Real),
            },
            span: *sp,
        },
        Expr::Approximate(inner, sp) => resolve_approximate_expr(ctx, scope, inner, expected, *sp),
        Expr::CharLit(s, raw_unit, sp) => TypedExpr {
            kind: TypedExprKind::CharLit(s.clone(), *raw_unit),
            ty: coerce_lit_ty(expected, &ctx.unifier, Ty::Char),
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
        Expr::Null(sp) => {
            let wanted = expected.map(|ty| ctx.unifier.resolve(ty));
            if let Some(ty) = &wanted {
                let is_invalid_nullable_trait = matches!(
                    ty,
                    Ty::Trait { id, nullable: true, .. }
                        if ctx.program.value_traits.contains(id)
                );
                if is_invalid_nullable_trait || matches!(ty, Ty::Error) {
                    ctx.error(
                        *sp,
                        "type of 'null' is a reference type, but it is used as ()",
                    );
                } else if is_value_type(ty) || is_value_trait(&ctx.program, ty) {
                    let ty = ty.clone();
                    ctx.error(
                        *sp,
                        format!("type of 'null' is a reference type, but it is used as {ty}"),
                    );
                }
            }
            TypedExpr {
                kind: TypedExprKind::Null,
                ty: expected.cloned().unwrap_or(Ty::Object { nullable: true }),
                span: *sp,
            }
        }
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
    if ctx.included_files.contains(&sp.file.source()) {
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
    let ty = Ty::Tuple(resolved.iter().map(|e| e.ty.clone()).collect());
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
                || ctx.visible_module_path(scope.mod_idx, &mod_path).is_some())
        {
            return resolve_member_expr(ctx, scope, receiver, index, &[], span, expected);
        }
    }
    let rec = resolve_expr(ctx, scope, receiver, None);
    let rec_ty = ctx.unifier.resolve(&rec.ty);
    let idx = index.parse::<usize>().unwrap_or(0);
    let tuple_index = |rec: TypedExpr, ty: Ty| TypedExpr {
        kind: TypedExprKind::TupleIndex {
            receiver: Box::new(rec),
            index: idx,
        },
        ty,
        span,
    };
    if let Ty::Tuple(elems) = rec_ty.unwrap_subset_base() {
        let ty = elems.get(idx).map(|t| t.unwrap_ghost().clone());
        if ty.is_none() {
            let message = format!(
                "member '{index}' does not exist in datatype '_tuple#{}'",
                elems.len()
            );
            ctx.error(last_name_span(span, index), message);
        }
        return tuple_index(rec, ty.unwrap_or(Ty::Error));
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
        return tuple_index(rec, res);
    }
    ctx.error(
        span,
        format!("tuple index '.{index}' on non-tuple type '{rec_ty}'"),
    );
    tuple_index(rec, Ty::Error)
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
    let out_ty = newtype_over(resolved_exp.as_ref(), |b| matches!(b, Ty::Seq(_)))
        .unwrap_or_else(|| Ty::Seq(Box::new(final_elem)));
    let mut display = TypedExpr {
        kind: TypedExprKind::SeqDisplay(out),
        ty: out_ty,
        span: sp,
    };
    join_display_elements(ctx, &mut display);
    display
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
    unify_if_not_int(ctx, &r_len.ty, &Ty::Int);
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
        Ty::Arrow { ret, .. } => match &r_init.kind {
            TypedExprKind::Lambda { body, .. } => function_type(ctx, [&**body]).unwrap_or(*ret),
            _ => *ret,
        },
        _ => exp_elem.unwrap_or_else(|| ctx.unifier.fresh_proxy()),
    };
    let out_ty = newtype_over(resolved_exp.as_ref(), |b| matches!(b, Ty::Seq(_)))
        .unwrap_or_else(|| Ty::Seq(Box::new(elem_ty)));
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
    let ty = newtype_over(resolved_exp.as_ref(), |b| {
        matches!(b, Ty::Set(_) | Ty::ISet(_))
    })
    .unwrap_or_else(|| {
        if is_iset {
            Ty::ISet(Box::new(final_elem))
        } else {
            Ty::Set(Box::new(final_elem))
        }
    });
    let mut display = TypedExpr {
        kind: TypedExprKind::SetDisplay {
            is_iset,
            elems: out,
        },
        ty,
        span,
    };
    join_display_elements(ctx, &mut display);
    display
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
    let ty = newtype_over(resolved_exp.as_ref(), |b| matches!(b, Ty::MultiSet(_)))
        .unwrap_or_else(|| Ty::MultiSet(Box::new(final_elem)));
    let mut display = TypedExpr {
        kind: TypedExprKind::MultiSetDisplay(out),
        ty,
        span,
    };
    join_display_elements(ctx, &mut display);
    display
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
    let ty = newtype_over(resolved_exp.as_ref(), |b| {
        matches!(b, Ty::Map(_, _) | Ty::IMap(_, _))
    })
    .unwrap_or_else(|| {
        if is_imap {
            Ty::IMap(Box::new(k_res), Box::new(v_res))
        } else {
            Ty::Map(Box::new(k_res), Box::new(v_res))
        }
    });
    let mut display = TypedExpr {
        kind: TypedExprKind::MapDisplay {
            is_imap,
            entries: out,
        },
        ty,
        span,
    };
    join_display_elements(ctx, &mut display);
    display
}

/// The token of a complete operand. The parser records member, call, index
/// and infix tokens on their expressions. Displays and groups start with
/// their own delimiter, even if the HIR does not retain the parentheses.
fn operand_span(expr: &Expr) -> Span {
    let at = expr.span();
    let len = match expr {
        Expr::Paren(..) | Expr::SeqDisplay(..) | Expr::SetDisplay { is_iset: false, .. } => 1,
        Expr::SetDisplay { is_iset: true, .. } => 4,
        Expr::MultisetDisplay { .. } => 8,
        _ => return at,
    };
    Span::new(at.file, at.start, at.start + len)
}

fn resolve_unary_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    op: UnOp,
    expr: &Expr,
    expected: Option<&Ty>,
    span: Span,
) -> TypedExpr {
    if matches!(op, UnOp::Neg)
        && let Expr::Approximate(inner, _) = expr
    {
        let lit_text = match inner.as_ref() {
            Expr::RealLit(s, _) | Expr::IntLit(s, _) => crate::model::floats::parse_decimal_lit(s)
                .map_or_else(|| s.clone(), |d| d.canonical()),
            _ => "...".to_owned(),
        };
        ctx.error(
            span,
            format!(
                "The approximate literal prefix ~ cannot be used after unary negation. Use ~-{lit_text} instead of -~{lit_text} to negate an approximate literal."
            ),
        );
        return TypedExpr {
            kind: TypedExprKind::ApproxLit {
                text: lit_text,
                is_neg: true,
            },
            ty: if let Some(t) = expected {
                ctx.unifier.resolve(t)
            } else {
                ctx.unifier.fresh_fp_proxy()
            },
            span,
        };
    }
    let r = resolve_constrained_expr(ctx, scope, expr, expected, ConstraintSite::Operand);
    let operand = ctx.unifier.resolve(&r.ty);
    if op == UnOp::Neg && matches!(expr, Expr::RealLit(..)) {
        ctx.program.signed_decimals.insert(span);
    }
    if op == UnOp::Neg && matches!(expr, Expr::IntLit(..)) {
        ctx.program.signed_integers.insert(r.span);
    }
    let at = if ctx.type_system_refresh && op != UnOp::Neg {
        span
    } else {
        operand_span(expr)
    };
    if !ctx.type_system_refresh && !ty_has_proxy(&operand) && !operands::numeric_calculation(&r) {
        operands::check_unary(ctx, op, &operand, at, false);
    } else {
        ctx.deferred_operands.push(OperandCheck::Unary {
            op,
            operand: operand.clone(),
            defaulted_number: !ctx.type_system_refresh && operands::default_number(&r),
            span: at,
        });
    }
    let ty = match (&op, &operand) {
        // The legacy resolver gives negation exactly the operand's type
        // before desugaring to zero minus that operand. A declared subset
        // survives, whereas literals and computed sums can have a wider type.
        (UnOp::Neg, ty)
            if !ctx.type_system_refresh
                && matches!(ty.unwrap_subset_base(), Ty::Int | Ty::Nat | Ty::Real) =>
        {
            inferred_type(ctx, &r)
        }
        (UnOp::Neg, Ty::Nat) => Ty::Int,
        _ => operand,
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
                || independent_order(*op, &prev_ty)
                || (!needs_expected_context(rhs) && !is_numeric_lit_expr(rhs))
            {
                None
            } else {
                Some(&prev_ty)
            };
            resolve_expr(ctx, scope, rhs, exp_rhs)
        };
        let previous = resolved_ops.last().map_or(&r_first, |(_, e)| e);
        check_rel_binary_operands(ctx, *op, previous, &r_rhs, span);
        if matches!(op, BinOp::In | BinOp::NotIn) {
            let before = resolved_ops
                .last()
                .map_or(r_first.span, |(_, e): &(_, TypedExpr)| e.span);
            ctx.deferred_operands.push(OperandCheck::Binary {
                op: *op,
                left: prev_ty.clone(),
                right: r_rhs.ty.clone(),
                is_open: false,
                span: operator_span(before, r_rhs.span, *op),
            });
        }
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

/// Reports an index of a sequence or array that is no number.
pub(crate) fn check_index_type(
    ctx: &mut ResolverCtx,
    collection: &Ty,
    index: &TypedExpr,
    indices: usize,
) {
    let index_ty = resolve_failed_ty(&ctx.unifier, &index.ty);
    let is_index = matches!(
        index_ty.unwrap_newtype_and_subset_base(),
        Ty::Int | Ty::Nat | Ty::BitVec(_) | Ty::Proxy(_) | Ty::Error
    );
    if !is_index && indices == 1 {
        let message = if ctx.type_system_refresh {
            format!("index expression must have an integer or bitvector type (got {index_ty})")
        } else {
            format!("incorrect type for selection into {collection} (got {index_ty})")
        };
        ctx.error(index.span, message);
    }
}

fn resolve_index_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    receiver: &Expr,
    indices: &[Expr],
    expected: Option<&Ty>,
    span: Span,
) -> TypedExpr {
    let rec = resolve_expr(ctx, scope, receiver, None);
    let rec_ty = ctx.unifier.resolve(&rec.ty);
    let mut r_indices = Vec::with_capacity(indices.len());
    let elem_ty = match rec_ty.unwrap_newtype_and_subset_base() {
        Ty::Seq(inner) | Ty::Array { elem: inner, .. } => {
            for idx in indices {
                let r_idx = resolve_expr(ctx, scope, idx, None);
                check_index_type(ctx, &rec_ty, &r_idx, indices.len());
                if !r_idx.ty.is_int_family()
                    && !matches!(r_idx.ty, Ty::Error | Ty::TypeParam { .. })
                {
                    // The index can still get another number type, such as a bitvector.
                    let number = ctx.unifier.fresh_int_proxy();
                    let _ = ctx.unifier.unify(&r_idx.ty, &number);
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
            if matches!(rec_ty.unwrap_subset_base(), Ty::Newtype { .. }) {
                newtype_over(expected, |b| matches!(b, Ty::Int | Ty::Nat)).unwrap_or(Ty::Nat)
            } else {
                Ty::Nat
            }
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
    let mut rec_ty = ctx.unifier.resolve(&rec.ty);
    let (exp_idx, exp_val, int_idx, int_val) = match rec_ty.unwrap_newtype_and_subset_base() {
        Ty::Seq(v) => (None, Some((**v).clone()), true, false),
        Ty::Map(k, v) | Ty::IMap(k, v) => (Some((**k).clone()), Some((**v).clone()), false, false),
        Ty::MultiSet(k) => (Some((**k).clone()), None, false, true),
        _ => (None, None, false, false),
    };
    let r_idx = resolve_expr(ctx, scope, index, exp_idx.as_ref());
    if int_idx {
        unify_if_not_int(ctx, &r_idx.ty, &Ty::Int);
    }
    let is_joined = exp_val.as_ref().is_some_and(is_reference) && !needs_expected_context(value);
    let update = Target::Update(match rec_ty.unwrap_newtype_and_subset_base() {
        Ty::Map(..) => "map",
        Ty::IMap(..) => "imap",
        _ => "sequence",
    });
    let wanted = exp_val.as_ref().filter(|_| !is_joined);
    let r_val = resolve_value(ctx, scope, value, wanted, &update);
    if is_joined && let Some(elem) = &exp_val {
        // Only a variable without a declared type can get a wider type.
        let is_declared = !matches!(rec.kind, TypedExprKind::Local(id, _) if scope.unannotated_locals.contains(&id));
        let got = ctx.unifier.resolve(&r_val.ty);
        if is_declared && ctx.type_system_refresh && needs_downcast(&ctx.program, &got, elem) {
            let start = ctx.diagnostics.len();
            report_value(ctx, &r_val, &got, elem);
            retarget(ctx, scope, start, &r_val, &update);
        } else if let Some(joined) = join_values(ctx, elem, &r_val.ty) {
            if let Ty::Seq(v) | Ty::Map(_, v) | Ty::IMap(_, v) = &mut rec_ty {
                **v = joined;
            }
        } else {
            let start = ctx.diagnostics.len();
            report_value(ctx, &r_val, &got, elem);
            retarget(ctx, scope, start, &r_val, &update);
        }
    }
    if int_val {
        unify_if_not_int(ctx, &r_val.ty, &Ty::Nat);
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
    let resolved_ty = resolve_failed_ty(&ctx.unifier, &rb.ty);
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
        unify_if_not_int(ctx, &rl.ty, &Ty::Int);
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
    let tmp_var = plain_var(tmp_id, tmp_name.clone(), rec_ty.clone(), false, span);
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
                let map = type_param_mapping(&d.type_params, args);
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
            // As in Dafny, the new value does not have the constraint of a subset type.
            ty: rec_base.clone(),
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
    if let Some(sup) = join_values(ctx, then_ty, else_ty) {
        return sup;
    }
    let lt = resolve_failed_ty(&ctx.unifier, then_ty);
    let rt = resolve_failed_ty(&ctx.unifier, else_ty);
    if let Some(exp) = expected.map(|e| ctx.unifier.resolve(e))
        && is_assignable_subtype(&ctx.program, &lt, &exp)
        && is_assignable_subtype(&ctx.program, &rt, &exp)
    {
        return exp;
    }
    if !matches!(lt, Ty::Error | Ty::Proxy(_))
        && !matches!(rt, Ty::Error | Ty::Proxy(_))
        && !ctx.included_files.contains(&span.file.source())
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
            no_auto_triggers: false,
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
        let (mut bs, dom_preds) =
            resolve_bound_vars_with_domains(ctx, scope, "bound-variable", spec.guard_vars);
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
        (!matches!(spec.else_branch, Expr::As { .. })
            && needs_expected_context(spec.else_branch)
            && !is_display_with_type(spec.else_branch))
        .then_some(&r_then.ty)
    });
    let r_else = resolve_expr(ctx, scope, spec.else_branch, else_exp);
    let ty = join_if_branch_tys(ctx, &r_then.ty, &r_else.ty, expected, spec.span);
    let ty = function_type(ctx, [&r_then, &r_else]).unwrap_or(ty);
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
        Some(te) => resolve_local_type_expr(ctx, scope.mod_idx, &scope.type_params, te),
        None if !spec.is_such_that => {
            let base_rhs = |ridx: usize| -> Option<Ty> {
                r_rhs.get(ridx).map(|e| {
                    let rt = ctx.unifier.resolve(&e.ty);
                    if spec.is_bind
                        && let Some(ext_ty) =
                            crate::passes::pretype::lookup_member_type_on_ty(ctx, &rt, "Extract")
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

/// If `vars` destructure `r_rhs[rhs_idx]` as a tuple and that RHS still has an open proxy type,
/// unify it with a tuple of distinct fresh proxies so field lookups resolve to `TupleIndex`.
fn constrain_tuple_destruct_rhs(
    ctx: &mut ResolverCtx,
    spec: &LetExprSpec<'_>,
    r_rhs: &[TypedExpr],
) {
    if spec.is_such_that {
        return;
    }
    let mut arities: Vec<(usize, usize)> = Vec::new();
    for (idx, bv) in spec.vars.iter().enumerate() {
        let (rhs_idx, elem_idx) = if let Some((ri, path)) = &bv.destruct_path {
            match path.first() {
                Some((None, ei)) => (*ri, *ei),
                _ => continue,
            }
        } else if spec.vars.len() > 1 && r_rhs.len() == 1 {
            (0, idx)
        } else {
            continue;
        };
        if let Some((_, max_len)) = arities.iter_mut().find(|(ri, _)| *ri == rhs_idx) {
            *max_len = (*max_len).max(elem_idx + 1);
        } else {
            arities.push((rhs_idx, elem_idx + 1));
        }
    }
    for (rhs_idx, len) in arities {
        if len < 2 {
            continue;
        }
        if let Some(rhs) = r_rhs.get(rhs_idx) {
            let rhs_ty = ctx.unifier.resolve(&rhs.ty);
            if matches!(rhs_ty, Ty::Proxy(_)) {
                let elems: Vec<Ty> = (0..len).map(|_| ctx.unifier.fresh_proxy()).collect();
                let _ = ctx.unifier.unify(&rhs.ty, &Ty::Tuple(elems));
            }
        }
    }
}

/// Allocates the variables a `var` expression binds and adds them to the current frame.
fn declare_let_vars(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    spec: &LetExprSpec<'_>,
    r_rhs: &[TypedExpr],
) -> Vec<VarDeclHir> {
    constrain_tuple_destruct_rhs(ctx, spec, r_rhs);
    let mut r_vars = Vec::with_capacity(spec.vars.len());
    for (idx, bv) in spec.vars.iter().enumerate() {
        let id = ctx.alloc_local();
        let ty = resolve_let_var_ty(ctx, scope, spec, bv, idx, r_rhs);
        let value = r_rhs.get(idx).filter(|_| bv.destruct_path.is_none());
        let is_open = spec.is_such_that
            || value.is_some_and(|v| inferred_type(ctx, v) != ctx.unifier.resolve(&v.ty));
        if bv.ty.is_some() {
            ctx.typed_locals.insert(id);
        } else if is_open {
            declare_open_var(ctx, scope, id, bv.name.span);
        } else if value.is_some_and(|v| has_kept_type(ctx, v)) {
            ctx.kept_vars.insert(id);
        }
        let eff_ghost = spec.is_ghost || is_let_var_field_ghost(ctx, spec, bv, idx, r_rhs);
        let zero_ctor = if !spec.is_such_that && bv.destruct_path.is_some() && bv.ty.is_none() {
            let rty = ctx.unifier.resolve(&ty);
            crate::passes::stmt_resolve::is_zero_arg_destruct_ctor(ctx, &rty, &bv.name.name)
        } else {
            None
        };
        if zero_ctor.is_none() {
            ctx.check_new_name(scope, "let-variable", &bv.name.name, bv.name.span);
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
        r_vars.push(plain_var(id, bv.name.name.clone(), ty, eff_ghost, bv.span));
    }
    r_vars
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
                    .map(|t| resolve_local_type_expr(ctx, scope.mod_idx, &scope.type_params, t))
            };
            let mut rhs = resolve_expr(ctx, scope, r, ann.as_ref());
            if ann.is_none() {
                adapt_lambda_type(&mut rhs);
            }
            r_rhs.push(rhs);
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
    let r_vars = declare_let_vars(ctx, scope, &spec, &r_rhs);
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
        None,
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
        None,
    ) {
        crate::passes::stmt_resolve::TmpMemberResolved::Expr(e) => e,
        crate::passes::stmt_resolve::TmpMemberResolved::Method(..) => {
            err_expr(expected.cloned().unwrap_or(Ty::Error))
        }
    };
    let else_expr = if crate::passes::stmt_resolve::has_failure_member(ctx, &tmp_ty, "Extract") {
        let ext_expr = match crate::passes::stmt_resolve::resolve_tmp_member(
            ctx, scope, &tmp_name, &tmp_ty, "Extract", None, spec.span, None,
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
        let r_vars = declare_let_vars(ctx, scope, &inner_spec, &else_rhs);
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
    if ty_has_proxy(&ctx.unifier.resolve(&prop_expr.ty)) {
        let _ = ctx.unifier.unify(&prop_expr.ty, &out_ty);
    }
    let if_expr = TypedExpr {
        kind: TypedExprKind::If {
            cond: Box::new(fail_expr),
            then_branch: Box::new(prop_expr),
            else_branch: Box::new(else_expr),
        },
        ty: out_ty.clone(),
        span: spec.span,
    };
    let tmp_var = plain_var(tmp_id, tmp_name, tmp_ty, spec.is_ghost, rhs0.span);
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
        tmp_vars.push(plain_var(
            tid,
            tname.clone(),
            tty.clone(),
            is_ghost,
            rhs_e.span,
        ));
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
                    is_calc_step: false,
                    is_contradiction: false,
                    from_by_block: false,
                    error_message: None,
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

fn unknown_match_source(what: &str) -> String {
    format!(
        "Could not resolve the type of the source of the match {what}. Please provide additional \
         typing annotations."
    )
}

/// Is the type of the source of a `match` known? If not, Dafny does not look at the cases, but with
/// the refreshed type system it does, see [`report_unknown_source`].
pub fn has_match_source_type(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    source: &TypedExpr,
    what: &str,
    span: Span,
) -> bool {
    let Ty::Proxy(id) = ctx.unifier.resolve(&source.ty) else {
        return true;
    };
    // An integer literal without another use has the type `int`.
    if ctx.unifier.is_numeric_proxy(id) {
        if !ctx.type_system_refresh {
            let _ = ctx.unifier.unify(&source.ty, &Ty::Int);
        }
        return true;
    }
    let is_local = matches!(source.kind, TypedExprKind::Local(id, _)
        if scope.unannotated_locals.contains(&id));
    if !is_local || ctx.included_files.contains(&span.file.source()) {
        return true;
    }
    if !ctx.type_system_refresh {
        ctx.error(span, unknown_match_source(what));
    }
    false
}

/// With the refreshed type system, each name in a pattern needs the type of the source.
pub fn report_unknown_source(
    ctx: &mut ResolverCtx,
    pattern: &Pattern,
    resolved: &TypedPattern,
    source: Span,
) {
    match pattern {
        // The name of a constant does not need it.
        Pattern::Ident(_) if matches!(resolved, TypedPattern::Lit(_)) => {}
        Pattern::Ident(_) | Pattern::Ctor { .. } | Pattern::Tuple { .. } => {
            ctx.error(source, unknown_match_source("expression"));
        }
        _ => {}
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
    let mut has_type = has_match_source_type(ctx, scope, &r_scrut, "expression", span);
    let cases = if has_type || ctx.type_system_refresh {
        cases
    } else {
        &[]
    };
    let mut r_cases = Vec::with_capacity(cases.len());
    let mut result_ty = expected.cloned();
    let (errors, mut pattern_errors) = (ctx.diagnostics.len(), Vec::new());
    for case in cases {
        scope.push_frame();
        let before = ctx.diagnostics.len();
        let cur_scrut_ty = ctx.unifier.resolve(&r_scrut.ty);
        let pat = resolve_pattern(ctx, scope, &case.pattern, &cur_scrut_ty);
        if !has_type && !matches!(ctx.unifier.resolve(&r_scrut.ty), Ty::Proxy(_)) {
            has_type = true;
        }
        if !has_type {
            report_unknown_source(ctx, &case.pattern, &pat, r_scrut.span);
        }
        keep_pattern_types(ctx, &r_scrut, &pat);
        let after = ctx.diagnostics.len();
        pattern_errors.append(&mut ctx.pattern_errors);
        let has_type = !needs_expected_context(&case.body) || is_display_with_type(&case.body);
        let is_joined = expected.is_none() && has_type;
        let wanted = result_ty.clone().filter(|_| !is_joined);
        let body = resolve_expr(ctx, scope, &case.body, wanted.as_ref());
        if after > before {
            ctx.drop_case_errors(after);
        }
        if is_joined && let Some(rt) = result_ty.take() {
            let joined = join_values(ctx, &rt, &body.ty);
            if joined.is_none() {
                let got = ctx.unifier.resolve(&body.ty);
                let want = ctx.unifier.resolve(&rt);
                ctx.error(
                    body.span,
                    format!("type mismatch: expected '{want}', got '{got}'"),
                );
            }
            result_ty = Some(joined.unwrap_or(rt));
        } else if let Some(rt) = &result_ty {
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
    ctx.keep_pattern_errors(errors, pattern_errors);
    let ty = if let Some(ty) = function_type(ctx, r_cases.iter().map(|case| &case.body)) {
        ty
    } else if let Some(t) = result_ty {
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
    let outer_params = scope.implicit_lambda_parameters.len();
    let mut r_params = Vec::with_capacity(params.len());
    for p in params {
        let id = ctx.alloc_local();
        let ty = if let Some(te) = p.ty.as_ref() {
            resolve_local_type_expr(ctx, scope.mod_idx, &scope.type_params, te)
        } else if ctx.type_system_refresh {
            ctx.unifier.fresh_bound_proxy()
        } else {
            ctx.unifier.fresh_proxy()
        };
        ctx.check_new_name(scope, "bound-variable", &p.name.name, p.name.span);
        if p.ty.is_none() {
            scope.implicit_lambda_parameters.push(id);
        }
        scope.insert(
            p.name.name.clone(),
            LocalBinding {
                id,
                ty: ty.clone(),
                is_ghost: false,
                is_mutable: false,
            },
        );
        r_params.push(plain_var(id, p.name.name.clone(), ty, false, p.span));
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
                    reads_star |= matches!(fr, FrameExpr::Star(_) | FrameExpr::StarStar(_));
                    reads.extend(resolve_frame(ctx, scope, fr));
                }
            }
            _ => {}
        }
    }
    scope.in_ghost_or_spec = prev_ghost;
    let r_body = resolve_expr(ctx, scope, body, None);
    // The value of an arithmetic operation has the base type, also if its operands are of type
    // `nat`.
    let ret = match r_body.kind {
        TypedExprKind::Binary { .. } | TypedExprKind::Cardinality(_) if r_body.ty == Ty::Nat => {
            Ty::Int
        }
        _ => r_body.ty.clone(),
    };
    let arrow_ty = Ty::Arrow {
        kind: arrow_kind(reads_star || !reads.is_empty(), !reqs.is_empty()),
        params: r_params.iter().map(|p| p.ty.clone()).collect(),
        ret: Box::new(ret),
    };
    scope.implicit_lambda_parameters.truncate(outer_params);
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

/// Resolves the bound `k` of a prefix call or comparison. It has the type `nat` or `ORDINAL`.
pub(crate) fn resolve_prefix_bound(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    k: &Expr,
) -> TypedExpr {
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
    } else if needs_expected_context(right) {
        let rl = resolve_expr(ctx, scope, left, None);
        let rr = resolve_expr(ctx, scope, right, Some(&rl.ty));
        (rl, rr)
    } else {
        let rl = resolve_expr(ctx, scope, left, None);
        let rr = resolve_expr(ctx, scope, right, None);
        let lt = ctx.unifier.resolve(&rl.ty);
        let rt = ctx.unifier.resolve(&rr.ty);
        if !matches!(lt, Ty::Proxy(_) | Ty::Error)
            && !matches!(rt, Ty::Proxy(_) | Ty::Error)
            && !ctx.unifier.unify(&lt, &rt)
            && !tys_eq_compat(&ctx.program, &lt, &rt)
        {
            ctx.error(
                rr.span,
                format!("type mismatch: expected '{lt}', got '{rt}'"),
            );
        }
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
        if !is_codata && !ctx.included_files.contains(&span.file.source()) {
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

/// Element type of `new T[..]`; without `T`, taken from the expected array type.
fn new_array_elem_ty(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    ty: Option<&TypeExpr>,
    expected: Option<&Ty>,
) -> Ty {
    match ty {
        Some(t) => resolve_local_type_expr(ctx, scope.mod_idx, &scope.type_params, t),
        None => match expected.map(|e| ctx.unifier.resolve(e)) {
            Some(Ty::Array { elem, .. }) => *elem,
            _ => ctx.unifier.fresh_proxy(),
        },
    }
}

#[allow(clippy::too_many_arguments)]
pub fn resolve_new_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    ty: Option<&TypeExpr>,
    ctor: Option<&CtorName>,
    dims: &[Expr],
    init: Option<&Expr>,
    expected: Option<&Ty>,
    span: Span,
    assign_span: Span,
) -> TypedExpr {
    let mut r_dims = Vec::with_capacity(dims.len());
    for d in dims {
        let rd = resolve_expr(ctx, scope, d, None);
        unify_if_not_int(ctx, &rd.ty, &Ty::Int);
        r_dims.push(rd);
    }
    if !dims.is_empty() {
        return resolve_new_array_with_dims(ctx, scope, ty, r_dims, init, expected, span);
    }
    if matches!(init, Some(Expr::SeqDisplay(_, _))) {
        let elem_ty = new_array_elem_ty(ctx, scope, ty, expected);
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
    resolve_new_object_expr(ctx, scope, ty, ctor, init, expected, span, assign_span)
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
    if ty.is_some() {
        ctx.explicit_type_args.insert(span);
    }
    let elem_ty = new_array_elem_ty(ctx, scope, ty, expected);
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
            report(ctx, span, false, &arr_ty, &want);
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
) -> (Ty, Option<CtorName>) {
    let mut stripped_ctor_name: Option<CtorName> = None;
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
                let attempt = resolve_local_type_expr(ctx, scope.mod_idx, &scope.type_params, t);
                ctx.report_unresolved_types = prev;
                if matches!(attempt, Ty::Error) {
                    stripped_ctor_name = path.last().map(|name| CtorName {
                        name: name.clone(),
                        type_args: args.clone(),
                    });
                    let stripped = TypeExpr::Named {
                        path: path[..path.len() - 1].to_vec(),
                        args: Vec::new(),
                        span: *tspan,
                    };
                    resolve_local_type_expr(ctx, scope.mod_idx, &scope.type_params, &stripped)
                } else {
                    attempt
                }
            } else {
                resolve_local_type_expr(ctx, scope.mod_idx, &scope.type_params, t)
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

/// The constructor, or the method without results, that a `new` expression calls.
struct NewObjectCtor {
    id: DefId,
    /// How Dafny names the constructor in errors.
    description: String,
    is_method: bool,
    params: Vec<VarDeclHir>,
    /// The type arguments of the class.
    mapping: Vec<(u32, Ty)>,
}

fn find_new_object_ctor(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    out: &Ty,
    wanted_ctor: Option<&str>,
    ctor_type_args: &[TypeExpr],
    has_init: bool,
) -> Option<NewObjectCtor> {
    let Ty::Class { id, args, .. } = out else {
        return None;
    };
    let (ctor_id, description, is_method, params, mut mapping, ctor_type_params) = {
        let cl = ctx.class_decl(*id)?;
        let mapping = type_param_mapping(&cl.type_params, args);
        let wanted = has_init.then(|| wanted_ctor.unwrap_or("constructor"))?;
        let mut methods = cl.methods.iter().filter_map(|id| ctx.method(*id));
        let m = methods.find(|m| {
            let is_constructor = m.kind == bayleaf_syntax::MethodKind::Constructor;
            let can_init = wanted_ctor.is_some() && !m.is_static && m.returns.is_empty();
            m.name == wanted && (is_constructor || can_init)
        })?;
        let is_method = m.kind != bayleaf_syntax::MethodKind::Constructor;
        let description = match (is_method, m.name.as_str()) {
            (true, name) => format!("method '{name}'"),
            (false, "constructor") => "constructor '_ctor'".to_owned(),
            (false, name) => format!("constructor '{name}'"),
        };
        (
            m.id,
            description,
            is_method,
            m.params.clone(),
            mapping,
            m.type_params.clone(),
        )
    };
    if !ctor_type_params.is_empty() {
        let resolved_ctor_targs: Vec<Ty> = if ctor_type_args.len() == ctor_type_params.len() {
            ctor_type_args
                .iter()
                .map(|ta| resolve_local_type_expr(ctx, scope.mod_idx, &scope.type_params, ta))
                .collect()
        } else {
            ctor_type_params
                .iter()
                .map(|_| ctx.unifier.fresh_proxy())
                .collect()
        };
        mapping.extend(type_param_mapping(&ctor_type_params, &resolved_ctor_targs));
    }
    Some(NewObjectCtor {
        id: ctor_id,
        description,
        is_method,
        params,
        mapping,
    })
}

/// The parts of a `new` expression that Dafny checks before the arguments.
struct NewObject<'a> {
    ty: &'a TypeExpr,
    /// The name of the constructor or method.
    name: Option<&'a Ident>,
    has_args: bool,
    span: Span,
}

/// As in Dafny, `new array<int>` is no error, but the type has no constructor.
fn check_new_array_without_size(ctx: &mut ResolverCtx, dims: usize, new: &NewObject<'_>) {
    if !new.has_args {
        return;
    }
    let dims = if dims == 1 {
        String::new()
    } else {
        dims.to_string()
    };
    no_anonymous_constructor(ctx, new.ty.span(), "array type", &format!("array{dims}"));
}

fn no_anonymous_constructor(ctx: &mut ResolverCtx, at: Span, kind: &str, name: &str) {
    let quote = if ctx.type_system_refresh { "'" } else { "" };
    ctx.error(
        at,
        format!("{kind} {quote}{name}{quote} does not have an anonymous constructor"),
    );
}

/// The type must be a class with the wanted constructor or initialization method.
fn check_new_object(
    ctx: &mut ResolverCtx,
    out: &Ty,
    new: &NewObject<'_>,
    callee: Option<&NewObjectCtor>,
) {
    if let (
        Ty::Array {
            dims,
            nullable: false,
            ..
        },
        None,
    ) = (out, new.name)
    {
        return check_new_array_without_size(ctx, *dims, new);
    }
    let path = match new.ty {
        TypeExpr::Named { path, .. } => path.as_slice(),
        _ => &[],
    };
    let class = match out {
        Ty::Error | Ty::Proxy(_) | Ty::Object { nullable: false } => return,
        Ty::Class {
            id,
            nullable: false,
            ..
        } => ctx.class_decl(*id),
        _ => None,
    };
    let Some(class) = class else {
        let message = format!("new can be applied only to class types (got {out})");
        ctx.error(new.span, message);
        return;
    };
    let class_name = class
        .name
        .rsplit('.')
        .next()
        .unwrap_or(&class.name)
        .to_owned();
    let Some(name) = new.name else {
        if new.has_args && callee.is_none() {
            let kind = if class.is_iterator {
                "iterator"
            } else {
                "class"
            };
            let at = path.last().map_or_else(|| new.ty.span(), |last| last.span);
            no_anonymous_constructor(ctx, at, kind, &class_name);
        }
        return;
    };
    let member = &name.name;
    if !new.has_args {
        let mut names: Vec<&str> = path.iter().map(|part| part.name.as_str()).collect();
        if names.last() != Some(&member.as_str()) {
            names.push(member);
        }
        let path = names.join(".");
        ctx.error(
            name.span,
            format!(
                "member '{member}' does not exist in type '{class_name}' or cannot be part of type name"
            ),
        );
        let message = format!("new can be applied only to class types (got {path})");
        ctx.error(new.span, message);
        return;
    }
    if callee.is_none()
        && let Some((at, message)) = init_member_error(ctx, class, name, path)
    {
        ctx.error(at, message);
    }
}

/// The error for `new C.member(..)` if the member is not a constructor or initialization method.
fn init_member_error(
    ctx: &ResolverCtx,
    class: &ClassHir,
    name: &Ident,
    path: &[Ident],
) -> Option<(Span, String)> {
    let member = &name.name;
    let class_name = class.name.rsplit('.').next().unwrap_or(&class.name);
    let method = (class.methods.iter())
        .filter_map(|id| ctx.method(*id))
        .find(|m| m.name == *member);
    let is_member = class.fields.iter().any(|field| field.name == *member)
        || (class.functions.iter())
            .filter_map(|id| ctx.function(*id))
            .any(|f| f.name == *member)
        || (class.consts.iter())
            .filter_map(|id| ctx.program.consts.iter().find(|c| c.id == *id))
            .any(|c| c.name == *member);
    Some(match method {
        Some(m) if m.is_static => (
            name.span,
            "a method called as an initialization method must not be 'static'".to_owned(),
        ),
        Some(m) if !m.returns.is_empty() => (
            name.span,
            "a method called as an initialization method must not have any result arguments"
                .to_owned(),
        ),
        Some(_) => return None,
        None if is_member => (
            name.span,
            format!(
                "object initialization must denote an initializing method or constructor ({member})"
            ),
        ),
        // A trait can have the member.
        None if !class.extends.is_empty() => return None,
        None => {
            let of_type = path.iter().rev().find(|part| part.name != *member);
            (
                of_type.map_or(name.span, |part| part.span),
                format!("member '{member}' does not exist in class '{class_name}'"),
            )
        }
    })
}

/// The error for the number of positional arguments, as in Dafny's `ResolveActualParameters`.
fn argument_count_error(ctor: &NewObjectCtor, count: usize, refresh: bool) -> Option<String> {
    let max = ctor.params.len();
    let min = ctor.params.iter().filter(|p| p.default.is_none()).count();
    if (min..=max).contains(&count) {
        return None;
    }
    let expected = if min == max {
        max.to_string()
    } else if count < min {
        format!("at least {min}")
    } else {
        format!("at most {max}")
    };
    if refresh {
        return Some(format!(
            "wrong number of arguments ({} expects {expected}, got {count})",
            ctor.description
        ));
    }
    let params: Vec<String> = (ctor.params.iter())
        .map(|p| format!("{}: {}", p.name, p.ty))
        .collect();
    let signature = if params.is_empty() {
        String::new()
    } else {
        format!(": ({})", params.join(", "))
    };
    Some(format!(
        "wrong number of arguments (got {count}, but {} expects {expected}{signature})",
        ctor.description
    ))
}

/// Gives each parameter of the constructor its argument or its default value.
fn resolve_new_object_args(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    ctor: &NewObjectCtor,
    args: &[Expr],
    span: Span,
) -> Vec<TypedExpr> {
    let is_named = |arg: &Expr| matches!(arg, Expr::NamedArg { .. });
    let count_error = (!args.iter().any(is_named))
        .then(|| argument_count_error(ctor, args.len(), ctx.type_system_refresh))
        .flatten();
    let has_count_error = count_error.is_some();
    if let Some(message) = count_error {
        ctx.error(span, message);
    }
    let kind = if ctor.is_method {
        "method in-parameter"
    } else {
        "constructor parameter"
    };
    let callee = Callee {
        kind: kind.to_owned(),
        names: ctor.params.iter().map(|p| p.name.clone()).collect(),
    };
    let formals: Vec<Option<Ty>> = (ctor.params.iter())
        .map(|p| Some(param_expectation(ctx, scope.mod_idx, p, &ctor.mapping)))
        .collect();
    let positional = args.iter().take_while(|arg| !is_named(arg)).count();
    let mut slots: Vec<Option<TypedExpr>> = vec![None; ctor.params.len()];
    if positional == args.len() {
        // The arguments choose the omitted type arguments of the class together.
        let values = resolve_call_args(ctx, scope, &callee, &formals, args);
        for (slot, value) in slots.iter_mut().zip(values) {
            *slot = Some(value);
        }
    }
    let rest = if positional == args.len() { &[] } else { args };
    for (pos, arg) in rest.iter().enumerate() {
        let (value, slot) = match arg {
            Expr::NamedArg { name, value, .. } => {
                let slot = ctor.params.iter().position(|p| p.name == name.name);
                let error = match slot {
                    None => Some(format!(
                        "the binding named '{}' does not correspond to any formal parameter",
                        name.name
                    )),
                    Some(i) if i < positional => Some(format!(
                        "the parameter named '{}' is already given positionally",
                        name.name
                    )),
                    Some(i) if slots[i].is_some() => Some(format!(
                        "duplicate binding for parameter name '{}'",
                        name.name
                    )),
                    Some(_) => None,
                };
                let slot = slot.filter(|_| error.is_none());
                if let Some(message) = error {
                    ctx.error(name.span, message);
                }
                (&**value, slot)
            }
            _ if pos >= positional => {
                let message = "a positional argument is not allowed to follow named arguments";
                ctx.error(arg.span(), message.to_owned());
                (arg, None)
            }
            _ => {
                if pos == slots.len() && !has_count_error {
                    let message = format!(
                        "wrong number of arguments ({} expects {}, got {})",
                        ctor.description,
                        slots.len(),
                        args.len()
                    );
                    ctx.error(span, message);
                }
                (arg, (pos < slots.len()).then_some(pos))
            }
        };
        let expected = slot.and_then(|i| formals[i].as_ref());
        let target = callee.argument_for(slot.unwrap_or(pos), pos, args.len());
        let value = resolve_value(ctx, scope, value, expected, &target);
        if let Some(i) = slot {
            slots[i] = Some(value);
        }
    }
    fill_param_defaults(ctx, None, None, &ctor.params, &ctor.mapping, &mut slots);
    for (i, param) in ctor.params.iter().enumerate() {
        if slots[i].is_none() && !has_count_error {
            let index = if ctor.params.len() > 1 {
                format!(" at index {i}")
            } else {
                String::new()
            };
            let message = format!(
                "{kind} '{}'{index} requires an argument of type {}",
                param.name, param.ty
            );
            ctx.error(span, message);
        }
    }
    (slots.into_iter())
        .map(|slot| slot.unwrap_or_else(|| err_expr(Span::dummy())))
        .collect()
}

#[allow(clippy::too_many_arguments)]
fn resolve_new_object_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    ty: Option<&TypeExpr>,
    ctor: Option<&CtorName>,
    init: Option<&Expr>,
    expected: Option<&Ty>,
    span: Span,
    assign_span: Span,
) -> TypedExpr {
    if matches!(ty, Some(TypeExpr::Named { args, .. }) if !args.is_empty()) {
        ctx.typed_objects.insert(span);
    }
    let start = ctx.diagnostics.len();
    let (out, stripped_ctor_name) = resolve_new_object_ty(ctx, scope, ty, expected);
    let is_wrong_count = |d: &Diagnostic| d.message.starts_with("Wrong number of type arguments");
    if ctx.diagnostics.iter().skip(start).any(is_wrong_count) && matches!(out, Ty::Class { .. }) {
        let message = format!("new can be applied only to class types (got {out})");
        ctx.error(span, message);
        return err_expr(span);
    }
    let wanted = ctor.or(stripped_ctor_name.as_ref());
    let wanted_ctor = wanted.map(|c| &c.name);
    let wanted_name = wanted_ctor.map(|c| c.name.as_str());
    let ctor_type_args = wanted.map_or(&[][..], |c| &c.type_args);
    let callee = find_new_object_ctor(
        ctx,
        scope,
        &out,
        wanted_name,
        ctor_type_args,
        init.is_some(),
    );
    if let Some(name) = wanted_ctor
        && let Some(callee) = &callee
        && let Some(ctor_decl) = ctx.method(callee.id)
        && let Some(message) = wrong_type_arg_count(
            "method",
            &name.name,
            ctor_decl.type_params.len(),
            ctor_type_args.len(),
        )
    {
        // Dafny gives the start of the type here, and not the name.
        let first = match ty {
            Some(TypeExpr::Named { path, .. }) => path.first(),
            _ => None,
        };
        ctx.error(first.unwrap_or(name).span, message);
    }
    if !ctor_type_args.is_empty() {
        ctx.explicit_type_args.insert(span);
    }
    if let Some(ty) = ty {
        let new = NewObject {
            ty,
            name: wanted_ctor,
            has_args: init.is_some(),
            span,
        };
        check_new_object(ctx, &out, &new, callee.as_ref());
    }
    if let Ty::Class { id, .. } = &out
        && callee.as_ref().is_none_or(|callee| callee.is_method)
    {
        ctx.direct_allocations.push((assign_span, *id));
    }
    let args = match init {
        None => &[],
        Some(Expr::Tuple(elems, _)) => elems.as_slice(),
        Some(other) => std::slice::from_ref(other),
    };
    let resolved_args = match &callee {
        Some(callee) if init.is_some() => {
            let at = wanted_ctor.map_or(span, |name| name.span);
            ctx.call_positions.push((callee.id, at));
            resolve_new_object_args(ctx, scope, callee, args, at)
        }
        _ => resolve_args_against(ctx, scope, &Callee::default(), args, &[]),
    };
    let ctor_args: Vec<Ty> = match (&callee, &out) {
        (Some(callee), Ty::Class { args, .. }) => callee
            .mapping
            .iter()
            .skip(args.len())
            .map(|(_, ty)| ctx.unifier.resolve(ty))
            .collect(),
        _ => Vec::new(),
    };
    let resolved_ctor_id = callee.map(|callee| callee.id);
    ctx.call_tokens
        .insert(span, wanted_ctor.map_or(span, |name| name.span));
    let out_ty = ctx.unifier.resolve(&out);
    let (class_id, ctor_id, type_args) = match &out_ty {
        Ty::Class { id, args, .. } => {
            let args = (args.iter().chain(&ctor_args)).map(|arg| ctx.unifier.resolve(arg));
            (Some(*id), resolved_ctor_id, args.collect())
        }
        _ => (None, None, Vec::new()),
    };
    TypedExpr {
        kind: TypedExprKind::NewObject {
            class_id,
            ctor_id,
            type_args,
            args: resolved_args,
        },
        ty: out_ty,
        span,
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
    if let Some(c) = const_member(ctx, &this_expr, this_ty, name, span) {
        return Some(c);
    }
    let mut visited = HashSet::new();
    if let Some((fid, owner_args)) = lookup_fn_on_ty(ctx, this_ty, name, &mut visited)
        && let Some(f) = ctx.function(fid)
    {
        let arrow = Ty::Arrow {
            kind: bayleaf_syntax::ArrowKind::Pure,
            params: f.params.iter().map(|p| p.ty.clone()).collect(),
            ret: Box::new(f.return_ty.clone()),
        };
        return Some(TypedExpr {
            kind: TypedExprKind::FunctionCall {
                at_label: None,
                func: fid,
                owner_args,
                type_args: Vec::new(),
                receiver: (!f.is_static).then(|| Box::new(this_expr)),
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
    if let Some(member_ty) = crate::passes::pretype::lookup_member_type_on_ty(ctx, this_ty, name) {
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
    if let Some(val) = ctx.lookup_bare_value(scope.mod_idx, name, span) {
        return resolve_value_def(ctx, &val, type_args, span, expected);
    }
    if let Some(owner_id) = scope.enclosing_datatype {
        if let Some(cid) = lookup_const_by_owner(ctx, owner_id, name)
            && let Some(c) = ctx.const_decl(cid)
        {
            let owner_ty = owner_self_ty(ctx, owner_id);
            let ty = owner_ty
                .as_ref()
                .and_then(|ot| crate::passes::pretype::lookup_member_type_on_ty(ctx, ot, name))
                .unwrap_or_else(|| c.ty.clone());
            let owner_args = owner_ty
                .as_ref()
                .map_or_else(Vec::new, |ot| const_owner_args(ctx, ot, c));
            return TypedExpr {
                kind: TypedExprKind::ConstRef(cid, c.name.clone(), None, owner_args),
                ty,
                span,
            };
        }
        if let Some(fid) = lookup_fn_by_owner(ctx, owner_id, name) {
            let owner_args = self_owner_args(ctx, owner_id, fid);
            return resolve_fn_value_def_in_mod(ctx, None, fid, &owner_args, type_args, span);
        }
        if let Some(dt) = ctx.datatype(owner_id)
            && let Some(cidx) = dt.ctors.iter().position(|c| c.name == name)
            && dt.ctors[cidx].params.is_empty()
        {
            let targs = choose_ctor_type_args(ctx, owner_id, type_args, expected);
            return instantiate_ctor(ctx, owner_id, cidx, &targs, Vec::new(), span);
        }
    }
    if let Some(exp) = expected
        && let Ty::Datatype { id, args, .. } = ctx.unifier.resolve(exp)
        && (ctx.module_reveals_datatype(scope.mod_idx, id)
            || ctx.included_files.contains(&span.file.source()))
        && let Some(dt) = ctx.datatype(id)
        && let Some(cidx) = dt.ctors.iter().position(|c| c.name == name)
        && dt.ctors[cidx].params.is_empty()
    {
        return instantiate_ctor(ctx, id, cidx, &args, Vec::new(), span);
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
    if let Ty::Datatype { id, args, .. } = rec_ty.unwrap_newtype_and_subset_base()
        && let Some(dt) = ctx.datatype(*id)
        && let Some(member) = datatype_member(*id, dt, args, rec, name, span)
    {
        return Some(member);
    }
    None
}

/// The const `name` of `rec`, which has type `rec_ty`.
fn const_member(
    ctx: &ResolverCtx,
    rec: &TypedExpr,
    rec_ty: &Ty,
    name: &str,
    span: Span,
) -> Option<TypedExpr> {
    let cid = lookup_const_on_ty(ctx, rec_ty, name)?;
    let c = ctx.const_decl(cid)?;
    let ty = crate::passes::pretype::lookup_member_type_on_ty(ctx, rec_ty, name)
        .unwrap_or_else(|| c.ty.clone());
    Some(TypedExpr {
        kind: TypedExprKind::ConstRef(
            cid,
            c.name.clone(),
            (!c.is_static).then(|| Box::new(rec.clone())),
            const_owner_args(ctx, rec_ty, c),
        ),
        ty,
        span,
    })
}

/// The arguments that `rec_ty` gives to the type parameters of the type that declares `c`.
pub(crate) fn const_owner_args(
    ctx: &ResolverCtx,
    rec_ty: &Ty,
    c: &crate::model::hir::ConstHir,
) -> Vec<Ty> {
    c.enclosing_type
        .and_then(|owner| project_owner_type_args(ctx, rec_ty, owner))
        .unwrap_or_default()
}

/// The type of `this` in the members of `owner`.
fn owner_self_ty(ctx: &ResolverCtx, owner: DefId) -> Option<Ty> {
    crate::passes::stmt_resolve::owner_type_info(ctx, owner).map(|(_, ty)| ty)
}

/// The owner type arguments of a function that a member of `owner` names without a receiver.
fn self_owner_args(ctx: &ResolverCtx, owner: DefId, fid: DefId) -> Vec<Ty> {
    ctx.function(fid)
        .and_then(|f| f.enclosing_datatype)
        .and_then(|decl| project_owner_type_args(ctx, &owner_self_ty(ctx, owner)?, decl))
        .unwrap_or_default()
}

/// The owner type arguments of function `fid` in `T<receiver_ta>.F`.
fn typedef_fn_owner_args(
    ctx: &mut ResolverCtx,
    tdef: &TypeDef,
    fid: DefId,
    receiver_ta: &[Ty],
) -> Vec<Ty> {
    let decl = ctx.function(fid).and_then(|f| f.enclosing_datatype);
    typedef_owner_args(ctx, tdef, decl, receiver_ta)
}

/// The type arguments of `decl`, the type that declares a member, in `T<receiver_ta>.member`.
pub(crate) fn typedef_owner_args(
    ctx: &mut ResolverCtx,
    tdef: &TypeDef,
    decl: Option<DefId>,
    receiver_ta: &[Ty],
) -> Vec<Ty> {
    let Some(decl) = decl else {
        return Vec::new();
    };
    typedef_instance_ty(ctx, tdef, receiver_ta)
        .and_then(|ty| project_owner_type_args(ctx, &ty, decl))
        .unwrap_or_default()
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

pub(crate) fn owner_type_param_ids(ctx: &ResolverCtx, owner_id: DefId) -> Vec<u32> {
    ctx.datatype(owner_id)
        .map(|d| &d.type_params)
        .or_else(|| ctx.class_decl(owner_id).map(|c| &c.type_params))
        .or_else(|| ctx.trait_decl(owner_id).map(|t| &t.type_params))
        .or_else(|| ctx.opaque(owner_id).map(|o| &o.type_params))
        .map_or_else(Vec::new, |tps| tps.iter().map(|tp| tp.id).collect())
}

fn resolve_fn_value_def_in_mod(
    ctx: &mut ResolverCtx,
    target_mod: Option<usize>,
    fid: DefId,
    owner_args: &[Ty],
    type_args: &[Ty],
    span: Span,
) -> TypedExpr {
    let Some(f) = ctx.function(fid) else {
        return err_expr(span);
    };
    // Copy only the signature: `f` also owns the specs and the body.
    let kind = fn_arrow_kind(f);
    let enclosing_datatype = f.enclosing_datatype;
    let tp_ids: Vec<u32> = f.type_params.iter().map(|tp| tp.id).collect();
    let (raw_params, raw_ret): (Vec<Ty>, Ty) = target_mod
        .and_then(|tm| ctx.export_fn_sigs.get(&(tm, fid)).cloned())
        .unwrap_or_else(|| {
            (
                f.params.iter().map(|p| p.ty.clone()).collect(),
                f.return_ty.clone(),
            )
        });
    let mut mapping: Vec<(u32, Ty)> = Vec::new();
    if let Some(owner_id) = enclosing_datatype {
        let owner_tps = owner_type_param_ids(ctx, owner_id);
        for (idx, tp_id) in owner_tps.into_iter().enumerate() {
            let arg = owner_args
                .get(idx)
                .cloned()
                .unwrap_or_else(|| ctx.unifier.fresh_proxy());
            mapping.push((tp_id, arg));
        }
    }
    let owner_args = mapping.iter().map(|(_, t)| t.clone()).collect();
    let targs = if type_args.is_empty() {
        tp_ids.iter().map(|_| ctx.unifier.fresh_proxy()).collect()
    } else {
        type_args.to_vec()
    };
    mapping.extend(tp_ids.into_iter().zip(targs.clone()));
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
            at_label: None,
            func: fid,
            owner_args,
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
                kind: TypedExprKind::ConstRef(*id, name, None, Vec::new()),
                ty,
                span,
            }
        }
        ValueDef::DatatypeCtor {
            datatype, ctor_idx, ..
        } => {
            if ctx.datatype(*datatype).is_none() {
                return err_expr(span);
            }
            let targs = choose_ctor_type_args(ctx, *datatype, type_args, expected);
            instantiate_ctor(ctx, *datatype, *ctor_idx, &targs, Vec::new(), span)
        }
        ValueDef::Function(fid) => {
            resolve_fn_value_def_in_mod(ctx, target_mod, *fid, &[], type_args, span)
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
        ValueDef::Method(id) => {
            let name = ctx.method(*id).map_or("", |m| &m.name).to_owned();
            let message = format!("expression is not allowed to invoke a method ({name})");
            ctx.error(last_name_span(span, &name), message);
            err_expr(span)
        }
        ValueDef::Module(module) => {
            let name = ctx.modules[*module].path.last().cloned();
            let name = name.unwrap_or_default();
            let message = format!("name of module ({name}) is used as a variable");
            ctx.error(last_name_span(span, &name), message);
            err_expr(span)
        }
    }
}

fn choose_ctor_type_args(
    ctx: &mut ResolverCtx,
    datatype: DefId,
    explicit: &[Ty],
    expected: Option<&Ty>,
) -> Vec<Ty> {
    if !explicit.is_empty() {
        return explicit.to_vec();
    }
    let arity = ctx.datatype(datatype).map_or(0, |d| d.type_params.len());
    if let Some(exp) = expected
        && let Ty::Datatype { id, args, .. } = ctx.unifier.resolve(exp)
        && id == datatype
        && args.len() == arity
    {
        return args;
    }
    (0..arity).map(|_| ctx.unifier.fresh_proxy()).collect()
}

fn instantiate_ctor(
    ctx: &ResolverCtx,
    datatype: DefId,
    ctor_idx: usize,
    type_args: &[Ty],
    args: Vec<TypedExpr>,
    span: Span,
) -> TypedExpr {
    let resolved_targs: Vec<Ty> = type_args.iter().map(|t| ctx.unifier.resolve(t)).collect();
    TypedExpr {
        kind: TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            type_args: resolved_targs.clone(),
            args,
        },
        ty: Ty::Datatype {
            id: datatype,
            name: ctx
                .datatype(datatype)
                .map_or_else(String::new, |d| d.name.clone()),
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

fn typedef_owner_id(ctx: &ResolverCtx, tdef: &TypeDef) -> Option<DefId> {
    match *tdef {
        TypeDef::Datatype(id)
        | TypeDef::Class { id, .. }
        | TypeDef::Trait { id, .. }
        | TypeDef::Newtype { id, .. }
        | TypeDef::Opaque(id) => Some(id),
        TypeDef::Subset(_) | TypeDef::Synonym { .. } => typedef_datatype_id(ctx, tdef),
    }
}

pub(crate) fn lookup_const_in_typedef(
    ctx: &ResolverCtx,
    tdef: &TypeDef,
    name: &str,
) -> Option<DefId> {
    lookup_const_by_owner(ctx, typedef_owner_id(ctx, tdef)?, name)
}

pub(crate) fn lookup_fn_in_typedef(ctx: &ResolverCtx, tdef: &TypeDef, name: &str) -> Option<DefId> {
    lookup_fn_by_owner(ctx, typedef_owner_id(ctx, tdef)?, name)
}

/// Searches `owner_id`, then the traits it extends; `find` gets each one's consts and functions.
fn find_in_owner_chain(
    ctx: &ResolverCtx,
    owner_id: DefId,
    visited: &mut HashSet<DefId>,
    find: &impl Fn(&[DefId], &[DefId]) -> Option<DefId>,
) -> Option<DefId> {
    if !visited.insert(owner_id) {
        return None;
    }
    let (consts, functions, extends): (&[DefId], &[DefId], &[Ty]) =
        if let Some(d) = ctx.datatype(owner_id) {
            (&d.consts, &d.functions, &d.extends)
        } else if let Some(c) = ctx.class_decl(owner_id) {
            (&c.consts, &c.functions, &c.extends)
        } else if let Some(t) = ctx.trait_decl(owner_id) {
            (&t.consts, &t.functions, &t.extends)
        } else if let Some(n) = ctx.newtype(owner_id) {
            (&n.consts, &n.functions, &n.extends)
        } else {
            let o = ctx.opaque(owner_id)?;
            (&o.consts, &o.functions, &o.extends)
        };
    find(consts, functions).or_else(|| {
        extends.iter().find_map(|ext| {
            if let Ty::Trait { id: tid, .. } = ext {
                find_in_owner_chain(ctx, *tid, visited, find)
            } else {
                None
            }
        })
    })
}

fn lookup_const_by_owner(ctx: &ResolverCtx, owner_id: DefId, name: &str) -> Option<DefId> {
    find_in_owner_chain(ctx, owner_id, &mut HashSet::new(), &|consts, _| {
        consts
            .iter()
            .copied()
            .find(|cid| ctx.const_decl(*cid).is_some_and(|c| c.name == name))
    })
}

fn lookup_fn_by_owner(ctx: &ResolverCtx, owner_id: DefId, name: &str) -> Option<DefId> {
    find_in_owner_chain(ctx, owner_id, &mut HashSet::new(), &|_, functions| {
        functions
            .iter()
            .copied()
            .find(|fid| ctx.function(*fid).is_some_and(|f| f.name == name))
    })
}

pub(crate) fn lookup_const_on_ty(ctx: &ResolverCtx, ty: &Ty, name: &str) -> Option<DefId> {
    match ty.unwrap_subset_base() {
        Ty::Datatype { id, .. }
        | Ty::Class { id, .. }
        | Ty::Trait { id, .. }
        | Ty::Newtype { id, .. }
        | Ty::Opaque { id, .. } => lookup_const_by_owner(ctx, *id, name),
        Ty::TypeParam { id, .. } => ctx
            .program
            .type_param_bounds
            .get(id)?
            .iter()
            .find_map(|bound| lookup_const_on_ty(ctx, bound, name)),
        _ => None,
    }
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
    let mapping = type_param_mapping(tps, args);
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

pub(crate) fn extract_receiver_type_path(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    receiver: &Expr,
    allow_nested_member_ta: bool,
) -> (Option<Vec<String>>, Vec<Ty>) {
    match receiver {
        Expr::TypeAppliedIdent {
            ident, type_args, ..
        } => {
            let path = vec![ident.name.clone()];
            check_receiver_type_args(ctx, scope.mod_idx, &path, type_args.len(), ident.span);
            (Some(path), resolve_type_args(ctx, scope, type_args))
        }
        Expr::Member {
            receiver: inner_rec,
            member,
            type_args,
            ..
        } if allow_nested_member_ta && !type_args.is_empty() => {
            let path = try_extract_module_path(inner_rec).map(|mut p| {
                p.push(member.name.clone());
                p
            });
            if let Some(path) = &path {
                check_receiver_type_args(ctx, scope.mod_idx, path, type_args.len(), member.span);
            }
            (path, resolve_type_args(ctx, scope, type_args))
        }
        _ => (try_extract_module_path(receiver), Vec::new()),
    }
}

#[derive(Clone, Copy)]
struct MemberLookupSpec<'a> {
    mod_path: &'a [String],
    receiver_ta: &'a [Ty],
    member_name: &'a str,
    type_args: &'a [TypeExpr],
    span: Span,
    /// The name of the type that has the member.
    owner_span: Span,
    expected: Option<&'a Ty>,
}

fn resolve_typedef_const_ty(
    ctx: &mut ResolverCtx,
    tdef: &TypeDef,
    c: &crate::model::hir::ConstHir,
    receiver_ta: &[Ty],
    span: Span,
) -> (Ty, Vec<Ty>) {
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
        let owner_args = typedef_instance_ty(ctx, tdef, receiver_ta)
            .map_or_else(Vec::new, |ty| const_owner_args(ctx, &ty, c));
        return (c.ty.clone(), owner_args);
    }
    if receiver_ta.is_empty() && !ctx.included_files.contains(&span.file.source()) {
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
    let owner_ty = typedef_instance_ty(ctx, tdef, &actual);
    let owner_args = owner_ty
        .as_ref()
        .map_or_else(Vec::new, |oty| const_owner_args(ctx, oty, c));
    let ty = owner_ty
        .and_then(|oty| crate::passes::pretype::lookup_member_type_on_ty(ctx, &oty, &c.name))
        .unwrap_or_else(|| c.ty.substitute_params(&mapping));
    (ty, owner_args)
}

/// The type that `tdef<args>` names, with a fresh proxy for each missing argument.
fn typedef_instance_ty(ctx: &mut ResolverCtx, tdef: &TypeDef, args: &[Ty]) -> Option<Ty> {
    let (tps, generic) = match tdef {
        TypeDef::Datatype(id)
        | TypeDef::Class { id, .. }
        | TypeDef::Trait { id, .. }
        | TypeDef::Newtype { id, .. }
        | TypeDef::Opaque(id) => crate::passes::stmt_resolve::owner_type_info(ctx, *id)?,
        TypeDef::Subset(id) => {
            let s = ctx.subset(*id)?;
            (s.type_params.clone(), s.base.clone())
        }
        TypeDef::Synonym { params, rhs, .. } => (params.clone(), rhs.clone()),
    };
    let mapping: Vec<(u32, Ty)> = tps
        .iter()
        .enumerate()
        .map(|(i, tp)| {
            let arg = args
                .get(i)
                .cloned()
                .unwrap_or_else(|| ctx.unifier.fresh_proxy());
            (tp.id, arg)
        })
        .collect();
    Some(generic.substitute_params(&mapping))
}

fn resolve_typedef_member(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    tdef: &TypeDef,
    spec: MemberLookupSpec<'_>,
) -> Option<TypedExpr> {
    if let Some(dt_id) = typedef_datatype_id(ctx, tdef)
        && (ctx.module_reveals_datatype(scope.mod_idx, dt_id)
            || ctx.included_files.contains(&spec.span.file.source()))
        && let Some(dt) = ctx.datatype(dt_id)
        && let Some(cidx) = dt.ctors.iter().position(|c| c.name == spec.member_name)
    {
        let type_params = dt.type_params.clone();
        let ctor_params = dt.ctors[cidx].params.clone();
        let mut resolved_ta = resolve_type_args(ctx, scope, spec.type_args);
        if resolved_ta.is_empty() && !spec.receiver_ta.is_empty() {
            resolved_ta = spec.receiver_ta.to_vec();
        }
        let targs = choose_ctor_type_args(ctx, dt_id, &resolved_ta, spec.expected);
        let mapping = type_param_mapping(&type_params, &targs);
        let params_info: Vec<(LocalId, Option<&TypedExpr>)> = ctor_params
            .iter()
            .map(|p| (p.id, p.default.as_deref()))
            .collect();
        let mut slots: Vec<Option<TypedExpr>> = vec![None; params_info.len()];
        fill_default_arg_slots(ctx, None, None, &params_info, &mapping, &mut slots);
        let ctor_args: Vec<TypedExpr> = slots.into_iter().map_while(|s| s).collect();
        return Some(instantiate_ctor(
            ctx, dt_id, cidx, &targs, ctor_args, spec.span,
        ));
    }
    if let Some(cid) = lookup_const_in_typedef(ctx, tdef, spec.member_name)
        && let Some(c) = ctx.const_decl(cid).cloned()
    {
        let (ty, owner_args) =
            resolve_typedef_const_ty(ctx, tdef, &c, spec.receiver_ta, spec.owner_span);
        return Some(TypedExpr {
            kind: TypedExprKind::ConstRef(cid, c.name, None, owner_args),
            ty,
            span: spec.span,
        });
    }
    if let Some(fid) = lookup_fn_in_typedef(ctx, tdef, spec.member_name) {
        let resolved_ta = resolve_type_args(ctx, scope, spec.type_args);
        let owner_args = typedef_fn_owner_args(ctx, tdef, fid, spec.receiver_ta);
        return Some(resolve_fn_value_def_in_mod(
            ctx,
            None,
            fid,
            &owner_args,
            &resolved_ta,
            spec.span,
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
    if let Some(val) = ctx.lookup_qualified_value(
        target_mod,
        spec.member_name,
        last_name_span(spec.span, spec.member_name),
    ) {
        let resolved_ta = resolve_type_args(ctx, scope, spec.type_args);
        let mut res = resolve_value_def_in_mod(
            ctx,
            Some(target_mod),
            &val,
            &resolved_ta,
            spec.span,
            spec.expected,
        );
        res.ty = apply_import_opaque_substs(ctx, scope.mod_idx, target_mod, &res.ty);
        return Some(res);
    }
    if report_unknown_module_member(
        ctx,
        scope.mod_idx,
        target_mod,
        spec.mod_path,
        spec.member_name,
        spec.span,
    ) {
        return Some(err_expr(spec.span));
    }
    None
}

/// Applies the opaque substitutions of the imported module, then those of the importer.
fn apply_import_opaque_substs(
    ctx: &ResolverCtx,
    scope_mod: usize,
    target_mod: usize,
    ty: &Ty,
) -> Ty {
    let out = apply_mod_opaque_substs(ctx, target_mod, ty);
    if scope_mod == target_mod {
        out
    } else {
        apply_mod_opaque_substs(ctx, scope_mod, &out)
    }
}

/// The position of `name`, which is the last part of the expression at `span`.
fn last_name_span(span: Span, name: &str) -> Span {
    let length = u32::try_from(name.len()).unwrap_or_default();
    Span {
        start: span.end.saturating_sub(length).max(span.start),
        ..span
    }
}

/// Reports `name` as unresolved unless it can still name a type or a nested module.
fn report_unknown_module_member(
    ctx: &mut ResolverCtx,
    scope_mod: usize,
    target_mod: usize,
    mod_path: &[String],
    name: &str,
    span: Span,
) -> bool {
    let unknown = ctx.lookup_type_def(scope_mod, mod_path).is_none()
        && !ctx.modules[target_mod].submodules.contains_key(name)
        && !ctx.modules[target_mod].alias_imports.contains_key(name)
        && !ctx.included_files.contains(&span.file.source());
    if unknown {
        let position = last_name_span(span, name);
        ctx.error(position, format!("unresolved identifier: {name}"));
    }
    unknown
}

fn fn_arrow_kind(f: &crate::model::hir::FunctionHir) -> bayleaf_syntax::ArrowKind {
    arrow_kind(f.reads_star || !f.reads.is_empty(), !f.requires.is_empty())
}

fn arrow_kind(reads: bool, requires: bool) -> ArrowKind {
    if reads {
        ArrowKind::Total
    } else if requires {
        ArrowKind::Partial
    } else {
        ArrowKind::Pure
    }
}

fn resolve_fn_member_on_rec(
    ctx: &mut ResolverCtx,
    rec: TypedExpr,
    fid: DefId,
    rec_ta: &[Ty],
    span: Span,
) -> Option<TypedExpr> {
    let f = ctx.function(fid)?;
    let tp_ids: Vec<u32> = f.type_params.iter().map(|tp| tp.id).collect();
    let mut mapping: Vec<(u32, Ty)> = Vec::new();
    if let Some(owner_id) = f.enclosing_datatype {
        let owner_tps = owner_type_param_ids(ctx, owner_id);
        for (idx, tp_id) in owner_tps.into_iter().enumerate() {
            let arg = rec_ta
                .get(idx)
                .cloned()
                .unwrap_or_else(|| ctx.unifier.fresh_proxy());
            mapping.push((tp_id, arg));
        }
    }
    let owner_args = mapping.iter().map(|(_, t)| t.clone()).collect();
    for tp_id in tp_ids {
        mapping.push((tp_id, ctx.unifier.fresh_proxy()));
    }
    let f = ctx.function(fid)?;
    let arrow = Ty::Arrow {
        kind: fn_arrow_kind(f),
        params: f
            .params
            .iter()
            .map(|p| p.ty.substitute_params(&mapping))
            .collect(),
        ret: Box::new(f.return_ty.substitute_params(&mapping)),
    };
    Some(TypedExpr {
        kind: TypedExprKind::FunctionCall {
            at_label: None,
            func: fid,
            owner_args,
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
    if !ctx.module_reveals_datatype(scope.mod_idx, *id)
        && !ctx.included_files.contains(&span.file.source())
    {
        return None;
    }
    datatype_member(*id, ctx.datatype(*id)?, args, rec, member_name, span)
}

/// A `Ctor?` discriminator or a destructor of datatype `id` applied to `rec`.
fn datatype_member(
    id: DefId,
    dt: &crate::model::hir::DatatypeHir,
    args: &[Ty],
    rec: &TypedExpr,
    name: &str,
    span: Span,
) -> Option<TypedExpr> {
    if let Some(ctor_name) = name.strip_suffix('?')
        && let Some(cidx) = dt.ctors.iter().position(|c| c.name == ctor_name)
    {
        return Some(TypedExpr {
            kind: TypedExprKind::DatatypeDiscriminator {
                receiver: Box::new(rec.clone()),
                datatype: id,
                ctor_idx: cidx,
            },
            ty: Ty::Bool,
            span,
        });
    }
    let field = dt
        .ctors
        .iter()
        .find_map(|c| c.params.iter().find(|p| p.name == name))?;
    Some(TypedExpr {
        kind: TypedExprKind::DatatypeDestructor {
            receiver: Box::new(rec.clone()),
            datatype: id,
            field_name: name.to_owned(),
        },
        ty: field
            .ty
            .substitute_params(&type_param_mapping(&dt.type_params, args)),
        span,
    })
}

fn implicit_lambda_receiver(scope: &LocalScope, rec: &TypedExpr) -> bool {
    matches!(rec.kind, TypedExprKind::Local(id, _) if scope.implicit_lambda_parameters.contains(&id))
}

/// Member resolution sees constraints that have already been generated
/// in the lambda, not the enclosing arrow type or a later binder use.
fn unresolved_lambda_receiver(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    rec: &TypedExpr,
    ty: &Ty,
    span: Span,
) -> bool {
    if matches!(ty, Ty::Proxy(_)) && implicit_lambda_receiver(scope, rec) {
        ctx.error(
            span,
            "type of the receiver is not fully determined at this program point",
        );
        return true;
    }
    false
}

fn resolve_member_on_resolved_rec(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    rec: TypedExpr,
    member_name: &str,
    span: Span,
) -> TypedExpr {
    let mut rec_ty = ctx.unifier.resolve(&rec.ty);
    if let Ty::Proxy(id) = rec_ty
        && ctx.unifier.default_number(id) == Some(Ty::Real)
    {
        let _ = ctx.unifier.unify(&rec_ty, &Ty::Real);
        rec_ty = Ty::Real;
    }
    if matches!(rec_ty, Ty::Proxy(_)) {
        let member = ctx
            .member_tokens
            .get(&span)
            .copied()
            .unwrap_or_else(|| last_name_span(span, member_name));
        if unresolved_lambda_receiver(ctx, scope, &rec, &rec_ty, member) {
            return err_expr(span);
        }
    }
    let base_rec_ty = rec_ty.unwrap_newtype_and_subset_base().clone();

    if let Some(res) = resolve_builtin_member(&rec, &base_rec_ty, member_name, span) {
        return res;
    }
    if let Some(res) = resolve_dt_member_on_rec(ctx, scope, &rec, &base_rec_ty, member_name, span) {
        return res;
    }
    if let Some(c) = const_member(ctx, &rec, &rec_ty, member_name, span) {
        return c;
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
        crate::passes::pretype::lookup_member_type_on_ty(ctx, &rec_ty, member_name)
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
    if let Expr::Ident(id) = receiver
        && scope.lookup(&id.name).is_none()
        && let Some(kind) = fp_kind_from_name(&id.name)
        && let Some(fc) = crate::model::hir::FpConst::from_name(member_name)
    {
        return TypedExpr {
            kind: TypedExprKind::FpConst(kind, fc),
            ty: kind.ty(),
            span,
        };
    }
    let (type_path_opt, receiver_ta) = extract_receiver_type_path(ctx, scope, receiver, true);
    if let Some(mod_path) = type_path_opt {
        let shadowed_by_local = mod_path.len() == 1 && scope.lookup(&mod_path[0]).is_some();
        if !shadowed_by_local {
            let spec = MemberLookupSpec {
                mod_path: &mod_path,
                receiver_ta: &receiver_ta,
                member_name,
                type_args,
                span,
                owner_span: match receiver {
                    Expr::Member { member, .. } => member.span,
                    _ => receiver.span(),
                },
                expected,
            };
            if let Some(tdef) = ctx.lookup_type_def(scope.mod_idx, &mod_path)
                && let Some(res) = resolve_typedef_member(ctx, scope, &tdef, spec)
            {
                return res;
            }
            if let Some(raw_target_mod) = ctx.visible_module_path(scope.mod_idx, &mod_path)
                && let Some(res) = resolve_module_member(ctx, scope, raw_target_mod, &spec)
            {
                return res;
            }
        }
    }

    let rec = resolve_expr(ctx, scope, receiver, None);
    resolve_member_on_resolved_rec(ctx, scope, rec, member_name, span)
}

fn obj_field_ty() -> Ty {
    Ty::Tuple(vec![Ty::Object { nullable: false }, Ty::Field])
}

/// `set<ty>` for a location taken over a collection of objects, else `ty`.
fn set_if(is_coll: bool, ty: Ty) -> Ty {
    if is_coll { Ty::Set(Box::new(ty)) } else { ty }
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
        let local = scope
            .lookup(&fid.name)
            .filter(|b| !(scope.in_requires && scope.return_vars.iter().any(|r| r.id == b.id)));
        let Some(local) = local else {
            ctx.error(
                span,
                format!("locals`{} is not defined in this scope", fid.name),
            );
            return Some(err_expr(span));
        };
        return Some(TypedExpr {
            kind: TypedExprKind::MemLoc {
                receiver: None,
                field: Some(format!("locals`{}", fid.name)),
                // Methods can have variables of the same name.
                indices: vec![TypedExpr {
                    kind: TypedExprKind::Local(local.id, fid.name.clone()),
                    ty: local.ty.clone(),
                    span,
                }],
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
    let ty = set_if(is_coll, obj_field_ty());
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
    let ty = set_if(is_coll, obj_field_ty());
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

/// Checks that `field` in the frame of `span` is a field of the objects that the frame gives.
fn check_frame_field(ctx: &mut ResolverCtx, receiver: &Ty, field: &Ident, span: Span) {
    let object = objects_of_frame(ctx, receiver);
    let name = &field.name;
    match object.unwrap_newtype_and_subset_base() {
        Ty::Class { id, .. } | Ty::Trait { id, .. } => match find_member(ctx, *id, name) {
            Some(MemberKind::Field | MemberKind::Constant) => {}
            Some(MemberKind::Callable) => {
                let mut nullable = object.unwrap_newtype_and_subset_base().clone();
                if let Ty::Class { nullable, .. } | Ty::Trait { nullable, .. } = &mut nullable {
                    *nullable |= !ctx.type_system_refresh;
                }
                ctx.error(
                    span,
                    format!("member {name} in type {nullable} does not refer to a field"),
                );
            }
            None => {
                let owner = ctx.class_decl(*id).map(|class| ("class", &class.name));
                let owner = owner.or_else(|| ctx.trait_decl(*id).map(|t| ("trait", &t.name)));
                if let Some((kind, owner)) = owner {
                    let message = format!("member '{name}' does not exist in {kind} '{owner}'");
                    ctx.error(span, message);
                }
            }
        },
        Ty::Object { .. } => ctx.error(
            span,
            format!("member '{name}' does not exist in trait 'object'"),
        ),
        Ty::Array { .. } | Ty::Proxy(_) | Ty::Error => {}
        // The check of the frame reports these types.
        Ty::Datatype { .. } if ctx.type_system_refresh => {}
        other if ctx.type_system_refresh => {
            let kind = if matches!(other, Ty::TypeParam { .. }) {
                "type parameter"
            } else {
                "type"
            };
            let message = format!("member '{name}' does not exist in {kind} '{other}'");
            ctx.error(span, message);
        }
        _ => ctx.error(
            span,
            "type of the receiver is not fully determined at this program point",
        ),
    }
}

enum MemberKind {
    Field,
    Constant,
    Callable,
}

/// The kind of the member `name` of a class or trait, or `None` if there is no such member.
fn find_member(ctx: &ResolverCtx, owner: DefId, name: &str) -> Option<MemberKind> {
    let (fields, consts, functions, methods, extends) = if let Some(class) = ctx.class_decl(owner) {
        if class.is_iterator && name.starts_with('_') {
            return Some(MemberKind::Field);
        }
        (
            &class.fields,
            &class.consts,
            &class.functions,
            &class.methods,
            &class.extends,
        )
    } else {
        let decl = ctx.trait_decl(owner)?;
        (
            &decl.fields,
            &decl.consts,
            &decl.functions,
            &decl.methods,
            &decl.extends,
        )
    };
    let is_const = |id: &DefId| ctx.const_decl(*id).is_some_and(|c| c.name == name);
    let is_function = |id: &DefId| ctx.function(*id).is_some_and(|f| f.name == name);
    let is_method = |id: &DefId| ctx.method(*id).is_some_and(|m| m.name == name);
    if fields.iter().any(|f| f.name == name) {
        return Some(MemberKind::Field);
    }
    if consts.iter().any(is_const) {
        return Some(MemberKind::Constant);
    }
    if functions.iter().any(is_function) || methods.iter().any(is_method) {
        return Some(MemberKind::Callable);
    }
    (extends.iter()).find_map(|parent| match parent.unwrap_newtype_and_subset_base() {
        Ty::Trait { id, .. } => find_member(ctx, *id, name),
        _ => None,
    })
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
        if let Some(field) = field {
            check_frame_field(ctx, &rec_ty, field, span);
        }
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
    if !ctx.type_system_refresh {
        // Dafny gives the position of the name or of the bracket after the backtick.
        let position = field.map_or_else(
            || Span {
                start: r_rec.span.end.saturating_add(1),
                ..span
            },
            |field| field.span,
        );
        ctx.error(position, "Requires --type-system-refresh to resolve");
        return TypedExpr {
            kind: TypedExprKind::MemLoc {
                receiver: Some(Box::new(r_rec)),
                field: None,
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
    let ty = set_if(is_coll, Ty::Object { nullable: true });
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
    let this = Expr::This(span);
    let rec = match receiver {
        Some(rec) => rec,
        None if !ctx.referrers && scope.this_binding.is_some() => &this,
        None => return resolve_memloc_bare_field(ctx, scope, field, span),
    };
    if let Some(special) = resolve_memloc_locals_or_method(ctx, scope, rec, field, span) {
        return special;
    }
    let r_rec = resolve_expr(ctx, scope, rec, None);
    resolve_memloc_on_resolved_rec(ctx, scope, r_rec, field, indices, span)
}

fn check_memloc_field_on_ty(ctx: &ResolverCtx, ty: &Ty, name: &str) -> Option<String> {
    let (decl_kind, decl_name, fields, consts, functions, extends) =
        match ty.unwrap_newtype_and_subset_base() {
            Ty::Class { id, .. } => {
                let cl = ctx.class_decl(*id)?;
                (
                    "class",
                    &cl.name,
                    &cl.fields,
                    &cl.consts,
                    &cl.functions,
                    &cl.extends,
                )
            }
            Ty::Trait { id, .. } => {
                let tr = ctx.trait_decl(*id)?;
                (
                    "trait",
                    &tr.name,
                    &tr.fields,
                    &tr.consts,
                    &tr.functions,
                    &tr.extends,
                )
            }
            _ => return None,
        };
    if fields.iter().any(|f| f.name == name) {
        return None;
    }
    if let Some(c) = consts
        .iter()
        .filter_map(|cid| ctx.const_decl(*cid))
        .find(|c| c.name == name)
    {
        return c
            .is_static
            .then(|| "static fields are not memory locations".to_owned());
    }
    if functions
        .iter()
        .any(|fid| ctx.function(*fid).is_some_and(|f| f.name == name))
    {
        return Some("Expected constant or mutable field reference, but got function".to_owned());
    }
    if extends
        .iter()
        .any(|ext| check_memloc_field_on_ty(ctx, ext, name).is_none())
    {
        return None;
    }
    Some(format!(
        "member '{name}' does not exist in {decl_kind} '{decl_name}'"
    ))
}

/// `m.Keys`, `m.Values` or `m.Items`: a `set` for a `map`, an `iset` for an `imap`.
fn map_member(
    rec: &TypedExpr,
    map_ty: &Ty,
    member: MapMemberKind,
    elem: Box<Ty>,
    span: Span,
) -> TypedExpr {
    let ty = if matches!(map_ty, Ty::Map(_, _)) {
        Ty::Set(elem)
    } else {
        Ty::ISet(elem)
    };
    TypedExpr {
        kind: TypedExprKind::MapMember {
            receiver: Box::new(rec.clone()),
            member,
        },
        ty,
        span,
    }
}

fn resolve_builtin_member(
    rec: &TypedExpr,
    base_rec_ty: &Ty,
    member_name: &str,
    span: Span,
) -> Option<TypedExpr> {
    match (base_rec_ty, member_name) {
        (Ty::Fp32, name) => crate::model::hir::FpOp::from_instance_name(name).map(|op| TypedExpr {
            kind: TypedExprKind::FpBuiltin(crate::model::hir::FpKind::Fp32, op, vec![rec.clone()]),
            ty: Ty::Bool,
            span,
        }),
        (Ty::Fp64, name) => crate::model::hir::FpOp::from_instance_name(name).map(|op| TypedExpr {
            kind: TypedExprKind::FpBuiltin(crate::model::hir::FpKind::Fp64, op, vec![rec.clone()]),
            ty: Ty::Bool,
            span,
        }),
        (Ty::Real, "Floor") => Some(TypedExpr {
            kind: TypedExprKind::RealFloor(Box::new(rec.clone())),
            ty: Ty::Int,
            span,
        }),
        (Ty::Map(k, _) | Ty::IMap(k, _), "Keys") => Some(map_member(
            rec,
            base_rec_ty,
            MapMemberKind::Keys,
            k.clone(),
            span,
        )),
        (Ty::Map(_, v) | Ty::IMap(_, v), "Values") => Some(map_member(
            rec,
            base_rec_ty,
            MapMemberKind::Values,
            v.clone(),
            span,
        )),
        (Ty::Map(k, v) | Ty::IMap(k, v), "Items") => Some(map_member(
            rec,
            base_rec_ty,
            MapMemberKind::Items,
            Box::new(Ty::Tuple(vec![(**k).clone(), (**v).clone()])),
            span,
        )),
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

/// Dafny reports the errors about a function value in a call at that value.
fn report_at_callee(call: &mut TypedExpr, callee: Span) {
    if let TypedExprKind::Apply { callee: value, .. } = &mut call.kind
        && value.span == call.span
    {
        value.span = callee;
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
    let mut call = resolve_any_call(ctx, scope, callee, type_args, args, span, expected);
    report_at_callee(&mut call, bayleaf_syntax::expr_span(callee));
    call
}

#[allow(clippy::too_many_lines)]
fn resolve_any_call(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    callee: &Expr,
    type_args: &[TypeExpr],
    args: &[Expr],
    span: Span,
    expected: Option<&Ty>,
) -> TypedExpr {
    let resolved_ta = resolve_type_args(ctx, scope, type_args);

    match callee {
        Expr::Ident(id) if id.name == "multiset" && args.len() == 1 => {
            let inner = resolve_expr(ctx, scope, &args[0], None);
            let elem_ty = collection_elem_ty(ctx, &inner.ty);
            let resolved_exp = expected.map(|t| ctx.unifier.resolve(t));
            let out_ty = newtype_over(resolved_exp.as_ref(), |b| matches!(b, Ty::MultiSet(_)))
                .unwrap_or_else(|| Ty::MultiSet(Box::new(elem_ty)));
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
            let Some(arg) = args.first() else {
                return err_expr(span);
            };
            let mut operand = resolve_expr(ctx, scope, arg, None);
            if let TypedExprKind::Local(id, _) = &mut operand.kind {
                *id = id.tracker();
                operand.ty = Ty::Bool;
            }
            TypedExpr {
                kind: TypedExprKind::Assigned(Box::new(operand)),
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
                owner_args: &[],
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
        } => {
            if let Expr::Ident(id) = receiver.as_ref()
                && scope.lookup(&id.name).is_none()
                && let Some(kind) = fp_kind_from_name(&id.name)
                && let Some(op) = crate::model::hir::FpOp::from_static_name(&member.name)
            {
                let want = kind.ty();
                if args.len() != op.arity() {
                    ctx.error(
                        *callee_span,
                        format!(
                            "wrong number of arguments to {}.{} (expected {}, got {})",
                            kind.as_str(),
                            member.name,
                            op.arity(),
                            args.len()
                        ),
                    );
                }
                let r_args: Vec<TypedExpr> = args
                    .iter()
                    .map(|a| resolve_expr(ctx, scope, a, Some(&want)))
                    .collect();
                return TypedExpr {
                    kind: TypedExprKind::FpBuiltin(kind, op, r_args),
                    ty: op.return_ty(kind),
                    span,
                };
            }
            resolve_member_call_expr(
                ctx,
                scope,
                receiver,
                member,
                *callee_span,
                CallTargetSpec {
                    target_mod: None,
                    receiver: None,
                    owner_args: &[],
                    type_args: &resolved_ta,
                    args,
                    span,
                    expected,
                },
            )
        }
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
            let owner_args = self_owner_args(ctx, owner_id, fid);
            return Some(resolve_call_target(
                ctx,
                scope,
                &ValueDef::Function(fid),
                CallTargetSpec {
                    owner_args: &owner_args,
                    ..spec
                },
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
    let val = ctx.lookup_bare_value(scope.mod_idx, &id.name, id.span)?;
    if matches!(val, ValueDef::Module(_)) {
        let message = format!("name of module ({}) is used as a function", id.name);
        // The position is the parenthesis after the name.
        let position = Span {
            start: id.span.end,
            ..id.span
        };
        ctx.error(position, message);
        return Some(err_expr(spec.span));
    }
    Some(resolve_call_target(ctx, scope, &val, spec))
}

fn resolve_this_ident_call(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    this_ty: &Ty,
    id: &Ident,
    spec: &CallTargetSpec<'_>,
) -> Option<TypedExpr> {
    let base_this_ty = this_ty.unwrap_newtype_and_subset_base().clone();
    let this_expr = || TypedExpr {
        kind: TypedExprKind::This,
        ty: this_ty.clone(),
        span: id.span,
    };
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
                left: Box::new(this_expr()),
                right: Box::new(r_arg),
            },
            ty: base_this_ty,
            span: spec.span,
        });
    }
    let mut visited = HashSet::new();
    if let Some((fid, owner_args)) = lookup_fn_on_ty(ctx, this_ty, &id.name, &mut visited) {
        // A static member found through the enclosing type has no implicit
        // receiver. Keep its owner arguments without inventing a use of this.
        // An explicit receiver still goes through resolve_member_call_expr.
        let receiver = ctx
            .function(fid)
            .filter(|f| !f.is_static)
            .map(|_| this_expr());
        return Some(resolve_call_target(
            ctx,
            scope,
            &ValueDef::Function(fid),
            CallTargetSpec {
                target_mod: None,
                receiver,
                owner_args: &owner_args,
                type_args: spec.type_args,
                args: spec.args,
                span: spec.span,
                expected: spec.expected,
            },
        ));
    }
    if let Some(raw_member_ty) =
        crate::passes::pretype::lookup_member_type_on_ty(ctx, this_ty, &id.name)
    {
        let member_ty =
            apply_mod_opaque_substs(ctx, scope.mod_idx, &ctx.unifier.resolve(&raw_member_ty));
        if let Ty::Arrow { params, ret, .. } = member_ty.unwrap_subset_base().clone() {
            let member = const_member(ctx, &this_expr(), this_ty, &id.name, spec.span).map_or_else(
                || TypedExprKind::FieldRead {
                    receiver: Box::new(this_expr()),
                    owner: lookup_field_owner_on_ty(ctx, this_ty, &id.name),
                    field: id.name.clone(),
                },
                |c| c.kind,
            );
            let field_callee = TypedExpr {
                kind: member,
                ty: member_ty,
                span: spec.span,
            };
            let r_args =
                resolve_args_against(ctx, scope, &Callee::application(), spec.args, &params);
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
                && let Some(dt) = ctx.datatype(dt_id)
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
                let owner_args = typedef_fn_owner_args(ctx, &tdef, fid, &receiver_ta);
                return resolve_call_target(
                    ctx,
                    scope,
                    &ValueDef::Function(fid),
                    CallTargetSpec {
                        owner_args: &owner_args,
                        ..spec
                    },
                );
            }
        }
        if !shadowed_by_local
            && let Some(raw_target_mod) = ctx.visible_module_path(scope.mod_idx, &mod_path)
        {
            let target_mod = ctx.effective_mod_view(scope.mod_idx, raw_target_mod);
            if let Some(val) = ctx.lookup_qualified_value(target_mod, &member.name, member.span) {
                let mut res = resolve_call_target_in_mod(
                    ctx,
                    scope,
                    &val,
                    CallTargetSpec {
                        target_mod: Some(target_mod),
                        ..spec
                    },
                );
                res.ty = apply_import_opaque_substs(ctx, scope.mod_idx, target_mod, &res.ty);
                return res;
            }
            if report_unknown_module_member(
                ctx,
                scope.mod_idx,
                target_mod,
                &mod_path,
                &member.name,
                callee_span,
            ) {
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
        let r_args = resolve_args_against(ctx, scope, &Callee::application(), args, params);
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
    if unresolved_lambda_receiver(ctx, scope, &rec, &rec_ty, member.span) {
        return err_expr(spec.span);
    }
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
                owner_args: &[],
                type_args: spec.type_args,
                args: spec.args,
                span: spec.span,
                expected: spec.expected,
            },
        );
    }
    if let Some(raw_member_ty) =
        crate::passes::pretype::lookup_member_type_on_ty(ctx, &rec_ty, &member.name)
    {
        let member_ty =
            apply_mod_opaque_substs(ctx, scope.mod_idx, &ctx.unifier.resolve(&raw_member_ty));
        if let Ty::Arrow { params, ret, .. } = member_ty.unwrap_subset_base().clone() {
            let member_callee =
                resolve_member_on_resolved_rec(ctx, scope, rec, &member.name, callee_span);
            let r_args =
                resolve_args_against(ctx, scope, &Callee::application(), spec.args, &params);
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
            callee_span,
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
    let (args, tps, extends) = match ty.unwrap_subset_base() {
        Ty::Datatype { id, args, .. } => {
            if *id == target_id {
                return Some(args.clone());
            }
            let d = ctx.datatype(*id)?;
            (args, &d.type_params, &d.extends)
        }
        Ty::Class { id, args, .. } => {
            if *id == target_id {
                return Some(args.clone());
            }
            let c = ctx.class_decl(*id)?;
            (args, &c.type_params, &c.extends)
        }
        Ty::Trait { id, args, .. } => {
            if *id == target_id {
                return Some(args.clone());
            }
            if !visited.insert(*id) {
                return None;
            }
            let t = ctx.trait_decl(*id)?;
            (args, &t.type_params, &t.extends)
        }
        Ty::Opaque { id, args, .. } => {
            if *id == target_id {
                return Some(args.clone());
            }
            let o = ctx.opaque(*id)?;
            (args, &o.type_params, &o.extends)
        }
        // The type `Ty::Newtype` does not carry type arguments.
        Ty::Newtype { id, base, .. } => {
            if *id == target_id {
                return Some(Vec::new());
            }
            return ctx
                .newtype(*id)?
                .extends
                .iter()
                .chain([base.as_ref()])
                .find_map(|t| project_owner_type_args_inner(ctx, t, target_id, visited));
        }
        Ty::TypeParam { id, .. } => {
            return ctx
                .program
                .type_param_bounds
                .get(id)?
                .iter()
                .find_map(|t| project_owner_type_args_inner(ctx, t, target_id, visited));
        }
        _ => return None,
    };
    let map = type_param_mapping(tps, args);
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
    /// Arguments of the type parameters of the type that declares the target, when there is no
    /// receiver. A missing argument is inferred.
    owner_args: &'a [Ty],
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
    enclosing_datatype: Option<DefId>,
    tp_ids: &[u32],
    receiver: Option<&TypedExpr>,
    owner_args: &[Ty],
    targs: &[Ty],
) -> Vec<(u32, Ty)> {
    let mut mapping: Vec<(u32, Ty)> = Vec::new();
    if let Some(owner_id) = enclosing_datatype {
        let owner_tps = owner_type_param_ids(ctx, owner_id);
        let rec_args: Vec<Ty> = receiver.map_or_else(
            || owner_args.to_vec(),
            |rec| {
                let rty = ctx.unifier.resolve(&rec.ty);
                project_owner_type_args(ctx, &rty, owner_id).unwrap_or_default()
            },
        );
        for (idx, tp_id) in owner_tps.into_iter().enumerate() {
            let arg_ty = rec_args
                .get(idx)
                .cloned()
                .unwrap_or_else(|| ctx.unifier.fresh_proxy());
            mapping.push((tp_id, arg_ty));
        }
    }
    mapping.extend(tp_ids.iter().copied().zip(targs.iter().cloned()));
    mapping
}

/// The type arguments that Dafny infers for a call. Unification gives each type parameter the type
/// of the first argument; here it gets a common supertype of all of them. For example, `T` is `C?`
/// in `Same(c, null)` with `predicate Same<T>(a: T, b: T)`.
///
/// A `nat` stays a `nat`, as in Dafny: an argument that can be negative is an error.
pub(crate) fn widen_type_args(
    ctx: &mut ResolverCtx,
    tp_ids: &[u32],
    params: &[Ty],
    args: &[TypedExpr],
    targs: &[Ty],
) -> Vec<Ty> {
    let null_ty = Ty::Object { nullable: true };
    let arg_tys: Vec<Ty> = args.iter().map(|a| ctx.unifier.resolve(&a.ty)).collect();
    let mut out = Vec::with_capacity(targs.len());
    for (tp, targ) in tp_ids.iter().zip(targs) {
        let mut cur = ctx.unifier.resolve(targ);
        if !matches!(targ, Ty::Proxy(_)) {
            // The context gives the type, so each argument must have it.
            out.push(cur);
            continue;
        }
        if let Some(fixed) = fixed_type_arg(ctx, *tp, params, &arg_tys) {
            out.push(fixed);
            continue;
        }
        let direct = |p: &Ty| matches!(p, Ty::TypeParam { id, .. } if id == tp);
        if ctx.type_system_refresh
            && matches!(cur, Ty::Nat | Ty::Subset { .. })
            && matches!(cur.unwrap_subset_base(), Ty::Int | Ty::Nat | Ty::Real)
            && !params.iter().any(|p| !direct(p) && ty_mentions_tp(p, *tp))
        {
            // A literal and a declared subset have their base type in
            // common. An invariant argument must retain its exact type.
            let base = without_constraints(&cur);
            if params
                .iter()
                .zip(args)
                .any(|(p, a)| direct(p) && inferred_type(ctx, a) == base)
            {
                cur = base;
            }
        }
        for ((p, a), a_ty) in params.iter().zip(args).zip(&arg_tys) {
            if !direct(p) {
                // `Cons(n, tail)` with a `nat` and a `Stream<int>` is a `Stream<int>`.
                if matches!(cur, Ty::Nat)
                    && ty_mentions_tp(p, *tp)
                    && p.substitute_params(&[(*tp, Ty::Int)]) == *a_ty
                    && supplies_lower_bound(ctx, *tp, p, a_ty)
                {
                    cur = Ty::Int;
                }
                continue;
            }
            if matches!(a.kind, TypedExprKind::Null) {
                if matches!(cur, Ty::Proxy(_)) {
                    let _ = ctx.unifier.unify(&cur, &null_ty);
                    cur = null_ty.clone();
                } else {
                    cur = into_nullable(cur);
                }
            } else if cur.unwrap_subset_base() != a_ty.unwrap_subset_base()
                && !is_int_or_nat(&cur)
                && !ty_has_proxy(&cur)
                && !ty_has_proxy(a_ty)
            {
                let is_nullable = is_nullable_ref(&cur) || is_nullable_ref(a_ty);
                cur = common_supertype(&ctx.program, &cur, a_ty).unwrap_or(cur);
                if is_nullable {
                    cur = into_nullable(cur);
                }
            }
        }
        out.push(cur);
    }
    out
}

fn inferred_args(ctx: &ResolverCtx, targs: &[Ty]) -> Vec<Ty> {
    targs.iter().map(|t| ctx.unifier.resolve(t)).collect()
}

/// Under legacy `--type-system-refresh=false`, in `Ap(F, null)` with a function `F` that takes a
/// `C` and `Ap<T>(f: T -> int, x: T)`, the type argument is `C?`. Dafny then has no obligation for
/// `F`, so `F` gets the type `C? -> int`.
fn accept_null(tp_ids: &[u32], params: &[Ty], args: &mut [TypedExpr], targs: &[Ty]) {
    for (tp, targ) in tp_ids.iter().zip(targs) {
        let is_param = |ty: &Ty| matches!(ty, Ty::TypeParam { id, .. } if id == tp);
        let nullable = into_nullable(targ.clone());
        let mut pairs = params.iter().zip(args.iter());
        if nullable == *targ
            || !pairs.any(|(param, arg)| is_param(param) && matches!(arg.kind, TypedExprKind::Null))
        {
            continue;
        }
        for (param, arg) in params.iter().zip(args.iter_mut()) {
            if let (
                Ty::Arrow {
                    params: formals, ..
                },
                Ty::Arrow { params: own, .. },
            ) = (param, &mut arg.ty)
            {
                for (_, own) in (formals.iter().zip(own)).filter(|(formal, _)| is_param(formal)) {
                    *own = nullable.clone();
                }
            }
        }
    }
}

fn mentions_invariant_tp(ty: &Ty, tp_ids: &[u32]) -> bool {
    match ty {
        Ty::Class { args, .. } | Ty::Trait { args, .. } => args
            .iter()
            .any(|arg| tp_ids.iter().any(|id| ty_mentions_tp(arg, *id))),
        Ty::Array { elem, .. } => tp_ids.iter().any(|id| ty_mentions_tp(elem, *id)),
        _ => {
            let mut found = false;
            ty.for_each_child(&mut |child| found |= mentions_invariant_tp(child, tp_ids));
            found
        }
    }
}

fn is_int_or_nat(ty: &Ty) -> bool {
    matches!(ty.unwrap_subset_base(), Ty::Int | Ty::Nat)
}

/// `C?` for `C`. Each other type stays the same.
fn into_nullable(ty: Ty) -> Ty {
    match ty {
        Ty::Class { id, name, args, .. } => Ty::Class {
            id,
            name,
            args,
            nullable: true,
        },
        Ty::Trait { id, name, args, .. } => Ty::Trait {
            id,
            name,
            args,
            nullable: true,
        },
        Ty::Array { dims, elem, .. } => Ty::Array {
            dims,
            elem,
            nullable: true,
        },
        Ty::Object { .. } => Ty::Object { nullable: true },
        other => other,
    }
}

#[allow(clippy::too_many_lines)]
fn resolve_fn_call_target_in_mod(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    fid: DefId,
    spec: CallTargetSpec<'_>,
) -> TypedExpr {
    let Some(f) = ctx.function(fid) else {
        return err_expr(spec.span);
    };
    // Copy only the signature: `f` also owns the specs and the body.
    let enclosing_datatype = f.enclosing_datatype;
    let tp_ids: Vec<u32> = f.type_params.iter().map(|tp| tp.id).collect();
    let params = f.params.clone();
    let return_ty = f.return_ty.clone();
    let kind = function_kind(f.kind);
    let targs: Vec<Ty> = if spec.type_args.is_empty() {
        tp_ids.iter().map(|_| ctx.unifier.fresh_proxy()).collect()
    } else {
        spec.type_args.to_vec()
    };
    let mapping = build_fn_call_type_mapping(
        ctx,
        enclosing_datatype,
        &tp_ids,
        spec.receiver.as_ref(),
        spec.owner_args,
        &targs,
    );
    let (osubst, p_osubst) = collect_mod_opaque_substs(ctx, spec.target_mod, scope.mod_idx);
    let sig_mod = spec.target_mod.unwrap_or(scope.mod_idx);
    let export_sig = ctx.export_fn_sigs.get(&(sig_mod, fid)).cloned();
    let subst_params: Vec<VarDeclHir> = params
        .into_iter()
        .enumerate()
        .map(|(i, mut cp)| {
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
    let raw_ret = export_sig.map_or(return_ty, |(_, er)| er);
    let raw_ret = ctx.unifier.resolve(&raw_ret);
    let instantiate_ret = |mapping: &[(u32, Ty)]| {
        let mut ret_ty = raw_ret.substitute_params(mapping);
        if !osubst.is_empty() {
            ret_ty = ret_ty.substitute_opaques(&osubst);
        }
        if !p_osubst.is_empty() {
            ret_ty = ret_ty.substitute_param_opaques(&p_osubst);
        }
        ret_ty
    };
    let ret_ty = instantiate_ret(&mapping);
    let has_invariant_param = !ctx.type_system_refresh
        && spec.type_args.is_empty()
        && subst_params
            .iter()
            .any(|p| mentions_invariant_tp(&p.ty, &tp_ids));
    let infer_number = spec.type_args.is_empty()
        && matches!(&raw_ret, Ty::TypeParam { id, .. } if tp_ids.contains(id))
        && subst_params.iter().any(|p| p.ty == raw_ret)
        && spec.expected.is_some_and(|ty| {
            matches!(ty, Ty::Nat | Ty::Subset { .. })
                && matches!(ty.unwrap_subset_base(), Ty::Nat | Ty::Int | Ty::Real)
        });
    if let Some(exp) = spec.expected
        && !has_invariant_param
        && !infer_number
    {
        let _ = ctx.unifier.unify(&ret_ty, exp);
    }
    let mut r_args = resolve_positional_or_named_args_in_mod(
        ctx,
        scope,
        spec.target_mod,
        spec.receiver.as_ref(),
        kind,
        &subst_params,
        &mapping,
        spec.args,
    );
    if infer_number
        && let Some(exp) = spec.expected
        && !has_invariant_param
    {
        let hint = super::local_types::call_result_hint(ctx, &ret_ty, exp);
        let _ = ctx.unifier.unify(&ret_ty, &hint);
    }
    let own_start = mapping.len() - tp_ids.len().min(targs.len());
    let owner_args: Vec<Ty> = mapping[..own_start]
        .iter()
        .map(|(_, t)| ctx.unifier.resolve(t))
        .collect();
    let inferred: Vec<Ty> = targs.iter().map(|t| ctx.unifier.resolve(t)).collect();
    let (final_targs, final_ret) = if spec.type_args.is_empty() {
        let param_tys: Vec<Ty> = subst_params.iter().map(|p| p.ty.clone()).collect();
        if !ctx.type_system_refresh {
            accept_null(&tp_ids, &param_tys, &mut r_args, &inferred);
        }
        let widened = widen_type_args(ctx, &tp_ids, &param_tys, &r_args, &targs);
        let ret_ty = if widened == inferred {
            ret_ty
        } else {
            let mut wide_mapping = mapping[..own_start].to_vec();
            wide_mapping.extend(tp_ids.iter().copied().zip(widened.iter().cloned()));
            instantiate_ret(&wide_mapping)
        };
        (widened, ctx.unifier.resolve(&ret_ty))
    } else {
        ctx.explicit_type_args.insert(spec.span);
        (inferred, ctx.unifier.resolve(&ret_ty))
    };
    TypedExpr {
        kind: TypedExprKind::FunctionCall {
            at_label: None,
            func: fid,
            owner_args,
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
    // Across modules, an overload is picked by function arity before the general rules.
    let val = match val {
        ValueDef::Overloaded(candidates) if spec.target_mod.is_some() => candidates
            .iter()
            .find(|v| {
                matches!(v, ValueDef::Function(fid) if ctx.function(*fid).is_some_and(|f| f.params.len() == spec.args.len()))
            })
            .unwrap_or(val),
        _ => val,
    };
    match val {
        ValueDef::Function(fid) => resolve_fn_call_target_in_mod(ctx, scope, *fid, spec),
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
    let Some(dt) = ctx.datatype(datatype) else {
        return err_expr(spec.span);
    };
    let type_params = dt.type_params.clone();
    let ctor_params: Vec<VarDeclHir> = dt.ctors[ctor_idx]
        .params
        .iter()
        .map(|p| VarDeclHir {
            default: p.default.clone(),
            ..plain_var(p.id, p.name.clone(), p.ty.clone(), false, p.span)
        })
        .collect();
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
    let mut targs = choose_ctor_type_args(ctx, datatype, spec.type_args, eff_expected);
    if has_opaque {
        for ta in &mut targs {
            *ta = apply_mod_opaque_substs(ctx, scope.mod_idx, ta);
        }
    }
    let mapping = type_param_mapping(&type_params, &targs);
    let mut r_args = resolve_positional_or_named_args_in_mod(
        ctx,
        scope,
        None,
        None,
        "datatype constructor",
        &ctor_params,
        &mapping,
        spec.args,
    );
    let final_targs: Vec<Ty> = if spec.type_args.is_empty() {
        let tp_ids: Vec<u32> = type_params.iter().map(|tp| tp.id).collect();
        let param_tys: Vec<Ty> = ctor_params.iter().map(|p| p.ty.clone()).collect();
        if !ctx.type_system_refresh {
            accept_null(
                &tp_ids,
                &param_tys,
                &mut r_args,
                &inferred_args(ctx, &targs),
            );
        }
        let mut inferred = widen_type_args(ctx, &tp_ids, &param_tys, &r_args, &targs);
        // Dafny resolves the generated prefix body with its original inference pass after
        // refreshed inference of the source declaration.
        if ctx.type_system_refresh && !scope.in_prefix_lemma_body {
            for (index, (id, inferred)) in tp_ids.iter().zip(&mut inferred).enumerate() {
                if variance_of(&ctx.program, datatype, index) != TypeVariance::Invariant {
                    continue;
                }
                let direct = param_tys
                    .iter()
                    .zip(&r_args)
                    .filter_map(|(param, arg)| match param {
                        Ty::TypeParam { id: param_id, .. } if param_id == id => Some(arg),
                        _ => None,
                    });
                // Numeric literals can take the contextual refinement when no direct
                // argument has a type of its own.
                if !direct
                    .clone()
                    .any(|arg| flexible_number(arg, &arg.ty).is_none())
                {
                    continue;
                }
                let mut direct = direct.map(|arg| inferred_type(ctx, arg));
                let Some(first) = direct.next() else { continue };
                let common = direct.try_fold(first, |candidate, other| {
                    join_types(&ctx.program, true, &candidate, &other)
                });
                if let Some(common) = common
                    && !ty_has_proxy(&common)
                    && without_constraints(&common) == without_constraints(inferred)
                {
                    // The declared result supplies a pre-type. The actual arguments determine
                    // its refinement, even when an invariant field needs a checked conversion.
                    *inferred = common;
                }
            }
        }
        inferred
    } else {
        ctx.explicit_type_args.insert(spec.span);
        targs.iter().map(|t| ctx.unifier.resolve(t)).collect()
    };
    instantiate_ctor(ctx, datatype, ctor_idx, &final_targs, r_args, spec.span)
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
    not_callable(ctx, spec.span)
}

fn not_callable(ctx: &mut ResolverCtx, span: Span) -> TypedExpr {
    ctx.error(span, "target is not a callable function");
    err_expr(span)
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
                let _ =
                    resolve_args_against(ctx, scope, &Callee::application(), spec.args, &params);
                TypedExpr {
                    kind: TypedExprKind::Error,
                    ty: ctx.unifier.resolve(&ret),
                    span: spec.span,
                }
            } else {
                not_callable(ctx, spec.span)
            }
        }
        ValueDef::Const(cid) => {
            if let Some(ch) = ctx.const_decl(*cid).cloned()
                && let Ty::Arrow { params, ret, .. } = ch.ty.unwrap_subset_base().clone()
            {
                let r_args =
                    resolve_args_against(ctx, scope, &Callee::application(), spec.args, &params);
                TypedExpr {
                    kind: TypedExprKind::Apply {
                        callee: Box::new(TypedExpr {
                            kind: TypedExprKind::ConstRef(*cid, ch.name.clone(), None, Vec::new()),
                            ty: ch.ty,
                            span: spec.span,
                        }),
                        args: r_args,
                    },
                    ty: *ret,
                    span: spec.span,
                }
            } else {
                not_callable(ctx, spec.span)
            }
        }
        ValueDef::Method(_) | ValueDef::Module(_) => not_callable(ctx, spec.span),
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
    let subst = |t: &Ty| {
        inst.resolver
            .unifier
            .resolve(t)
            .substitute_params(inst.mapping)
    };
    match kind {
        TypedExprKind::FunctionCall {
            at_label: _,
            func,
            owner_args,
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
            for t in owner_args.iter_mut().chain(type_args) {
                *t = subst(t);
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
        TypedExprKind::ConstRef(cid, name, receiver, owner_args) => {
            if let Some(rec) = receiver {
                **rec = rw(rec);
            }
            for t in owner_args {
                *t = subst(t);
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
        | TypedExprKind::Assigned(inner)
        | TypedExprKind::FieldRead {
            receiver: inner, ..
        }
        | TypedExprKind::ArrayLength {
            receiver: inner, ..
        } => **inner = rw(inner),
        TypedExprKind::Cast { expr: inner, to } => {
            **inner = rw(inner);
            *to = subst(to);
        }
        TypedExprKind::IsType {
            expr: inner,
            target,
        } => {
            **inner = rw(inner);
            *target = subst(target);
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
        TypedExprKind::ConstRef(_, _, Some(rec), _) => expr_mentions_any_local(rec, ids),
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
        | TypedExprKind::Assigned(inner)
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
    let filled = |ordered: &[Option<TypedExpr>]| -> Vec<(LocalId, TypedExpr)> {
        param_defaults
            .iter()
            .zip(ordered.iter())
            .filter_map(|((id, _), opt)| opt.as_ref().map(|e| (*id, e.clone())))
            .collect()
    };
    // The position tells that this is a default value, also if the value is another argument.
    let instantiate = |def: &TypedExpr, subst: &[(LocalId, TypedExpr)]| TypedExpr {
        span: def.span,
        ..instantiate_default_expr(ctx, target_mod, def, mapping, subst, receiver)
    };
    loop {
        let mut progress = false;
        let mut subst = filled(ordered);
        for (i, (pid, def_opt)) in param_defaults.iter().enumerate() {
            if ordered[i].is_none()
                && let Some(def) = def_opt
                && !expr_mentions_any_local(def, &unresolved)
            {
                let inst = instantiate(def, &subst);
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
        let subst = filled(ordered);
        for (i, (_, def_opt)) in param_defaults.iter().enumerate() {
            if ordered[i].is_none()
                && let Some(def) = def_opt
            {
                ordered[i] = Some(instantiate(def, &subst));
            }
        }
    }
}

const fn function_kind(kind: FunctionKind) -> &'static str {
    match kind {
        FunctionKind::Function | FunctionKind::FunctionMethod => "function",
        FunctionKind::Predicate | FunctionKind::PredicateMethod => "predicate",
        FunctionKind::LeastPredicate => "least predicate",
        FunctionKind::GreatestPredicate => "greatest predicate",
        FunctionKind::TwostateFunction => "twostate function",
        FunctionKind::TwostatePredicate => "twostate predicate",
    }
}

#[allow(clippy::too_many_arguments)]
fn resolve_named_args_in_mod(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    target_mod: Option<usize>,
    receiver: Option<&TypedExpr>,
    callee: &Callee,
    params: &[VarDeclHir],
    mapping: &[(u32, Ty)],
    args: &[Expr],
) -> Vec<TypedExpr> {
    let mut ordered: Vec<Option<TypedExpr>> = vec![None; params.len()];
    for (pos, arg) in args.iter().enumerate() {
        match arg {
            Expr::NamedArg { name, value, span } => {
                if let Some(pidx) = params.iter().position(|p| p.name == name.name) {
                    if ordered[pidx].is_some() {
                        ctx.error(*span, format!("duplicate binding named '{}'", name.name));
                    }
                    let exp = param_expectation(ctx, scope.mod_idx, &params[pidx], mapping);
                    let target = callee.argument_for(pidx, pos, args.len());
                    ordered[pidx] = Some(resolve_value(ctx, scope, value, Some(&exp), &target));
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
                    let exp = param_expectation(ctx, scope.mod_idx, &params[pos], mapping);
                    let target = callee.argument(pos, args.len());
                    ordered[pos] = Some(resolve_value(ctx, scope, other, Some(&exp), &target));
                }
            }
        }
    }
    fill_param_defaults(ctx, target_mod, receiver, params, mapping, &mut ordered);
    ordered
        .into_iter()
        .map(|opt| opt.unwrap_or_else(|| err_expr(Span::dummy())))
        .collect()
}

#[allow(clippy::too_many_arguments)]
fn resolve_positional_or_named_args_in_mod(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    target_mod: Option<usize>,
    receiver: Option<&TypedExpr>,
    kind: &str,
    params: &[VarDeclHir],
    mapping: &[(u32, Ty)],
    args: &[Expr],
) -> Vec<TypedExpr> {
    let callee = Callee {
        kind: format!("{kind} parameter"),
        names: params.iter().map(|p| p.name.clone()).collect(),
    };
    if args.iter().any(|a| matches!(a, Expr::NamedArg { .. })) {
        return resolve_named_args_in_mod(
            ctx, scope, target_mod, receiver, &callee, params, mapping, args,
        );
    }
    let formals: Vec<Option<Ty>> = (0..args.len())
        .map(|idx| {
            let param = params.get(idx)?;
            Some(param_expectation(ctx, scope.mod_idx, param, mapping))
        })
        .collect();
    let out = resolve_call_args(ctx, scope, &callee, &formals, args);
    if out.len() < params.len() {
        let mut slots: Vec<Option<TypedExpr>> = vec![None; params.len()];
        for (i, e) in out.into_iter().enumerate() {
            slots[i] = Some(e);
        }
        fill_param_defaults(ctx, target_mod, receiver, params, mapping, &mut slots);
        return slots.into_iter().map_while(|s| s).collect();
    }
    out
}

/// Expected type of the argument bound to `param`, as seen from module `scope_mod`.
fn param_expectation(
    ctx: &ResolverCtx,
    scope_mod: usize,
    param: &VarDeclHir,
    mapping: &[(u32, Ty)],
) -> Ty {
    apply_mod_opaque_substs(ctx, scope_mod, &param.ty.substitute_params(mapping))
}

fn fill_param_defaults(
    ctx: &ResolverCtx,
    target_mod: Option<usize>,
    receiver: Option<&TypedExpr>,
    params: &[VarDeclHir],
    mapping: &[(u32, Ty)],
    slots: &mut [Option<TypedExpr>],
) {
    let param_defaults: Vec<(LocalId, Option<&TypedExpr>)> = params
        .iter()
        .map(|p| (p.id, p.default.as_deref()))
        .collect();
    fill_default_arg_slots(ctx, target_mod, receiver, &param_defaults, mapping, slots);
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
    let (r_args, ty) = if let Ty::Arrow { params, ret, .. } = callee_ty.unwrap_subset_base().clone()
    {
        let r_args = resolve_args_against(ctx, scope, &Callee::application(), args, &params);
        (r_args, ctx.unifier.resolve(&ret))
    } else {
        let r_args = resolve_args_against(ctx, scope, &Callee::application(), args, &[]);
        (r_args, ctx.unifier.fresh_proxy())
    };
    TypedExpr {
        kind: TypedExprKind::Apply {
            callee: Box::new(r_callee),
            args: r_args,
        },
        ty,
        span,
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
            let resolved = expected.map(|t| ctx.unifier.resolve(t));
            let newtype = newtype_over(resolved.as_ref(), |b| matches!(b, Ty::Bool));
            Some(newtype.unwrap_or(Ty::Bool))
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

fn is_null_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Null(_) => true,
        Expr::Paren(inner, _) => is_null_expr(inner),
        _ => false,
    }
}

/// A rank comparison does not infer the type of either operand from the
/// other. Invalid operand types must also reach the orderability check.
fn independent_order(op: BinOp, ty: &Ty) -> bool {
    matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
        && matches!(
            ty.unwrap_subset_base(),
            Ty::Datatype { .. } | Ty::TypeParam { .. } | Ty::Tuple(_) | Ty::Proxy(_) | Ty::Bool
        )
}

#[allow(clippy::too_many_lines)]
fn resolve_binary_operands(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    op: BinOp,
    left: &Expr,
    right: &Expr,
    hint: Option<&Ty>,
) -> (TypedExpr, TypedExpr) {
    if hint.is_none()
        && is_null_expr(left)
        && !is_null_expr(right)
        && matches!(op, BinOp::Eq | BinOp::Neq | BinOp::In | BinOp::NotIn)
    {
        let rr = resolve_expr(ctx, scope, right, None);
        let exp_left = if matches!(op, BinOp::In | BinOp::NotIn) {
            collection_elem_ty(ctx, &rr.ty)
        } else {
            ctx.unifier.resolve(&rr.ty)
        };
        let exp_left = (!matches!(exp_left, Ty::Proxy(_))).then_some(exp_left);
        let rl = resolve_expr(ctx, scope, left, exp_left.as_ref());
        return (rl, rr);
    }
    let equality = matches!(op, BinOp::Eq | BinOp::Neq);
    let prefer_context = |mut expr: &Expr| {
        while let Expr::Paren(inner, _) = expr {
            expr = inner;
        }
        is_numeric_lit_expr(expr) || (equality && matches!(expr, Expr::BoolLit(..)))
    };
    let number_context = matches!(op, BinOp::Add | BinOp::Mul | BinOp::Div)
        || (op == BinOp::Sub && !ctx.type_system_refresh);
    let resolve_rhs_first = (hint.is_none()
        || (number_context && matches!(hint, Some(Ty::Int | Ty::Nat | Ty::Real))))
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
        && prefer_context(left)
        && !prefer_context(right);

    if resolve_rhs_first {
        let rr = resolve_constrained_expr(ctx, scope, right, hint, ConstraintSite::Operand);
        let exp_left = ctx.unifier.resolve(&rr.ty);
        let hint = (!independent_order(op, &exp_left)).then_some(&exp_left);
        // A number on the left has the same operand constraint as a number
        // on the right. A failed literal check still fixes the result type.
        let site = if matches!(exp_left, Ty::Int | Ty::Nat | Ty::Real | Ty::Bool) {
            ConstraintSite::Operand
        } else {
            ConstraintSite::Value(None)
        };
        let rl = resolve_constrained_expr(ctx, scope, left, hint, site);
        return (rl, rr);
    }

    let site = if matches!(
        op,
        BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::Mod
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
    ) {
        ConstraintSite::Operand
    } else {
        ConstraintSite::Value(None)
    };
    let rl = resolve_constrained_expr(ctx, scope, left, hint, site);
    let rl_resolved = ctx.unifier.resolve(&rl.ty);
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
            _ if independent_order(op, &rl_resolved) => None,
            BinOp::Sub if may_be_map(ctx, &rl_resolved) => None,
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
            // The constraint of the left element type does not hold for the right elements.
            BinOp::Eq | BinOp::Neq if makes_collection(right) => {
                Some(without_number_constraints(ctx, &rl_resolved))
            }
            _ => Some(rl.ty.clone()),
        }
    };
    // Two unconstrained numbers first acquire their own numeric families.
    // Only a concrete operand provides a contextual type for a literal.
    let numeric_proxy = matches!(rl_resolved, Ty::Proxy(id) if ctx.unifier.is_numeric_proxy(id));
    let exp_right = if numeric_proxy
        && prefer_context(right)
        && (equality || matches!(site, ConstraintSite::Operand))
    {
        None
    } else {
        exp_right.as_ref()
    };
    let site = if equality && matches!(rl_resolved, Ty::Int | Ty::Nat | Ty::Real | Ty::Bool) {
        ConstraintSite::Operand
    } else {
        site
    };
    let rr = resolve_constrained_expr(ctx, scope, right, exp_right, site);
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

/// Dafny's RankOrderable constraint permits a type parameter only in the
/// smaller position. Return false for ordinary comparisons or pending types.
fn check_rank_comparison(ctx: &mut ResolverCtx, op: BinOp, lhs: &Ty, rhs: &Ty, span: Span) -> bool {
    let lt = ctx.unifier.resolve(lhs);
    let rt = ctx.unifier.resolve(rhs);
    let (small, large) = if op == BinOp::Gt {
        (&rt, &lt)
    } else {
        (&lt, &rt)
    };
    let inductive = |ty: &Ty| match ty.unwrap_subset_base() {
        Ty::Datatype { id, .. } => ctx.datatype(*id).is_some_and(|d| !d.is_codatatype),
        Ty::Tuple(_) => true,
        _ => false,
    };
    let child = inductive(small) || matches!(small.unwrap_subset_base(), Ty::TypeParam { .. });
    let parent = inductive(large);
    if !child && !parent {
        return false;
    }
    let pending = |ty: &Ty| matches!(ty, Ty::Proxy(id) if !ctx.unifier.is_numeric_proxy(*id));
    if pending(large) || matches!(small, Ty::Error) || matches!(large, Ty::Error) {
        return false;
    }
    if !parent || !(child || pending(small)) {
        let lt = resolve_failed_ty(&ctx.unifier, lhs);
        let rt = resolve_failed_ty(&ctx.unifier, rhs);
        ctx.error(
            span,
            format!("arguments to rank comparison must be datatypes (got {lt} and {rt})"),
        );
    }
    true
}

fn is_orderable_operand(ctx: &ResolverCtx, op: BinOp, ty: &Ty) -> bool {
    match ty.unwrap_newtype_and_subset_base() {
        Ty::Int
        | Ty::Nat
        | Ty::Real
        | Ty::Fp32
        | Ty::Fp64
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

/// An ordinary ordering requires a common supertype and an orderable
/// left operand. Dafny checks these separately from the rank constraint.
fn check_ordering_operands(
    ctx: &mut ResolverCtx,
    op: BinOp,
    left: &TypedExpr,
    right: &TypedExpr,
    span: Span,
    compatible: bool,
) {
    let symbol = match op {
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        _ => unreachable!(),
    };
    let lt = resolve_failed_ty(&ctx.unifier, &left.ty);
    let rt = resolve_failed_ty(&ctx.unifier, &right.ty);
    let mut ordered = &lt;
    let mut common_error = None;
    let guarded = matches!(op, BinOp::Lt | BinOp::Gt);
    if !compatible {
        // Pre-type inference gives a literal the other operand's type
        // before checking which literals that type accepts.
        let literal = |e: &TypedExpr| {
            matches!(
                e.kind,
                TypedExprKind::IntLit(_)
                    | TypedExprKind::RealLit(_)
                    | TypedExprKind::BoolLit(_)
                    | TypedExprKind::CharLit(..)
            )
        };
        if ctx.type_system_refresh && literal(left) && !is_orderable_operand(ctx, op, &rt) {
            report_value(ctx, left, &lt, &rt);
            ordered = &rt;
        } else if ctx.type_system_refresh && literal(right) && !is_orderable_operand(ctx, op, &lt) {
            report_value(ctx, right, &rt, &lt);
        } else {
            // The refreshed resolver compares pre-types. A subset has its
            // base's pre-type, whereas a newtype retains its own identity.
            let shown = |ty: &Ty| {
                if ctx.type_system_refresh {
                    match ty.unwrap_subset_base() {
                        Ty::Nat => Ty::Int.to_string(),
                        base => base.to_string(),
                    }
                } else {
                    ty.to_string()
                }
            };
            let message = format!(
                "arguments to {symbol} must have a common supertype (got {} and {})",
                shown(&lt),
                shown(&rt)
            );
            // Legacy numeric proxies are resolved after checking orderability.
            if !ctx.type_system_refresh
                && matches!(
                    right.kind,
                    TypedExprKind::IntLit(_) | TypedExprKind::RealLit(_)
                )
            {
                common_error = Some(message);
            } else if guarded {
                ctx.ordering_error(span, message, OrderingPhase::Guarded);
            } else {
                ctx.error(span, message);
            }
        }
    }
    if !is_orderable_operand(ctx, op, ordered)
        || (compatible && !is_orderable_operand(ctx, op, &rt))
    {
        let seq_clause = if matches!(op, BinOp::Lt | BinOp::Le) {
            "a sequence type, "
        } else {
            ""
        };
        let shown = if ctx.type_system_refresh {
            ordered.to_string()
        } else if let Ty::Datatype { name, .. } = &lt
            && lt == rt
        {
            format!("{name} and {name}")
        } else {
            format!("{lt} and {rt}")
        };
        ctx.ordering_error(
            span,
            format!(
                "arguments to {symbol} must be of a numeric type, bitvector type, ORDINAL, char, {seq_clause}or a set-like type (instead got {shown})"
            ),
            if guarded {
                OrderingPhase::GuardedConfirmation
            } else {
                OrderingPhase::Confirmation
            },
        );
    }
    if let Some(message) = common_error {
        ctx.operand_error(span, message, OrderingPhase::Confirmation);
    }
}

/// The range compares the variable with a negative number, so the variable has the type `int` in Dafny.
fn compares_with_negative(range: &Expr, variable: &str) -> bool {
    let is_negative = |e: &Expr| matches!(e, Expr::Unary { op: UnOp::Neg, .. });
    let is_variable = |e: &Expr| matches!(e, Expr::Ident(id) if id.name == variable);
    let fits =
        |a: &Expr, b: &Expr| is_negative(a) && is_variable(b) || is_variable(a) && is_negative(b);
    match range {
        Expr::Paren(range, _) => compares_with_negative(range, variable),
        Expr::Binary {
            op: BinOp::And,
            left,
            right,
            ..
        } => compares_with_negative(left, variable) || compares_with_negative(right, variable),
        Expr::Binary {
            op: BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge,
            left,
            right,
            ..
        } => fits(left, right),
        Expr::ChainedRel { first, ops, .. } => {
            let parts: Vec<&Expr> = std::iter::once(&**first)
                .chain(ops.iter().map(|(_, e)| e))
                .collect();
            parts.windows(2).any(|pair| fits(pair[0], pair[1]))
        }
        _ => false,
    }
}

/// The expression makes a collection, so it can have other elements than its target allows.
pub(super) fn makes_collection(expr: &Expr) -> bool {
    match expr {
        Expr::SetDisplay { .. }
        | Expr::MultisetDisplay { .. }
        | Expr::SeqDisplay(..)
        | Expr::MapDisplay { .. } => true,
        Expr::SetComprehension {
            binders,
            range,
            term,
            ..
        } => {
            let variable = match term.as_deref() {
                Some(Expr::Ident(id)) => Some(&id.name),
                Some(_) => return true,
                None => binders.first().map(|binder| &binder.name.name),
            };
            (variable.zip(range.as_ref()))
                .is_some_and(|(v, range)| compares_with_negative(range, v))
        }
        Expr::Paren(expr, _) => makes_collection(expr),
        Expr::Binary { left, right, .. } => makes_collection(left) || makes_collection(right),
        Expr::If {
            then_branch,
            else_branch,
            ..
        } => makes_collection(then_branch) || makes_collection(else_branch),
        _ => false,
    }
}

/// The type with `int` or `real` for each subset type of numbers. The type arguments of a class and
/// of an array stay as they are: `G<nat>` and `G<int>` have no common values.
pub(super) fn without_number_constraints(ctx: &ResolverCtx, ty: &Ty) -> Ty {
    match ty.unwrap_subset_base() {
        Ty::Int | Ty::Nat => Ty::Int,
        Ty::Real => Ty::Real,
        Ty::Fp32 => Ty::Fp32,
        Ty::Fp64 => Ty::Fp64,
        Ty::Seq(_)
        | Ty::Set(_)
        | Ty::ISet(_)
        | Ty::MultiSet(_)
        | Ty::Map(..)
        | Ty::IMap(..)
        | Ty::Tuple(_) => ty.map_children(&mut |child| without_number_constraints(ctx, child)),
        Ty::Datatype { id, args, name } => {
            let params = ctx.datatype(*id).map_or(&[][..], |d| &d.type_params);
            let args = args.iter().enumerate().map(|(i, arg)| {
                let is_covariant = params.get(i).is_some_and(|param| {
                    ctx.program.type_param_variances.get(&param.id)
                        == Some(&bayleaf_syntax::TypeVariance::Covariant)
                });
                if is_covariant {
                    without_number_constraints(ctx, arg)
                } else {
                    arg.clone()
                }
            });
            Ty::Datatype {
                id: *id,
                args: args.collect(),
                name: name.clone(),
            }
        }
        _ => ty.clone(),
    }
}

/// Gives each number of an unknown type in `open` the base type of its counterpart in `other`: the
/// constraint of a subset type does not go from one operand of a comparison to the other.
fn bind_numbers_to_base(ctx: &mut ResolverCtx, open: &Ty, other: &Ty) {
    let open = ctx.unifier.resolve(open);
    let other = ctx.unifier.resolve(other);
    if let Ty::Proxy(id) = open {
        let base = match other.unwrap_subset_base() {
            Ty::Nat => &Ty::Int,
            base => base,
        };
        if ctx.unifier.is_numeric_proxy(id) && *base != other {
            ctx.unifier.unify(&open, base);
        }
        return;
    }
    let other = other.unwrap_subset_base();
    if std::mem::discriminant(&open) != std::mem::discriminant(other) {
        return;
    }
    let mut parts = Vec::new();
    open.for_each_child(&mut |child| parts.push(child.clone()));
    let mut others = Vec::new();
    other.for_each_child(&mut |child| others.push(child.clone()));
    for (open, other) in parts.iter().zip(&others) {
        bind_numbers_to_base(ctx, open, other);
    }
}

/// True when `lt` and `rt` can be compared with `==`, `!=`, `in`, or `==#[k]` because their
/// components or type arguments are pairwise related by subtyping in either direction.
fn tys_eq_compat(program: &ResolvedProgram, lt: &Ty, rt: &Ty) -> bool {
    let lt = lt.unwrap_subset_base();
    let rt = rt.unwrap_subset_base();
    if lt == rt || is_assignable_subtype(program, lt, rt) || is_assignable_subtype(program, rt, lt)
    {
        return true;
    }
    match (lt, rt) {
        (Ty::Tuple(a), Ty::Tuple(b)) if a.len() == b.len() => a
            .iter()
            .zip(b.iter())
            .all(|(x, y)| tys_eq_compat(program, x, y)),
        (Ty::Seq(a), Ty::Seq(b))
        | (Ty::Set(a), Ty::Set(b))
        | (Ty::ISet(a), Ty::ISet(b))
        | (Ty::MultiSet(a), Ty::MultiSet(b)) => tys_eq_compat(program, a, b),
        (Ty::Map(k1, v1), Ty::Map(k2, v2)) | (Ty::IMap(k1, v1), Ty::IMap(k2, v2)) => {
            tys_eq_compat(program, k1, k2) && tys_eq_compat(program, v1, v2)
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
            p1.iter()
                .zip(p2.iter())
                .all(|(x, y)| tys_eq_compat(program, x, y))
                && tys_eq_compat(program, r1, r2)
        }
        (
            Ty::Datatype {
                id: id1, args: a1, ..
            },
            Ty::Datatype {
                id: id2, args: a2, ..
            },
        ) if id1 == id2 && a1.len() == a2.len() => {
            let tps = program
                .datatypes
                .iter()
                .find(|d| d.id == *id1)
                .map_or(&[][..], |d| d.type_params.as_slice());
            a1.iter().zip(a2.iter()).enumerate().all(|(i, (x, y))| {
                let v = tps
                    .get(i)
                    .and_then(|tp| program.type_param_variances.get(&tp.id).copied())
                    .unwrap_or(bayleaf_syntax::TypeVariance::Nonvariant);
                matches!(
                    v,
                    bayleaf_syntax::TypeVariance::Covariant
                        | bayleaf_syntax::TypeVariance::Contravariant
                ) && tys_eq_compat(program, x, y)
            })
        }
        _ => false,
    }
}

/// Checks that `lhs` can be tested for membership in a collection of `elem`.
fn check_membership_elem(
    ctx: &mut ResolverCtx,
    lhs: &Ty,
    elem: &Ty,
    lhs_is_local: bool,
    span: Span,
) {
    bind_numbers_to_base(ctx, elem, lhs);
    if !lhs_is_local || ctx.type_system_refresh {
        bind_numbers_to_base(ctx, lhs, elem);
    }
    if !ctx.unifier.unify(lhs, elem) {
        let lt = ctx.unifier.resolve(lhs);
        let rt = ctx.unifier.resolve(elem);
        // See `check_deferred_operands` for the old type system.
        if ctx.type_system_refresh
            && !tys_eq_compat(&ctx.program, &lt, &rt)
            && !matches!(lt, Ty::Error | Ty::Proxy(_))
            && !matches!(rt, Ty::Error | Ty::Proxy(_))
        {
            ctx.error(span, format!("type mismatch: expected '{rt}', got '{lt}'"));
        }
    }
}

fn check_rel_binary_operands(
    ctx: &mut ResolverCtx,
    op: BinOp,
    left: &TypedExpr,
    right: &TypedExpr,
    span: Span,
) {
    let (lhs, rhs) = (&left.ty, &right.ty);
    // The legacy resolver tests for datatype ranks before adding a strict
    // comparison. It first solves pending constraints for open operand
    // types, including numeric literals inferred from the other operand.
    if !ctx.type_system_refresh
        && matches!(op, BinOp::Lt | BinOp::Gt)
        && [left, right]
            .iter()
            .any(|e| matches!(e.ty, Ty::Proxy(_)) || operands::literal(e))
    {
        ctx.finish_partial_resolution();
    }
    if matches!(op, BinOp::Eq | BinOp::Neq) {
        bind_numbers_to_base(ctx, lhs, rhs);
        bind_numbers_to_base(ctx, rhs, lhs);
    }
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
            } else {
                let lhs_is_local = matches!(left.kind, TypedExprKind::Local(..));
                check_membership_elem(ctx, lhs, &elem, lhs_is_local, span);
            }
        }
        BinOp::Lt | BinOp::Gt if check_rank_comparison(ctx, op, lhs, rhs, span) => {}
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
            let lt = resolve_failed_ty(&ctx.unifier, lhs);
            let rt = resolve_failed_ty(&ctx.unifier, rhs);
            let arr_tp_ok = matches!(op, BinOp::Eq | BinOp::Neq)
                && (tys_arr_tp_compat(&lt, &rt) || tys_eq_compat(&ctx.program, &lt, &rt));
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
                || (!arr_tp_ok
                    && !is_assignable_subtype(&ctx.program, &lt, &rt)
                    && !is_assignable_subtype(&ctx.program, &rt, &lt)
                    && common_supertype(&ctx.program, &lt, &rt).is_none()
                    && !matches!(lt, Ty::Error | Ty::Proxy(_))
                    && !matches!(rt, Ty::Error | Ty::Proxy(_)))
            {
                if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
                    check_ordering_operands(ctx, op, left, right, span, false);
                } else if matches!(op, BinOp::Eq | BinOp::Neq)
                    && operands::different_number_types(&lt, &rt)
                {
                    operands::number_equality_error(ctx, left, right, &lt, &rt, span);
                } else {
                    ctx.error(span, format!("type mismatch: expected '{lt}', got '{rt}'"));
                }
            }
        }
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            check_ordering_operands(ctx, op, left, right, span, true);
        }
        _ => {}
    }
}

pub(super) fn resolve_arith_binary_ty(
    ctx: &mut ResolverCtx,
    op: BinOp,
    lhs: &Ty,
    rhs: &Ty,
    span: Span,
) -> Ty {
    if !unify_bin_operands(ctx, lhs, rhs) {
        let lt = resolve_failed_ty(&ctx.unifier, lhs);
        let rt = resolve_failed_ty(&ctx.unifier, rhs);
        if let Some(sup) = common_supertype(&ctx.program, &lt, &rt) {
            if op == BinOp::Sub
                && matches!(
                    lt.unwrap_subset_base(),
                    Ty::Set(_) | Ty::ISet(_) | Ty::MultiSet(_)
                )
            {
                return lt;
            }
            return sup;
        }
        if !matches!(lt, Ty::Error | Ty::Proxy(_)) && !matches!(rt, Ty::Error | Ty::Proxy(_)) {
            let message = if ctx.type_system_refresh && op == BinOp::Sub {
                format!("type of right argument to - ({lt}) must agree with the result type ({rt})")
            } else {
                format!("type mismatch: expected '{lt}', got '{rt}'")
            };
            ctx.error(span, message);
        }
    }
    let res = ctx.unifier.resolve(lhs);
    let rhs_res = ctx.unifier.resolve(rhs);
    if !ctx.type_system_refresh
        && op == BinOp::Sub
        && matches!(res.unwrap_newtype_and_subset_base(), Ty::Seq(_))
    {
        ctx.error(
            span,
            format!(
                "arguments to - must be of a numeric type, bitvector type, ORDINAL, char, or a set-like or map-like type (instead got {res} and {rhs_res})"
            ),
        );
        return Ty::Error;
    }
    if matches!(res, Ty::Nat) && (matches!(op, BinOp::Sub) || matches!(rhs_res, Ty::Int)) {
        Ty::Int
    } else if op == BinOp::Add
        && matches!(
            res,
            Ty::Seq(_) | Ty::Set(_) | Ty::ISet(_) | Ty::MultiSet(_) | Ty::Map(..) | Ty::IMap(..)
        )
        && let Some(joined) = join_types(&ctx.program, ctx.type_system_refresh, &res, &rhs_res)
    {
        joined
    } else {
        res
    }
}

/// The position of the operator, when the space before it is the same as the space after it.
fn operator_span(left: Span, right: Span, op: BinOp) -> Span {
    let length = match op {
        BinOp::ShiftLeft | BinOp::ShiftRight | BinOp::Eq | BinOp::Neq | BinOp::In => 2,
        BinOp::NotIn => 3,
        _ => 1,
    };
    let space = right.start.saturating_sub(left.end).saturating_sub(length) / 2;
    let start = left.end + space;
    Span {
        start,
        end: start + length,
        ..left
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

    // Legacy inference partially solves the constraints collected so far
    // to distinguish map subtraction from the uniform operator.
    if !ctx.type_system_refresh && op == BinOp::Sub {
        ctx.finish_partial_resolution();
    }

    let contextual = operands::legacy_result(ctx, op, &r_left, &r_right, hint.as_ref(), span);
    let inferred_result = contextual.is_some();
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
            check_rel_binary_operands(ctx, op, &r_left, &r_right, span);
            Ty::Bool
        }
        BinOp::DecreasesTo | BinOp::NonincreasesTo => Ty::Bool,
        BinOp::ShiftLeft | BinOp::ShiftRight | BinOp::BvRotateLeft | BinOp::BvRotateRight => {
            ctx.unifier.resolve(&r_left.ty)
        }
        BinOp::Sub if may_be_map(ctx, &ctx.unifier.resolve(&r_left.ty)) => {
            ctx.deferred_operands.push(OperandCheck::Subtraction {
                left: r_left.ty.clone(),
                right: r_right.ty.clone(),
                operator: span,
                argument: operand_span(right),
            });
            // Entry removal preserves key and value types but may invalidate
            // a subset predicate on the whole map.
            ctx.unifier.resolve(&r_left.ty).unwrap_subset_base().clone()
        }
        BinOp::Add
        | BinOp::Sub
        | BinOp::Mul
        | BinOp::Div
        | BinOp::Mod
        | BinOp::BitAnd
        | BinOp::BitOr
        | BinOp::BitXor => contextual
            .or_else(|| operands::mixed_number_result(ctx, op, &r_left, &r_right, span))
            .unwrap_or_else(|| resolve_arith_binary_ty(ctx, op, &r_left.ty, &r_right.ty, span)),
    };

    if matches!(
        op,
        BinOp::ShiftLeft
            | BinOp::ShiftRight
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor
            | BinOp::Eq
            | BinOp::Neq
            | BinOp::In
            | BinOp::NotIn
    ) {
        ctx.deferred_operands.push(OperandCheck::Binary {
            op,
            left: r_left.ty.clone(),
            right: r_right.ty.clone(),
            // The new type system can still give a local variable a wider type.
            is_open: ctx.type_system_refresh
                && [&r_left, &r_right].iter().any(|operand| {
                    matches!(operand.kind, TypedExprKind::Local(id, _) if scope.unannotated_locals.contains(&id))
                }),
            span: operator_span(r_left.span, r_right.span, op),
        });
    } else if matches!(
        op,
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod
    ) {
        operands::require_arithmetic(ctx, op, &out_ty, span, inferred_result);
    }

    r_left.ty = ctx.unifier.resolve(&r_left.ty);
    r_right.ty = ctx.unifier.resolve(&r_right.ty);
    let mut value = TypedExpr {
        kind: TypedExprKind::Binary {
            op,
            left: Box::new(r_left),
            right: Box::new(r_right),
        },
        ty: ctx.unifier.resolve(&out_ty),
        span,
    };
    // In the legacy resolver the operation's type variable can retain a
    // subset from inferred inputs such as sequence elements. Check it even
    // when an enclosing expression or assignment has a wider type.
    if !ctx.type_system_refresh
        && matches!(
            op,
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod
        )
        && matches!(value.ty.unwrap_subset_base(), Ty::Nat | Ty::Int | Ty::Real)
    {
        value.ty = inferred_type(ctx, &value);
    }
    value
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
        } else if !is_display_with_type(e) && (needs_expected_context(e) || is_numeric_lit_expr(e))
        {
            out.push(resolve_expr(ctx, scope, e, Some(&cur_elem)));
        } else {
            let re = resolve_expr(ctx, scope, e, None);
            let cur_res = ctx.unifier.resolve(&cur_elem);
            let re_res = ctx.unifier.resolve(&re.ty);
            if ctx.unifier.unify(&cur_res, &re_res) {
                // An element with a precondition makes the type of all elements partial. The first
                // element decides the types of the parameters.
                if let (Ty::Arrow { kind, params, ret }, Ty::Arrow { kind: later, .. }) =
                    (cur_res, &re_res)
                    && arrow_generality(*later) > arrow_generality(kind)
                {
                    let kind = *later;
                    cur_elem = Ty::Arrow { kind, params, ret };
                }
            } else {
                let cur_res = resolve_failed_ty(&ctx.unifier, &cur_res);
                let re_res = resolve_failed_ty(&ctx.unifier, &re_res);
                let refresh = ctx.type_system_refresh;
                if let Some(sup) = join_types(&ctx.program, refresh, &cur_res, &re_res) {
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

pub(crate) fn note_trigger_attrs(
    ctx: &mut ResolverCtx,
    attrs: &[bayleaf_syntax::Attribute],
    span: Span,
) {
    if !attrs.is_empty() {
        let attrs = super::triggers::TriggerAttrs::new(attrs);
        ctx.trigger_attrs.insert(span, attrs);
    }
}

fn resolve_comprehension(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    spec: CompSpec<'_>,
    expected: Option<&Ty>,
) -> TypedExpr {
    note_trigger_attrs(ctx, spec.attrs, spec.span);
    let in_start = ctx.deferred_in_bounds.len();
    scope.push_frame();
    let (r_binders, dom_preds) =
        resolve_bound_vars_with_domains(ctx, scope, "bound-variable", spec.binders);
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
    note_trigger_attrs(ctx, spec.attrs, spec.span);
    let in_start = ctx.deferred_in_bounds.len();
    scope.push_frame();
    let (r_binders, dom_preds) =
        resolve_bound_vars_with_domains(ctx, scope, "bound-variable", spec.binders);
    let r_range = conjoin_binder_ranges(ctx, scope, spec.binders, dom_preds, spec.range, spec.span)
        .map(Box::new);
    let r_body = resolve_expr(ctx, scope, spec.body, Some(&Ty::Bool));
    let r_triggers = resolve_attr_triggers(ctx, scope, spec.attrs);
    scope.pop_frame();
    let names: Vec<&str> = (spec.binders.iter().map(|b| b.name.name.as_str())).collect();
    super::warnings::warn_induction(ctx, spec.attrs, &names, None);
    if spec.kind == QuantKind::Exists
        && spec.range.is_none()
        && (spec.binders.iter()).all(|b| b.domain.is_none() && b.range.is_none())
        && matches!(
            spec.body,
            Expr::Binary {
                op: BinOp::Implies,
                ..
            }
        )
    {
        ctx.exists_implications.insert(spec.span);
    }

    flush_deferred_in_bounds(ctx, in_start);

    let resolved_binders = r_binders
        .into_iter()
        .map(|mut b| {
            b.ty = ctx.unifier.resolve(&b.ty);
            b
        })
        .collect();

    // `{:name false}` turns an attribute off; any other argument list turns it on.
    let attr_is = |name: &str, off: bool| {
        spec.attrs.iter().any(|attr| {
            attr.name == name && matches!(attr.args.as_slice(), [Expr::BoolLit(false, _)]) == off
        })
    };
    let has_induction = attr_is("induction", false);
    let induction_disabled = attr_is("induction", true);
    let no_split = attr_is("split", true);
    let allow_matching_loop = attr_is("matchingloop", false);
    let no_matching_loop_rewrite = attr_is("matchinglooprewrite", true);
    let no_auto_triggers = attr_is("autotriggers", true);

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
            no_auto_triggers,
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
                let Some(dt) = ctx.datatype(dt_id) else {
                    break;
                };
                let Some(ctor) =
                    crate::passes::stmt_resolve::find_destruct_ctor(dt, ctor_opt.as_deref())
                else {
                    break;
                };
                let Some(field) = ctor.params.get(idx) else {
                    break;
                };
                let map = type_param_mapping(&dt.type_params, &args);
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
        check_membership_elem(ctx, &lt, &rt, false, sp);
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
    kind: &str,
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
        let ty = if let Some(te) = &bv.ty {
            resolve_local_type_expr(ctx, scope.mod_idx, &scope.type_params, te)
        } else {
            declare_open_var(ctx, scope, id, bv.name.span);
            if ctx.type_system_refresh {
                let binder = ctx.unifier.fresh_bound_proxy();
                if let Some(domain) = dom_ty {
                    let _ = ctx.unifier.unify(&binder, &domain);
                }
                binder
            } else {
                dom_ty.unwrap_or_else(|| ctx.unifier.fresh_proxy())
            }
        };
        ctx.check_new_name(scope, kind, &bv.name.name, bv.name.span);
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
        out.push(plain_var(id, bv.name.name.clone(), ty, true, bv.span));
    }
    (out, dom_preds)
}

pub fn resolve_bound_vars(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    binders: &[bayleaf_syntax::BoundVar],
) -> Vec<VarDeclHir> {
    resolve_bound_vars_with_domains(ctx, scope, "bound-variable", binders).0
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
    let outer = ctx.pattern_place;
    if !matches!(pat, Pattern::Typed { .. }) {
        ctx.pattern_place.is_part = true;
    }
    let resolved = match pat {
        Pattern::Wildcard(sp) => TypedPattern::Wildcard(exp, *sp),
        Pattern::Lit(e) => {
            let re = resolve_expr(ctx, scope, e, Some(&exp));
            check_pattern_value_ty(ctx, &re.ty, &exp, re.span);
            TypedPattern::Lit(re)
        }
        Pattern::Tuple { elems, span } => {
            ctx.record_bare_pattern(pat, *span);
            resolve_tuple_pattern(ctx, scope, elems, &exp, pat_is_ghost, *span)
        }
        Pattern::Typed { inner, ty, span } => {
            resolve_typed_pattern(ctx, scope, inner, ty, &exp, pat_is_ghost, *span)
        }
        Pattern::Or { left, right, span } => {
            if outer.is_part {
                let message = "Disjunctive patterns are not allowed inside other patterns";
                ctx.error(*span, message.to_owned());
            }
            ctx.pattern_place = PatternPlace {
                // `a | b | c` is one disjunctive pattern.
                is_part: !matches!(**left, Pattern::Or { .. }),
                is_alternative: true,
            };
            let rl = resolve_pattern(ctx, scope, left, expected_ty);
            ctx.pattern_place.is_part = true;
            // A name in both patterns is no duplicate; it is an error in each of them.
            // The type system refresh reports it.
            let of_left = (!ctx.type_system_refresh)
                .then(|| scope.frames.last_mut().map(std::mem::take))
                .flatten();
            let rr = resolve_pattern(ctx, scope, right, expected_ty);
            if let (Some(frame), Some(names)) = (scope.frames.last_mut(), of_left) {
                frame.extend(names);
            }
            TypedPattern::Or {
                left: Box::new(rl),
                right: Box::new(rr),
                ty: exp,
                span: *span,
            }
        }
        Pattern::Ident(ident) => {
            let resolved = resolve_ident_pattern(ctx, scope, ident, &exp, pat_is_ghost);
            if matches!(resolved, TypedPattern::Ctor { .. }) {
                ctx.record_bare_pattern(pat, ident.span);
            }
            resolved
        }
        Pattern::Ctor {
            path, args, span, ..
        } => resolve_ctor_pattern(ctx, scope, path, args, &exp, pat_is_ghost, *span),
    };
    ctx.pattern_place = outer;
    match &resolved {
        TypedPattern::Ctor { span, .. } => {
            ctx.program.ctor_patterns.insert(*span);
        }
        TypedPattern::Lit(lit)
            if matches!(
                raw_exp.unwrap_ghost(),
                Ty::Nat | Ty::Subset { .. } | Ty::Newtype { .. }
            ) =>
        {
            ctx.program.constrained_literal_patterns.insert(lit.span);
        }
        _ => {}
    }
    resolved
}

/// Checks a literal or constant pattern of type `got` against the matched type.
fn check_pattern_value_ty(ctx: &mut ResolverCtx, got: &Ty, exp: &Ty, span: Span) {
    let rt = ctx.unifier.resolve(got);
    let lt = ctx.unifier.resolve(exp);
    if !ctx.unifier.unify(got, exp)
        && !matches!(rt, Ty::Error | Ty::Proxy(_))
        && !matches!(lt, Ty::Error | Ty::Proxy(_))
        && !is_assignable_subtype(&ctx.program, &rt, &lt)
    {
        ctx.error(
            span,
            format!("type mismatch in pattern: expected '{lt}', got '{rt}'"),
        );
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
        && !ctx.included_files.contains(&span.file.source())
    {
        ctx.pattern_error(span, "parentheses are not allowed around a pattern");
    }
    if elems.len() > 1
        && let Ty::Tuple(ts) = exp.unwrap_subset_base()
        && ts.len() != elems.len()
        && !ctx.included_files.contains(&span.file.source())
    {
        ctx.pattern_error(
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
        Ty::Proxy(_) => {
            let ts: Vec<Ty> = (0..elems.len())
                .map(|_| ctx.unifier.fresh_proxy())
                .collect();
            let _ = ctx.unifier.unify(exp, &Ty::Tuple(ts.clone()));
            ts
        }
        _ => (0..elems.len())
            .map(|_| ctx.unifier.fresh_proxy())
            .collect(),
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
    let explicit = resolve_local_type_expr(ctx, scope.mod_idx, &scope.type_params, ty);
    let pre_got = ctx.unifier.resolve(exp);
    let pre_want = ctx.unifier.resolve(&explicit);
    if !ctx.type_system_refresh
        && matches!(
            pre_got.unwrap_subset_base(),
            Ty::Object { .. } | Ty::Trait { .. }
        )
        && matches!(pre_want.unwrap_subset_base(), Ty::Class { .. })
        && !ctx.included_files.contains(&span.file.source())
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
            && !ctx.included_files.contains(&span.file.source())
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
    } = exp.unwrap_subset_base()
        && (ctx.module_reveals_datatype(scope.mod_idx, *dt_id)
            || ctx.included_files.contains(&ident.span.file.source()))
        && let Some(dt) = ctx.datatype(*dt_id)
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
        if !valid_init && !ctx.included_files.contains(&ident.span.file.source()) {
            ctx.pattern_error(
                ident.span,
                format!("{} is not initialized as a constant literal", ident.name),
            );
        }
        check_pattern_value_ty(ctx, &ty, exp, ident.span);
        return TypedPattern::Lit(TypedExpr {
            kind: TypedExprKind::ConstRef(cid, ident.name.clone(), None, Vec::new()),
            ty,
            span: ident.span,
        });
    }
    if ctx.pattern_place.is_alternative {
        let message = "Disjunctive patterns may not bind variables";
        ctx.error(ident.span, message.to_owned());
    }
    let id = ctx.alloc_local();
    let errors = ctx.diagnostics.len();
    ctx.check_new_name(scope, "parameter", &ident.name, ident.span);
    let duplicate = ctx.diagnostics.iter().skip(errors).cloned();
    ctx.pattern_errors.extend(duplicate);
    scope.insert(
        ident.name.clone(),
        LocalBinding {
            id,
            ty: exp.clone(),
            is_ghost: pat_is_ghost,
            is_mutable: false,
        },
    );
    TypedPattern::Var(plain_var(
        id,
        ident.name.clone(),
        exp.clone(),
        pat_is_ghost,
        ident.span,
    ))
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
        let mut r_args = Vec::with_capacity(args.len());
        if let Some(d) = ctx.datatype(dt_id) {
            let map = type_param_mapping(&d.type_params, &dt_targs);
            let ctor_params = d.ctors[cidx].params.clone();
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
    ctx.pattern_error(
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
                .is_some_and(|p| ctx.included_files.contains(&p.span.file.source())))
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
                    .is_some_and(|p| ctx.included_files.contains(&p.span.file.source())))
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

pub(crate) fn needs_expected_context(expr: &Expr) -> bool {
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

fn fp_kind_from_name(name: &str) -> Option<crate::model::hir::FpKind> {
    match name {
        "fp32" => Some(crate::model::hir::FpKind::Fp32),
        "fp64" => Some(crate::model::hir::FpKind::Fp64),
        _ => None,
    }
}

fn resolve_approximate_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    inner: &Expr,
    expected: Option<&Ty>,
    span: Span,
) -> TypedExpr {
    let target_ty = match expected.map(|ty| ctx.unifier.resolve(ty)) {
        Some(t @ (Ty::Fp32 | Ty::Fp64)) => t,
        Some(Ty::Proxy(_)) | None => ctx.unifier.fresh_fp_proxy(),
        Some(other) => {
            let fp = ctx.unifier.fresh_fp_proxy();
            let _ = ctx.unifier.unify(&fp, &other);
            fp
        }
    };
    let (text, is_neg) = match inner {
        Expr::RealLit(s, _) => (s.clone(), false),
        Expr::Unary {
            op: UnOp::Neg,
            expr,
            ..
        } => match expr.as_ref() {
            Expr::RealLit(s, _) => (s.clone(), true),
            Expr::IntLit(..) => {
                ctx.error(span, "~ prefix not allowed on integer literals");
                return err_expr(span);
            }
            _ => {
                ctx.error(
                    span,
                    "~ prefix can only be applied to numeric literals, not to variables or expressions",
                );
                let _ = resolve_expr(ctx, scope, inner, None);
                return err_expr(span);
            }
        },
        Expr::IntLit(..) => {
            ctx.error(span, "~ prefix not allowed on integer literals");
            return err_expr(span);
        }
        Expr::CharLit(..) => {
            ctx.error(span, "~ prefix not allowed on character literals");
            return err_expr(span);
        }
        Expr::StringLit(..) => {
            ctx.error(span, "~ prefix not allowed on string literals");
            return err_expr(span);
        }
        _ => {
            ctx.error(
                span,
                "~ prefix can only be applied to numeric literals, not to variables or expressions",
            );
            let _ = resolve_expr(ctx, scope, inner, None);
            return err_expr(span);
        }
    };
    TypedExpr {
        kind: TypedExprKind::ApproxLit { text, is_neg },
        ty: target_ty,
        span,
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
