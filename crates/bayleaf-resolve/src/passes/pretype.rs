use std::collections::HashSet;

use crate::model::hir::{ResolvedProgram, TypeParamHir};
use crate::model::scope::{LateConst, ResolverCtx};
use crate::model::types::{DefId, Ty};

/// Look up a field, const, or function member on a resolved type (walking parent `extends` traits).
#[must_use]
#[allow(clippy::too_many_lines)]
pub fn lookup_member_type_on_ty(ctx: &ResolverCtx, rec_ty: &Ty, member_name: &str) -> Option<Ty> {
    match rec_ty.unwrap_subset_base() {
        Ty::Array { dims, .. } => {
            if member_name == "Length" && *dims == 1 {
                return Some(Ty::Int);
            }
            if let Some(rest) = member_name.strip_prefix("Length")
                && let Ok(idx) = rest.parse::<usize>()
                && idx < *dims
            {
                return Some(Ty::Int);
            }
            None
        }
        Ty::Ordinal => match member_name {
            "IsLimit" | "IsSucc" | "IsNat" => Some(Ty::Bool),
            "Offset" => Some(Ty::Int),
            _ => None,
        },
        Ty::Tuple(elems) => member_name
            .parse::<usize>()
            .ok()
            .and_then(|idx| elems.get(idx).cloned()),
        Ty::Arrow { params, .. } => match member_name {
            "requires" => Some(Ty::Arrow {
                kind: bayleaf_syntax::ArrowKind::Total,
                params: params.clone(),
                ret: Box::new(Ty::Bool),
            }),
            "reads" => Some(Ty::Arrow {
                kind: bayleaf_syntax::ArrowKind::Total,
                params: params.clone(),
                ret: Box::new(Ty::Set(Box::new(Ty::Object { nullable: true }))),
            }),
            _ => None,
        },
        Ty::Datatype { id, args, .. } => {
            let dt = ctx.datatype(*id)?;
            if let Some(ctor_name) = member_name.strip_suffix('?')
                && dt.ctors.iter().any(|c| c.name == ctor_name)
            {
                return Some(Ty::Bool);
            }
            let mapping = type_param_mapping(&dt.type_params, args);
            for c in &dt.ctors {
                if let Some(f) = c.params.iter().find(|p| p.name == member_name) {
                    return Some(f.ty.substitute_params(&mapping));
                }
            }
            lookup_consts_and_fns(ctx, &dt.consts, &dt.functions, &mapping, member_name)
                .or_else(|| lookup_in_parents(ctx, &dt.extends, &mapping, member_name))
        }
        Ty::Class { id, args, .. } => {
            let cl = ctx.class_decl(*id)?;
            let mapping = type_param_mapping(&cl.type_params, args);
            if let Some(f) = cl.fields.iter().find(|f| f.name == member_name) {
                return Some(f.ty.substitute_params(&mapping));
            }
            lookup_consts_and_fns(ctx, &cl.consts, &cl.functions, &mapping, member_name)
                .or_else(|| lookup_in_parents(ctx, &cl.extends, &mapping, member_name))
        }
        base_ty @ Ty::Trait { .. } => {
            let mut visited = HashSet::new();
            lookup_in_trait_chain(ctx, base_ty, member_name, &mut visited)
        }
        Ty::Newtype { id, .. } => {
            let nt = ctx.newtype(*id)?;
            lookup_consts_and_fns(ctx, &nt.consts, &nt.functions, &[], member_name)
                .or_else(|| lookup_in_parents(ctx, &nt.extends, &[], member_name))
        }
        Ty::Opaque { id, args, .. } => {
            let op = ctx.opaque(*id)?;
            let mapping = type_param_mapping(&op.type_params, args);
            lookup_consts_and_fns(ctx, &op.consts, &op.functions, &mapping, member_name)
                .or_else(|| lookup_in_parents(ctx, &op.extends, &mapping, member_name))
        }
        Ty::TypeParam { id, .. } => {
            let bounds = ctx.program.type_param_bounds.get(id)?;
            lookup_in_parents(ctx, bounds, &[], member_name)
        }
        _ => None,
    }
}

/// Pair each declared type parameter with the type argument at the same position.
pub(crate) fn type_param_mapping(type_params: &[TypeParamHir], args: &[Ty]) -> Vec<(u32, Ty)> {
    type_params
        .iter()
        .map(|tp| tp.id)
        .zip(args.iter().cloned())
        .collect()
}

fn lookup_in_parents(
    ctx: &ResolverCtx,
    parents: &[Ty],
    mapping: &[(u32, Ty)],
    member_name: &str,
) -> Option<Ty> {
    let mut visited = HashSet::new();
    parents.iter().find_map(|parent| {
        lookup_in_trait_chain(
            ctx,
            &parent.substitute_params(mapping),
            member_name,
            &mut visited,
        )
    })
}

fn lookup_in_trait_chain(
    ctx: &ResolverCtx,
    trait_ty: &Ty,
    member_name: &str,
    visited: &mut HashSet<DefId>,
) -> Option<Ty> {
    let Ty::Trait { id, args, .. } = trait_ty else {
        return None;
    };
    if !visited.insert(*id) {
        return None;
    }
    let tr = ctx.trait_decl(*id)?;
    let mapping = type_param_mapping(&tr.type_params, args);
    if let Some(f) = tr.fields.iter().find(|f| f.name == member_name) {
        return Some(f.ty.substitute_params(&mapping));
    }
    lookup_consts_and_fns(ctx, &tr.consts, &tr.functions, &mapping, member_name).or_else(|| {
        tr.extends.iter().find_map(|ext| {
            lookup_in_trait_chain(ctx, &ext.substitute_params(&mapping), member_name, visited)
        })
    })
}

fn lookup_consts_and_fns(
    ctx: &ResolverCtx,
    consts: &[DefId],
    functions: &[DefId],
    mapping: &[(u32, Ty)],
    member_name: &str,
) -> Option<Ty> {
    let const_ty = consts.iter().find_map(|cid| {
        let c = ctx.const_decl(*cid)?;
        (c.name == member_name).then(|| c.ty.substitute_params(mapping))
    });
    const_ty.or_else(|| {
        functions.iter().find_map(|fid| {
            let f = ctx.function(*fid)?;
            (f.name == member_name).then(|| Ty::Arrow {
                kind: bayleaf_syntax::ArrowKind::Pure,
                params: f
                    .params
                    .iter()
                    .map(|p| p.ty.substitute_params(mapping))
                    .collect(),
                ret: Box::new(f.return_ty.substitute_params(mapping)),
            })
        })
    })
}

/// Check whether `sub_ty` implements or extends `target_trait` (transitively).
#[must_use]
pub fn implements_trait(program: &ResolvedProgram, sub_ty: &Ty, target_trait: DefId) -> bool {
    let base_ty = sub_ty.unwrap_subset_base();
    let mut visited = HashSet::new();
    let parents = match base_ty {
        Ty::Trait { .. } => {
            return trait_contains(program, base_ty, target_trait, &mut visited);
        }
        Ty::Class { id, .. } => program
            .classes
            .iter()
            .find(|c| c.id == *id)
            .map(|c| &c.extends),
        Ty::Datatype { id, .. } => program
            .datatypes
            .iter()
            .find(|d| d.id == *id)
            .map(|d| &d.extends),
        Ty::Newtype { id, .. } => program
            .newtypes
            .iter()
            .find(|n| n.id == *id)
            .map(|n| &n.extends),
        Ty::Opaque { id, .. } => program
            .opaques
            .iter()
            .find(|o| o.id == *id)
            .map(|o| &o.extends),
        Ty::TypeParam { id, .. } => program.type_param_bounds.get(id),
        _ => None,
    };
    parents.is_some_and(|parents| {
        parents
            .iter()
            .any(|e| trait_contains(program, e, target_trait, &mut visited))
    })
}

fn trait_contains(
    program: &ResolvedProgram,
    ty: &Ty,
    target_trait: DefId,
    visited: &mut HashSet<DefId>,
) -> bool {
    let Ty::Trait { id, .. } = ty else {
        return false;
    };
    if *id == target_trait {
        return true;
    }
    if !visited.insert(*id) {
        return false;
    }
    program
        .traits
        .iter()
        .find(|t| t.id == *id)
        .is_some_and(|t| {
            t.extends
                .iter()
                .any(|e| trait_contains(program, e, target_trait, visited))
        })
}

fn late_const(ctx: &ResolverCtx, rec_ty: &Ty, name: &str) -> Option<LateConst> {
    let id = crate::passes::expr_resolve::lookup_const_on_ty(ctx, rec_ty, name)?;
    let c = ctx.const_decl(id)?;
    Some(LateConst {
        rec_ty: rec_ty.clone(),
        name: name.to_owned(),
        id,
        is_static: c.is_static,
        owner_args: crate::passes::expr_resolve::const_owner_args(ctx, rec_ty, c),
    })
}

/// Fixed-point solver for deferred member/call constraints (`--type-system-refresh` & proxy receivers).
pub fn solve_deferred_members(ctx: &mut ResolverCtx) {
    let deferred_in = std::mem::take(&mut ctx.deferred_in_bounds);
    for (lt, rt, _sp) in deferred_in {
        if matches!(ctx.unifier.resolve(&lt), Ty::Proxy(_)) {
            let _ = ctx.unifier.unify(&lt, &rt);
        }
    }

    let pending = std::mem::take(&mut ctx.deferred_members);
    for _ in 0..pending.len().max(1) {
        let mut changed = false;
        for item in &pending {
            let rec = ctx.unifier.resolve(&item.rec_ty);
            if matches!(rec, Ty::Proxy(_) | Ty::Error) {
                continue;
            }
            if let Some(member_ty) = lookup_member_type_on_ty(ctx, &rec, &item.member) {
                let target_ty = if item.is_call {
                    match member_ty {
                        Ty::Arrow { ret, .. } => *ret,
                        other => other,
                    }
                } else {
                    member_ty
                };
                let prev = ctx.unifier.resolve(&item.result_ty);
                if ctx.unifier.unify(&item.result_ty, &target_ty)
                    && ctx.unifier.resolve(&item.result_ty) != prev
                {
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    for item in pending {
        let rec = ctx.unifier.resolve(&item.rec_ty);
        if matches!(rec, Ty::Error | Ty::Proxy(_)) {
            continue;
        }
        if let Some(late) = late_const(ctx, &rec, &item.member) {
            ctx.late_consts.push(late);
        } else if lookup_member_type_on_ty(ctx, &rec, &item.member).is_none() {
            let kind = if item.is_call {
                "method/function"
            } else {
                "member"
            };
            ctx.error(
                item.span,
                format!("unresolved {kind} '{}' on type '{rec}'", item.member),
            );
        }
    }
}
