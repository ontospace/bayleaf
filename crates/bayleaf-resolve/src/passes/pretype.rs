use std::collections::HashSet;

use crate::model::hir::ResolvedProgram;
use crate::model::scope::ResolverCtx;
use crate::model::types::{DefId, Ty};

/// Look up a field, const, or function member on a resolved type (walking parent `extends` traits).
#[must_use]
#[allow(clippy::too_many_lines)]
pub fn lookup_member_type_on_ty(
    program: &ResolvedProgram,
    rec_ty: &Ty,
    member_name: &str,
) -> Option<Ty> {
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
            let dt = program.datatypes.iter().find(|d| d.id == *id)?;
            if let Some(ctor_name) = member_name.strip_suffix('?')
                && dt.ctors.iter().any(|c| c.name == ctor_name)
            {
                return Some(Ty::Bool);
            }
            let mapping: Vec<(u32, Ty)> = dt
                .type_params
                .iter()
                .map(|tp| tp.id)
                .zip(args.iter().cloned())
                .collect();
            for c in &dt.ctors {
                if let Some(f) = c.params.iter().find(|p| p.name == member_name) {
                    return Some(f.ty.substitute_params(&mapping));
                }
            }
            if let Some(ty) =
                lookup_consts_and_fns(program, &dt.consts, &dt.functions, &mapping, member_name)
            {
                return Some(ty);
            }
            let mut visited = HashSet::new();
            for ext in &dt.extends {
                if let Some(ty) = lookup_in_trait_chain(
                    program,
                    &ext.substitute_params(&mapping),
                    member_name,
                    &mut visited,
                ) {
                    return Some(ty);
                }
            }
            None
        }
        Ty::Class { id, args, .. } => {
            let cl = program.classes.iter().find(|c| c.id == *id)?;
            let mapping: Vec<(u32, Ty)> = cl
                .type_params
                .iter()
                .map(|tp| tp.id)
                .zip(args.iter().cloned())
                .collect();
            if let Some(f) = cl.fields.iter().find(|f| f.name == member_name) {
                return Some(f.ty.substitute_params(&mapping));
            }
            if let Some(ty) =
                lookup_consts_and_fns(program, &cl.consts, &cl.functions, &mapping, member_name)
            {
                return Some(ty);
            }
            let mut visited = HashSet::new();
            for ext in &cl.extends {
                if let Some(ty) = lookup_in_trait_chain(
                    program,
                    &ext.substitute_params(&mapping),
                    member_name,
                    &mut visited,
                ) {
                    return Some(ty);
                }
            }
            None
        }
        base_ty @ Ty::Trait { .. } => {
            let mut visited = HashSet::new();
            lookup_in_trait_chain(program, base_ty, member_name, &mut visited)
        }
        Ty::Newtype { id, .. } => {
            let nt = program.newtypes.iter().find(|n| n.id == *id)?;
            if let Some(ty) =
                lookup_consts_and_fns(program, &nt.consts, &nt.functions, &[], member_name)
            {
                return Some(ty);
            }
            let mut visited = HashSet::new();
            for ext in &nt.extends {
                if let Some(ty) = lookup_in_trait_chain(program, ext, member_name, &mut visited) {
                    return Some(ty);
                }
            }
            None
        }
        Ty::Opaque { id, args, .. } => {
            let op = program.opaques.iter().find(|o| o.id == *id)?;
            let mapping: Vec<(u32, Ty)> = op
                .type_params
                .iter()
                .map(|tp| tp.id)
                .zip(args.iter().cloned())
                .collect();
            if let Some(ty) =
                lookup_consts_and_fns(program, &op.consts, &op.functions, &mapping, member_name)
            {
                return Some(ty);
            }
            let mut visited = HashSet::new();
            for ext in &op.extends {
                if let Some(ty) = lookup_in_trait_chain(
                    program,
                    &ext.substitute_params(&mapping),
                    member_name,
                    &mut visited,
                ) {
                    return Some(ty);
                }
            }
            None
        }
        Ty::TypeParam { id, .. } => {
            if let Some(bounds) = program.type_param_bounds.get(id) {
                let mut visited = HashSet::new();
                for b in bounds {
                    if let Some(ty) = lookup_in_trait_chain(program, b, member_name, &mut visited) {
                        return Some(ty);
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn lookup_in_trait_chain(
    program: &ResolvedProgram,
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
    let tr = program.traits.iter().find(|t| t.id == *id)?;
    let mapping: Vec<(u32, Ty)> = tr
        .type_params
        .iter()
        .map(|tp| tp.id)
        .zip(args.iter().cloned())
        .collect();
    if let Some(f) = tr.fields.iter().find(|f| f.name == member_name) {
        return Some(f.ty.substitute_params(&mapping));
    }
    if let Some(ty) =
        lookup_consts_and_fns(program, &tr.consts, &tr.functions, &mapping, member_name)
    {
        return Some(ty);
    }
    for ext in &tr.extends {
        if let Some(ty) = lookup_in_trait_chain(
            program,
            &ext.substitute_params(&mapping),
            member_name,
            visited,
        ) {
            return Some(ty);
        }
    }
    None
}

fn lookup_consts_and_fns(
    program: &ResolvedProgram,
    consts: &[DefId],
    functions: &[DefId],
    mapping: &[(u32, Ty)],
    member_name: &str,
) -> Option<Ty> {
    for cid in consts {
        if let Some(c) = program.consts.iter().find(|c| c.id == *cid)
            && c.name == member_name
        {
            return Some(c.ty.substitute_params(mapping));
        }
    }
    for fid in functions {
        if let Some(f) = program.functions.iter().find(|f| f.id == *fid)
            && f.name == member_name
        {
            let arrow = Ty::Arrow {
                kind: bayleaf_syntax::ArrowKind::Pure,
                params: f
                    .params
                    .iter()
                    .map(|p| p.ty.substitute_params(mapping))
                    .collect(),
                ret: Box::new(f.return_ty.substitute_params(mapping)),
            };
            return Some(arrow);
        }
    }
    None
}

/// Check whether `sub_ty` implements or extends `target_trait` (transitively).
#[must_use]
pub fn implements_trait(program: &ResolvedProgram, sub_ty: &Ty, target_trait: DefId) -> bool {
    let mut visited = HashSet::new();
    match sub_ty.unwrap_subset_base() {
        Ty::Class { id, .. } => program
            .classes
            .iter()
            .find(|c| c.id == *id)
            .is_some_and(|c| {
                c.extends
                    .iter()
                    .any(|e| trait_contains(program, e, target_trait, &mut visited))
            }),
        Ty::Trait { id, .. } => {
            *id == target_trait
                || program
                    .traits
                    .iter()
                    .find(|t| t.id == *id)
                    .is_some_and(|t| {
                        t.extends
                            .iter()
                            .any(|e| trait_contains(program, e, target_trait, &mut visited))
                    })
        }
        Ty::Datatype { id, .. } => {
            program
                .datatypes
                .iter()
                .find(|d| d.id == *id)
                .is_some_and(|d| {
                    d.extends
                        .iter()
                        .any(|e| trait_contains(program, e, target_trait, &mut visited))
                })
        }
        Ty::Newtype { id, .. } => program
            .newtypes
            .iter()
            .find(|n| n.id == *id)
            .is_some_and(|n| {
                n.extends
                    .iter()
                    .any(|e| trait_contains(program, e, target_trait, &mut visited))
            }),
        Ty::Opaque { id, .. } => program
            .opaques
            .iter()
            .find(|o| o.id == *id)
            .is_some_and(|o| {
                o.extends
                    .iter()
                    .any(|e| trait_contains(program, e, target_trait, &mut visited))
            }),
        Ty::TypeParam { id, .. } => program.type_param_bounds.get(id).is_some_and(|bounds| {
            bounds
                .iter()
                .any(|b| trait_contains(program, b, target_trait, &mut visited))
        }),
        _ => false,
    }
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
            if let Some(member_ty) = lookup_member_type_on_ty(&ctx.program, &rec, &item.member) {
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
        if lookup_member_type_on_ty(&ctx.program, &rec, &item.member).is_none() {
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
