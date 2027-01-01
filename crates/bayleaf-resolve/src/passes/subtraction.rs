//! Subtraction is heterogeneous only for maps. Delay the right-hand bound
//! while the left-hand type can still become a map, e.g. through a later
//! assignment to an unannotated local.

use bayleaf_core::Span;
use bayleaf_syntax::BinOp;

use crate::model::scope::{OperandCheck, ResolverCtx};
use crate::model::types::Ty;
use crate::passes::expr_resolve::{
    is_assignable_subtype, is_assignable_subtype_opts, resolve_arith_binary_ty, resolve_failed_ty,
};
use crate::passes::local_types::needs_downcast;
use crate::passes::stmt_resolve::ty_has_proxy;

fn domain(ty: &Ty) -> Option<&Ty> {
    match ty.unwrap_newtype_and_subset_base() {
        Ty::Map(key, _) | Ty::IMap(key, _) => Some(key),
        _ => None,
    }
}

pub(super) fn may_be_map(ctx: &ResolverCtx, left: &Ty) -> bool {
    domain(left).is_some()
        || ctx.type_system_refresh
            && matches!(left, Ty::Proxy(id) if !ctx.unifier.is_numeric_proxy(*id))
}

/// A finite domain-removal set, even for an infinite map.
pub(super) struct Removal {
    key: Ty,
    right: Ty,
    span: Span,
}

impl Removal {
    fn wrong_set(&self, ctx: &mut ResolverCtx, detail: &str) {
        let key = resolve_failed_ty(&ctx.unifier, &self.key);
        let right = resolve_failed_ty(&ctx.unifier, &self.right);
        ctx.error(self.span, format!(
            "map subtraction expects right-hand operand to have type set<{key}> (instead got {right}){detail}"
        ));
    }

    /// Project the element type for the domain constraint. The refreshed
    /// resolver defaults numeric literals in the set independently of the map.
    fn infer(&self, ctx: &mut ResolverCtx) {
        let right = ctx.unifier.resolve(&self.right);
        match right.unwrap_newtype_and_subset_base() {
            Ty::Set(elem) => {
                let element = if ctx.type_system_refresh {
                    resolve_failed_ty(&ctx.unifier, elem)
                } else {
                    (**elem).clone()
                };
                if ctx.unifier.is_open(&self.key)
                    || ctx.unifier.is_open(&element)
                    || !ctx.type_system_refresh
                {
                    ctx.unifier.unify(&self.key, &element);
                }
            }
            Ty::Proxy(id) if !ctx.unifier.is_numeric_proxy(*id) => {
                ctx.unifier
                    .unify(&right, &Ty::Set(Box::new(self.key.clone())));
            }
            Ty::Error => {}
            _ => self.wrong_set(ctx, ""),
        }
    }

    fn check_key(&self, ctx: &mut ResolverCtx) {
        let key = resolve_failed_ty(&ctx.unifier, &self.key);
        let right = resolve_failed_ty(&ctx.unifier, &self.right);
        let Ty::Set(elem) = right.unwrap_newtype_and_subset_base() else {
            return;
        };
        if ctx.type_system_refresh {
            // The guard asks whether a key of this map can be in the set.
            if !is_assignable_subtype(&ctx.program, &key, elem)
                || needs_downcast(&ctx.program, &key, elem)
            {
                ctx.error(
                    self.span,
                    format!("element type of set expected to be {elem} (got {key})"),
                );
            }
        } else if !is_assignable_subtype_opts(false, &ctx.program, elem, &key) {
            self.wrong_set(
                ctx,
                &format!(" (covariant type parameter would require {elem} <: {key})"),
            );
        }
    }

    /// Refreshed inference also confirms the operator's finite-set requirement
    /// after solving the element bounds. This is distinct from projecting an
    /// element type during inference, which may have failed earlier.
    pub(super) fn confirm(&self, ctx: &mut ResolverCtx) {
        let right = resolve_failed_ty(&ctx.unifier, &self.right);
        if ctx.type_system_refresh
            && !matches!(
                right.unwrap_newtype_and_subset_base(),
                Ty::Set(_) | Ty::Error
            )
        {
            self.wrong_set(ctx, "");
        }
    }
}

pub(super) fn infer(ctx: &mut ResolverCtx, checks: &[OperandCheck]) -> Vec<Removal> {
    // Propagate ordinary arithmetic constraints first. An unannotated local
    // may be shared by several operators, so inspect its resolved type again
    // before applying the domain rule.
    for check in checks {
        if let OperandCheck::Subtraction {
            left,
            right,
            operator,
            ..
        } = check
            && domain(&ctx.unifier.resolve(left)).is_none()
        {
            resolve_arith_binary_ty(ctx, BinOp::Sub, left, right, *operator);
        }
    }
    let mut maps = Vec::new();
    for check in checks {
        let OperandCheck::Subtraction {
            left,
            right,
            operator,
            argument,
        } = check
        else {
            continue;
        };
        let left = ctx.unifier.resolve(left);
        if let Some(key) = domain(&left) {
            maps.push(Removal {
                key: key.clone(),
                right: right.clone(),
                span: if ctx.type_system_refresh {
                    *argument
                } else {
                    *operator
                },
            });
        }
    }
    // A literal or display with an undetermined element type must wait
    // for bounds from uses whose argument types are already known.
    let (deferred, ready): (Vec<_>, Vec<_>) = maps
        .iter()
        .partition(|r| ctx.type_system_refresh && ty_has_proxy(&ctx.unifier.resolve(&r.right)));
    for removal in ready.into_iter().chain(deferred) {
        removal.infer(ctx);
    }
    for removal in &maps {
        removal.check_key(ctx);
    }
    maps
}
