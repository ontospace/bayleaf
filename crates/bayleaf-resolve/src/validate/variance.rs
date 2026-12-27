//! Checks that a type declaration uses its type parameters according to their variance.
//!
//! This is `CheckVariance` of Dafny. A place is lax if there can be more values than the type
//! argument has, for example left of an arrow or in `iset<T>`. A strict type parameter, and the
//! type that the declaration defines, cannot be in such a place.

use std::collections::HashSet;

use bayleaf_core::Span;
use bayleaf_syntax::{TypeExpr, TypeVariance};

use super::call_graph::CallGraph;
use super::meta::{ValidationMeta, is_inc};
use super::written_types::Shape;
use crate::model::scope::ResolverCtx;
use crate::model::types::{DefId, Ty};
use crate::passes::decl_resolve::PendingUnits;

/// Checks all modules that are not in `failed`.
pub(super) fn check_variance(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
    graph: &CallGraph,
    failed: &HashSet<usize>,
) -> Vec<(Span, String)> {
    let is_checked = |span: Span| {
        !is_inc(pending, span) && !failed.contains(&pending.module_spans.module_at(span))
    };
    let types = pending
        .types
        .iter()
        .map(|t| (t.id, &t.decl.name, &t.decl.extends));
    let subsets = pending
        .subsets
        .iter()
        .map(|s| (s.id, &s.decl.name, &s.decl.extends));
    let newtypes = pending
        .newtypes
        .iter()
        .map(|n| (n.id, &n.decl.name, &n.decl.extends));
    let datatypes = pending
        .datatypes
        .iter()
        .map(|d| (d.id, &d.decl.name, &d.decl.extends));
    let opaques = pending
        .opaques
        .iter()
        .map(|o| (o.id, &o.decl.name, &o.decl.extends));
    let traits = pending
        .traits
        .iter()
        .map(|t| (t.id, &t.decl.name, &t.decl.extends));
    let classes = pending
        .classes
        .iter()
        .map(|c| (c.id, &c.decl.name, &c.decl.extends));
    let owners = (types.chain(subsets).chain(newtypes))
        .chain(datatypes.chain(opaques).chain(traits).chain(classes))
        .filter(|(_, name, _)| is_checked(name.span));
    let mut check = VarianceCheck {
        ctx,
        meta,
        graph,
        owner: DefId(u32::MAX),
        errors: Vec::new(),
    };
    let reference_types = (pending
        .classes
        .iter()
        .map(|c| (&c.decl.type_params, "class")))
    .chain(
        pending
            .traits
            .iter()
            .map(|t| (&t.decl.type_params, "trait")),
    );
    for (params, kind) in reference_types {
        for param in params {
            if param.variance != TypeVariance::Invariant && is_checked(param.name.span) {
                let message =
                    format!("{kind} declarations only support non-variant type parameters");
                check.errors.push((param.name.span, message));
            }
        }
    }
    // Without such a type parameter, only the types can show a place that is lax.
    let has_lax_params = !ctx.program.lax_type_params.is_empty();
    for (id, name, written_parents) in owners {
        let parents = parents(ctx, id);
        let has_params = meta
            .type_params
            .get(&id)
            .is_some_and(|params| !params.is_empty());
        if !has_params && !has_lax_params && !has_lax_place(ctx, id) {
            continue;
        }
        check.owner = id;
        for shape in parts(ctx, meta, id) {
            check.visit(&shape, TypeVariance::Covariant, false);
        }
        for (index, parent) in parents.iter().enumerate() {
            let span = written_parents.get(index).map_or(name.span, TypeExpr::span);
            check.visit(
                &meta.written.at(span, parent),
                TypeVariance::Covariant,
                false,
            );
        }
    }
    let mut errors = check.errors;
    errors.sort_by_key(|(span, _)| (span.file, span.start));
    errors
}

/// The types that a declaration consists of: the right side, the base type or the fields.
fn parts(ctx: &ResolverCtx, meta: &ValidationMeta, id: DefId) -> Vec<Shape> {
    if let Some(shape) = meta.written.right_side(id) {
        return vec![shape.clone()];
    }
    if let Some(newtype) = ctx.newtype(id) {
        return (meta.written.find(newtype.span, &newtype.base))
            .into_iter()
            .collect();
    }
    let fields = (ctx.datatype(id).into_iter())
        .flat_map(|datatype| &datatype.ctors)
        .flat_map(|ctor| &ctor.params);
    fields
        .map(|field| meta.written.at(field.span, &field.ty))
        .collect()
}

fn parents(ctx: &ResolverCtx, id: DefId) -> &[Ty] {
    (ctx.datatype(id).map(|d| d.extends.as_slice()))
        .or_else(|| ctx.newtype(id).map(|n| n.extends.as_slice()))
        .or_else(|| ctx.class_decl(id).map(|c| c.extends.as_slice()))
        .or_else(|| ctx.trait_decl(id).map(|t| t.extends.as_slice()))
        .or_else(|| ctx.opaque(id).map(|o| o.extends.as_slice()))
        .unwrap_or_default()
}

/// Whether a type in the declaration has a function type or an infinite collection in it.
fn has_lax_place(ctx: &ResolverCtx, id: DefId) -> bool {
    fn is_lax(ty: &Ty) -> bool {
        let mut found = matches!(ty, Ty::Arrow { .. } | Ty::ISet(_) | Ty::IMap(..));
        ty.for_each_child(&mut |child| found = found || is_lax(child));
        found
    }
    let Some(datatype) = ctx.datatype(id) else {
        return true;
    };
    let mut fields = datatype.ctors.iter().flat_map(|ctor| &ctor.params);
    fields.any(|field| is_lax(&field.ty)) || datatype.extends.iter().any(is_lax)
}

struct VarianceCheck<'a> {
    ctx: &'a ResolverCtx,
    meta: &'a ValidationMeta,
    graph: &'a CallGraph,
    owner: DefId,
    errors: Vec<(Span, String)>,
}

impl VarianceCheck<'_> {
    /// `context` is `Invariant` where a type parameter must have no variance.
    fn visit(&mut self, shape: &Shape, context: TypeVariance, is_lax: bool) {
        if let Some((id, name)) = &shape.def {
            // Dafny does not find the cycle through a parent of a class or trait.
            if is_lax && self.ctx.datatype(*id).is_some() && self.is_part_of_owner(*id) {
                self.errors.push((shape.origin, format!("using the type being defined ('{name}') here would cause a logical inconsistency by defining a type whose cardinality exceeds itself (like the Continuum Transfunctioner, you might say its power would then be exceeded only by its mystery)")));
            }
            let params = self.meta.type_params.get(id);
            for (index, arg) in shape.args.iter().enumerate() {
                let param = params.and_then(|params| params.get(index));
                let direction =
                    param.map_or(TypeVariance::Invariant, |(id, _)| self.direction(*id));
                let is_strict = param.is_none_or(|(id, _)| self.is_strict(*id));
                self.visit(arg, inner(context, direction), is_lax || !is_strict);
            }
            return;
        }
        match &shape.ty {
            Ty::TypeParam { id, name } => self.type_param(*id, name, shape.origin, context, is_lax),
            Ty::Arrow { params, .. } => {
                for (index, arg) in shape.args.iter().enumerate() {
                    if index < params.len() {
                        self.visit(arg, inner(context, TypeVariance::Contravariant), true);
                    } else {
                        self.visit(arg, context, is_lax);
                    }
                }
            }
            Ty::Array { .. } => {
                for arg in &shape.args {
                    self.visit(arg, TypeVariance::Invariant, is_lax);
                }
            }
            ty => {
                // The keys of an infinite map and the elements of an infinite set are lax.
                let is_infinite = matches!(ty, Ty::ISet(_) | Ty::IMap(..));
                for (index, arg) in shape.args.iter().enumerate() {
                    self.visit(arg, context, is_lax || is_infinite && index == 0);
                }
            }
        }
    }

    fn type_param(&mut self, id: u32, name: &str, at: Span, context: TypeVariance, is_lax: bool) {
        let direction = self.direction(id);
        let message = format!(
            "formal type parameter '{name}' is not used according to its variance specification"
        );
        if direction != TypeVariance::Invariant && direction != context {
            self.errors.push((at, message));
        } else if is_lax && self.is_strict(id) {
            let hint = if direction == TypeVariance::Invariant {
                format!("declaring '{name}' as '-{name}' or '!{name}'")
            } else {
                format!("changing the declaration from '+{name}' to '*{name}'")
            };
            self.errors.push((
                at,
                format!("{message} (it is used left of an arrow) (perhaps try {hint})"),
            ));
        }
    }

    fn direction(&self, param: u32) -> TypeVariance {
        let variances = &self.ctx.program.type_param_variances;
        variances
            .get(&param)
            .copied()
            .unwrap_or(TypeVariance::Invariant)
    }

    fn is_strict(&self, param: u32) -> bool {
        !self.ctx.program.lax_type_params.contains(&param)
    }

    /// Whether the declaration needs the type `id`, and `id` needs the declaration.
    fn is_part_of_owner(&self, id: DefId) -> bool {
        self.graph.in_same_component(self.owner, id)
            || self.mentions(self.owner, id) && self.mentions(id, self.owner)
    }

    fn mentions(&self, from: DefId, to: DefId) -> bool {
        let mut seen = HashSet::from([from]);
        let mut open = parts(self.ctx, self.meta, from);
        while let Some(shape) = open.pop() {
            if let Some((id, _)) = &shape.def {
                if *id == to {
                    return true;
                }
                if seen.insert(*id) {
                    open.extend(parts(self.ctx, self.meta, *id));
                }
            }
            open.extend(shape.args);
        }
        false
    }
}

/// The variance that a type argument for a parameter with `direction` must have.
const fn inner(context: TypeVariance, direction: TypeVariance) -> TypeVariance {
    match (context, direction) {
        (TypeVariance::Covariant, direction) => direction,
        (TypeVariance::Contravariant, TypeVariance::Covariant) => TypeVariance::Contravariant,
        (TypeVariance::Contravariant, TypeVariance::Contravariant) => TypeVariance::Covariant,
        _ => TypeVariance::Invariant,
    }
}
