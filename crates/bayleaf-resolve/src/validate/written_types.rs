//! Types as the program has them: with their synonyms, and with the position of each name.
//!
//! `Ty` has neither. Dafny checks type arguments on the types as they are written, and it reports
//! an error at the name of the type, also if the type comes to a variable by inference.

use std::collections::{HashMap, HashSet};

use bayleaf_core::Span;

use crate::model::scope::{ResolverCtx, TypeDef, WrittenType};
use crate::model::types::{DefId, Ty, deep_base_type};
use crate::passes::decl_resolve::PendingUnits;

/// A type with its synonyms and positions.
#[derive(Debug, Clone)]
pub(super) struct Shape {
    /// The type without synonyms.
    pub(super) ty: Ty,
    /// The declaration that gets the arguments, and its name. Built-in types have none.
    pub(super) def: Option<(DefId, String)>,
    pub(super) args: Vec<Self>,
    /// The name of the type.
    pub(super) origin: Span,
}

impl Shape {
    /// A type that no part of the program has in this form. `origin` gives the position of a name.
    pub(super) fn inferred(ty: &Ty, origin: &dyn Fn(Option<DefId>) -> Span) -> Self {
        let shapes = |args: &[Ty]| args.iter().map(|a| Self::inferred(a, origin)).collect();
        let (def, args) = match ty {
            Ty::Datatype { id, name, args }
            | Ty::Subset { id, name, args, .. }
            | Ty::Opaque { id, name, args }
            | Ty::Class { id, name, args, .. }
            | Ty::Trait { id, name, args, .. } => (Some((*id, name.clone())), shapes(args)),
            // The arguments of a newtype are not a part of its `Ty`.
            Ty::Newtype { id, name, .. } => (Some((*id, name.clone())), Vec::new()),
            _ => {
                let mut args = Vec::new();
                ty.for_each_child(&mut |child| args.push(Self::inferred(child, origin)));
                (None, args)
            }
        };
        Self {
            ty: ty.clone(),
            origin: origin(def.as_ref().map(|(id, _)| *id)),
            def,
            args,
        }
    }

    /// A built-in type with these arguments.
    pub(super) const fn built_in(ty: Ty, args: Vec<Self>, origin: Span) -> Self {
        Self {
            ty,
            def: None,
            args,
            origin,
        }
    }

    /// This shape for `ty`, which is the same type or has only other kinds of arrows.
    pub(super) fn fit(mut self, ty: &Ty) -> Option<Self> {
        if self.ty == *ty {
            return Some(self);
        }
        let is_same = match (&self.ty, ty) {
            (Ty::Datatype { id, .. }, Ty::Datatype { id: other, .. })
            | (Ty::Class { id, .. }, Ty::Class { id: other, .. })
            | (Ty::Trait { id, .. }, Ty::Trait { id: other, .. })
            | (Ty::Opaque { id, .. }, Ty::Opaque { id: other, .. }) => {
                id == other && self.def.as_ref().is_some_and(|(def, _)| def == id)
            }
            (Ty::Seq(_), Ty::Seq(_))
            | (Ty::Set(_), Ty::Set(_))
            | (Ty::ISet(_), Ty::ISet(_))
            | (Ty::MultiSet(_), Ty::MultiSet(_))
            | (Ty::Map(..), Ty::Map(..))
            | (Ty::IMap(..), Ty::IMap(..))
            | (Ty::Tuple(_), Ty::Tuple(_))
            | (Ty::Arrow { .. }, Ty::Arrow { .. }) => self.def.is_none(),
            _ => false,
        };
        let mut children = Vec::new();
        ty.for_each_child(&mut |child| children.push(child.clone()));
        if !is_same || children.len() != self.args.len() {
            return None;
        }
        let args = std::mem::take(&mut self.args).into_iter().zip(&children);
        self.args = args
            .map(|(arg, child)| arg.fit(child))
            .collect::<Option<_>>()?;
        self.ty = ty.clone();
        Some(self)
    }

    /// The type to write in a message.
    pub(super) fn display(&self) -> Ty {
        let mut args = self.args.iter().map(Self::display);
        match (&self.def, &self.ty) {
            (
                Some((id, name)),
                Ty::Class { nullable: true, .. } | Ty::Trait { nullable: true, .. },
            ) => Ty::Class {
                id: *id,
                name: name.strip_suffix('?').unwrap_or(name).to_owned(),
                args: args.collect(),
                nullable: true,
            },
            (Some((id, name)), _) => Ty::Datatype {
                id: *id,
                name: name.clone(),
                args: args.collect(),
            },
            (None, ty) => {
                ty.map_children(&mut |child| args.next().unwrap_or_else(|| child.clone()))
            }
        }
    }

    pub(super) fn substitute(&self, mapping: &[(u32, Self)]) -> Self {
        if mapping.is_empty() {
            return self.clone();
        }
        let types: Vec<(u32, Ty)> = mapping.iter().map(|(id, s)| (*id, s.ty.clone())).collect();
        self.substitute_with(mapping, &types)
    }

    fn substitute_with(&self, mapping: &[(u32, Self)], types: &[(u32, Ty)]) -> Self {
        if self.def.is_none()
            && let Ty::TypeParam { id, .. } = &self.ty
            && let Some((_, arg)) = mapping.iter().find(|(param, _)| param == id)
        {
            return arg.clone();
        }
        Self {
            ty: self.ty.substitute_params(types),
            def: self.def.clone(),
            args: (self.args.iter())
                .map(|a| a.substitute_with(mapping, types))
                .collect(),
            origin: self.origin,
        }
    }

    /// Finds the type parameters in `self`, the type of a formal parameter, from the actual type.
    pub(super) fn match_params(&self, actual: &Self, found: &mut Vec<(u32, Self)>) {
        if self.def.is_none()
            && let Ty::TypeParam { id, .. } = &self.ty
        {
            if found.iter().all(|(param, _)| param != id) {
                found.push((*id, actual.clone()));
            }
            return;
        }
        let is_same_type = match (&self.def, &actual.def) {
            (Some((formal, _)), Some((actual, _))) => formal == actual,
            (None, None) => std::mem::discriminant(&self.ty) == std::mem::discriminant(&actual.ty),
            _ => false,
        };
        if is_same_type && self.args.len() == actual.args.len() {
            for (formal, actual) in self.args.iter().zip(&actual.args) {
                formal.match_params(actual, found);
            }
        }
    }
}

/// The written types of the program, in the order of their positions.
pub(super) struct WrittenTypes {
    types: Vec<WrittenType>,
    /// The type parameters and the right side of each synonym and subset type.
    right_sides: HashMap<DefId, (Vec<u32>, Shape)>,
}

impl WrittenTypes {
    pub(super) fn new(ctx: &ResolverCtx, pending: &PendingUnits) -> Self {
        let mut types = ctx.written_types.clone();
        for written in &mut types {
            let args = written.args.iter_mut().map(|(_, ty)| ty);
            for ty in args.chain([&mut written.ty]) {
                *ty = ctx.unifier.resolve(ty).default_proxies(&HashSet::new());
            }
        }
        // The outer type is before the types in it.
        types.sort_by_key(|t| (t.span.file, t.span.start, std::cmp::Reverse(t.span.end)));
        types.dedup_by(|a, b| {
            a.span == b.span && a.def == b.def && a.ty == b.ty && a.args == b.args
        });
        let mut index = Self {
            types,
            right_sides: HashMap::new(),
        };
        let mut right_sides = HashMap::new();
        for synonym in &pending.types {
            let Some(bayleaf_syntax::TypeSynonymRhs::Synonym(rhs)) = &synonym.decl.rhs else {
                continue;
            };
            let types = &ctx.modules[synonym.mod_idx].types;
            if let Some(TypeDef::Synonym {
                id,
                params,
                rhs: ty,
            }) = types.get(&synonym.decl.name.name)
                && *id == synonym.id
            {
                let params = params.iter().map(|p| p.id).collect();
                right_sides.insert(*id, (params, index.at(rhs.span(), ty)));
            }
        }
        for subset in &pending.subsets {
            if let Some(bayleaf_syntax::TypeSynonymRhs::Subset { base, .. }) = &subset.decl.rhs
                && let Some(decl) = ctx.subset(subset.id)
            {
                let span = base
                    .as_ref()
                    .map_or(decl.span, bayleaf_syntax::TypeExpr::span);
                let params = decl.type_params.iter().map(|p| p.id).collect();
                right_sides.insert(subset.id, (params, index.at(span, &decl.base)));
            }
        }
        // A type in its own right side has no end. Another check reports it.
        let endless: Vec<DefId> = (right_sides.keys().copied())
            .filter(|id| is_in_right_side(&right_sides, *id))
            .collect();
        for id in endless {
            right_sides.remove(&id);
        }
        index.right_sides = right_sides;
        index
    }

    /// The right side of a synonym or a subset type.
    pub(super) fn right_side(&self, id: DefId) -> Option<&Shape> {
        self.right_sides.get(&id).map(|(_, rhs)| rhs)
    }

    /// Replaces a synonym or a subset type by its right side.
    pub(super) fn expand(&self, shape: &Shape) -> Shape {
        let mut shape = shape.clone();
        while let Some(rhs) = self.expand_one(&shape) {
            shape = rhs;
        }
        shape
    }

    /// When inferring a component, Dafny expands the raw right side of a
    /// synonym before substituting the caller's printable arguments. Thus
    /// `type Row = seq<Key>` erases the name `Key`, but `Row<Key>` with
    /// `type Row<T> = seq<T>` retains it.
    pub(super) fn pretype_components(&self, mut shape: Shape) -> Shape {
        while let Some((id, _)) = &shape.def
            && let Some((params, rhs)) = self.right_sides.get(id)
            && params.len() == shape.args.len()
        {
            let mapping: Vec<_> = params.iter().copied().zip(shape.args).collect();
            shape = if matches!(shape.ty, Ty::Subset { id: subset, .. } if subset == *id) {
                rhs.substitute(&mapping)
            } else {
                Shape::inferred(&rhs.ty, &|_| rhs.origin).substitute(&mapping)
            };
        }
        shape
    }

    /// Convert a pre-type back to a type. A transparent synonym retains
    /// its original right side with the inferred type arguments. A subset
    /// or a built-in collection contributes its unconstrained pre-type.
    pub(super) fn binder_type(&self, shape: &Shape) -> Ty {
        if let Some((id, _)) = &shape.def
            && let Some((params, rhs)) = self.right_sides.get(id)
        {
            let args = shape.args.iter().map(|arg| self.binder_type(arg));
            let mapping: Vec<_> = params.iter().copied().zip(args).collect();
            return if matches!(shape.ty, Ty::Subset { id: subset, .. } if subset == *id) {
                deep_base_type(&rhs.ty).substitute_params(&mapping)
            } else {
                rhs.ty.substitute_params(&mapping)
            };
        }
        match &shape.ty {
            Ty::Nat => Ty::Int,
            ty @ Ty::Newtype { .. } => ty.clone(),
            ty => {
                let mut args = shape.args.iter();
                ty.map_children(&mut |child| {
                    args.next()
                        .map_or_else(|| child.clone(), |arg| self.binder_type(arg))
                })
            }
        }
    }

    /// The right side of the synonym or subset type `shape`, with its arguments.
    pub(super) fn expand_one(&self, shape: &Shape) -> Option<Shape> {
        let (id, _) = shape.def.as_ref()?;
        let (params, rhs) = self.right_sides.get(id)?;
        if params.len() != shape.args.len() {
            return None;
        }
        let args = shape.args.iter().cloned();
        let mapping: Vec<_> = params.iter().copied().zip(args).collect();
        Some(rhs.substitute(&mapping))
    }

    /// The first type in `span` that resolves to `ty`. An argument that is not written has a dummy
    /// position.
    pub(super) fn find(&self, span: Span, ty: &Ty) -> Option<Shape> {
        let first =
            (self.types).partition_point(|t| (t.span.file, t.span.start) < (span.file, span.start));
        (self.types.get(first..)?.iter())
            .take_while(|t| t.span.file == span.file && t.span.start < span.end)
            .find(|t| t.span.end <= span.end && t.ty == *ty)
            .map(|t| self.shape(t))
    }

    /// The types in `span` that are not a part of another type there.
    pub(super) fn outer_types(&self, span: Span) -> Vec<(Span, Shape)> {
        let first =
            (self.types).partition_point(|t| (t.span.file, t.span.start) < (span.file, span.start));
        let mut end = span.start;
        let mut found = Vec::new();
        for written in self.types.get(first..).into_iter().flatten() {
            if written.span.file != span.file || written.span.start >= span.end {
                break;
            }
            if written.span.start >= end && written.span.end <= span.end {
                end = written.span.end;
                found.push((written.span, self.shape(written)));
            }
        }
        found
    }

    /// The first type after `span`, if it resolves to `ty`.
    pub(super) fn after(&self, span: Span, ty: &Ty) -> Option<Shape> {
        let first =
            (self.types).partition_point(|t| (t.span.file, t.span.start) < (span.file, span.end));
        (self.types.get(first))
            .filter(|t| t.span.file == span.file && t.ty == *ty)
            .map(|t| self.shape(t))
    }

    /// The type `ty` that is written in `span`.
    pub(super) fn at(&self, span: Span, ty: &Ty) -> Shape {
        if let Ty::Ghost(inner) = ty {
            return Shape::built_in(ty.clone(), vec![self.at(span, inner)], span);
        }
        self.find(span, ty)
            .unwrap_or_else(|| Shape::inferred(ty, &|_| span))
    }

    fn shape(&self, written: &WrittenType) -> Shape {
        let args = written.args.iter().map(|(span, ty)| {
            // A part has always a smaller span, so this ends.
            if *span == Span::dummy() {
                Shape::inferred(ty, &|_| Span::dummy())
            } else if *span == written.span {
                Shape::inferred(ty, &|_| written.name_span)
            } else {
                self.at(*span, ty)
            }
        });
        Shape {
            ty: written.ty.clone(),
            args: args.collect(),
            def: written.def.map(|id| (id, written.name.clone())),
            origin: written.name_span,
        }
    }
}

/// Whether the right side of `id` contains `id`, also through other right sides.
fn is_in_right_side(right_sides: &HashMap<DefId, (Vec<u32>, Shape)>, id: DefId) -> bool {
    let mut seen = HashSet::new();
    let mut open: Vec<&Shape> = right_sides
        .get(&id)
        .map(|(_, rhs)| rhs)
        .into_iter()
        .collect();
    while let Some(shape) = open.pop() {
        open.extend(&shape.args);
        if let Some((part, _)) = &shape.def {
            if *part == id {
                return true;
            }
            if seen.insert(*part) {
                open.extend(right_sides.get(part).map(|(_, rhs)| rhs));
            }
        }
    }
    false
}
