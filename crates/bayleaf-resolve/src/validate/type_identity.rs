//! Whether two types are the same type for a module, in declarations that Dafny compares.

use std::collections::HashMap;

use crate::model::hir::TypeParamHir;
use crate::model::scope::{ResolverCtx, TypeDef};
use crate::model::types::{DefId, Ty};

/// The types of all modules by ID, to compare types that two modules see in different ways. One
/// module can see only the name of a type, and a refining module can define a type again.
pub(super) struct TypeIdentity<'a> {
    ctx: &'a ResolverCtx,
    synonyms: HashMap<DefId, (&'a [TypeParamHir], &'a Ty)>,
    names: Vec<HashMap<DefId, &'a str>>,
}

impl<'a> TypeIdentity<'a> {
    pub(super) fn new(ctx: &'a ResolverCtx) -> Self {
        let mut synonyms = HashMap::new();
        let mut names = Vec::new();
        for module in &ctx.modules {
            let mut names_here = HashMap::new();
            for (name, definition) in &module.types {
                if let TypeDef::Synonym { id, params, rhs } = definition {
                    synonyms.entry(*id).or_insert((params.as_slice(), rhs));
                }
                names_here.insert(definition_id(definition), name.as_str());
            }
            names.push(names_here);
        }
        Self {
            ctx,
            synonyms,
            names,
        }
    }

    pub(super) fn is_same(&self, module: usize, one: &Ty, other: &Ty) -> bool {
        let scope = &self.ctx.modules[module];
        let imported = scope.alias_imports.values().chain(&scope.opened_imports);
        let refining = imported
            .map(|import| {
                let source = self.ctx.modules[*import].export_source_mod;
                source.unwrap_or(*import)
            })
            .filter(|import| self.ctx.modules[*import].refined_module.is_some());
        std::iter::once(module)
            .chain(refining)
            .any(|module| self.normal_form(module, one) == self.normal_form(module, other))
    }

    /// `ty` with the full types for synonyms and hidden types, and without names. The types of a
    /// refined module are the ones with the same name in `module`.
    fn normal_form(&self, module: usize, ty: &Ty) -> Ty {
        let named = match ty {
            Ty::Subset { id, args, .. }
            | Ty::Opaque { id, args, .. }
            | Ty::Datatype { id, args, .. } => Some((*id, args.as_slice(), None)),
            Ty::Newtype { id, .. } => Some((*id, &[][..], None)),
            Ty::Class {
                id, args, nullable, ..
            }
            | Ty::Trait {
                id, args, nullable, ..
            } => Some((*id, args.as_slice(), Some(*nullable))),
            _ => None,
        };
        let Some((id, args, nullable)) = named else {
            return ty.map_children(&mut |child| self.normal_form(module, child));
        };
        let id = self.id_in_refining_module(module, id);
        if let Some((params, full)) = self.synonyms.get(&id) {
            let arguments: Vec<(u32, Ty)> = (params.iter().map(|param| param.id))
                .zip(args.iter().cloned())
                .collect();
            return self.normal_form(module, &full.substitute_params(&arguments));
        }
        let args = args.iter().map(|arg| self.normal_form(module, arg));
        Ty::Class {
            id,
            name: String::new(),
            args: args.collect(),
            nullable: nullable.unwrap_or_default(),
        }
    }

    fn id_in_refining_module(&self, module: usize, id: DefId) -> DefId {
        let types = &self.ctx.modules[module].types;
        refined_modules(self.ctx, module)
            .find_map(|refined| self.names[refined].get(&id))
            .and_then(|name| types.get(*name).map(definition_id))
            .unwrap_or(id)
    }
}

/// The module that `module` refines, the one that this module refines, and so on.
pub(super) fn refined_modules(
    ctx: &ResolverCtx,
    module: usize,
) -> impl Iterator<Item = usize> + '_ {
    let refined = |module: &usize| ctx.modules[*module].refined_module;
    std::iter::successors(refined(&module), move |module| refined(module)).take(ctx.modules.len())
}

fn definition_id(definition: &TypeDef) -> DefId {
    match definition {
        TypeDef::Datatype(id)
        | TypeDef::Subset(id)
        | TypeDef::Opaque(id)
        | TypeDef::Synonym { id, .. }
        | TypeDef::Newtype { id, .. }
        | TypeDef::Class { id, .. }
        | TypeDef::Trait { id, .. } => *id,
    }
}
