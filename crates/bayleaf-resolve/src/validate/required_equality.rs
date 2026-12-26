//! Finds the type parameters that must support equality because of the types in a signature.
//!
//! This is `InferEqualitySupport` of Dafny. It needs the types as they are written: in
//! `function F<T>(w: W<T>)` with `type W<X(==)> = seq<X>`, the synonym needs the equality.

use std::collections::{HashMap, HashSet};

use bayleaf_core::Span;
use bayleaf_syntax::TypeExpr;

use crate::model::scope::ResolverCtx;
use crate::model::types::{DefId, Ty};
use crate::passes::decl_resolve::PendingUnits;

use super::meta::ParamBounds;
use super::written_types::{Shape, WrittenTypes};

/// The parameters of a declaration, and the types that can need equality for them.
struct Signature {
    id: DefId,
    types: Vec<Shape>,
    /// The results of a method or an iterator.
    results: Vec<Shape>,
}

/// Adds the need for equality to `reqs`, and returns the type parameters that got it.
#[allow(clippy::too_many_lines)]
pub(super) fn infer_required_equality(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    written: &WrittenTypes,
    params: &HashMap<DefId, Vec<(u32, String)>>,
    reqs: &mut HashMap<DefId, Vec<ParamBounds>>,
    is_ghost: &dyn Fn(DefId) -> bool,
) -> HashSet<u32> {
    let program = &ctx.program;
    let shape = |span: Span, ty: &Ty| {
        (written.find(span, ty)).unwrap_or_else(|| Shape::inferred(ty, &|_| span))
    };
    let mut inference = Inference {
        written,
        params,
        reqs,
        found: HashSet::new(),
    };

    let mut types: Vec<Signature> = Vec::new();
    for datatype in &program.datatypes {
        let fields = datatype.ctors.iter().flat_map(|c| &c.params);
        let parents = datatype.extends.iter().map(|t| shape(datatype.span, t));
        types.push(Signature {
            id: datatype.id,
            types: fields
                .map(|p| shape(p.span, &p.ty))
                .chain(parents)
                .collect(),
            results: Vec::new(),
        });
    }
    let synonyms = pending.types.iter().map(|t| t.id);
    for id in synonyms.chain(program.subsets.iter().map(|s| s.id)) {
        types.push(Signature {
            id,
            types: written.right_side(id).cloned().into_iter().collect(),
            results: Vec::new(),
        });
    }
    for newtype in &pending.newtypes {
        if let (Some(base), Some(decl)) = (&newtype.decl.base, ctx.newtype(newtype.id)) {
            types.push(Signature {
                id: newtype.id,
                types: vec![shape(base.span(), &decl.base)],
                results: Vec::new(),
            });
        }
    }
    let provided = provided_types(ctx, pending);
    types.retain(|signature| !provided.contains(&signature.id));
    while types
        .iter()
        .any(|signature| inference.each_param(signature))
    {}

    for iterator in &pending.iterators {
        let class = ctx.class_decl(iterator.class_id);
        let part = |params: &[bayleaf_syntax::Param]| {
            (params.iter())
                .filter_map(|param| {
                    let name = &param.name.as_ref()?.name;
                    let field = class?.fields.iter().find(|f| f.name == *name)?;
                    let span = param.ty.as_ref().map_or(param.span, TypeExpr::span);
                    Some(shape(span, &field.ty))
                })
                .collect()
        };
        inference.each_param(&Signature {
            id: iterator.class_id,
            types: part(&iterator.decl.params),
            results: part(&iterator.decl.yields),
        });
    }
    // Dafny does not look at the members of datatypes, newtypes and abstract types.
    let has_inference = |owner: Option<DefId>| {
        owner.is_none_or(|id| ctx.class_decl(id).is_some() || ctx.trait_decl(id).is_some())
    };
    let result_spans: HashMap<DefId, Span> = (pending.functions.iter())
        .filter_map(|f| Some((f.id, f.decl.return_type.as_ref()?.span())))
        .collect();
    for function in &program.functions {
        if has_inference(function.enclosing_datatype) && !is_ghost(function.id) {
            let span = result_spans
                .get(&function.id)
                .copied()
                .unwrap_or(function.span);
            let params = function.params.iter().map(|p| shape(p.span, &p.ty));
            inference.each_param(&Signature {
                id: function.id,
                types: std::iter::once(shape(span, &function.return_ty))
                    .chain(params)
                    .collect(),
                results: Vec::new(),
            });
        }
    }
    for method in &program.methods {
        if has_inference(method.enclosing_datatype) && !is_ghost(method.id) {
            inference.each_param(&Signature {
                id: method.id,
                types: method.params.iter().map(|p| shape(p.span, &p.ty)).collect(),
                results: method
                    .returns
                    .iter()
                    .map(|r| shape(r.span, &r.ty))
                    .collect(),
            });
        }
    }
    inference.found
}

/// The types that an export set gives without their definition. Different modules see different
/// parts of them, so Dafny infers nothing from the definition.
fn provided_types(ctx: &ResolverCtx, pending: &PendingUnits) -> HashSet<DefId> {
    let mut provided = HashSet::new();
    let datatypes = pending
        .datatypes
        .iter()
        .map(|d| (d.mod_idx, &d.decl.name, d.id));
    let synonyms = pending
        .types
        .iter()
        .map(|t| (t.mod_idx, &t.decl.name, t.id));
    let subsets = pending
        .subsets
        .iter()
        .map(|s| (s.mod_idx, &s.decl.name, s.id));
    let newtypes = pending
        .newtypes
        .iter()
        .map(|n| (n.mod_idx, &n.decl.name, n.id));
    for (module, name, id) in datatypes.chain(synonyms).chain(subsets).chain(newtypes) {
        let exports = ctx.modules.get(module).into_iter().flat_map(|m| &m.exports);
        if exports.flat_map(|e| &e.provides).any(|item| {
            matches!(item.path.as_slice(), [only] if only.name == name.name || only.name == "*")
        }) {
            provided.insert(id);
        }
    }
    provided
}

struct Inference<'a> {
    written: &'a WrittenTypes,
    params: &'a HashMap<DefId, Vec<(u32, String)>>,
    reqs: &'a mut HashMap<DefId, Vec<ParamBounds>>,
    found: HashSet<u32>,
}

impl Inference<'_> {
    /// Looks at each parameter of a declaration. Returns whether one got the need for equality.
    fn each_param(&mut self, signature: &Signature) -> bool {
        let mut has_changed = false;
        let mut is_done = false;
        let params = self
            .params
            .get(&signature.id)
            .map_or(&[][..], Vec::as_slice);
        for (index, (param, _)) in params.iter().enumerate() {
            if self.has_equality(signature.id, index) {
                continue;
            }
            let needs = |types: &[Shape]| types.iter().any(|ty| self.needs_equality(*param, ty));
            // As in Dafny, a need from the inputs stops the search in the results, also for the
            // parameters after this one.
            let from_types = needs(&signature.types);
            is_done |= from_types;
            if from_types || (!is_done && needs(&signature.results)) {
                has_changed = true;
                self.found.insert(*param);
                let reqs = self.reqs.get_mut(&signature.id);
                if let Some((req, _)) = reqs.and_then(|reqs| reqs.get_mut(index)) {
                    req.eq = true;
                }
            }
        }
        has_changed
    }

    fn has_equality(&self, id: DefId, index: usize) -> bool {
        let reqs = self.reqs.get(&id);
        reqs.and_then(|reqs| reqs.get(index))
            .is_none_or(|(req, _)| req.eq)
    }

    fn needs_equality(&self, param: u32, shape: &Shape) -> bool {
        let is_param =
            |ty: &Ty| matches!(ty.unwrap_subset_base(), Ty::TypeParam { id, .. } if *id == param);
        let Some((id, _)) = &shape.def else {
            let is_key = matches!(
                shape.ty,
                Ty::Set(_) | Ty::ISet(_) | Ty::MultiSet(_) | Ty::Map(..) | Ty::IMap(..)
            );
            return (is_key && shape.args.first().is_some_and(|key| is_param(&key.ty)))
                || shape.args.iter().any(|arg| self.needs_equality(param, arg));
        };
        let from_arg = (shape.args.iter().enumerate()).any(|(index, arg)| {
            (self.has_equality(*id, index) && is_param(&arg.ty)) || self.needs_equality(param, arg)
        });
        let is_opaque = matches!(shape.ty, Ty::Opaque { id: opaque, .. } if opaque == *id);
        from_arg
            || (!is_opaque
                && (self.written.expand_one(shape))
                    .is_some_and(|rhs| self.needs_equality(param, &rhs)))
    }
}
