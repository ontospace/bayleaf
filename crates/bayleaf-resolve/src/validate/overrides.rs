//! The members that a type gets from its traits, and the rules for declaring them again.

use std::collections::{BTreeMap, HashMap, HashSet};

use bayleaf_core::Span;
use bayleaf_syntax::{FunctionKind, Ident, MethodKind, Param, TypeCharacteristic, TypeParam};

use super::meta::{has_attr, is_inc};
use super::type_identity::TypeIdentity;
use super::types::has_error_ty;
use crate::model::hir::{FieldHir, TypeParamHir, TypedDecreases, VarDeclHir};
use crate::model::scope::ResolverCtx;
use crate::model::types::{DefId, Ty};
use crate::passes::decl_resolve::{PendingUnits, type_param_args};
use crate::passes::expr_resolve::all_implemented_traits;
use crate::passes::pretype::type_param_mapping;

/// Checks that each type implements the functions and methods of its traits, that no member comes
/// from two traits, and that a member of a trait is declared again only if this is allowed.
pub(super) fn check_implementations(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
) -> Vec<(Span, String)> {
    let extern_functions = (pending.functions.iter())
        .filter(|f| has_attr(&f.decl.attrs, "extern"))
        .map(|f| f.id);
    let extern_methods = (pending.methods.iter())
        .filter(|m| has_attr(&m.decl.attrs, "extern"))
        .map(|m| m.id);
    let externs: HashSet<DefId> = extern_functions.chain(extern_methods).collect();
    let refining: HashSet<DefId> = refining_declarations(pending).collect();
    let names = NameSpans::new(pending);
    let mut diags = Vec::new();
    let mut known_traits = HashMap::new();
    for ty in types_with_members(ctx, pending) {
        let (kind, name) = (ty.kind, ty.name);
        if is_inc(pending, name.span) {
            continue;
        }
        let own = own_members(ctx, &names, &ty);
        if kind == "trait" {
            let constructors = own.iter().filter(|member| member.kind == "constructor");
            diags.extend(constructors.map(|member| {
                let message = "a trait is not allowed to declare a constructor";
                (member.span, message.to_owned())
            }));
        }
        if ty.extends.is_empty() {
            continue;
        }
        let (mut members, conflicts) =
            inherited_members(ctx, &names, ty.extends, &mut known_traits);
        for (first, second) in conflicts {
            let message = format!(
                "{kind} '{}' inherits a member named '{}' from both trait '{}' and trait '{}'",
                name.name, first.name, first.owner_name, second.owner_name
            );
            diags.push((name.span, message));
            members.remove(first.name);
        }
        if let Some((first, second)) = different_parents(ctx, ty.extends) {
            let message = format!(
                "duplicate trait parents with the same head type must also have the same type arguments; got {first} and {second}"
            );
            diags.push((name.span, message));
        }
        for member in &own {
            let Some(inherited) = members.remove(member.name) else {
                continue;
            };
            let is_refining =
                refining.contains(&ty.id) || member.id.is_some_and(|id| refining.contains(&id));
            if let Some(message) = redeclaration_error(ctx, member, &inherited, is_refining) {
                diags.push((member.span, message));
            }
        }
        if kind == "trait" {
            continue;
        }
        for member in members.into_values() {
            if let Some(id) = member.id
                && !member.is_field
                && !member.is_static
                && !member.has_body
                && !externs.contains(&id)
            {
                let message = format!(
                    "{kind} '{}' does not implement trait {} '{}.{}'",
                    name.name, member.kind, member.owner_name, member.name
                );
                diags.push((name.span, message));
            }
        }
    }
    diags
}

/// The declarations with `...` in a refining module.
fn refining_declarations(pending: &PendingUnits) -> impl Iterator<Item = DefId> + '_ {
    let classes = (pending.classes.iter()).map(|t| (t.id, t.decl.is_refining));
    let datatypes = (pending.datatypes.iter()).map(|t| (t.id, t.decl.is_refining));
    let newtypes = (pending.newtypes.iter()).map(|t| (t.id, t.decl.is_refining));
    let traits = (pending.traits.iter()).map(|t| (t.id, t.decl.is_refining));
    let functions = (pending.functions.iter()).map(|f| (f.id, f.decl.is_refining));
    let methods = (pending.methods.iter()).map(|m| (m.id, m.decl.is_refining));
    let types = classes.chain(datatypes).chain(newtypes).chain(traits);
    types
        .chain(functions)
        .chain(methods)
        .filter_map(|(id, is_refining)| is_refining.then_some(id))
}

/// Why a type cannot declare `own`, if it gets `inherited` with the same name from a trait.
fn redeclaration_error(
    ctx: &ResolverCtx,
    own: &Member<'_>,
    inherited: &Member<'_>,
    is_refining: bool,
) -> Option<String> {
    let (name, kind, owner) = (own.name, inherited.kind, inherited.owner_name);
    let not_allowed = |what: &str| {
        format!(
            "{what}{kind} '{name}' is inherited from trait '{owner}' and is not allowed to be re-declared"
        )
    };
    // The kinds of members that can override each other.
    let group = |kind: &'static str| match kind {
        "predicate" => "function",
        "twostate predicate" => "twostate function",
        other => other,
    };
    if inherited.is_static {
        return (!is_refining).then(|| not_allowed("static "));
    }
    if own.is_static {
        return Some(format!(
            "static member '{name}' overrides non-static member in trait '{owner}'"
        ));
    }
    if inherited.is_field {
        return (!is_refining).then(|| not_allowed(""));
    }
    // Dafny accepts a second declaration of a method with a body.
    let is_function = inherited.id.is_some_and(|id| ctx.function(id).is_some());
    if inherited.has_body && is_function && !is_refining {
        return Some(not_allowed("fully defined "));
    }
    if group(own.kind) != group(kind) {
        return Some(format!(
            "{kind} '{name}' in trait '{owner}' can only be overridden by a {kind} (got {})",
            own.kind
        ));
    }
    if own.is_ghost != inherited.is_ghost {
        return Some(format!(
            "overridden {kind} '{name}' in '{}' has different ghost/compiled status than in trait '{owner}'",
            own.owner_name
        ));
    }
    let need_not_terminate = |member: &Member<'_>| {
        let decreases = member.id.and_then(|id| {
            let function = ctx.function(id).map(|f| &f.decreases);
            function.or_else(|| ctx.method(id).map(|m| &m.decreases))
        });
        decreases.is_some_and(|decreases| has_decreases_star(decreases))
    };
    if need_not_terminate(own) && !need_not_terminate(inherited) {
        let kind = if ctx.function(own.id?).is_some() {
            "function"
        } else {
            "method"
        };
        return Some(format!(
            "not allowed to override a terminating {kind} with a possibly non-terminating {kind} ('{name}')"
        ));
    }
    None
}

fn has_decreases_star(decreases: &[TypedDecreases]) -> bool {
    decreases
        .iter()
        .any(|d| matches!(d, TypedDecreases::Star(_)))
}

/// The errors for overrides with a signature that differs from the one in the trait. `redeclared`
/// has the positions of the members that already have an error.
pub(super) fn check_signatures(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    redeclared: &HashSet<Span>,
) -> Vec<(Span, String)> {
    let signatures = signatures(pending);
    let types = TypeIdentity::new(ctx);
    let names = NameSpans::new(pending);
    let mut errors = Vec::new();
    let mut known_traits = HashMap::new();
    for ty in types_with_members(ctx, pending) {
        if ty.extends.is_empty() || is_inc(pending, ty.name.span) {
            continue;
        }
        let (members, _) = inherited_members(ctx, &names, ty.extends, &mut known_traits);
        let parents: Vec<Ty> = (ty.extends.iter())
            .flat_map(|parent| all_implemented_traits(&ctx.program, parent))
            .collect();
        for member in own_members(ctx, &names, &ty) {
            let Some(inherited) = members.get(member.name) else {
                continue;
            };
            if redeclared.contains(&member.span) || inherited.is_static {
                continue;
            }
            let (Some(own), Some(overridden)) = (member.id, inherited.id) else {
                continue;
            };
            let mut arguments = Vec::new();
            for parent in &parents {
                if let Ty::Trait { id, args, .. } = parent.unwrap_subset_base()
                    && *id == inherited.owner
                    && let Some(decl) = ctx.trait_decl(*id)
                {
                    arguments = type_param_mapping(&decl.type_params, args);
                    break;
                }
            }
            if let (Some(own_signature), Some(signature)) =
                (signatures.get(&own), signatures.get(&overridden))
            {
                let pair = Overriding {
                    ctx,
                    types: &types,
                    module: ty.module,
                    own: (own, own_signature),
                    overridden: (overridden, signature),
                    span: member.span,
                    errors: &mut errors,
                };
                pair.check(arguments);
            }
        }
    }
    errors
}

/// The declared parameters of a function or method.
struct Signature<'a> {
    name: &'a str,
    type_params: &'a [TypeParam],
    params: &'a [Param],
    returns: &'a [Param],
}

fn signatures(pending: &PendingUnits) -> HashMap<DefId, Signature<'_>> {
    let functions = pending.functions.iter().map(|function| {
        let decl = &function.decl;
        let signature = Signature {
            name: &decl.name.name,
            type_params: &decl.type_params,
            params: &decl.params,
            returns: &[],
        };
        (function.id, signature)
    });
    let methods = pending.methods.iter().map(|method| {
        let decl = &method.decl;
        let signature = Signature {
            name: decl.name.as_ref().map_or("", |name| &name.name),
            type_params: &decl.type_params,
            params: &decl.params,
            returns: &decl.returns,
        };
        (method.id, signature)
    });
    functions.chain(methods).collect()
}

/// A member and the member of a trait that it overrides.
struct Overriding<'a> {
    ctx: &'a ResolverCtx,
    types: &'a TypeIdentity<'a>,
    module: usize,
    own: (DefId, &'a Signature<'a>),
    overridden: (DefId, &'a Signature<'a>),
    span: Span,
    errors: &'a mut Vec<(Span, String)>,
}

impl Overriding<'_> {
    /// `arguments` has the type arguments of the trait.
    fn check(mut self, mut arguments: Vec<(u32, Ty)>) {
        let ctx = self.ctx;
        if let (Some(own), Some(overridden)) =
            (ctx.function(self.own.0), ctx.function(self.overridden.0))
        {
            arguments.extend(renamed(&overridden.type_params, &own.type_params));
            self.check_type_params(
                "function",
                &own.type_params,
                &overridden.type_params,
                &arguments,
            );
            let lists = (self.own.1.params, self.overridden.1.params);
            let types = (types_of(&own.params), types_of(&overridden.params));
            self.check_params("function", "parameter", lists, types, &arguments);
            if let Some((result, expected)) =
                self.different_types(&own.return_ty, &overridden.return_ty, &arguments)
            {
                let message = format!(
                    "the result type of function '{}' ({result}) differs from that in the overridden function ({expected})",
                    own.name
                );
                self.errors.push((self.span, message));
            }
        }
        if let (Some(own), Some(overridden)) =
            (ctx.method(self.own.0), ctx.method(self.overridden.0))
        {
            arguments.extend(renamed(&overridden.type_params, &own.type_params));
            self.check_type_params(
                "method",
                &own.type_params,
                &overridden.type_params,
                &arguments,
            );
            let ins = (self.own.1.params, self.overridden.1.params);
            let types = (types_of(&own.params), types_of(&overridden.params));
            self.check_params("method", "in-parameter", ins, types, &arguments);
            let outs = (self.own.1.returns, self.overridden.1.returns);
            let types = (types_of(&own.returns), types_of(&overridden.returns));
            self.check_params("method", "out-parameter", outs, types, &arguments);
        }
    }

    fn different_types(
        &self,
        own: &Ty,
        overridden: &Ty,
        arguments: &[(u32, Ty)],
    ) -> Option<(Ty, Ty)> {
        let own = self.ctx.unifier.resolve(own);
        let expected = (self.ctx.unifier).resolve(&overridden.substitute_params(arguments));
        let is_different = own != expected
            && !has_error_ty(&own)
            && !has_error_ty(&expected)
            && !self.types.is_same(self.module, &own, &expected);
        is_different.then_some((own, expected))
    }

    fn check_params(
        &mut self,
        kind: &str,
        thing: &str,
        (own, overridden): (&[Param], &[Param]),
        (own_types, types): (Vec<&Ty>, Vec<&Ty>),
        arguments: &[(u32, Ty)],
    ) {
        let name = self.own.1.name;
        if own.len() != overridden.len() {
            let message = format!(
                "{kind} '{name}' is declared with a different number of {thing} ({} instead of {}) than in the overridden {kind}",
                own.len(),
                overridden.len()
            );
            self.errors.push((self.span, message));
            return;
        }
        let params = own.iter().zip(overridden);
        for ((param, other), (ty, expected)) in params.zip(own_types.into_iter().zip(types)) {
            let position = param.name.as_ref().map_or(param.span, |name| name.span);
            let param_name = param.name.as_ref().map_or("", |name| name.name.as_str());
            let modifiers = [
                (param.is_ghost, other.is_ghost, "ghost"),
                (param.is_new, other.is_new, "new"),
                (param.is_older, other.is_older, "older"),
            ];
            let changed = (modifiers.iter()).find(|(own, other, _)| own != other);
            if let Some((is_set, _, modifier)) = changed {
                let (from, to) = if *is_set { ("non-", "") } else { ("", "non-") };
                let message = format!(
                    "{thing} '{param_name}' of {kind} {name} cannot be changed, compared to in the overridden {kind}, from {from}{modifier} to {to}{modifier}"
                );
                self.errors.push((position, message));
            } else if let Some((ty, expected)) = self.different_types(ty, expected, arguments) {
                let message = format!(
                    "the type of {thing} '{param_name}' is different from the type of the corresponding {thing} in trait {kind} ('{ty}' instead of '{expected}')"
                );
                self.errors.push((position, message));
            }
        }
    }

    fn check_type_params(
        &mut self,
        kind: &str,
        own_ids: &[TypeParamHir],
        ids: &[TypeParamHir],
        arguments: &[(u32, Ty)],
    ) {
        let name = self.own.1.name;
        let (own, overridden) = (self.own.1.type_params, self.overridden.1.type_params);
        if own.len() != overridden.len() {
            let message = format!(
                "{kind} '{name}' is declared with a different number of type parameters ({} instead of {}) than in the overridden {kind}",
                own.len(),
                overridden.len()
            );
            self.errors.push((self.span, message));
            return;
        }
        let ids = own_ids.iter().zip(ids);
        for ((param, other), (own_id, id)) in own.iter().zip(overridden).zip(ids) {
            let position = param.name.span;
            let param_name = &param.name.name;
            let differs = |characteristic: TypeCharacteristic| {
                param.characteristics.contains(&characteristic)
                    != other.characteristics.contains(&characteristic)
            };
            let mut requirements = Vec::new();
            if differs(TypeCharacteristic::Equality) {
                requirements.push("requirement of supporting equality");
            }
            if differs(TypeCharacteristic::AutoInit) {
                requirements.push("requirement of supporting auto-initialization");
            } else if differs(TypeCharacteristic::NonEmpty) {
                requirements.push("requirement of being nonempty");
            }
            if differs(TypeCharacteristic::NoReference) {
                requirements.push("no-reference-type requirement");
            }
            for requirement in requirements {
                let message = format!(
                    "type parameter '{param_name}' is not allowed to change the {requirement}"
                );
                self.errors.push((position, message));
            }
            let bounds = |id: u32| {
                let bounds = self.ctx.program.type_param_bounds.get(&id);
                bounds.map_or(&[][..], Vec::as_slice)
            };
            let (own_bounds, bounds) = (bounds(own_id.id), bounds(id.id));
            if own_bounds.len() != bounds.len() {
                let message = format!(
                    "type parameter '{param_name}' of {kind} '{name}' is declared with a different number of type bounds than in the {kind} it overrides (expected {}, found {})",
                    bounds.len(),
                    own_bounds.len()
                );
                self.errors.push((position, message));
                continue;
            }
            for (own_bound, bound) in own_bounds.iter().zip(bounds) {
                if let Some((found, expected)) = self.different_types(own_bound, bound, arguments) {
                    let message = format!(
                        "type bound for type parameter '{param_name}' of {kind} '{name}' is different from the corresponding type bound of the corresponding type parameter of the {kind} it overrides (expected '{expected}', found '{found}')"
                    );
                    self.errors.push((position, message));
                }
            }
        }
    }
}

fn types_of(params: &[VarDeclHir]) -> Vec<&Ty> {
    params.iter().map(|param| &param.ty).collect()
}

/// The type parameters of an override in place of those of the overridden member.
fn renamed(overridden: &[TypeParamHir], own: &[TypeParamHir]) -> Vec<(u32, Ty)> {
    let own = type_param_args(own);
    overridden.iter().map(|param| param.id).zip(own).collect()
}

/// A type that can have traits as its parents.
struct TypeWithMembers<'a> {
    id: DefId,
    module: usize,
    kind: &'static str,
    name: &'a Ident,
    extends: &'a [Ty],
    fields: &'a [FieldHir],
    consts: &'a [DefId],
    functions: &'a [DefId],
    methods: &'a [DefId],
}

fn types_with_members<'a>(
    ctx: &'a ResolverCtx,
    pending: &'a PendingUnits,
) -> Vec<TypeWithMembers<'a>> {
    macro_rules! with_members {
        ($pending:expr, $decl:expr, $kind:expr, $fields:expr) => {
            TypeWithMembers {
                id: $pending.id,
                module: $pending.mod_idx,
                kind: $kind,
                name: &$pending.decl.name,
                extends: &$decl.extends,
                fields: $fields,
                consts: &$decl.consts,
                functions: &$decl.functions,
                methods: &$decl.methods,
            }
        };
    }
    let mut types = Vec::new();
    for t in &pending.traits {
        if let Some(d) = ctx.trait_decl(t.id) {
            types.push(with_members!(t, d, "trait", &d.fields));
        }
    }
    for c in &pending.classes {
        if let Some(d) = ctx.class_decl(c.id) {
            types.push(with_members!(c, d, "class", &d.fields));
        }
    }
    for t in &pending.datatypes {
        if let Some(d) = ctx.datatype(t.id) {
            let kind = if d.is_codatatype {
                "codatatype"
            } else {
                "datatype"
            };
            types.push(with_members!(t, d, kind, &[]));
        }
    }
    for n in &pending.newtypes {
        if let Some(d) = ctx.newtype(n.id) {
            types.push(with_members!(n, d, "newtype", &[]));
        }
    }
    for o in &pending.opaques {
        if let Some(d) = ctx.opaque(o.id) {
            types.push(with_members!(o, d, "abstract type", &[]));
        }
    }
    types
}

/// Two parents, direct or not, that are the same trait with different type arguments.
fn different_parents(ctx: &ResolverCtx, extends: &[Ty]) -> Option<(String, String)> {
    let base = |ty: &Ty| -> Ty {
        fn without_constraints(ty: &Ty) -> Ty {
            match ty {
                Ty::Nat => Ty::Int,
                Ty::Subset { base, .. } => without_constraints(base),
                _ => ty.map_children(&mut without_constraints),
            }
        }
        without_constraints(ty)
    };
    let mut parents: Vec<(Ty, String)> = Vec::new();
    for parent in extends {
        parents.push((base(parent), parent.to_string()));
    }
    for direct in extends {
        let Ty::Trait { name: via, .. } = direct.unwrap_subset_base() else {
            continue;
        };
        for ancestor in all_implemented_traits(&ctx.program, direct) {
            if ancestor != *direct {
                parents.push((base(&ancestor), format!("{ancestor} (via {via})")));
            }
        }
    }
    let id = |ty: &Ty| match ty {
        Ty::Trait { id, .. } => Some(*id),
        _ => None,
    };
    parents.iter().enumerate().find_map(|(index, (ty, text))| {
        let earlier = parents[..index].iter();
        let mut different = earlier.filter(|(other, _)| id(other) == id(ty) && other != ty);
        different
            .next()
            .map(|(_, other)| (other.clone(), text.clone()))
    })
}

#[derive(Clone)]
#[allow(clippy::struct_excessive_bools)]
struct Member<'a> {
    /// Fields that are not constants have no id.
    id: Option<DefId>,
    name: &'a str,
    kind: &'static str,
    span: Span,
    is_field: bool,
    is_static: bool,
    is_ghost: bool,
    has_body: bool,
    owner: DefId,
    owner_name: &'a str,
}

type Members<'a> = BTreeMap<&'a str, Member<'a>>;

/// The positions of the names of functions, methods and constants.
struct NameSpans(HashMap<DefId, Span>);

impl NameSpans {
    fn new(pending: &PendingUnits) -> Self {
        let functions = (pending.functions.iter()).map(|f| (f.id, f.decl.name.span));
        let methods = (pending.methods.iter())
            .filter_map(|m| m.decl.name.as_ref().map(|name| (m.id, name.span)));
        let consts = (pending.consts.iter()).map(|c| (c.id, c.decl.name.span));
        Self(functions.chain(methods).chain(consts).collect())
    }

    fn get(&self, id: DefId, declaration: Span) -> Span {
        self.0.get(&id).copied().unwrap_or(declaration)
    }
}

/// The members that the declaration of `ty` contains.
fn own_members<'a>(
    ctx: &'a ResolverCtx,
    names: &NameSpans,
    ty: &TypeWithMembers<'a>,
) -> Vec<Member<'a>> {
    let owner = (ty.id, ty.name.name.as_str());
    let lists = (ty.functions, ty.methods);
    declared_members(ctx, names, owner, lists, ty.consts, ty.fields)
}

fn declared_members<'a>(
    ctx: &'a ResolverCtx,
    names: &NameSpans,
    (owner, owner_name): (DefId, &'a str),
    (functions, methods): (&'a [DefId], &'a [DefId]),
    consts: &'a [DefId],
    fields: &'a [FieldHir],
) -> Vec<Member<'a>> {
    let functions = functions.iter().filter_map(|id| {
        let function = ctx.function(*id)?;
        Some(Member {
            id: Some(*id),
            name: &function.name,
            kind: match function.kind {
                FunctionKind::Function | FunctionKind::FunctionMethod => "function",
                FunctionKind::Predicate | FunctionKind::PredicateMethod => "predicate",
                FunctionKind::LeastPredicate => "least predicate",
                FunctionKind::GreatestPredicate => "greatest predicate",
                FunctionKind::TwostateFunction => "twostate function",
                FunctionKind::TwostatePredicate => "twostate predicate",
            },
            span: names.get(*id, function.span),
            is_field: false,
            is_static: function.is_static,
            is_ghost: function.is_ghost,
            has_body: function.body.is_some(),
            owner,
            owner_name,
        })
    });
    let methods = methods.iter().filter_map(|id| {
        let method = ctx.method(*id)?;
        let is_unnamed = method.kind == MethodKind::Constructor && method.name == "constructor";
        Some(Member {
            id: Some(*id),
            name: if is_unnamed { "_ctor" } else { &method.name },
            kind: match method.kind {
                MethodKind::Method => "method",
                MethodKind::Constructor => "constructor",
                MethodKind::Lemma => "lemma",
                MethodKind::LeastLemma => "least lemma",
                MethodKind::GreatestLemma => "greatest lemma",
                MethodKind::TwostateLemma => "twostate lemma",
            },
            span: names.get(*id, method.span),
            is_field: false,
            is_static: method.is_static,
            is_ghost: method.is_ghost,
            has_body: method.body.is_some(),
            owner,
            owner_name,
        })
    });
    let consts = consts.iter().filter_map(|id| {
        let constant = ctx.const_decl(*id)?;
        Some(Member {
            id: Some(*id),
            name: &constant.name,
            kind: "const field",
            span: names.get(*id, constant.span),
            is_field: true,
            is_static: constant.is_static,
            is_ghost: constant.is_ghost,
            has_body: false,
            owner,
            owner_name,
        })
    });
    let fields = fields.iter().map(|field| Member {
        id: None,
        name: &field.name,
        kind: "field",
        span: field.span,
        is_field: true,
        is_static: false,
        is_ghost: field.is_ghost,
        has_body: false,
        owner,
        owner_name,
    });
    // In a refining module, the members of the refined type come after the ones that replace them.
    let mut known = HashSet::new();
    functions
        .chain(methods)
        .chain(consts)
        .chain(fields)
        .filter(|member| known.insert(member.name))
        .collect()
}

/// The members that a type gets from its traits, and the pairs of members with the same name from
/// two traits. A trait hides the members of its own parents.
fn inherited_members<'a>(
    ctx: &'a ResolverCtx,
    names: &NameSpans,
    extends: &[Ty],
    known_traits: &mut HashMap<DefId, Members<'a>>,
) -> (Members<'a>, Vec<(Member<'a>, Member<'a>)>) {
    let mut members: Members<'a> = BTreeMap::new();
    let mut conflicts = Vec::new();
    for parent in extends {
        let Ty::Trait { id, .. } = parent.unwrap_subset_base() else {
            continue;
        };
        for (name, member) in members_of_trait(ctx, names, *id, known_traits) {
            let Some(known) = members.get(name) else {
                members.insert(name, member);
                continue;
            };
            if known.owner == member.owner || trait_strictly_extends(ctx, known.owner, member.owner)
            {
                continue;
            }
            if trait_strictly_extends(ctx, member.owner, known.owner) {
                members.insert(name, member);
            } else {
                conflicts.push((known.clone(), member));
            }
        }
    }
    (members, conflicts)
}

fn members_of_trait<'a>(
    ctx: &'a ResolverCtx,
    names: &NameSpans,
    id: DefId,
    known_traits: &mut HashMap<DefId, Members<'a>>,
) -> Members<'a> {
    if let Some(members) = known_traits.get(&id) {
        return members.clone();
    }
    // This entry stops the recursion if a trait is its own parent.
    known_traits.insert(id, BTreeMap::new());
    let Some(decl) = ctx.trait_decl(id) else {
        return BTreeMap::new();
    };
    let (mut members, _) = inherited_members(ctx, names, &decl.extends, known_traits);
    let lists = (decl.functions.as_slice(), decl.methods.as_slice());
    let owner = (id, decl.name.as_str());
    for member in declared_members(ctx, names, owner, lists, &decl.consts, &decl.fields) {
        members.insert(member.name, member);
    }
    known_traits.insert(id, members.clone());
    members
}

fn trait_strictly_extends(ctx: &ResolverCtx, sub: DefId, anc: DefId) -> bool {
    if sub == anc {
        return false;
    }
    let mut stack = vec![sub];
    let mut seen = HashSet::new();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) {
            continue;
        }
        if let Some(tr) = ctx.trait_decl(cur) {
            for ext in &tr.extends {
                if let Ty::Trait { id, .. } = ext.unwrap_subset_base() {
                    if *id == anc {
                        return true;
                    }
                    stack.push(*id);
                }
            }
        }
    }
    false
}
