//! Module refinement.
//!
//! A refining module gets its own copy of each declaration of the module that it refines. This is
//! done on the syntax tree, before name resolution, so that the names in a copy are those of the
//! refining module. The locations in a copy have the number of the copy (see [`Span::in_copy`]):
//! Dafny does not verify again what a module inherits.

use std::collections::{HashMap, HashSet};
use std::hash::Hash;

use bayleaf_core::Span;
use bayleaf_syntax::{
    Attribute, ConstDecl, DatatypeDecl, DecreasesItem, ExportDecl, FieldDecl, FunctionDecl,
    FunctionKind, Ident, IteratorDecl, MethodDecl, MethodKind, ModuleDecl, Param, Respan,
    SpecClause, TopDecl, TypeCharacteristic, TypeExpr, TypeParam, TypeSynonymRhs, TypeVariance,
    expr_span, frame_span, type_to_string,
};

use crate::passes::refine_stmts::BodyMerger;

/// A type of a refining module that stands for an abstract type of the refined module.
#[derive(Debug, Clone)]
pub struct TypeReplacement {
    pub name: Ident,
    /// The kind and the name of the type, as Dafny gives them in messages.
    pub what: String,
    pub characteristics: Vec<TypeCharacteristic>,
    /// The kind and the name of the abstract type.
    pub refined: String,
}

/// What the merge of a module gives, apart from its declarations.
#[derive(Debug, Default)]
pub struct MergeResult {
    pub errors: Vec<(Span, String)>,
    /// Dafny's identifiers of the errors whose message is not enough to find it.
    pub error_ids: HashMap<Span, &'static str>,
    pub replacements: Vec<TypeReplacement>,
    /// The assignments that a refining method adds to an inherited body.
    pub added_assignments: Vec<Span>,
    /// Explicit refinements of iterators. Their new implementations and
    /// clauses need proofs even though Dafny omits their verification tasks.
    pub refining_iterators: Vec<(Span, Span)>,
}

/// The refined module, as the merge sees it.
#[derive(Clone, Copy)]
pub struct Base<'a> {
    /// The name after `refines`.
    pub target: &'a str,
    /// The full name of the module.
    pub path: &'a str,
    pub decls: &'a [TopDecl],
}

pub(crate) struct Merger<'a> {
    copy: u32,
    base: Base<'a>,
    module: &'a Ident,
    /// Whether `function` is ghost in this version of the syntax.
    ghost_functions: bool,
    out: MergeResult,
}

/// Merges the declarations of a refining module with those of the module that it refines.
#[must_use]
pub fn merge_module(
    child: &ModuleDecl,
    module: &Ident,
    base: Base<'_>,
    copy: u32,
    ghost_functions: bool,
) -> (Vec<TopDecl>, MergeResult) {
    let mut merger = Merger {
        copy,
        base,
        module,
        ghost_functions,
        out: MergeResult::default(),
    };
    let decls = merger.merge(&child.decls);
    (decls, merger.out)
}

/// A refining mark (`...`) in a module that refines nothing.
pub fn superfluous_marks(decls: &[TopDecl]) -> impl Iterator<Item = (Span, String)> {
    (decls.iter())
        .filter(|d| is_refining(d))
        .filter_map(|d| top_name(d, None))
        .map(superfluous_mark)
}

fn superfluous_mark(name: &Ident) -> (Span, String) {
    let message = format!(
        "declaration '{}' indicates refining (notation `...`), but does not refine anything",
        name.name
    );
    (name.span, message)
}

/// The constants, functions, and methods outside a type are members of a class `_default`.
const fn is_member(decl: &TopDecl) -> bool {
    matches!(
        decl,
        TopDecl::Const(_) | TopDecl::Field(_) | TopDecl::Function(_) | TopDecl::Method(_)
    )
}

/// The name of a declaration that is not a member. An export set without a name has that of its
/// module.
fn top_name<'a>(decl: &'a TopDecl, module: Option<&'a Ident>) -> Option<&'a Ident> {
    match decl {
        TopDecl::Module(d) => d.name.first(),
        TopDecl::Import(d) => d.local_name.as_ref().or_else(|| d.target.last()),
        TopDecl::Export(d) => d.name.as_ref().or(module),
        TopDecl::Datatype(d) => Some(&d.name),
        TopDecl::Class(d) => Some(&d.name),
        TopDecl::Trait(d) => Some(&d.name),
        TopDecl::TypeDecl(d) => Some(&d.name),
        TopDecl::Newtype(d) => Some(&d.name),
        TopDecl::Iterator(d) => Some(&d.name),
        TopDecl::Const(_) | TopDecl::Field(_) | TopDecl::Function(_) | TopDecl::Method(_) => None,
    }
}

const fn is_refining(decl: &TopDecl) -> bool {
    match decl {
        TopDecl::Export(d) => d.is_refining,
        TopDecl::Datatype(d) => d.is_refining,
        TopDecl::Class(d) => d.is_refining,
        TopDecl::Trait(d) => d.is_refining,
        TopDecl::TypeDecl(d) => d.is_refining,
        TopDecl::Newtype(d) => d.is_refining,
        TopDecl::Iterator(d) => d.is_refining,
        _ => false,
    }
}

const fn what_kind(decl: &TopDecl) -> &'static str {
    match decl {
        TopDecl::Module(_) | TopDecl::Import(_) => "module",
        TopDecl::Export(_) => "export",
        TopDecl::Datatype(d) => {
            if d.is_codatatype {
                "codatatype"
            } else {
                "datatype"
            }
        }
        TopDecl::Class(_) => "class",
        TopDecl::Trait(_) => "trait",
        TopDecl::TypeDecl(d) => match d.rhs {
            None => "abstract type",
            Some(TypeSynonymRhs::Synonym(_)) => "type synonym",
            Some(TypeSynonymRhs::Subset { .. }) => "subset type",
        },
        TopDecl::Newtype(_) => "newtype",
        TopDecl::Iterator(_) => "iterator",
        TopDecl::Const(_) => "const",
        TopDecl::Field(_) => "field",
        TopDecl::Function(f) => function_kind(f.kind),
        TopDecl::Method(_) => "method",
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

const fn is_abstract_type(decl: &TopDecl) -> bool {
    matches!(decl, TopDecl::TypeDecl(d) if d.rhs.is_none())
}

/// The parts of a type that has members.
struct TypeParts<'a> {
    name: &'a Ident,
    attrs: &'a mut Vec<Attribute>,
    type_params: &'a [TypeParam],
    extends: Option<&'a mut Vec<TypeExpr>>,
    members: &'a mut Vec<TopDecl>,
}

fn parts_mut(decl: &mut TopDecl) -> Option<TypeParts<'_>> {
    macro_rules! parts {
        ($d:expr) => {
            Some(TypeParts {
                name: &$d.name,
                attrs: &mut $d.attrs,
                type_params: &$d.type_params,
                extends: Some(&mut $d.extends),
                members: &mut $d.members,
            })
        };
    }
    match decl {
        TopDecl::Datatype(d) => parts!(d),
        TopDecl::Class(d) => parts!(d),
        TopDecl::Trait(d) => parts!(d),
        TopDecl::Newtype(d) => parts!(d),
        TopDecl::TypeDecl(d) if d.rhs.is_none() => parts!(d),
        _ => None,
    }
}

type Inherited<'a> = (
    &'a [Attribute],
    &'a [TypeParam],
    &'a [TypeExpr],
    &'a [TopDecl],
);

fn inherited_parts(decl: &TopDecl) -> Inherited<'_> {
    match decl {
        TopDecl::Datatype(d) => (&d.attrs, &d.type_params, &d.extends, &d.members),
        TopDecl::Class(d) => (&d.attrs, &d.type_params, &d.extends, &d.members),
        TopDecl::Trait(d) => (&d.attrs, &d.type_params, &d.extends, &d.members),
        TopDecl::Newtype(d) => (&d.attrs, &d.type_params, &d.extends, &d.members),
        TopDecl::TypeDecl(d) => (&d.attrs, &d.type_params, &d.extends, &d.members),
        _ => (&[], &[], &[], &[]),
    }
}

/// The names of a member. Only a field declaration can have more than one.
fn member_names(decl: &TopDecl) -> Vec<String> {
    match decl {
        TopDecl::Const(d) => vec![d.name.name.clone()],
        TopDecl::Function(d) => vec![d.name.name.clone()],
        TopDecl::Method(d) => vec![method_name(d).to_owned()],
        TopDecl::Field(d) => d.names.iter().map(|(n, _)| n.name.clone()).collect(),
        _ => Vec::new(),
    }
}

/// The name of a method. Dafny gives the name `_ctor` to a constructor without a name.
pub(crate) fn method_name(decl: &MethodDecl) -> &str {
    decl.name.as_ref().map_or("_ctor", |n| n.name.as_str())
}

fn member_span(decl: &TopDecl, name: &str) -> Span {
    match decl {
        TopDecl::Const(d) => d.name.span,
        TopDecl::Function(d) => d.name.span,
        TopDecl::Method(d) => d.name.as_ref().map_or(d.span, |n| n.span),
        TopDecl::Field(d) => (d.names.iter())
            .find(|(n, _)| n.name == name)
            .map_or(d.span, |(n, _)| n.span),
        _ => Span::dummy(),
    }
}

fn first_places<K: Eq + Hash>(keys: impl Iterator<Item = (K, usize)>) -> HashMap<K, usize> {
    let mut places = HashMap::new();
    for (key, i) in keys {
        places.entry(key).or_insert(i);
    }
    places
}

fn type_text(ty: Option<&TypeExpr>) -> String {
    ty.map_or_else(|| "bool".to_owned(), type_to_string)
}

fn decreases_span(item: &DecreasesItem) -> Span {
    match item {
        DecreasesItem::Star(span) => *span,
        DecreasesItem::Expr(expr) => expr_span(expr),
    }
}

/// The location of the first specification of each kind.
#[derive(Default)]
struct SpecSpans {
    requires: Option<Span>,
    yield_requires: Option<Span>,
    reads: Option<Span>,
    modifies: Option<Span>,
    decreases: Option<Span>,
}

impl SpecSpans {
    fn of(specs: &[SpecClause]) -> Self {
        let mut out = Self::default();
        for spec in specs {
            let (place, span) = match spec {
                SpecClause::Requires { is_yield, expr, .. } => {
                    let place = if *is_yield {
                        &mut out.yield_requires
                    } else {
                        &mut out.requires
                    };
                    (place, Some(expr_span(expr)))
                }
                SpecClause::Reads { frames, .. } => {
                    (&mut out.reads, frames.first().map(frame_span))
                }
                SpecClause::Modifies { frames, .. } => {
                    (&mut out.modifies, frames.first().map(frame_span))
                }
                SpecClause::Decreases { items, .. } => {
                    (&mut out.decreases, items.first().map(decreases_span))
                }
                SpecClause::Ensures { .. } | SpecClause::Invariant { .. } => continue,
            };
            *place = place.or(span);
        }
        out
    }
}

/// Whether the specification has `decreases *`.
pub(crate) fn has_decreases_star(specs: &[SpecClause]) -> bool {
    specs.iter().any(|s| {
        matches!(s, SpecClause::Decreases { items, .. }
            if items.iter().any(|i| matches!(i, DecreasesItem::Star(_))))
    })
}

impl Merger<'_> {
    fn error(&mut self, span: Span, message: String) {
        self.out.errors.push((span, message));
    }

    /// The copy of a part of the refined module.
    fn copy<T: Clone + Respan>(&self, item: &T) -> T {
        let mut item = item.clone();
        item.respan(self.copy);
        item
    }

    fn merge(&mut self, child: &[TopDecl]) -> Vec<TopDecl> {
        let base = self.base;
        let (mut members, mut decls): (Vec<_>, Vec<_>) = child.iter().cloned().partition(is_member);
        self.merge_members(&mut members, base.decls, "_default");

        let own_name = |d| top_name(d, Some(self.module)).map(|n| n.name.clone());
        let places = first_places(
            (decls.iter().enumerate()).filter_map(|(i, d)| own_name(d).map(|name| (name, i))),
        );
        let base_name = Ident {
            name: base.path.rsplit('.').next().unwrap_or_default().to_owned(),
            span: Span::dummy(),
        };
        let mut inherited_names = HashSet::new();
        for decl in base.decls {
            let Some(name) = top_name(decl, Some(&base_name)) else {
                continue;
            };
            inherited_names.insert(name.name.as_str());
            let Some(own) = places.get(&name.name).and_then(|i| decls.get_mut(*i)) else {
                // The modules and the imports of the refined module are not copied but shared.
                if !matches!(decl, TopDecl::Module(_) | TopDecl::Import(_)) {
                    decls.push(self.inherit(decl, name));
                }
                continue;
            };
            let own_name = top_name(own, Some(self.module))
                .unwrap_or(self.module)
                .clone();
            if is_refining(own) || is_abstract_type(decl) {
                self.merge_decl(own, decl, &own_name);
            } else if matches!(own, TopDecl::TypeDecl(t) if t.rhs.is_some()) {
                self.error(
                    own_name.span,
                    format!(
                        "a type synonym ({}) is not allowed to replace a {} from the refined module ({}), even if it denotes the same type",
                        own_name.name,
                        what_kind(decl),
                        base.target
                    ),
                );
            } else if !matches!(decl, TopDecl::Import(i) if i.is_abstract) {
                self.error(
                    own_name.span,
                    format!(
                        "to redeclare and refine declaration '{}' from module '{}', you must use the refining (`...`) notation",
                        name.name, base.target
                    ),
                );
            }
        }
        for decl in decls.iter().filter(|d| is_refining(d)) {
            if let Some(name) = top_name(decl, Some(self.module))
                && !inherited_names.contains(name.name.as_str())
            {
                self.out.errors.push(superfluous_mark(name));
            }
        }
        for decl in &mut decls {
            clear_refining_mark(decl, &inherited_names);
        }
        decls.extend(members);
        decls
    }

    /// The copy of a declaration that the refining module does not have.
    fn inherit(&self, decl: &TopDecl, name: &Ident) -> TopDecl {
        let mut decl = self.copy(decl);
        if let TopDecl::Export(export) = &mut decl {
            // The default export set keeps the name of its module.
            export.name.get_or_insert_with(|| name.clone());
        }
        decl
    }

    fn merge_decl(&mut self, own: &mut TopDecl, base: &TopDecl, name: &Ident) {
        let kind = what_kind(own);
        let mismatch = format!(
            "a {kind} declaration ({}) in a refinement module can only refine a {kind} declaration or replace an abstract type declaration",
            name.name
        );
        match (own, base) {
            (TopDecl::Export(own), TopDecl::Export(base)) => self.merge_export(own, base, name),
            (_, TopDecl::Export(_)) => {
                let message = format!("a module export ({}) must refine another export", name.name);
                self.error(name.span, message);
            }
            (own, base) if is_abstract_type(base) => self.replace_abstract_type(own, base, name),
            (TopDecl::Module(_) | TopDecl::Import(_), _)
            | (_, TopDecl::Module(_) | TopDecl::Import(_)) => {
                let message = format!("a module ({}) must refine another module", name.name);
                self.error(name.span, message);
            }
            (own, _) if is_abstract_type(own) => self.error(
                name.span,
                format!(
                    "an abstract type declaration ({}) in a refining module cannot replace a more specific type declaration in the refinement base",
                    name.name
                ),
            ),
            (own @ TopDecl::Datatype(_), TopDecl::Datatype(from)) => {
                let TopDecl::Datatype(DatatypeDecl {
                    is_codatatype,
                    ctors,
                    ..
                }) = own
                else {
                    return;
                };
                if *is_codatatype == from.is_codatatype {
                    ctors.extend(self.copy(&from.ctors));
                    self.merge_type(own, base, kind);
                } else {
                    self.error(name.span, mismatch);
                }
            }
            (own @ TopDecl::Newtype(_), TopDecl::Newtype(from)) => {
                let TopDecl::Newtype(newtype) = own else {
                    return;
                };
                newtype.constraint_binder = self.copy(&from.constraint_binder);
                newtype.base = self.copy(&from.base);
                newtype.constraint = self.copy(&from.constraint);
                newtype.witness = self.copy(&from.witness);
                self.merge_type(own, base, kind);
            }
            (TopDecl::Iterator(own), TopDecl::Iterator(base)) => self.merge_iterator(own, base),
            (TopDecl::Iterator(_), _) => self.error(
                name.span,
                format!(
                    "an iterator declaration ({}) in a refining module cannot replace a different kind of declaration in the refinement base",
                    name.name
                ),
            ),
            // To Dafny, an iterator is a class. It has no members at this time.
            (TopDecl::Class(_), TopDecl::Iterator(_)) => {}
            (own @ TopDecl::Trait(_), TopDecl::Trait(_))
            | (own @ TopDecl::Class(_), TopDecl::Class(_)) => self.merge_type(own, base, kind),
            _ => self.error(name.span, mismatch),
        }
    }

    fn merge_export(&mut self, own: &mut ExportDecl, base: &ExportDecl, name: &Ident) {
        let own_default = name.name == self.module.name;
        let base_module = self.base.path.rsplit('.').next();
        let base_default =
            (base.name.as_ref()).is_none_or(|n| Some(n.name.as_str()) == base_module);
        if own_default != base_default {
            self.error(
                name.span,
                format!("can't change if a module export is default ({})", name.name),
            );
        }
        own.provides.extend(self.copy(&base.provides));
        own.reveals.extend(self.copy(&base.reveals));
        own.extends.extend(self.copy(&base.extends));
    }

    fn replace_abstract_type(&mut self, own: &mut TopDecl, base: &TopDecl, name: &Ident) {
        let TopDecl::TypeDecl(from) = base else {
            return;
        };
        if matches!(
            own,
            TopDecl::Module(_) | TopDecl::Import(_) | TopDecl::Export(_)
        ) {
            let message = format!("a module ({}) must refine another module", name.name);
            self.error(name.span, message);
            let id = "ref_module_must_refine_module_2";
            self.out.error_ids.insert(name.span, id);
            return;
        }
        let kind = what_kind(own);
        self.out.replacements.push(TypeReplacement {
            name: name.clone(),
            what: format!("{kind} '{}.{}'", self.module.name, name.name),
            characteristics: from.characteristics.clone(),
            refined: format!(
                "abstract type '{}.{}'",
                self.base.path.rsplit('.').next().unwrap_or_default(),
                from.name.name
            ),
        });
        if parts_mut(own).is_some() {
            self.merge_type(own, base, kind);
        } else if from.members.is_empty() {
            let type_params = match own {
                TopDecl::TypeDecl(d) => &d.type_params,
                TopDecl::Iterator(d) => &d.type_params,
                _ => return,
            };
            self.check_type_params(&from.type_params, type_params, name, "type");
        } else {
            self.error(
                name.span,
                format!(
                    "a {kind} ({}) cannot declare members, so it cannot refine an abstract type with members",
                    name.name
                ),
            );
        }
    }

    fn merge_type(&mut self, own: &mut TopDecl, base: &TopDecl, kind: &str) {
        let Some(own) = parts_mut(own) else {
            return;
        };
        let (attrs, type_params, extends, members) = inherited_parts(base);
        self.check_type_params(type_params, own.type_params, own.name, kind);
        if let Some(own_extends) = own.extends {
            own_extends.extend(self.copy(&extends.to_vec()));
        }
        self.merge_attributes(own.attrs, attrs);
        let name = own.name.name.clone();
        self.merge_members(own.members, members, &name);
    }

    /// The attributes of the refined declaration come first.
    fn merge_attributes(&self, own: &mut Vec<Attribute>, base: &[Attribute]) {
        let mut attrs = self.copy(&base.to_vec());
        attrs.append(own);
        *own = attrs;
    }

    fn merge_members(&mut self, own: &mut Vec<TopDecl>, base: &[TopDecl], ty: &str) {
        let places = first_places(
            (own.iter().enumerate())
                .flat_map(|(i, d)| member_names(d).into_iter().map(move |name| (name, i))),
        );
        for member in base.iter().filter(|d| is_member(d)) {
            if let TopDecl::Field(fields) = member {
                let mut kept = fields.clone();
                kept.names.retain(|(n, _)| !places.contains_key(&n.name));
                if !kept.names.is_empty() {
                    own.push(self.copy(&TopDecl::Field(kept)));
                }
                for field in &fields.names {
                    let place = places.get(&field.0.name);
                    if let Some(refining) = place.and_then(|i| own.get_mut(*i)) {
                        self.merge_field(refining, fields.is_ghost, field, ty);
                    }
                }
                continue;
            }
            let name = member_names(member).pop().unwrap_or_default();
            let Some(refining) = places.get(&name).and_then(|i| own.get_mut(*i)) else {
                own.push(self.copy(member));
                continue;
            };
            let at = member_span(refining, &name);
            match (refining, member) {
                (TopDecl::Const(own), base) => self.merge_const(own, base, ty),
                (TopDecl::Field(_), _) => self.error(at, field_mismatch(&name, ty)),
                (TopDecl::Function(own), TopDecl::Function(base))
                    if function_kind(own.kind) == function_kind(base.kind) =>
                {
                    self.merge_function(own, base);
                }
                (TopDecl::Function(own), _) => {
                    let kind = function_kind(own.kind);
                    let message = format!("a {kind} declaration ({name}) can only refine a {kind}");
                    self.error(at, message);
                }
                (TopDecl::Method(own), TopDecl::Method(base)) => self.merge_method(own, base, at),
                _ => {
                    let message = format!("a method declaration ({name}) can only refine a method");
                    self.error(at, message);
                }
            }
        }
    }

    fn merge_field(
        &mut self,
        own: &mut TopDecl,
        base_is_ghost: bool,
        (name, base_ty): &(Ident, Option<TypeExpr>),
        ty: &str,
    ) {
        let at = member_span(own, &name.name);
        let name = &name.name;
        let message = match own {
            TopDecl::Field(FieldDecl {
                is_ghost, names, ..
            }) => {
                let own_ty = (names.iter()).find_map(|(n, t)| (n.name == *name).then_some(t));
                if own_ty.is_some_and(|t| type_text(t.as_ref()) != type_text(base_ty.as_ref())) {
                    format!(
                        "a field declaration ({name}) in a refining class ({ty}) must repeat the syntactically same type as the field has in the refinement base"
                    )
                } else if base_is_ghost || !*is_ghost {
                    format!(
                        "a field re-declaration ({name}) must be to add 'ghost' to the field declaration"
                    )
                } else {
                    return;
                }
            }
            TopDecl::Const(_) => const_mismatch(name, ty),
            TopDecl::Function(f) => {
                let kind = function_kind(f.kind);
                format!("a {kind} declaration ({name}) can only refine a {kind}")
            }
            _ => format!("a method declaration ({name}) can only refine a method"),
        };
        self.error(at, message);
    }

    fn merge_const(&mut self, own: &mut ConstDecl, base: &TopDecl, ty: &str) {
        let name = own.name.name.clone();
        let TopDecl::Const(base) = base else {
            return self.error(own.name.span, const_mismatch(&name, ty));
        };
        let changes_type = matches!((&own.ty, &base.ty), (Some(own), Some(base))
            if type_to_string(own) != type_to_string(base));
        let message = if changes_type {
            Some(format!(
                "the type of a const declaration ({name}) in a refining class ({ty}) must be syntactically the same as for the const being refined"
            ))
        } else if own.init.is_some() && base.init.is_some() {
            Some(format!(
                "a const re-declaration ({name}) can give an initializing expression only if the const in the refinement base does not"
            ))
        } else if own.is_static != base.is_static {
            Some(format!(
                "a const in a refining module cannot be changed from static to non-static or vice versa: {name}"
            ))
        } else if base.is_ghost && !own.is_ghost {
            Some(format!(
                "a const re-declaration ({name}) is not allowed to remove 'ghost' from the const declaration"
            ))
        } else if own.init.is_none() && own.is_ghost == base.is_ghost {
            Some(format!(
                "a const re-declaration ({name}) must be to add 'ghost' to the const declaration{}",
                if base.init.is_none() {
                    " or to provide an initializing expression"
                } else {
                    ""
                }
            ))
        } else {
            None
        };
        if let Some(message) = message {
            self.error(own.name.span, message);
        }
        if own.ty.is_none() {
            own.ty = self.copy(&base.ty);
        }
        if own.init.is_none() {
            own.init = self.copy(&base.init);
        }
    }

    const fn is_ghost_function(&self, f: &FunctionDecl) -> bool {
        f.is_ghost
            || match f.kind {
                FunctionKind::Function | FunctionKind::Predicate => self.ghost_functions,
                FunctionKind::FunctionMethod | FunctionKind::PredicateMethod => false,
                _ => true,
            }
    }

    fn merge_function(&mut self, own: &mut FunctionDecl, base: &FunctionDecl) {
        let kind = function_kind(own.kind);
        let name = own.name.name.clone();
        let at = own.name.span;
        let specs = SpecSpans::of(&own.specs);
        if let Some(span) = specs.requires {
            let message = format!("a refining {kind} is not allowed to add preconditions");
            self.error(span, message);
        }
        if let Some(span) = specs.reads {
            let message = format!("a refining {kind} is not allowed to extend the reads clause");
            self.error(span, message);
        }
        if let Some(span) = specs.decreases {
            self.error(
                span,
                format!("decreases clause on refining {kind} not supported"),
            );
        }
        if own.is_static != base.is_static {
            self.error(at, format!("a function in a refining module cannot be changed from static to non-static or vice versa: {name}"));
        }
        let (own_ghost, base_ghost) = (self.is_ghost_function(own), self.is_ghost_function(base));
        if !base_ghost && own_ghost {
            self.error(at, format!("a compiled function cannot be changed into a ghost function in a refining module: {name}"));
        } else if base_ghost && !own_ghost && base.body.is_some() {
            self.error(at, format!("a ghost function can be changed into a compiled function in a refining module only if the function has not yet been given a body: {name}"));
        }
        if !own.is_refining {
            self.check_type_params(&base.type_params, &own.type_params, &own.name, "function");
            self.check_params(
                &base.params,
                &own.params,
                (&name, at),
                "function",
                "parameter",
            );
            if let (Some(own_result), Some(base_result)) = (&own.return_name, &base.return_name)
                && own_result.name != base_result.name
            {
                self.error(at, format!(
                    "the name of function return value '{name}'({}) differs from the name of corresponding function return value in the module it refines ({})",
                    own_result.name, base_result.name
                ));
            }
            let own_ty = type_text(own.return_type.as_ref());
            let base_ty = type_text(base.return_type.as_ref());
            if own_ty != base_ty {
                self.error(at, format!(
                    "the result type of function '{name}' ({own_ty}) differs from the result type of the corresponding function in the module it refines ({base_ty})"
                ));
            }
        }
        if base.body.is_some() {
            if own.body.is_some() {
                let message = format!("a refining {kind} is not allowed to extend/change the body");
                self.error(at, message);
            }
            own.body = self.copy(&base.body);
        }
        self.merge_attributes(&mut own.attrs, &base.attrs);
        own.is_static = base.is_static;
        own.is_opaque = base.is_opaque;
        own.is_refining = false;
        own.type_params = self.copy(&base.type_params);
        own.params = self.copy(&base.params);
        own.return_name = if base.return_name.is_some() {
            self.copy(&base.return_name)
        } else {
            self.copy(&own.return_name)
        };
        own.return_type = self.copy(&base.return_type);
        own.k_type = self.copy(&base.k_type);
        own.by_method = self.copy(&base.by_method);
        own.specs = self.merge_specs(&base.specs, &own.specs, base.body.is_none());
    }

    /// The specification of the refined declaration and the new postconditions. When the refined
    /// declaration has no body, nothing has proved its postconditions yet.
    fn merge_specs(
        &self,
        base: &[SpecClause],
        own: &[SpecClause],
        check_ensures: bool,
    ) -> Vec<SpecClause> {
        let is_ensures = |s: &&SpecClause| matches!(s, SpecClause::Ensures { .. });
        let inherited = base.iter().map(|spec| {
            let mut spec = spec.clone();
            let is_new = check_ensures && is_ensures(&&spec);
            spec.respan(if is_new { 0 } else { self.copy });
            spec
        });
        inherited
            .chain(own.iter().filter(is_ensures).cloned())
            .collect()
    }

    fn merge_method(&mut self, own: &mut MethodDecl, base: &MethodDecl, at: Span) {
        let name = method_name(own).to_owned();
        let specs = SpecSpans::of(&own.specs);
        if let Some(span) = specs.requires {
            let message = "a refining method is not allowed to add preconditions";
            self.error(span, message.to_owned());
        }
        if let Some(span) = specs.reads {
            let message = "a refining method is not allowed to extend the reads clause";
            self.error(span, message.to_owned());
        }
        if let Some(span) = specs.modifies {
            let message = "a refining method is not allowed to extend the modifies clause";
            self.error(span, message.to_owned());
        }
        if let Some(span) = specs.decreases
            && !has_decreases_star(&base.specs)
        {
            let message = "decreases clause on refining method not supported, unless the refined method was specified with 'decreases *'";
            self.error(span, message.to_owned());
        }
        if own.is_static != base.is_static {
            self.error(at, format!("a method in a refining module cannot be changed from static to non-static or vice versa: {name}"));
        }
        let is_ghost = |m: &MethodDecl| {
            m.is_ghost || !matches!(m.kind, MethodKind::Method | MethodKind::Constructor)
        };
        if is_ghost(base) && !is_ghost(own) {
            self.error(at, format!("a ghost method cannot be changed into a non-ghost method in a refining module: {name}"));
        } else if !is_ghost(base) && is_ghost(own) {
            self.error(
                at,
                format!(
                    "a method cannot be changed into a ghost method in a refining module: {name}"
                ),
            );
        }
        if !own.is_refining {
            let ident = Ident {
                name: name.clone(),
                span: at,
            };
            let at = (name.as_str(), at);
            self.check_type_params(&base.type_params, &own.type_params, &ident, "method");
            self.check_params(&base.params, &own.params, at, "method", "in-parameter");
            self.check_params(&base.returns, &own.returns, at, "method", "out-parameter");
        }
        own.body = match (own.body.take(), &base.body) {
            (Some(body), Some(inherited)) => {
                let formals = base.params.iter().chain(&base.returns);
                let formals = formals.filter_map(|p| Some(p.name.as_ref()?.name.clone()));
                Some(BodyMerger::new(self.copy, formals, &mut self.out).merge(&body, inherited))
            }
            (None, inherited) => self.copy(inherited),
            (body, None) => body,
        };
        let decreases = (own.specs.iter())
            .filter(|s| matches!(s, SpecClause::Decreases { .. }))
            .cloned()
            .collect::<Vec<_>>();
        let mut specs = self.merge_specs(&base.specs, &own.specs, base.body.is_none());
        if !decreases.is_empty() {
            specs.retain(|s| !matches!(s, SpecClause::Decreases { .. }));
            specs.extend(decreases);
        }
        own.specs = specs;
        self.merge_attributes(&mut own.attrs, &base.attrs);
        own.kind = base.kind;
        own.is_static = base.is_static;
        own.is_ghost = base.is_ghost;
        own.is_opaque = base.is_opaque;
        own.is_refining = false;
        own.type_params = self.copy(&base.type_params);
        own.params = self.copy(&base.params);
        own.returns = self.copy(&base.returns);
        own.k_type = self.copy(&base.k_type);
    }

    fn merge_iterator(&mut self, own: &mut IteratorDecl, base: &IteratorDecl) {
        self.out
            .refining_iterators
            .push((own.span, base.span.in_copy(self.copy)));
        let specs = SpecSpans::of(&own.specs);
        for (span, change) in [
            (specs.requires, "add preconditions"),
            (specs.yield_requires, "add yield preconditions"),
            (specs.reads, "extend the reads clause"),
            (specs.modifies, "extend the modifies clause"),
            (specs.decreases, "extend the decreases clause"),
        ] {
            if let Some(span) = span {
                let message = format!("a refining iterator is not allowed to {change}");
                self.error(span, message);
            }
        }
        own.body = match (own.body.take(), &base.body) {
            (Some(body), Some(inherited)) => {
                let formals = base.params.iter().chain(&base.yields);
                let formals = formals.filter_map(|p| Some(p.name.as_ref()?.name.clone()));
                Some(BodyMerger::new(self.copy, formals, &mut self.out).merge(&body, inherited))
            }
            (None, inherited) => self.copy(inherited),
            (body, None) => body,
        };
        // As for a method, the first body must establish all inherited
        // postconditions. Only copied statements were proved in the base.
        own.specs = self.merge_specs(&base.specs, &own.specs, base.body.is_none());
        self.merge_attributes(&mut own.attrs, &base.attrs);
        own.is_refining = false;
        own.type_params = self.copy(&base.type_params);
        own.params = self.copy(&base.params);
        own.yields = self.copy(&base.yields);
    }

    fn check_type_params(
        &mut self,
        base: &[TypeParam],
        own: &[TypeParam],
        name: &Ident,
        thing: &str,
    ) {
        let owner = &name.name;
        if base.len() != own.len() {
            return self.error(name.span, format!(
                "{thing} '{owner}' is declared with a different number of type parameters ({} instead of {}) than the corresponding {thing} in the module it refines",
                own.len(), base.len()
            ));
        }
        for (base, own) in base.iter().zip(own) {
            let at = own.name.span;
            let param = &own.name.name;
            if base.name.name != *param {
                self.error(at, format!(
                    "type parameters are not allowed to be renamed from the names given in the {thing} in the module being refined (expected '{}', found '{param}')",
                    base.name.name
                ));
                continue;
            }
            let differs = |c: TypeCharacteristic| {
                base.characteristics.contains(&c) != own.characteristics.contains(&c)
            };
            let mut change = |what: &str| {
                self.error(
                    at,
                    format!("type parameter '{param}' is not allowed to change the {what}"),
                );
            };
            if differs(TypeCharacteristic::Equality) {
                change("requirement of supporting equality");
            }
            if differs(TypeCharacteristic::AutoInit) {
                change("requirement of supporting auto-initialization");
            } else if differs(TypeCharacteristic::NonEmpty) {
                change("requirement of being nonempty");
            }
            if differs(TypeCharacteristic::NoReference) {
                change("no-reference-type requirement");
            }
            let variance = |v: TypeVariance| match v {
                TypeVariance::Covariant => "+",
                TypeVariance::Contravariant => "-",
                TypeVariance::Invariant | TypeVariance::Nonvariant => "=",
            };
            let (from, to) = (variance(base.variance), variance(own.variance));
            if from != to {
                self.error(at, format!("type parameter '{param}' is not allowed to change variance (here, from '{from}' to '{to}')"));
            }
            self.check_type_bounds(base, own, name, thing);
        }
    }

    fn check_type_bounds(&mut self, base: &TypeParam, own: &TypeParam, name: &Ident, thing: &str) {
        let (at, param, owner) = (own.name.span, &own.name.name, &name.name);
        if base.bounds.len() != own.bounds.len() {
            return self.error(at, format!(
                "type parameter '{param}' of {thing} '{owner}' is declared with a different number of type bounds than in the corresponding {thing} in the module it refines (expected {}, found {})",
                base.bounds.len(), own.bounds.len()
            ));
        }
        for (from, to) in base.bounds.iter().zip(&own.bounds) {
            let (from, to) = (type_to_string(from), type_to_string(to));
            if from != to {
                self.error(at, format!(
                    "type bound for type parameter '{param}' of {thing} '{owner}' is different from the corresponding type bound of the corresponding type parameter of the corresponding {thing} in the module it refines (expected '{from}', found '{to}')"
                ));
            }
        }
    }

    fn check_params(
        &mut self,
        base: &[Param],
        own: &[Param],
        (name, at): (&str, Span),
        thing: &str,
        kind: &str,
    ) {
        if base.len() != own.len() {
            return self.error(at, format!(
                "{thing} '{name}' is declared with a different number of {kind} ({} instead of {}) than the corresponding {thing} in the module it refines",
                own.len(), base.len()
            ));
        }
        for (i, (base, own)) in base.iter().zip(own).enumerate() {
            let at = own.name.as_ref().map_or(own.span, |n| n.span);
            let text = |p: &Param| p.name.as_ref().map_or_else(String::new, |n| n.name.clone());
            let (from, to) = (text(base), text(own));
            let change = [
                (base.is_ghost, own.is_ghost, "ghost", "non-ghost"),
                (!base.is_new, !own.is_new, "non-new", "new"),
                (base.is_older, own.is_older, "older", "non-older"),
            ]
            .into_iter()
            .find(|(before, after, _, _)| before != after);
            let (from_ty, to_ty) = (type_text(base.ty.as_ref()), type_text(own.ty.as_ref()));
            let message = if from != to {
                format!(
                    "there is a difference in name of {kind} {i} ('{to}' versus '{from}') of {thing} {name} compared to corresponding {thing} in the module it refines"
                )
            } else if let Some((before, _, yes, no)) = change {
                let (was, is) = if before { (yes, no) } else { (no, yes) };
                format!(
                    "{kind} '{to}' of {thing} {name} cannot be changed, compared to the corresponding {thing} in the module it refines, from {was} to {is}"
                )
            } else if from_ty != to_ty {
                format!(
                    "the type of {kind} '{to}' is different from the type of the same {kind} in the corresponding {thing} in the module it refines ('{to_ty}' instead of '{from_ty}')"
                )
            } else if own.default.is_some() {
                format!(
                    "a refining formal parameter ('{to}') in a refinement module is not allowed to give a default-value expression"
                )
            } else {
                continue;
            };
            self.error(at, message);
        }
    }
}

fn const_mismatch(name: &str, ty: &str) -> String {
    format!(
        "a const declaration ({name}) in a refining class ({ty}) must replace a const in the refinement base"
    )
}

fn field_mismatch(name: &str, ty: &str) -> String {
    format!(
        "a field declaration ({name}) in a refining class ({ty}) must replace a field in the refinement base"
    )
}

/// A refined type is complete, so that later passes see an ordinary declaration.
fn clear_refining_mark(decl: &mut TopDecl, inherited: &HashSet<&str>) {
    match decl {
        TopDecl::Datatype(d) if inherited.contains(d.name.name.as_str()) => d.is_refining = false,
        TopDecl::Class(d) if inherited.contains(d.name.name.as_str()) => d.is_refining = false,
        TopDecl::Trait(d) if inherited.contains(d.name.name.as_str()) => d.is_refining = false,
        TopDecl::TypeDecl(d) if inherited.contains(d.name.name.as_str()) => d.is_refining = false,
        TopDecl::Newtype(d) if d.base.is_some() || d.constraint.is_some() => d.is_refining = false,
        TopDecl::Export(d) => d.is_refining = false,
        _ => {}
    }
}
