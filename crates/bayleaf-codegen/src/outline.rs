//! The declarations of a program in the order in which Dafny compiles them.
//!
//! The outline comes from the syntax tree, because the resolved program does not keep attributes,
//! abstract modules or the members that a module inherits by refinement.

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

use bayleaf_core::{FileId, Span};
use bayleaf_syntax::{
    Attribute, Expr, Ident, ModuleDecl, Program, TopDecl, TypeParam, TypeSynonymRhs, TypeVariance,
};

use crate::Target;
use crate::module_order::module_order;

/// The modules in the order of compilation. A module comes after the modules that it needs, and the
/// default module, with the path `[]`, comes last.
#[derive(Debug, Clone, Default)]
pub struct Outline {
    pub modules: Vec<ModuleOutline>,
    /// The start of each declaration with its place in the order.
    starts: Vec<(FileId, u32, Place)>,
    /// The start of each member of a trait with `{:extern}`, also in libraries.
    pub extern_trait_members: HashSet<(FileId, u32)>,
}

/// The start of a declaration, and the module that takes it from the module that it refines.
pub type RefinedDecl = ((FileId, u32), Option<Span>);

/// The place of a declaration in the order: the module, the type in it and the member of the type.
///
/// The type 0 stands for the declarations outside types, and the member 0 for the type itself.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Place(pub usize, pub usize, pub usize);

#[derive(Debug, Clone, Default)]
pub struct ModuleOutline {
    pub path: Vec<String>,
    /// The name in the module declaration.
    pub at: Option<Span>,
    /// Dafny does not compile abstract modules, libraries and modules with `{:compile false}`.
    pub is_compiled: bool,
    /// The arguments of the attribute `{:extern}`. An argument that is not a string is `None`.
    pub extern_args: Vec<Option<String>>,
    /// The functions, methods and constants outside types.
    pub members: Vec<Member>,
    pub types: Vec<TypeOutline>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TypeKind {
    Datatype,
    Class,
    Trait,
    Newtype,
    Iterator,
    /// A type without a definition.
    Abstract,
    Synonym,
    Subset,
}

#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone)]
pub struct TypeOutline {
    pub kind: TypeKind,
    pub name: String,
    pub at: Span,
    pub start: u32,
    /// A module gets this type from the module that it refines.
    pub is_inherited: bool,
    pub is_compiled: bool,
    pub is_extern: bool,
    pub has_body: bool,
    /// The first contravariant type parameter.
    pub contravariant: Option<Span>,
    pub members: Vec<Member>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MemberKind {
    Function,
    Method,
    Field,
    Const,
}

#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone)]
pub struct Member {
    pub kind: MemberKind,
    /// `_ctor` for a constructor without a name.
    pub name: String,
    pub at: Span,
    pub start: u32,
    /// The start of the declaration with the body. A refining module can leave out the body.
    pub body_at: (FileId, u32),
    pub is_inherited: bool,
    pub is_static: bool,
    /// A field with the keyword `ghost`. The resolved program tells this for the other members.
    pub is_ghost_field: bool,
    pub is_constructor: bool,
    pub has_body: bool,
    pub is_extern: bool,
    /// Has the attribute `{:main}`.
    pub is_main: bool,
    /// Has the attribute `{:test}`.
    pub is_test: bool,
    /// Has the attribute `{:synthesize}`.
    pub is_synthesized: bool,
}

/// A part of a program.
#[derive(Clone, Copy)]
pub struct Unit<'a> {
    pub program: &'a Program,
    /// Whether another file includes this file.
    pub is_included: bool,
    /// Whether the unit is a library, which Dafny does not compile again.
    pub is_library: bool,
}

impl Outline {
    #[must_use]
    pub fn new(units: &[Unit<'_>]) -> Self {
        let mut ordered: Vec<&Unit<'_>> = units.iter().filter(|u| !u.is_library).collect();
        ordered.sort_by_key(|u| u.is_included);
        let mut default = ModuleOutline {
            is_compiled: true,
            ..ModuleOutline::default()
        };
        let mut decls = HashMap::new();
        for unit in &ordered {
            default.add_decls(&unit.program.decls);
            collect_modules(&unit.program.decls, &[], &mut decls);
        }

        let mut by_path: HashMap<Vec<String>, ModuleOutline> = HashMap::new();
        let mut modules = Vec::new();
        for path in module_order(units.iter().map(|u| u.program)) {
            // The modules of a library stay in the order, but they have no declarations here.
            let mut module = ModuleOutline {
                path: path.clone(),
                ..ModuleOutline::default()
            };
            if let Some(decl) = decls.get(&path) {
                module.at = decl.name.last().map(|n| n.span);
                module.is_compiled = !decl.is_abstract && is_compiled(&decl.attrs);
                module.extern_args = extern_args(&decl.attrs);
                module.add_decls(&decl.decls);
                if let Some(base) = (decl.refines.as_deref())
                    .and_then(|target| find_module(&by_path, &path, target))
                {
                    module.inherit(base);
                }
            }
            by_path.insert(path, module.clone());
            modules.push(module);
        }
        modules.push(default);
        for module in &mut modules {
            module.sort_constants();
        }
        let mut extern_trait_members = HashSet::new();
        for unit in units {
            collect_extern_trait_members(&unit.program.decls, &mut extern_trait_members);
        }
        // A refining trait takes the attribute from the refined one. A class member has no overrides.
        let members = modules
            .iter()
            .flat_map(|m| &m.types)
            .flat_map(|ty| &ty.members);
        let externs = members.filter(|m| m.is_extern);
        extern_trait_members.extend(externs.map(|m| (m.at.file, m.start)));
        Self {
            starts: starts(&modules),
            modules,
            extern_trait_members,
        }
    }

    /// The order in which a backend of Dafny emits the modules. Only the Rust backend sorts them.
    #[must_use]
    pub fn emitted_by(&self, target: Target) -> Cow<'_, Self> {
        if target != Target::Rs {
            return Cow::Borrowed(self);
        }
        let mut modules = self.modules.clone();
        modules.sort_by_cached_key(|m| m.path.join("."));
        Cow::Owned(Self {
            starts: starts(&modules),
            modules,
            extern_trait_members: self.extern_trait_members.clone(),
        })
    }

    /// The place of the declaration that contains the location.
    #[must_use]
    pub fn place(&self, at: Span) -> Place {
        let next =
            (self.starts).partition_point(|(f, start, _)| (*f, *start) <= (at.file, at.start));
        next.checked_sub(1)
            .and_then(|i| self.starts.get(i))
            .filter(|(file, _, _)| *file == at.file)
            .map_or_else(Place::default, |(_, _, place)| *place)
    }

    /// The start of each declaration, sorted. The module is `None` for a declaration that its own
    /// module compiles.
    #[must_use]
    pub fn refined_decls(&self) -> Vec<RefinedDecl> {
        let (mut modules, mut own) = (HashMap::new(), Vec::new());
        for module in self.modules.iter().filter(|m| m.is_compiled) {
            let Some(at) = module.at else { continue };
            let mut add = |members: &[Member]| {
                for m in members {
                    if m.is_inherited || m.body_at != (m.at.file, m.start) {
                        modules.entry(m.body_at).or_insert(at);
                    } else {
                        own.push(m.body_at);
                    }
                }
            };
            add(&module.members);
            module.types.iter().for_each(|ty| add(&ty.members));
            for ty in &module.types {
                let start = (ty.at.file, ty.start);
                if ty.is_inherited {
                    modules.entry(start).or_insert(at);
                } else {
                    own.push(start);
                }
            }
        }
        for start in own {
            modules.remove(&start);
        }
        if modules.is_empty() {
            return Vec::new();
        }
        let starts = self.starts.iter().map(|(file, start, _)| (*file, *start));
        starts.map(|at| (at, modules.get(&at).copied())).collect()
    }

    /// The methods with the name `name`, or with the attribute `{:main}`, that a compiled module
    /// has. Each comes with its module and its type.
    pub fn methods(
        &self,
        select: impl Fn(&Member) -> bool,
    ) -> impl Iterator<Item = (&ModuleOutline, Option<&TypeOutline>, &Member)> {
        (self.modules.iter())
            .filter(|m| m.is_compiled)
            .flat_map(|module| {
                let outside = module.members.iter().map(move |m| (module, None, m));
                let in_types = (module.types.iter())
                    .flat_map(move |ty| ty.members.iter().map(move |m| (module, Some(ty), m)));
                outside.chain(in_types)
            })
            .filter(move |(_, _, m)| m.kind == MemberKind::Method && select(m))
    }
}

impl ModuleOutline {
    fn add_decls(&mut self, decls: &[TopDecl]) {
        for decl in decls {
            if let Some(ty) = type_outline(decl) {
                self.types.push(ty);
            } else {
                add_members(decl, &mut self.members);
            }
        }
    }

    /// Adds what this module takes from the module that it refines. Dafny puts it after the
    /// declarations of the module itself.
    fn inherit(&mut self, base: &Self) {
        inherit_members(&mut self.members, &base.members);
        let places: HashMap<String, usize> = (self.types.iter().enumerate())
            .map(|(i, t)| (t.name.clone(), i))
            .collect();
        for ty in &base.types {
            if let Some(own) = (places.get(&ty.name)).and_then(|i| self.types.get_mut(*i)) {
                inherit_members(&mut own.members, &ty.members);
                own.contravariant = own.contravariant.or(ty.contravariant);
                own.has_body |= ty.has_body;
                own.is_extern |= ty.is_extern;
                own.is_compiled &= ty.is_compiled;
            } else {
                let mut ty = ty.clone();
                ty.is_inherited = true;
                for member in &mut ty.members {
                    member.is_inherited = true;
                }
                self.types.push(ty);
            }
        }
    }

    /// Dafny compiles the constants of a type after its other members.
    fn sort_constants(&mut self) {
        let is_const = |m: &Member| m.kind == MemberKind::Const;
        self.members.sort_by_key(is_const);
        for ty in &mut self.types {
            ty.members.sort_by_key(is_const);
        }
    }

    /// The name of a declaration of this module in Dafny's messages.
    #[must_use]
    pub fn full_name(&self, ty: Option<&TypeOutline>, member: Option<&Member>) -> String {
        let module = if self.path.is_empty() {
            "_module".to_owned()
        } else {
            self.path.join(".")
        };
        let ty = ty.map_or("_default", |t| &t.name);
        member.map_or_else(
            || format!("{module}.{ty}"),
            |m| format!("{module}.{ty}.{}", m.name),
        )
    }
}

fn inherit_members(own: &mut Vec<Member>, base: &[Member]) {
    let places: HashMap<String, usize> = (own.iter().enumerate())
        .map(|(i, m)| (m.name.clone(), i))
        .collect();
    for member in base {
        if let Some(refined) = places.get(&member.name).and_then(|i| own.get_mut(*i)) {
            // Dafny adds the body and the attributes of the refined member.
            if !refined.has_body {
                refined.has_body = member.has_body;
                refined.body_at = member.body_at;
            }
            refined.is_extern |= member.is_extern;
            refined.is_main |= member.is_main;
            refined.is_test |= member.is_test;
            refined.is_synthesized |= member.is_synthesized;
        } else {
            let mut member = member.clone();
            member.is_inherited = true;
            own.push(member);
        }
    }
}

fn starts(modules: &[ModuleOutline]) -> Vec<(FileId, u32, Place)> {
    let mut starts = Vec::new();
    for (m, module) in modules.iter().enumerate() {
        let mut add = |ty: usize, members: &[Member]| {
            for (i, member) in members.iter().enumerate() {
                if !member.is_inherited {
                    starts.push((member.at.file, member.start, Place(m, ty, i + 1)));
                }
            }
        };
        add(0, &module.members);
        for (t, ty) in module.types.iter().enumerate() {
            add(t + 1, &ty.members);
        }
        for (t, ty) in module.types.iter().enumerate() {
            if !ty.is_inherited {
                starts.push((ty.at.file, ty.start, Place(m, t + 1, 0)));
            }
        }
    }
    starts.sort_unstable();
    starts
}

fn collect_extern_trait_members(decls: &[TopDecl], out: &mut HashSet<(FileId, u32)>) {
    for decl in decls {
        match decl {
            TopDecl::Module(module) => collect_extern_trait_members(&module.decls, out),
            TopDecl::Trait(_) => {
                let members = type_outline(decl).map_or_else(Vec::new, |ty| ty.members);
                let externs = members.iter().filter(|m| m.is_extern);
                out.extend(externs.map(|m| (m.at.file, m.start)));
            }
            _ => {}
        }
    }
}

fn collect_modules<'a>(
    decls: &'a [TopDecl],
    scope: &[String],
    out: &mut HashMap<Vec<String>, &'a ModuleDecl>,
) {
    for decl in decls {
        if let TopDecl::Module(module) = decl {
            let names = module.name.iter().map(|part| part.name.clone());
            let path: Vec<String> = scope.iter().cloned().chain(names).collect();
            collect_modules(&module.decls, &path, out);
            out.insert(path, module);
        }
    }
}

/// Finds the module `target` in the innermost scope around the module `from`.
fn find_module<'a>(
    modules: &'a HashMap<Vec<String>, ModuleOutline>,
    from: &[String],
    target: &[Ident],
) -> Option<&'a ModuleOutline> {
    let scopes = from.split_last().map_or(from, |(_, scope)| scope);
    (0..=scopes.len()).rev().find_map(|depth| {
        let names = target.iter().map(|part| part.name.clone());
        let path: Vec<String> = scopes.iter().take(depth).cloned().chain(names).collect();
        modules.get(&path)
    })
}

fn has_attr(attrs: &[Attribute], name: &str) -> bool {
    attrs.iter().any(|a| a.name == name)
}

fn is_compiled(attrs: &[Attribute]) -> bool {
    !attrs
        .iter()
        .any(|a| a.name == "compile" && matches!(a.args.as_slice(), [Expr::BoolLit(false, _)]))
}

fn extern_args(attrs: &[Attribute]) -> Vec<Option<String>> {
    let text = |arg: &Expr| match arg {
        Expr::StringLit(value, ..) => Some(value.clone()),
        _ => None,
    };
    (attrs.iter().find(|a| a.name == "extern"))
        .map_or_else(Vec::new, |a| a.args.iter().map(text).collect())
}

fn contravariant(params: &[TypeParam]) -> Option<Span> {
    (params.iter())
        .find(|p| p.variance == TypeVariance::Contravariant)
        .map(|p| p.name.span)
}

fn type_outline(decl: &TopDecl) -> Option<TypeOutline> {
    let ty =
        |kind, name: &Ident, attrs: &[Attribute], params: &[TypeParam], start: Span| TypeOutline {
            kind,
            name: name.name.clone(),
            at: name.span,
            start: start.start,
            is_inherited: false,
            is_compiled: is_compiled(attrs),
            is_extern: has_attr(attrs, "extern"),
            has_body: true,
            contravariant: contravariant(params),
            members: Vec::new(),
        };
    let (mut outline, members): (TypeOutline, &[TopDecl]) = match decl {
        TopDecl::Datatype(d) => {
            let outline = ty(
                TypeKind::Datatype,
                &d.name,
                &d.attrs,
                &d.type_params,
                d.span,
            );
            (outline, &d.members)
        }
        TopDecl::Class(d) => {
            let outline = ty(TypeKind::Class, &d.name, &d.attrs, &d.type_params, d.span);
            (outline, &d.members)
        }
        TopDecl::Trait(d) => {
            let outline = ty(TypeKind::Trait, &d.name, &d.attrs, &d.type_params, d.span);
            (outline, &d.members)
        }
        TopDecl::Newtype(d) => {
            let outline = ty(TypeKind::Newtype, &d.name, &d.attrs, &d.type_params, d.span);
            (outline, &d.members)
        }
        TopDecl::TypeDecl(d) => {
            let kind = match d.rhs {
                Some(TypeSynonymRhs::Synonym(_)) => TypeKind::Synonym,
                Some(TypeSynonymRhs::Subset { .. }) => TypeKind::Subset,
                None => TypeKind::Abstract,
            };
            let outline = ty(kind, &d.name, &d.attrs, &d.type_params, d.span);
            (outline, &d.members)
        }
        TopDecl::Iterator(d) => {
            let mut outline = ty(
                TypeKind::Iterator,
                &d.name,
                &d.attrs,
                &d.type_params,
                d.span,
            );
            outline.has_body = d.body.is_some();
            (outline, &[])
        }
        _ => return None,
    };
    for member in members {
        add_members(member, &mut outline.members);
    }
    Some(outline)
}

fn add_members(decl: &TopDecl, out: &mut Vec<Member>) {
    let member = |kind, name: &str, at: Span, attrs: &[Attribute], start: Span| Member {
        kind,
        name: name.to_owned(),
        at,
        start: start.start,
        body_at: (at.file, start.start),
        is_inherited: false,
        is_static: false,
        is_ghost_field: false,
        is_constructor: false,
        has_body: true,
        is_extern: has_attr(attrs, "extern") && extern_args(attrs).first() != Some(&None),
        is_main: has_attr(attrs, "main"),
        is_test: has_attr(attrs, "test"),
        is_synthesized: has_attr(attrs, "synthesize"),
    };
    match decl {
        TopDecl::Function(f) => {
            let mut m = member(
                MemberKind::Function,
                &f.name.name,
                f.name.span,
                &f.attrs,
                f.span,
            );
            m.is_static = f.is_static;
            m.has_body = f.body.is_some() || f.by_method.is_some();
            out.push(m);
        }
        TopDecl::Method(d) => {
            let (name, at) =
                (d.name.as_ref()).map_or(("_ctor", d.span), |name| (name.name.as_str(), name.span));
            let mut m = member(MemberKind::Method, name, at, &d.attrs, d.span);
            m.is_static = d.is_static;
            m.is_constructor = d.kind == bayleaf_syntax::MethodKind::Constructor;
            m.has_body = d.body.is_some();
            out.push(m);
        }
        TopDecl::Const(c) => {
            let mut m = member(
                MemberKind::Const,
                &c.name.name,
                c.name.span,
                &c.attrs,
                c.span,
            );
            m.is_static = c.is_static;
            out.push(m);
        }
        TopDecl::Field(d) => {
            let names = d.names.iter().map(|(name, _)| name);
            out.extend(names.map(|name| Member {
                is_ghost_field: d.is_ghost,
                ..member(
                    MemberKind::Field,
                    &name.name,
                    name.span,
                    &d.attrs,
                    name.span,
                )
            }));
        }
        _ => {}
    }
}
