use std::collections::hash_map::Entry;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::hash::BuildHasher;

use bayleaf_core::{DafnyOptions, Diagnostic, FileId, Span};
use bayleaf_syntax::{
    Attribute, ClassDecl, ConstDecl, DatatypeDecl, ExportDecl, Expr, FieldDecl, FunctionDecl,
    FunctionKind, ImportDecl, IteratorDecl, MethodDecl, MethodKind, ModuleDecl, NewtypeDecl,
    TopDecl, TraitDecl, TypeCharacteristic, TypeDecl, TypeExpr, TypeParam, TypeSynonymRhs,
};

use crate::model::hir::{
    ClassHir, ConstHir, DatatypeCtorHir, DatatypeFieldHir, DatatypeHir, FieldHir, FunctionHir,
    MethodHir, NewtypeHir, OpaqueTypeHir, SubsetTypeHir, TraitHir, TypeParamHir, TypedExpr,
    TypedExprKind, VarDeclHir,
};
use crate::model::scope::{
    LocalBinding, LocalScope, ModuleScope, ResolverCtx, TypeDef, ValueDef, WrittenType,
};
use crate::model::types::{DefId, Ty};
use crate::passes::module_dependencies::missing_module;
use crate::passes::pretype::type_param_mapping;
use crate::passes::refine::TypeReplacement;

/// Pending body/spec items paired with their AST sources for Pass 2 & Pass 3 resolution.
#[derive(Debug, Default)]
pub struct PendingUnits {
    pub datatypes: Vec<PendingDatatype>,
    pub classes: Vec<PendingClass>,
    pub traits: Vec<PendingTrait>,
    pub newtypes: Vec<PendingNewtype>,
    pub types: Vec<PendingType>,
    pub subsets: Vec<PendingSubset>,
    pub opaques: Vec<PendingOpaque>,
    pub consts: Vec<PendingConst>,
    pub functions: Vec<PendingFunction>,
    pub methods: Vec<PendingMethod>,
    pub iterators: Vec<PendingIterator>,
    pub imports: Vec<(usize, usize, ImportDecl)>,
    pub exports: Vec<(usize, ExportDecl)>,
    pub refinements: Vec<PendingRefinement>,
    /// The module that replaces each replaceable module.
    pub replacements: HashMap<usize, usize>,
    /// The location of each refining module, by its copy number less one.
    pub refining: Vec<Span>,
    /// The number of errors after the refining modules are merged.
    pub merge_errors: usize,
    /// Each module with `replaces`, in the order of the program.
    pub replacing: Vec<Replacing>,
    pub included_files: HashSet<FileId>,
    /// The declaration of each module, and whether its name has a prefix, as `M` in `module M.N`.
    pub declared_modules: HashMap<usize, (Span, bool)>,
    pub module_spans: ModuleSpans,
    pub inherited_imports: HashSet<(usize, Span)>,
    /// The abstract types that refining modules replace.
    pub type_replacements: Vec<(usize, TypeReplacement)>,
    /// The assignments that a refining method adds to an inherited body.
    pub added_assignments: HashSet<Span>,
    pub pre_validation_diags: Vec<(Span, String)>,
}

/// The source range and the index of each `module` declaration.
#[derive(Debug, Clone, Default)]
pub struct ModuleSpans {
    declarations: Vec<(Span, usize)>,
    /// The module of each copy of inherited declarations, and the module that it refines. The
    /// first copy has the number 1.
    copies: Vec<(usize, usize)>,
}

impl ModuleSpans {
    fn declare(&mut self, span: Span, module: usize) {
        self.declarations.push((span, module));
    }

    /// Adds the next copy of inherited declarations.
    pub(super) fn add_copy(&mut self, module: usize, refined: usize) {
        self.copies.push((module, refined));
    }

    /// Whether `module` refines a module with `property`.
    pub fn refines(&self, module: usize, property: impl Fn(&usize) -> bool) -> bool {
        (self.copies.iter()).any(|(child, refined)| *child == module && property(refined))
    }

    /// The innermost module at `span`, or the default module.
    #[must_use]
    pub fn module_at(&self, span: Span) -> usize {
        if span.is_copy() {
            let copy = usize::try_from(span.file.copy()).unwrap_or(usize::MAX);
            return self.copies.get(copy - 1).map_or(0, |(module, _)| *module);
        }
        self.declarations
            .iter()
            .filter(|(outer, _)| {
                outer.file == span.file && outer.start <= span.start && span.end <= outer.end
            })
            .max_by_key(|(outer, _)| outer.start)
            .map_or(0, |(_, module)| *module)
    }
}

impl PendingUnits {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }
}

/// A module that replaces another one.
#[derive(Debug, Clone, Copy)]
pub struct Replacing {
    pub module: usize,
    pub target: usize,
    /// The name of the module.
    pub at: Span,
}

/// A refining module. Its declarations are not registered before the merge with those of the module
/// that it refines.
#[derive(Debug, Clone)]
pub struct PendingRefinement {
    pub mod_idx: usize,
    pub file_id: FileId,
    pub is_included: bool,
    pub decl: ModuleDecl,
}

#[derive(Debug, Clone)]
pub struct PendingDatatype {
    pub id: DefId,
    pub mod_idx: usize,
    pub type_param_map: HashMap<String, u32>,
    pub decl: DatatypeDecl,
}

#[derive(Debug, Clone)]
pub struct PendingClass {
    pub id: DefId,
    pub mod_idx: usize,
    pub type_param_map: HashMap<String, u32>,
    pub decl: ClassDecl,
    pub fields: Vec<(FieldDecl, FileId, bool)>,
}

#[derive(Debug, Clone)]
pub struct PendingTrait {
    pub id: DefId,
    pub mod_idx: usize,
    pub type_param_map: HashMap<String, u32>,
    pub decl: TraitDecl,
    pub fields: Vec<(FieldDecl, FileId, bool)>,
}

#[derive(Debug, Clone)]
pub struct PendingNewtype {
    pub id: DefId,
    pub mod_idx: usize,
    pub type_param_map: HashMap<String, u32>,
    pub decl: NewtypeDecl,
}

#[derive(Debug, Clone)]
pub struct PendingOpaque {
    pub id: DefId,
    pub mod_idx: usize,
    pub type_param_map: HashMap<String, u32>,
    pub decl: TypeDecl,
}

#[derive(Debug)]
pub struct PendingIterator {
    pub class_id: DefId,
    pub ctor_id: DefId,
    pub valid_fn_id: DefId,
    pub move_next_id: DefId,
    pub mod_idx: usize,
    pub type_param_map: HashMap<String, u32>,
    pub file_id: FileId,
    pub is_included: bool,
    pub decl: IteratorDecl,
}

#[derive(Debug)]
pub struct PendingType {
    pub id: DefId,
    pub mod_idx: usize,
    pub decl: TypeDecl,
}

#[derive(Debug)]
pub struct PendingSubset {
    pub id: DefId,
    pub mod_idx: usize,
    pub type_param_map: HashMap<String, u32>,
    pub decl: TypeDecl,
}

#[derive(Debug, Clone)]
pub struct PendingConst {
    pub id: DefId,
    pub mod_idx: usize,
    pub enclosing_type: Option<DefId>,
    pub decl: ConstDecl,
}

#[derive(Debug, Clone)]
pub struct PendingFunction {
    pub id: DefId,
    pub mod_idx: usize,
    pub enclosing_datatype: Option<DefId>,
    pub type_param_map: HashMap<String, u32>,
    pub decl: FunctionDecl,
}

#[derive(Debug, Clone)]
pub struct PendingMethod {
    pub id: DefId,
    pub mod_idx: usize,
    pub enclosing_datatype: Option<DefId>,
    pub type_param_map: HashMap<String, u32>,
    pub decl: MethodDecl,
}

#[must_use]
pub fn make_boogie_name(module_path: &[String], owner: Option<&str>, name: &str) -> String {
    let mut prefix = if module_path.is_empty() {
        "_module".to_owned()
    } else {
        module_path.join(".")
    };
    prefix.push('.');
    if let Some(o) = owner {
        prefix.push_str(o);
    } else {
        prefix.push_str("__default");
    }
    prefix.push('.');
    prefix.push_str(name);
    prefix
}

#[must_use]
pub fn make_type_boogie_name(module_path: &[String], name: &str) -> String {
    if module_path.is_empty() {
        format!("_module.{name}")
    } else {
        format!("{}.{name}", module_path.join("."))
    }
}

#[allow(clippy::too_many_arguments)]
pub fn register_declarations(
    ctx: &mut ResolverCtx,
    decls: &[TopDecl],
    mod_idx: usize,
    file_id: FileId,
    is_included: bool,
    opts: &DafnyOptions,
    pending: &mut PendingUnits,
) {
    register_top_decls(
        ctx,
        decls,
        mod_idx,
        None,
        file_id,
        is_included,
        opts,
        pending,
    );
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn register_top_decls(
    ctx: &mut ResolverCtx,
    decls: &[TopDecl],
    mod_idx: usize,
    enclosing_type: Option<DefId>,
    file_id: FileId,
    is_included: bool,
    opts: &DafnyOptions,
    pending: &mut PendingUnits,
) {
    for decl in decls {
        match decl {
            TopDecl::Module(m) => {
                register_module(ctx, m, mod_idx, file_id, is_included, opts, pending);
            }
            TopDecl::Import(imp) => {
                pending.imports.push((mod_idx, mod_idx, imp.clone()));
            }
            TopDecl::Export(exp) => {
                ctx.modules[mod_idx].exports.push(exp.clone());
                pending.exports.push((mod_idx, exp.clone()));
            }
            TopDecl::Datatype(dt) => {
                register_datatype(ctx, dt, mod_idx, file_id, is_included, opts, pending);
            }
            TopDecl::Class(c) => {
                register_class(ctx, c, mod_idx, file_id, is_included, opts, pending);
            }
            TopDecl::Trait(t) => {
                register_trait(ctx, t, mod_idx, file_id, is_included, opts, pending);
            }
            TopDecl::TypeDecl(td) => {
                register_type_decl(ctx, td, mod_idx, file_id, is_included, opts, pending);
            }
            TopDecl::Newtype(nt) => {
                register_newtype(ctx, nt, mod_idx, file_id, is_included, opts, pending);
            }
            TopDecl::Const(c) => {
                register_const(
                    ctx,
                    c,
                    mod_idx,
                    enclosing_type,
                    file_id,
                    is_included,
                    pending,
                );
            }
            TopDecl::Field(f) => {
                register_field(ctx, f, enclosing_type, file_id, is_included, pending);
            }
            TopDecl::Function(f) => {
                register_function(
                    ctx,
                    f,
                    mod_idx,
                    enclosing_type,
                    file_id,
                    is_included,
                    opts,
                    pending,
                );
            }
            TopDecl::Method(m) => {
                register_method(
                    ctx,
                    m,
                    mod_idx,
                    enclosing_type,
                    file_id,
                    is_included,
                    opts,
                    pending,
                );
            }
            TopDecl::Iterator(it) => {
                register_iterator(ctx, it, mod_idx, file_id, is_included, opts, pending);
            }
        }
    }
}

fn register_module(
    ctx: &mut ResolverCtx,
    m: &ModuleDecl,
    parent_mod: usize,
    file_id: FileId,
    is_included: bool,
    opts: &DafnyOptions,
    pending: &mut PendingUnits,
) {
    let segs: Vec<String> = m.name.iter().map(|i| i.name.clone()).collect();
    let child_mod = ctx.get_or_create_module(parent_mod, &segs);
    pending.module_spans.declare(m.span, child_mod);
    if has_attr(&m.attrs, "fuel") {
        ctx.program.explicit_fuel_scopes.insert(m.span);
    }
    if let Some(solver) = module_arithmetic_solver(&m.attrs) {
        ctx.program
            .module_arithmetic_solvers
            .insert(ctx.modules[child_mod].path.clone(), solver);
    }
    let has_prefix = segs.len() > 1;
    if let Some(first) = pending.declared_modules.get_mut(&child_mod) {
        if !is_included {
            // Dafny adds a module with a prefix after the other modules.
            let duplicate = if first.1 && !has_prefix {
                std::mem::replace(first, (m.span, has_prefix)).0
            } else {
                m.span
            };
            let leaf = segs.last().map_or("module", String::as_str);
            pending
                .pre_validation_diags
                .push((duplicate, format!("Duplicate module name: {leaf}")));
        }
    } else {
        let declared = (m.span, has_prefix);
        pending.declared_modules.insert(child_mod, declared);
    }
    if m.is_abstract {
        ctx.modules[child_mod].is_abstract = true;
    }
    if m.is_replaceable {
        ctx.modules[child_mod].is_replaceable = true;
    }
    if let Some(ext_name) = extract_extern_name(&m.attrs) {
        let mod_short = segs.last().cloned().unwrap_or_default();
        let mut sib_indices: Vec<usize> = ctx.modules[parent_mod]
            .submodules
            .values()
            .copied()
            .collect();
        sib_indices.sort_unstable();
        for sib_idx in sib_indices {
            if sib_idx != child_mod
                && ctx.modules[sib_idx].compile_name.as_deref() == Some(ext_name.as_str())
            {
                let sib_name = ctx.modules[sib_idx]
                    .path
                    .last()
                    .cloned()
                    .unwrap_or_default();
                ctx.late_error(
                    m.span,
                    format!(
                        "modules '{sib_name}' and '{mod_short}' both have CompileName '{ext_name}'"
                    ),
                );
            }
        }
        ctx.modules[child_mod].compile_name = Some(ext_name);
    }
    if m.refines.is_some() {
        pending.refinements.push(PendingRefinement {
            mod_idx: child_mod,
            file_id,
            is_included,
            decl: m.clone(),
        });
        let shared =
            (m.decls.iter()).filter(|d| matches!(d, TopDecl::Module(_) | TopDecl::Import(_)));
        for decl in shared {
            let decl = std::slice::from_ref(decl);
            register_top_decls(
                ctx,
                decl,
                child_mod,
                None,
                file_id,
                is_included,
                opts,
                pending,
            );
        }
        return;
    }
    register_top_decls(
        ctx,
        &m.decls,
        child_mod,
        None,
        file_id,
        is_included,
        opts,
        pending,
    );
}

fn extract_extern_name(attrs: &[Attribute]) -> Option<String> {
    let attr = attrs.iter().find(|a| a.name == "extern")?;
    match attr.args.first() {
        Some(Expr::StringLit(s, _, _)) => Some(s.clone()),
        _ => None,
    }
}

fn check_incompatible_attrs(ctx: &mut ResolverCtx, attrs: &[Attribute]) {
    if has_attr(attrs, "rlimit")
        && has_attr(attrs, "resource_limit")
        && let Some(attr) = attrs.iter().find(|a| a.name == "rlimit")
    {
        ctx.late_error(
            attr.span,
            "the rlimit and resource_limit attributes cannot be used together",
        );
    }
}

/// Dafny forwards only a zero-argument isolation attribute to Boogie.
fn isolates_assertions(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.args.is_empty()
            && matches!(
                a.name.as_str(),
                "isolate_assertions" | "IsolateAssertions" | "vcs_split_on_every_assert"
            )
    })
}

/// Dafny's ArithmeticSolver uses the last attribute and its first argument.
/// A nonliteral selects 0. A missing argument or Int32 overflow uses the default.
fn module_arithmetic_solver(attrs: &[Attribute]) -> Option<u32> {
    let attr = attrs.iter().rfind(|a| a.name == "z3ArithmeticSolver")?;
    let mut first = attr.args.first()?;
    while let Expr::Paren(inner, _) | Expr::As { expr: inner, .. } = first {
        first = inner;
    }
    let Expr::IntLit(raw, _) = first else {
        return Some(0);
    };
    let digits = raw.replace('_', "");
    let value = digits
        .strip_prefix("0x")
        .map_or_else(|| digits.parse::<i32>(), |hex| i32::from_str_radix(hex, 16));
    u32::try_from(value.ok()?).ok()
}

fn extract_resource_limit(attrs: &[Attribute], opts: &DafnyOptions) -> Option<u64> {
    if let Some(attr) = attrs.iter().find(|a| a.name == "resource_limit")
        && let Some(Expr::IntLit(raw, _)) = attr.args.first()
        && let Ok(n) = raw.replace('_', "").parse::<u64>()
    {
        return Some(n);
    }
    if let Some(attr) = attrs.iter().find(|a| a.name == "rlimit")
        && let Some(Expr::IntLit(raw, _)) = attr.args.first()
        && let Ok(n) = raw.replace('_', "").parse::<u64>()
    {
        return Some(n.saturating_mul(1000));
    }
    if let Some(attr) = attrs.iter().find(|a| a.name == "timeLimitMultiplier")
        && let Some(Expr::IntLit(raw, _)) = attr.args.first()
        && let Ok(mult) = raw.replace('_', "").parse::<u64>()
        && let Some(base) = opts.resource_limit
    {
        return Some(base.saturating_mul(mult));
    }
    None
}

fn extract_time_limit(attrs: &[Attribute], opts: &DafnyOptions) -> Option<u64> {
    if let Some(attr) = attrs.iter().find(|a| a.name == "timeLimit")
        && let Some(Expr::IntLit(raw, _)) = attr.args.first()
        && let Ok(n) = raw.replace('_', "").parse::<u64>()
    {
        return Some(opts.verification_time_limit.map_or(n, |cli| n.min(cli)));
    }
    if let Some(attr) = attrs.iter().find(|a| a.name == "timeLimitMultiplier")
        && let Some(Expr::IntLit(raw, _)) = attr.args.first()
        && let Ok(mult) = raw.replace('_', "").parse::<u64>()
        && let Some(base) = opts.effective_verification_time_limit(None)
    {
        return Some(base.saturating_mul(mult));
    }
    None
}

fn extract_auto_reveal_depth(attrs: &[Attribute]) -> Option<usize> {
    if let Some(attr) = attrs.iter().find(|a| a.name == "autoRevealDependencies") {
        if let Some(Expr::IntLit(raw, _)) = attr.args.first()
            && let Ok(n) = raw.replace('_', "").parse::<usize>()
        {
            return Some(n);
        }
        if let Some(Expr::BoolLit(false, _)) = attr.args.first() {
            return Some(0);
        }
        return Some(1);
    }
    None
}

fn build_type_params(
    ctx: &mut ResolverCtx,
    params: &[TypeParam],
) -> (Vec<TypeParamHir>, HashMap<String, u32>) {
    let mut out = Vec::with_capacity(params.len());
    let mut map = HashMap::new();
    for p in params {
        if map.contains_key(&p.name.name) {
            ctx.error(
                p.span,
                format!("Duplicate type-parameter name: {}", p.name.name),
            );
            continue;
        }
        let id = ctx.alloc_type_param();
        map.insert(p.name.name.clone(), id);
        ctx.program.type_param_variances.insert(id, p.variance);
        if p.is_permissive {
            ctx.program.lax_type_params.insert(id);
        }
        out.push(TypeParamHir {
            id,
            name: p.name.name.clone(),
            is_no_ref: p.characteristics.contains(&TypeCharacteristic::NoReference),
            is_auto_init: p.characteristics.contains(&TypeCharacteristic::AutoInit),
            is_nonempty: p.characteristics.contains(&TypeCharacteristic::NonEmpty),
        });
    }
    (out, map)
}

#[allow(clippy::too_many_arguments)]
fn register_datatype(
    ctx: &mut ResolverCtx,
    dt: &DatatypeDecl,
    mod_idx: usize,
    file_id: FileId,
    is_included: bool,
    opts: &DafnyOptions,
    pending: &mut PendingUnits,
) {
    check_incompatible_attrs(ctx, &dt.attrs);
    let id = ctx.alloc_def();
    let mod_path = ctx.modules[mod_idx].path.clone();
    let boogie_name = make_type_boogie_name(&mod_path, &dt.name.name);
    let (tp_hirs, tp_map) = build_type_params(ctx, &dt.type_params);

    let mut ctor_hirs = Vec::with_capacity(dt.ctors.len());
    for (idx, c) in dt.ctors.iter().enumerate() {
        let mut fields = Vec::with_capacity(c.params.len());
        let mut seen_fields = HashSet::new();
        for (p_idx, p) in c.params.iter().enumerate() {
            let name = p.name.as_ref().map_or_else(
                || format!("__anon_{}_{p_idx}", c.name.name),
                |id_n| id_n.name.clone(),
            );
            if p.name.is_some() && !seen_fields.insert(name.clone()) {
                let message =
                    format!("Duplicate use of deconstructor name in the same constructor: {name}");
                ctx.error(c.name.span, message);
            }
            fields.push(DatatypeFieldHir {
                id: ctx.alloc_local(),
                name,
                ty: Ty::Error,
                is_ghost: c.is_ghost || p.is_ghost,
                is_declared_ghost: p.is_ghost,
                default: None,
                span: p.span,
            });
        }
        ctor_hirs.push(DatatypeCtorHir {
            is_ghost: c.is_ghost,
            name: c.name.name.clone(),
            params: fields,
            span: c.span,
        });

        let cname = c.name.name.clone();
        let val = ValueDef::DatatypeCtor {
            datatype: id,
            ctor_idx: idx,
            ambiguous: false,
        };
        ctx.modules[mod_idx].insert_value(cname, val);
    }

    ctx.modules[mod_idx]
        .types
        .insert(dt.name.name.clone(), TypeDef::Datatype(id));

    ctx.push_datatype(DatatypeHir {
        id,
        module_path: mod_path,
        name: dt.name.name.clone(),
        boogie_name,
        is_codatatype: dt.is_codatatype,
        type_params: tp_hirs,
        extends: Vec::new(),
        ctors: ctor_hirs,
        consts: Vec::new(),
        methods: Vec::new(),
        functions: Vec::new(),
        span: dt.span,
    });

    ctx.datatype_owner_mod.insert(id, mod_idx);
    ctx.modules[mod_idx].declared_datatypes.insert(id);
    ctx.modules[mod_idx].revealed_datatypes.insert(id);
    pending.datatypes.push(PendingDatatype {
        id,
        mod_idx,
        type_param_map: tp_map,
        decl: dt.clone(),
    });

    register_top_decls(
        ctx,
        &dt.members,
        mod_idx,
        Some(id),
        file_id,
        is_included,
        opts,
        pending,
    );
}

#[allow(clippy::too_many_arguments)]
fn register_class(
    ctx: &mut ResolverCtx,
    c: &ClassDecl,
    mod_idx: usize,
    file_id: FileId,
    is_included: bool,
    opts: &DafnyOptions,
    pending: &mut PendingUnits,
) {
    check_incompatible_attrs(ctx, &c.attrs);
    if has_attr(&c.attrs, "fuel") {
        ctx.program.explicit_fuel_scopes.insert(c.span);
    }
    let id = ctx.alloc_def();
    let mod_path = ctx.modules[mod_idx].path.clone();
    let boogie_name = make_type_boogie_name(&mod_path, &c.name.name);
    let (tp_hirs, tp_map) = build_type_params(ctx, &c.type_params);
    ctx.modules[mod_idx].types.insert(
        c.name.name.clone(),
        TypeDef::Class {
            id,
            name: c.name.name.clone(),
        },
    );
    ctx.push_class(ClassHir {
        id,
        module_path: mod_path,
        name: c.name.name.clone(),
        boogie_name,
        type_params: tp_hirs,
        extends: Vec::new(),
        fields: Vec::new(),
        consts: Vec::new(),
        functions: Vec::new(),
        methods: Vec::new(),
        immutable_fields: Vec::new(),
        is_iterator: false,
        iterator_body: None,
        iterator_body_span: None,
        iterator_yields: Vec::new(),
        yield_ensures: Vec::new(),
        iterator_reads: Vec::new(),
        iterator_modifies: Vec::new(),
        iterator_decreases: Vec::new(),
        span: c.span,
    });
    pending.classes.push(PendingClass {
        id,
        mod_idx,
        type_param_map: tp_map,
        decl: c.clone(),
        fields: Vec::new(),
    });
    register_top_decls(
        ctx,
        &c.members,
        mod_idx,
        Some(id),
        file_id,
        is_included,
        opts,
        pending,
    );
    if needs_synthetic_valid(&c.attrs, c.is_refining, &c.members) {
        let valid_fn = synthetic_valid_fn(c.span);
        ctx.program.generated_function_spans.insert(valid_fn.span);
        register_function(
            ctx,
            &valid_fn,
            mod_idx,
            Some(id),
            file_id,
            is_included,
            opts,
            pending,
        );
    }
}

/// `{:autocontracts}` declares `Valid()` on a non-refining type that lacks one.
fn needs_synthetic_valid(attrs: &[Attribute], is_refining: bool, members: &[TopDecl]) -> bool {
    has_attr(attrs, "autocontracts")
        && !is_refining
        && !members.iter().any(|m| match m {
            TopDecl::Function(f) => f.name.name == "Valid",
            TopDecl::Method(m) => m.name.as_ref().is_some_and(|n| n.name == "Valid"),
            _ => false,
        })
}

fn synthetic_valid_fn(span: Span) -> FunctionDecl {
    FunctionDecl {
        attrs: Vec::new(),
        is_static: false,
        is_ghost: true,
        is_opaque: false,
        is_refining: false,
        kind: FunctionKind::Predicate,
        name: bayleaf_syntax::Ident {
            name: "Valid".to_owned(),
            span,
        },
        type_params: Vec::new(),
        params: Vec::new(),
        return_name: None,
        return_type: None,
        k_type: None,
        specs: Vec::new(),
        body: None,
        by_method: None,
        by_span: None,
        span,
    }
}

#[allow(clippy::too_many_arguments)]
fn register_trait(
    ctx: &mut ResolverCtx,
    t: &TraitDecl,
    mod_idx: usize,
    file_id: FileId,
    is_included: bool,
    opts: &DafnyOptions,
    pending: &mut PendingUnits,
) {
    check_incompatible_attrs(ctx, &t.attrs);
    if has_attr(&t.attrs, "fuel") {
        ctx.program.explicit_fuel_scopes.insert(t.span);
    }
    let id = ctx.alloc_def();
    let mod_path = ctx.modules[mod_idx].path.clone();
    let boogie_name = make_type_boogie_name(&mod_path, &t.name.name);
    let (tp_hirs, tp_map) = build_type_params(ctx, &t.type_params);
    ctx.modules[mod_idx].types.insert(
        t.name.name.clone(),
        TypeDef::Trait {
            id,
            name: t.name.name.clone(),
        },
    );
    ctx.modules[mod_idx].revealed_traits.insert(id);
    ctx.push_trait(TraitHir {
        id,
        module_path: mod_path,
        name: t.name.name.clone(),
        boogie_name,
        type_params: tp_hirs,
        extends: Vec::new(),
        fields: Vec::new(),
        consts: Vec::new(),
        functions: Vec::new(),
        methods: Vec::new(),
        span: t.span,
    });
    pending.traits.push(PendingTrait {
        id,
        mod_idx,
        type_param_map: tp_map,
        decl: t.clone(),
        fields: Vec::new(),
    });
    register_top_decls(
        ctx,
        &t.members,
        mod_idx,
        Some(id),
        file_id,
        is_included,
        opts,
        pending,
    );
    if needs_synthetic_valid(&t.attrs, t.is_refining, &t.members) {
        let valid_fn = synthetic_valid_fn(t.span);
        ctx.program.generated_function_spans.insert(valid_fn.span);
        register_function(
            ctx,
            &valid_fn,
            mod_idx,
            Some(id),
            file_id,
            is_included,
            opts,
            pending,
        );
    }
}

fn register_field(
    ctx: &mut ResolverCtx,
    f: &FieldDecl,
    enclosing_type: Option<DefId>,
    file_id: FileId,
    is_included: bool,
    pending: &mut PendingUnits,
) {
    let Some(owner) = enclosing_type else {
        return;
    };
    if let Some(pc) = pending.classes.iter_mut().find(|c| c.id == owner) {
        pc.fields.push((f.clone(), file_id, is_included));
        return;
    }
    if let Some(pt) = pending.traits.iter_mut().find(|t| t.id == owner) {
        pt.fields.push((f.clone(), file_id, is_included));
        return;
    }
    for (name, _) in &f.names {
        ctx.error(
            name.span,
            "mutable fields are allowed only in reference types (consider declaring the field as a 'const')",
        );
    }
}

fn build_iterator_valid_fn(
    valid_fn_id: DefId,
    class_id: DefId,
    mod_path: &[String],
    iter_name: &str,
    file_id: FileId,
    span: Span,
) -> FunctionHir {
    FunctionHir {
        id: valid_fn_id,
        module_path: mod_path.to_vec(),
        name: "Valid".to_owned(),
        full_name: format!("{iter_name}.Valid"),
        boogie_name: make_boogie_name(mod_path, Some(iter_name), "Valid"),
        enclosing_datatype: Some(class_id),
        is_static: false,
        kind: FunctionKind::Predicate,
        is_ghost: true,
        is_opaque: false,
        is_abstemious: false,
        is_axiom: false,
        is_concurrent: false,
        verify_disabled: true,
        is_recursive: false,
        scc_id: None,
        fuel: None,
        resource_limit: None,
        isolate_assertions: false,
        time_limit: None,
        auto_reveal_depth: None,
        type_params: Vec::new(),
        k_param: None,
        this_param: None,
        params: Vec::new(),
        return_var: None,
        return_ty: Ty::Bool,
        requires: Vec::new(),
        ensures: Vec::new(),
        reads: Vec::new(),
        reads_star: true,
        reads_star_star: false,
        decreases: Vec::new(),
        has_explicit_decreases: false,
        body: None,
        by_method: None,
        by_method_scc_id: None,
        by_span: None,
        file_id,
        is_included: true,
        span,
    }
}

fn build_iterator_ctor_method(
    ctor_id: DefId,
    class_id: DefId,
    mod_path: &[String],
    iter_name: &str,
    file_id: FileId,
    span: Span,
) -> MethodHir {
    MethodHir {
        id: ctor_id,
        module_path: mod_path.to_vec(),
        name: "constructor".to_owned(),
        full_name: format!("{iter_name}.constructor"),
        boogie_name: make_boogie_name(mod_path, Some(iter_name), "constructor"),
        enclosing_datatype: Some(class_id),
        is_static: false,
        kind: MethodKind::Constructor,
        is_ghost: false,
        is_test: false,
        is_opaque: false,
        is_axiom: false,
        is_concurrent: false,
        verify_disabled: true,
        is_recursive: false,
        scc_id: None,
        induction_disabled: false,
        induction_vars: Vec::new(),
        resource_limit: None,
        isolate_assertions: false,
        time_limit: None,
        auto_reveal_depth: None,
        type_params: Vec::new(),
        k_param: None,
        k_is_nat: false,
        this_param: None,
        params: Vec::new(),
        returns: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        reads: Vec::new(),
        has_explicit_reads: false,
        reads_star: false,
        reads_star_star: false,
        modifies: Vec::new(),
        decreases: Vec::new(),
        has_explicit_decreases: false,
        body: None,
        file_id,
        body_start: None,
        is_included: true,
        span,
    }
}

#[allow(clippy::too_many_arguments)]
fn build_iterator_move_next_method(
    ctx: &mut ResolverCtx,
    move_next_id: DefId,
    class_id: DefId,
    mod_path: &[String],
    iter_name: &str,
    file_id: FileId,
    span: Span,
) -> MethodHir {
    let more_id = ctx.alloc_local();
    MethodHir {
        id: move_next_id,
        module_path: mod_path.to_vec(),
        name: "MoveNext".to_owned(),
        full_name: format!("{iter_name}.MoveNext"),
        boogie_name: make_boogie_name(mod_path, Some(iter_name), "MoveNext"),
        enclosing_datatype: Some(class_id),
        is_static: false,
        kind: MethodKind::Method,
        is_ghost: false,
        is_test: false,
        is_opaque: false,
        is_axiom: false,
        is_concurrent: false,
        verify_disabled: true,
        is_recursive: false,
        scc_id: None,
        induction_disabled: false,
        induction_vars: Vec::new(),
        resource_limit: None,
        isolate_assertions: false,
        time_limit: None,
        auto_reveal_depth: None,
        type_params: Vec::new(),
        k_param: None,
        k_is_nat: false,
        this_param: None,
        params: Vec::new(),
        returns: vec![VarDeclHir {
            id: more_id,
            name: "more".to_owned(),
            ty: Ty::Bool,
            is_ghost: false,
            is_assumption: false,
            is_new: false,
            is_older: false,
            default: None,
            span,
        }],
        requires: Vec::new(),
        ensures: Vec::new(),
        reads: Vec::new(),
        has_explicit_reads: false,
        reads_star: false,
        reads_star_star: false,
        modifies: Vec::new(),
        decreases: Vec::new(),
        has_explicit_decreases: false,
        body: None,
        file_id,
        body_start: None,
        is_included: true,
        span,
    }
}

fn register_iterator(
    ctx: &mut ResolverCtx,
    it: &IteratorDecl,
    mod_idx: usize,
    file_id: FileId,
    is_included: bool,
    opts: &DafnyOptions,
    pending: &mut PendingUnits,
) {
    let class_id = ctx.alloc_def();
    let ctor_id = ctx.alloc_def();
    let valid_fn_id = ctx.alloc_def();
    let move_next_id = ctx.alloc_def();
    let mod_path = ctx.modules[mod_idx].path.clone();
    let boogie_name = make_type_boogie_name(&mod_path, &it.name.name);
    let (tp_hirs, tp_map) = build_type_params(ctx, &it.type_params);
    ctx.modules[mod_idx].types.insert(
        it.name.name.clone(),
        TypeDef::Class {
            id: class_id,
            name: it.name.name.clone(),
        },
    );

    ctx.push_class(ClassHir {
        id: class_id,
        module_path: mod_path.clone(),
        name: it.name.name.clone(),
        boogie_name,
        type_params: tp_hirs,
        extends: Vec::new(),
        fields: Vec::new(),
        consts: Vec::new(),
        functions: vec![valid_fn_id],
        methods: vec![ctor_id, move_next_id],
        immutable_fields: Vec::new(),
        is_iterator: true,
        iterator_body: None,
        iterator_body_span: None,
        iterator_yields: Vec::new(),
        yield_ensures: Vec::new(),
        iterator_reads: Vec::new(),
        iterator_modifies: Vec::new(),
        iterator_decreases: Vec::new(),
        span: it.span,
    });

    ctx.push_function(build_iterator_valid_fn(
        valid_fn_id,
        class_id,
        &mod_path,
        &it.name.name,
        file_id,
        it.span,
    ));

    // The verification settings of the iterator are the ones of its constructor.
    ctx.push_method(MethodHir {
        full_name: format!("{}._ctor", it.name.name),
        verify_disabled: attr_bool(&it.attrs, "verify") == Some(false),
        is_included,
        resource_limit: extract_resource_limit(&it.attrs, opts),
        isolate_assertions: isolates_assertions(&it.attrs),
        time_limit: extract_time_limit(&it.attrs, opts),
        ..build_iterator_ctor_method(
            ctor_id,
            class_id,
            &mod_path,
            &it.name.name,
            file_id,
            it.span,
        )
    });

    let move_next = build_iterator_move_next_method(
        ctx,
        move_next_id,
        class_id,
        &mod_path,
        &it.name.name,
        file_id,
        it.span,
    );
    ctx.push_method(move_next);

    pending.iterators.push(PendingIterator {
        class_id,
        ctor_id,
        valid_fn_id,
        move_next_id,
        mod_idx,
        type_param_map: tp_map,
        file_id,
        is_included,
        decl: it.clone(),
    });
}

#[allow(clippy::too_many_arguments)]
fn register_type_decl(
    ctx: &mut ResolverCtx,
    td: &TypeDecl,
    mod_idx: usize,
    file_id: FileId,
    is_included: bool,
    opts: &DafnyOptions,
    pending: &mut PendingUnits,
) {
    let mod_path = ctx.modules[mod_idx].path.clone();
    let id = match &td.rhs {
        None => register_opaque_type(ctx, td, mod_idx, mod_path, pending),
        Some(TypeSynonymRhs::Synonym(_)) => register_synonym_type(ctx, td, mod_idx, pending),
        Some(TypeSynonymRhs::Subset { binder, .. }) => {
            register_subset_type(ctx, td, binder, mod_idx, mod_path, file_id, pending)
        }
    };
    register_top_decls(
        ctx,
        &td.members,
        mod_idx,
        Some(id),
        file_id,
        is_included,
        opts,
        pending,
    );
}

fn register_opaque_type(
    ctx: &mut ResolverCtx,
    td: &TypeDecl,
    mod_idx: usize,
    mod_path: Vec<String>,
    pending: &mut PendingUnits,
) -> DefId {
    let id = ctx.alloc_def();
    let (tp_hirs, tp_map) = build_type_params(ctx, &td.type_params);
    let boogie_name = make_type_boogie_name(&mod_path, &td.name.name);
    ctx.modules[mod_idx]
        .types
        .insert(td.name.name.clone(), TypeDef::Opaque(id));
    // As in Dafny, only a named module has to declare `(!new)`.
    let is_no_ref = mod_path.is_empty()
        || td
            .characteristics
            .contains(&TypeCharacteristic::NoReference);
    ctx.push_opaque(OpaqueTypeHir {
        id,
        module_path: mod_path,
        name: td.name.name.clone(),
        boogie_name,
        type_params: tp_hirs,
        is_no_ref,
        is_auto_init: td.characteristics.contains(&TypeCharacteristic::AutoInit),
        is_nonempty: td.characteristics.contains(&TypeCharacteristic::NonEmpty),
        extends: Vec::new(),
        consts: Vec::new(),
        functions: Vec::new(),
        methods: Vec::new(),
        span: td.span,
    });
    pending.opaques.push(PendingOpaque {
        id,
        mod_idx,
        type_param_map: tp_map,
        decl: td.clone(),
    });
    id
}

fn register_synonym_type(
    ctx: &mut ResolverCtx,
    td: &TypeDecl,
    mod_idx: usize,
    pending: &mut PendingUnits,
) -> DefId {
    let id = ctx.alloc_def();
    ctx.modules[mod_idx].types.insert(
        td.name.name.clone(),
        TypeDef::Synonym {
            id,
            params: Vec::new(),
            rhs: Ty::Error,
        },
    );
    pending.types.push(PendingType {
        id,
        mod_idx,
        decl: td.clone(),
    });
    id
}

fn register_subset_type(
    ctx: &mut ResolverCtx,
    td: &TypeDecl,
    binder: &bayleaf_syntax::Ident,
    mod_idx: usize,
    mod_path: Vec<String>,
    file_id: FileId,
    pending: &mut PendingUnits,
) -> DefId {
    let id = ctx.alloc_def();
    let (tp_hirs, tp_map) = build_type_params(ctx, &td.type_params);
    let boogie_name = make_type_boogie_name(&mod_path, &td.name.name);
    ctx.modules[mod_idx]
        .types
        .insert(td.name.name.clone(), TypeDef::Subset(id));
    let binder_id = ctx.alloc_local();
    let binder_ty = ctx.unifier.fresh_proxy();
    ctx.push_subset(SubsetTypeHir {
        id,
        module_path: mod_path,
        name: td.name.name.clone(),
        boogie_name,
        type_params: tp_hirs,
        binder: VarDeclHir {
            id: binder_id,
            name: binder.name.clone(),
            ty: binder_ty.clone(),
            is_ghost: false,
            is_assumption: false,
            is_new: false,
            is_older: false,
            default: None,
            span: binder.span,
        },
        base: binder_ty,
        constraint: TypedExpr {
            kind: TypedExprKind::BoolLit(true),
            ty: Ty::Bool,
            span: td.span,
        },
        witness: crate::model::hir::TypedWitness::Default,
        file_id,
        span: td.span,
    });
    pending.subsets.push(PendingSubset {
        id,
        mod_idx,
        type_param_map: tp_map,
        decl: td.clone(),
    });
    id
}

type MemberLists<'a> = (&'a mut Vec<DefId>, &'a mut Vec<DefId>, &'a mut Vec<DefId>);

/// The `(consts, functions, methods)` lists of the type declaration `owner`.
fn owner_members_mut(ctx: &mut ResolverCtx, owner: DefId) -> Option<MemberLists<'_>> {
    let program = &mut ctx.program;
    if let Some(h) = program.datatypes.iter_mut().find(|d| d.id == owner) {
        return Some((&mut h.consts, &mut h.functions, &mut h.methods));
    }
    if let Some(h) = program.classes.iter_mut().find(|c| c.id == owner) {
        return Some((&mut h.consts, &mut h.functions, &mut h.methods));
    }
    if let Some(h) = program.traits.iter_mut().find(|t| t.id == owner) {
        return Some((&mut h.consts, &mut h.functions, &mut h.methods));
    }
    if let Some(h) = program.newtypes.iter_mut().find(|n| n.id == owner) {
        return Some((&mut h.consts, &mut h.functions, &mut h.methods));
    }
    let h = program.opaques.iter_mut().find(|o| o.id == owner)?;
    Some((&mut h.consts, &mut h.functions, &mut h.methods))
}

/// The span of a loop that leaves out its guard or its body with `...`.
#[must_use]
pub fn while_template(stmt: &bayleaf_syntax::Stmt) -> Option<Span> {
    let bayleaf_syntax::Stmt::While {
        cond, body, span, ..
    } = stmt
    else {
        return None;
    };
    // The parser puts the location of the loop into a body `...`.
    let is_dots = |s: &bayleaf_syntax::Stmt| matches!(s, bayleaf_syntax::Stmt::Skeleton(at) if at.start == span.start);
    (matches!(cond, Some(bayleaf_syntax::Expr::Wildcard(_)))
        || (body.as_ref()).is_some_and(|b| b.stmts.iter().any(is_dots)))
    .then_some(*span)
}

pub fn resolve_all_imports_and_exports(ctx: &mut ResolverCtx, pending: &mut PendingUnits) {
    let imports = pending.imports.clone();
    let (resolved_flags, pending_abstract_isolations) =
        resolve_imports_fixed_point(ctx, pending, &imports);

    report_unresolved_imports(ctx, &pending.inherited_imports, &imports, &resolved_flags);
    apply_abstract_import_isolations(ctx, pending_abstract_isolations);

    // Precompute default export views for submodules accessed directly without an explicit import.
    let raw_mod_count = ctx.modules.len();
    for m in 0..raw_mod_count {
        if !ctx.modules[m].is_export_view && !ctx.modules[m].exports.is_empty() {
            let def_v = build_export_view_for_module(ctx, m, &[], None);
            ctx.modules[m].default_export_view = Some(def_v);
        }
    }

    validate_all_exports(ctx, pending);
}

type PendingAbstractIsolation = (usize, Option<String>, usize, bool);

fn resolve_imports_fixed_point(
    ctx: &mut ResolverCtx,
    pending: &PendingUnits,
    imports: &[(usize, usize, ImportDecl)],
) -> (Vec<bool>, Vec<PendingAbstractIsolation>) {
    let mut resolved_flags = vec![false; imports.len()];
    let mut pending_abstract_isolations = Vec::new();

    for _round in 0..(imports.len() + pending.exports.len() + 4) {
        let mut progress = false;
        let mut grown = BTreeSet::new();
        for (idx, (dest_mod, lookup_mod, imp)) in imports.iter().enumerate() {
            if resolved_flags[idx] {
                continue;
            }
            let target_segs: Vec<String> = imp.target.iter().map(|i| i.name.clone()).collect();
            let Some(mut target_idx) = ctx.lookup_module_path(*lookup_mod, &target_segs) else {
                continue;
            };
            if !imp.export_sets.is_empty()
                && ctx.modules[target_idx].is_export_view
                && ctx.modules[target_idx].exports.is_empty()
                && let Some(src) = ctx.modules[target_idx].export_source_mod
                && ctx.modules[src].path.last() == target_segs.last()
            {
                target_idx = src;
            }
            if target_idx == *dest_mod {
                ctx.error(
                    imp.span,
                    format!("module '{}' cannot import itself", target_segs.join(".")),
                );
                resolved_flags[idx] = true;
                progress = true;
                continue;
            }
            let view_idx =
                if !ctx.modules[target_idx].exports.is_empty() || !imp.export_sets.is_empty() {
                    let set_names: Vec<String> =
                        imp.export_sets.iter().map(|i| i.name.clone()).collect();
                    build_export_view_for_module(ctx, target_idx, &set_names, Some(imp))
                } else {
                    target_idx
                };

            let local_name = imp
                .local_name
                .as_ref()
                .map(|i| i.name.clone())
                .or_else(|| target_segs.last().cloned());
            if imp.is_abstract
                && !ctx.modules[target_idx].is_abstract
                && !pending.inherited_imports.contains(&(*dest_mod, imp.span))
            {
                pending_abstract_isolations.push((
                    *dest_mod,
                    local_name.clone(),
                    view_idx,
                    imp.opened,
                ));
            }
            grown.insert(*dest_mod);
            if let Some(alias) = local_name {
                ctx.modules[*dest_mod]
                    .alias_imports
                    .insert(alias.clone(), view_idx);
                ctx.modules[*dest_mod]
                    .values
                    .insert(alias, ValueDef::Module(view_idx));
            }
            if imp.opened {
                ctx.modules[*dest_mod].opened_imports.push(view_idx);
            }
            if view_idx == target_idx {
                let dec_dts = ctx.modules[target_idx].declared_datatypes.clone();
                let rev_dts = ctx.modules[target_idx].revealed_datatypes.clone();
                let rev_traits = ctx.modules[target_idx].revealed_traits.clone();
                ctx.modules[*dest_mod].revealed_datatypes.extend(dec_dts);
                ctx.modules[*dest_mod].revealed_datatypes.extend(rev_dts);
                ctx.modules[*dest_mod].revealed_traits.extend(rev_traits);
            } else {
                let rev_dts = ctx.modules[view_idx].revealed_datatypes.clone();
                let rev_traits = ctx.modules[view_idx].revealed_traits.clone();
                ctx.modules[*dest_mod].revealed_datatypes.extend(rev_dts);
                ctx.modules[*dest_mod].revealed_traits.extend(rev_traits);
            }
            resolved_flags[idx] = true;
            progress = true;
        }
        // An import adds a name to its module, and this is all that the views read in this loop.
        for mod_idx in grown {
            refresh_export_views_of(ctx, mod_idx);
        }
        if !progress {
            break;
        }
    }
    // The hidden types of a view also depend on the modules that it imports.
    refresh_cached_export_views(ctx);

    (resolved_flags, pending_abstract_isolations)
}

/// Reports the part of the path at `position`, which follows an import with an error.
fn report_after_failed_import(ctx: &mut ResolverCtx, import: &ImportDecl, position: usize) {
    if let Some(part) = import.target.get(position) {
        let message = missing_module(&import.target, position) + " because of previous error";
        ctx.error(part.span, message);
    }
}

fn report_unresolved_imports(
    ctx: &mut ResolverCtx,
    inherited: &HashSet<(usize, Span)>,
    imports: &[(usize, usize, ImportDecl)],
    resolved_flags: &[bool],
) {
    let local_name = |imp: &ImportDecl| {
        let name = imp.local_name.as_ref().or_else(|| imp.target.last());
        name.map(|name| name.name.clone())
    };
    let failed: HashSet<(usize, String)> = (imports.iter().zip(resolved_flags))
        .filter(|(_, is_resolved)| !**is_resolved)
        .filter_map(|((module, _, imp), _)| Some((*module, local_name(imp)?)))
        .collect();
    let mut earlier: HashSet<(usize, String)> = HashSet::new();
    for (idx, (module, lookup_mod, imp)) in imports.iter().enumerate() {
        // A refining module has the imports of its base; the error is given for the base.
        if inherited.contains(&(*module, imp.span)) {
            continue;
        }
        // `import Y = Q.R` has no error of its own if there is an error for `import Q`.
        let depends_on_failed = imp.target.first().is_some_and(|first| {
            let import = (*module, first.name.clone());
            let is_itself = imp.local_name.is_none() && imp.target.len() == 1;
            failed.contains(&import) && (!is_itself || earlier.contains(&import))
        });
        if let Some(name) = local_name(imp) {
            earlier.insert((*module, name));
        }
        if depends_on_failed {
            report_after_failed_import(ctx, imp, 1);
            continue;
        }
        if !resolved_flags[idx] {
            let target_segs: Vec<String> = imp.target.iter().map(|i| i.name.clone()).collect();
            let missing_pos = find_first_missing_segment(ctx, *lookup_mod, &target_segs);
            let position = missing_pos.saturating_sub(1);
            let outer = target_segs.get(..position).unwrap_or_default();
            if position > 0
                && let Some(missing) = imp.target.get(position)
                && let Some(outer) = ctx.lookup_module_path(*lookup_mod, outer)
                && failed.contains(&(outer, missing.name.clone()))
            {
                report_after_failed_import(ctx, imp, position + 1);
                continue;
            }
            let at = imp.target.get(position).map_or(imp.span, |part| part.span);
            ctx.error(at, missing_module(&imp.target, position));
        }
    }
}

fn apply_abstract_import_isolations(
    ctx: &mut ResolverCtx,
    pending_abstract_isolations: Vec<PendingAbstractIsolation>,
) {
    for (dest_mod, alias_opt, old_view, is_opened) in pending_abstract_isolations {
        let has_dt = ctx.modules[old_view]
            .types
            .values()
            .any(|td| matches!(td, TypeDef::Datatype(_)));
        if !has_dt {
            continue;
        }
        let isolated = isolate_abstract_import_view(ctx, old_view);
        if let Some(alias) = alias_opt {
            ctx.modules[dest_mod]
                .alias_imports
                .insert(alias.clone(), isolated);
            ctx.modules[dest_mod]
                .values
                .insert(alias, ValueDef::Module(isolated));
        }
        if is_opened {
            for entry in &mut ctx.modules[dest_mod].opened_imports {
                if *entry == old_view {
                    *entry = isolated;
                }
            }
        }
        let rev_dts = ctx.modules[isolated].revealed_datatypes.clone();
        let rev_traits = ctx.modules[isolated].revealed_traits.clone();
        ctx.modules[dest_mod].revealed_datatypes.extend(rev_dts);
        ctx.modules[dest_mod].revealed_traits.extend(rev_traits);
    }
}

pub(crate) fn find_first_missing_segment(
    ctx: &ResolverCtx,
    mod_idx: usize,
    segs: &[String],
) -> usize {
    for len in 1..=segs.len() {
        if let Some(prefix) = segs.get(..len)
            && ctx.lookup_module_path(mod_idx, prefix).is_none()
        {
            return len;
        }
    }
    segs.len().max(1)
}

pub fn refresh_cached_export_views(ctx: &mut ResolverCtx) {
    for mod_idx in 0..ctx.modules.len() {
        refresh_export_views_of(ctx, mod_idx);
    }
}

fn refresh_export_views_of(ctx: &mut ResolverCtx, mod_idx: usize) {
    if ctx.modules[mod_idx].exports.is_empty() {
        return;
    }
    let mut cached: Vec<(Vec<String>, usize)> = ctx.modules[mod_idx]
        .cached_export_views
        .iter()
        .map(|(k, v)| (k.clone(), *v))
        .collect();
    cached.sort_by_key(|(_, view_idx)| *view_idx);
    for (sets, view_idx) in cached {
        populate_export_view(ctx, mod_idx, view_idx, &sets, None);
    }
}

pub fn populate_export_member_sigs(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    let mut views: Vec<usize> = ctx
        .modules
        .iter()
        .flat_map(|m| m.cached_export_views.values().copied())
        .collect();
    views.sort_unstable();
    views.dedup();
    for view_idx in views {
        populate_view_member_sigs(ctx, pending, view_idx);
    }
    propagate_export_fn_sigs_to_importers(ctx);
}

fn populate_view_member_sigs(ctx: &mut ResolverCtx, pending: &PendingUnits, view_idx: usize) {
    let has_abstract = ctx.modules[view_idx]
        .types
        .values()
        .any(|td| matches!(td, TypeDef::Opaque(_)))
        || ctx.modules[view_idx]
            .alias_imports
            .values()
            .chain(ctx.modules[view_idx].opened_imports.iter())
            .any(|&sub_v| {
                ctx.modules
                    .get(sub_v)
                    .is_some_and(|sm| sm.types.values().any(|td| matches!(td, TypeDef::Opaque(_))))
            });
    if !has_abstract {
        return;
    }
    let mut values: Vec<(String, ValueDef)> = ctx.modules[view_idx]
        .values
        .iter()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    values.sort_by(|a, b| a.0.cmp(&b.0));
    let mut types: Vec<(String, TypeDef)> = ctx.modules[view_idx]
        .types
        .iter()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    types.sort_by(|a, b| a.0.cmp(&b.0));
    let osubst = ctx.modules[view_idx].opaque_subst.clone();
    for (_name, v) in values {
        match v {
            ValueDef::Function(fid) => {
                populate_export_fn_sig(ctx, pending, view_idx, fid, &osubst);
            }
            ValueDef::Method(mid) => {
                populate_export_method_sig(ctx, pending, view_idx, mid, &osubst);
            }
            ValueDef::Const(cid) => {
                populate_export_const_ty(ctx, pending, view_idx, cid, &osubst);
            }
            ValueDef::Overloaded(cands) => {
                for c in cands {
                    if let ValueDef::Function(fid) = c {
                        populate_export_fn_sig(ctx, pending, view_idx, fid, &osubst);
                    } else if let ValueDef::Method(mid) = c {
                        populate_export_method_sig(ctx, pending, view_idx, mid, &osubst);
                    }
                }
            }
            _ => {}
        }
    }
    for (_name, td) in types {
        let (fn_ids, method_ids): (Vec<DefId>, Vec<DefId>) = match td {
            TypeDef::Class { id, .. } => ctx.class_decl(id).map_or((Vec::new(), Vec::new()), |c| {
                (c.functions.clone(), c.methods.clone())
            }),
            TypeDef::Trait { id, .. } => ctx.trait_decl(id).map_or((Vec::new(), Vec::new()), |t| {
                (t.functions.clone(), t.methods.clone())
            }),
            TypeDef::Datatype(id) => ctx.datatype(id).map_or((Vec::new(), Vec::new()), |d| {
                (d.functions.clone(), d.methods.clone())
            }),
            _ => (Vec::new(), Vec::new()),
        };
        for fid in fn_ids {
            populate_export_fn_sig(ctx, pending, view_idx, fid, &osubst);
        }
        for mid in method_ids {
            populate_export_method_sig(ctx, pending, view_idx, mid, &osubst);
        }
    }
}

type ExportFnSigEntry = ((usize, DefId), (Vec<Ty>, Ty));

fn propagate_export_fn_sigs_to_importers(ctx: &mut ResolverCtx) {
    let mut fn_sigs_snapshot: Vec<ExportFnSigEntry> = ctx
        .export_fn_sigs
        .iter()
        .map(|(k, v)| (*k, v.clone()))
        .collect();
    fn_sigs_snapshot.sort_by_key(|((vm, fid), _)| (*vm, fid.0));
    for mod_idx in 0..ctx.modules.len() {
        if ctx.modules[mod_idx].is_export_view {
            continue;
        }
        let mut alias_views: Vec<usize> = ctx.modules[mod_idx]
            .alias_imports
            .values()
            .copied()
            .collect();
        alias_views.sort_unstable();
        let imported_views: Vec<usize> = ctx.modules[mod_idx]
            .opened_imports
            .iter()
            .copied()
            .chain(alias_views)
            .filter(|&v| ctx.modules.get(v).is_some_and(|m| m.is_export_view))
            .collect();
        for view_idx in imported_views {
            let start = fn_sigs_snapshot.partition_point(|((vm, _), _)| *vm < view_idx);
            let slice = fn_sigs_snapshot.get(start..).unwrap_or_default();
            for &((vm, fid), ref sig) in slice {
                if vm != view_idx {
                    break;
                }
                ctx.export_fn_sigs
                    .entry((mod_idx, fid))
                    .or_insert_with(|| sig.clone());
            }
        }
    }
}

/// The owner's type parameters overlaid with the member's own.
fn combined_type_params(
    pending: &PendingUnits,
    owner: Option<DefId>,
    own: &HashMap<String, u32>,
) -> HashMap<String, u32> {
    let mut combined = owner.map_or_else(HashMap::new, |id| type_param_map_for_owner(pending, id));
    combined.extend(own.clone());
    combined
}

fn is_predicate_kind(kind: FunctionKind) -> bool {
    matches!(
        kind,
        FunctionKind::Predicate
            | FunctionKind::PredicateMethod
            | FunctionKind::LeastPredicate
            | FunctionKind::GreatestPredicate
            | FunctionKind::TwostatePredicate
    )
}

fn resolve_export_ty(
    ctx: &mut ResolverCtx,
    view_idx: usize,
    type_params: &HashMap<String, u32>,
    te: Option<&TypeExpr>,
    osubst: &[(DefId, Ty)],
) -> Ty {
    // The declaration itself has the errors.
    let reports = std::mem::replace(&mut ctx.report_unresolved_types, false);
    let ty = match te {
        Some(t) => resolve_type_expr(ctx, view_idx, type_params, t),
        None => ctx.unifier.fresh_proxy(),
    };
    ctx.report_unresolved_types = reports;
    ty.substitute_opaques(osubst)
}

fn populate_export_fn_sig(
    ctx: &mut ResolverCtx,
    pending: &PendingUnits,
    view_idx: usize,
    fid: DefId,
    osubst: &[(DefId, Ty)],
) {
    let Some(pf) = pending.functions.iter().find(|pf| pf.id == fid) else {
        return;
    };
    let combined_tp = combined_type_params(pending, pf.enclosing_datatype, &pf.type_param_map);
    let params = pf
        .decl
        .params
        .iter()
        .map(|p| resolve_export_ty(ctx, view_idx, &combined_tp, p.ty.as_ref(), osubst))
        .collect();
    let ret_ty = match &pf.decl.return_type {
        Some(t) if !is_predicate_kind(pf.decl.kind) => {
            resolve_export_ty(ctx, view_idx, &combined_tp, Some(t), osubst)
        }
        _ => Ty::Bool,
    };
    ctx.export_fn_sigs.insert((view_idx, fid), (params, ret_ty));
}

fn populate_export_method_sig(
    ctx: &mut ResolverCtx,
    pending: &PendingUnits,
    view_idx: usize,
    mid: DefId,
    osubst: &[(DefId, Ty)],
) {
    let Some(pm) = pending.methods.iter().find(|pm| pm.id == mid) else {
        return;
    };
    let combined_tp = combined_type_params(pending, pm.enclosing_datatype, &pm.type_param_map);
    let params = pm
        .decl
        .params
        .iter()
        .map(|p| resolve_export_ty(ctx, view_idx, &combined_tp, p.ty.as_ref(), osubst))
        .collect();
    let rets = pm
        .decl
        .returns
        .iter()
        .map(|r| resolve_export_ty(ctx, view_idx, &combined_tp, r.ty.as_ref(), osubst))
        .collect();
    ctx.export_method_sigs
        .insert((view_idx, mid), (params, rets));
}

fn populate_export_const_ty(
    ctx: &mut ResolverCtx,
    pending: &PendingUnits,
    view_idx: usize,
    cid: DefId,
    osubst: &[(DefId, Ty)],
) {
    let Some(pc) = pending.consts.iter().find(|pc| pc.id == cid) else {
        return;
    };
    let owner_tp = pc
        .enclosing_type
        .map_or_else(HashMap::new, |eid| type_param_map_for_owner(pending, eid));
    let Some(te) = &pc.decl.ty else {
        return;
    };
    let ty = resolve_export_ty(ctx, view_idx, &owner_tp, Some(te), osubst);
    ctx.export_const_tys.insert((view_idx, cid), ty);
}

fn isolate_abstract_import_view(ctx: &mut ResolverCtx, source_idx: usize) -> usize {
    let cloned = ctx.modules[source_idx].clone();
    let new_idx = ctx.modules.len();
    ctx.modules.push(ModuleScope {
        is_export_view: true,
        export_source_mod: cloned.export_source_mod.or(Some(source_idx)),
        cached_export_views: HashMap::new(),
        ..cloned
    });
    let mut dt_entries: Vec<(String, DefId)> = ctx.modules[new_idx]
        .types
        .iter()
        .filter_map(|(k, td)| match td {
            TypeDef::Datatype(did) => Some((k.clone(), *did)),
            _ => None,
        })
        .collect();
    dt_entries.sort_by(|a, b| a.0.cmp(&b.0));
    let mut id_remap: HashMap<DefId, DefId> = HashMap::new();
    for (k, old_id) in dt_entries {
        if let Some(orig_dt) = ctx.datatype(old_id).cloned() {
            let new_id = ctx.alloc_def();
            id_remap.insert(old_id, new_id);
            let mut new_dt = orig_dt;
            new_dt.id = new_id;
            ctx.push_datatype(new_dt);
            ctx.modules[new_idx]
                .types
                .insert(k, TypeDef::Datatype(new_id));
            if ctx.modules[new_idx].revealed_datatypes.remove(&old_id) {
                ctx.modules[new_idx].revealed_datatypes.insert(new_id);
            }
            ctx.datatype_owner_mod.insert(new_id, new_idx);
        }
    }
    for value in ctx.modules[new_idx].values.values_mut() {
        let candidates = match value {
            ValueDef::Overloaded(cands) => cands.as_mut_slice(),
            single => std::slice::from_mut(single),
        };
        for candidate in candidates {
            if let ValueDef::DatatypeCtor { datatype, .. } = candidate
                && let Some(&new_id) = id_remap.get(datatype)
            {
                *datatype = new_id;
            }
        }
    }
    new_idx
}

fn build_export_view_for_module(
    ctx: &mut ResolverCtx,
    target_mod: usize,
    requested_sets: &[String],
    import: Option<&ImportDecl>,
) -> usize {
    if let Some(&cached) = ctx.modules[target_mod]
        .cached_export_views
        .get(requested_sets)
    {
        return cached;
    }
    let view_idx = ctx.modules.len();
    let target_path = ctx.modules[target_mod].path.clone();
    ctx.modules.push(ModuleScope {
        path: target_path,
        parent: ctx.modules[target_mod].parent,
        is_export_view: true,
        export_source_mod: Some(target_mod),
        ..Default::default()
    });
    ctx.modules[target_mod]
        .cached_export_views
        .insert(requested_sets.to_vec(), view_idx);
    populate_export_view(ctx, target_mod, view_idx, requested_sets, import);
    view_idx
}

fn collect_active_export_indices(
    ctx: &mut ResolverCtx,
    exports: &[ExportDecl],
    mod_short: &str,
    requested_sets: &[String],
    import: Option<&ImportDecl>,
) -> Vec<usize> {
    let mut active_indices = Vec::new();
    if requested_sets.is_empty() {
        for (i, exp) in exports.iter().enumerate() {
            let is_default = exp.name.as_ref().is_none_or(|n| n.name == mod_short);
            if is_default {
                active_indices.push(i);
            }
        }
        if active_indices.is_empty()
            && !exports.is_empty()
            && let Some(sp) =
                import.map(|import| import.target.first().map_or(import.span, |name| name.span))
            && !ctx.included_files.contains(&sp.file.source())
        {
            ctx.error(
                sp,
                format!("no default export set declared in module: {mod_short}"),
            );
        }
    } else {
        for req in requested_sets {
            let mut matched = false;
            for (i, exp) in exports.iter().enumerate() {
                if exp.name.as_ref().is_some_and(|n| n.name == *req) {
                    active_indices.push(i);
                    matched = true;
                }
            }
            if !matched && let Some(import) = import {
                ctx.error(
                    (import.export_sets.iter())
                        .find(|set| set.name == *req)
                        .map_or(import.span, |set| set.span),
                    format!("no export set '{req}' in module '{mod_short}'"),
                );
            }
        }
    }

    let mut visited = HashSet::new();
    let mut q = active_indices;
    let mut expanded = Vec::new();
    while let Some(idx) = q.pop() {
        if !visited.insert(idx) {
            continue;
        }
        expanded.push(idx);
        for ext in &exports[idx].extends {
            for (j, e) in exports.iter().enumerate() {
                if e.name
                    .as_ref()
                    .map_or(ext.name == mod_short, |n| n.name == ext.name)
                {
                    q.push(j);
                }
            }
        }
    }
    expanded
}

fn expose_ctors(
    dt: &DatatypeHir,
    target_vals: &HashMap<String, ValueDef>,
    view_values: &mut HashMap<String, ValueDef>,
) {
    for c in &dt.ctors {
        if let Some(cv) = target_vals.get(&c.name) {
            view_values.insert(c.name.clone(), cv.clone());
        }
    }
}

fn apply_export_provides_item(
    item: &bayleaf_syntax::ExportItem,
    target_types: &HashMap<String, TypeDef>,
    target_vals: &HashMap<String, ValueDef>,
    ctx: &ResolverCtx,
    view_types: &mut HashMap<String, TypeDef>,
    view_values: &mut HashMap<String, ValueDef>,
    view_revealed_dts: &mut HashSet<DefId>,
) {
    if item.all_members && item.path.is_empty() {
        for (k, v) in target_types {
            let td = match v {
                TypeDef::Datatype(id) => TypeDef::Datatype(*id),
                TypeDef::Opaque(id)
                | TypeDef::Subset(id)
                | TypeDef::Synonym { id, .. }
                | TypeDef::Newtype { id, .. }
                | TypeDef::Trait { id, .. } => TypeDef::Opaque(*id),
                TypeDef::Class { id, name } => TypeDef::Class {
                    id: *id,
                    name: name.clone(),
                },
            };
            view_types.insert(k.clone(), td);
        }
        for (k, v) in target_vals {
            if !matches!(v, ValueDef::DatatypeCtor { .. }) {
                view_values.insert(k.clone(), v.clone());
            }
        }
        return;
    }
    let Some(first) = item.path.first().map(|i| &i.name) else {
        return;
    };
    if let Some(td) = target_types.get(first) {
        let hidden = match td {
            TypeDef::Synonym { id, .. } | TypeDef::Subset(id) => TypeDef::Opaque(*id),
            other => other.clone(),
        };
        view_types.insert(first.clone(), hidden);
        if item.all_members
            && let TypeDef::Datatype(dt_id) = td
            && let Some(dt) = ctx.datatype(*dt_id)
        {
            view_revealed_dts.insert(*dt_id);
            expose_ctors(dt, target_vals, view_values);
        }
    }
    if let Some(vd) = target_vals.get(first) {
        view_values.insert(first.clone(), vd.clone());
    }
}

#[allow(clippy::too_many_arguments)]
fn apply_export_reveals_item(
    item: &bayleaf_syntax::ExportItem,
    target_types: &HashMap<String, TypeDef>,
    target_vals: &HashMap<String, ValueDef>,
    ctx: &ResolverCtx,
    view_types: &mut HashMap<String, TypeDef>,
    view_values: &mut HashMap<String, ValueDef>,
    view_revealed_dts: &mut HashSet<DefId>,
    view_revealed_traits: &mut HashSet<DefId>,
) {
    if item.all_members && item.path.is_empty() {
        for (k, v) in target_types {
            match v {
                TypeDef::Datatype(dt_id) | TypeDef::Newtype { id: dt_id, .. } => {
                    view_revealed_dts.insert(*dt_id);
                }
                TypeDef::Trait { id, .. } => {
                    view_revealed_traits.insert(*id);
                }
                _ => {}
            }
            view_types.insert(k.clone(), v.clone());
        }
        for (k, v) in target_vals {
            view_values.insert(k.clone(), v.clone());
        }
        return;
    }
    let Some(first) = item.path.first().map(|i| &i.name) else {
        return;
    };
    if let Some(td) = target_types.get(first) {
        match td {
            TypeDef::Datatype(dt_id) | TypeDef::Newtype { id: dt_id, .. } => {
                view_revealed_dts.insert(*dt_id);
                if let Some(dt) = ctx.datatype(*dt_id) {
                    expose_ctors(dt, target_vals, view_values);
                }
            }
            TypeDef::Trait { id, .. } => {
                view_revealed_traits.insert(*id);
            }
            _ => {}
        }
        view_types.insert(first.clone(), td.clone());
    }
    if let Some(vd) = target_vals.get(first) {
        view_values.insert(first.clone(), vd.clone());
    }
}

fn re_resolve_export_synonyms(ctx: &mut ResolverCtx, view_idx: usize, hidden_ids: &HashSet<DefId>) {
    if hidden_ids.is_empty() {
        return;
    }
    let Some(view) = ctx.modules.get(view_idx) else {
        return;
    };
    let mut syn_entries: Vec<(String, DefId)> = view
        .types
        .iter()
        .filter_map(|(k, td)| match td {
            TypeDef::Synonym { id, .. } if ctx.synonym_ast.contains_key(id) => {
                Some((k.clone(), *id))
            }
            _ => None,
        })
        .collect();
    syn_entries.sort_by_key(|(_, id)| id.0);
    if syn_entries.is_empty() {
        return;
    }
    let prev_report = ctx.report_unresolved_types;
    ctx.report_unresolved_types = false;
    for _pass in 0..2 {
        for (name, syn_id) in &syn_entries {
            let Some((tp_hirs, tp_map, rhs_te)) = ctx.synonym_ast.get(syn_id).cloned() else {
                continue;
            };
            let new_rhs = resolve_type_expr(ctx, view_idx, &tp_map, &rhs_te);
            if ty_has_error(&new_rhs) {
                continue;
            }
            if let Some(view_mut) = ctx.modules.get_mut(view_idx) {
                view_mut.types.insert(
                    name.clone(),
                    TypeDef::Synonym {
                        id: *syn_id,
                        params: tp_hirs.clone(),
                        rhs: new_rhs.clone(),
                    },
                );
                if tp_hirs.is_empty() {
                    if let Some(entry) = view_mut
                        .opaque_subst
                        .iter_mut()
                        .find(|(oid, _)| oid == syn_id)
                    {
                        entry.1 = new_rhs;
                    }
                } else if let Some(entry) = view_mut
                    .param_opaque_subst
                    .iter_mut()
                    .find(|(oid, _, _)| oid == syn_id)
                {
                    entry.2 = new_rhs;
                }
            }
        }
    }
    ctx.report_unresolved_types = prev_report;
}

fn populate_export_view(
    ctx: &mut ResolverCtx,
    target_mod: usize,
    view_idx: usize,
    requested_sets: &[String],
    import: Option<&ImportDecl>,
) {
    let exports = ctx.modules[target_mod].exports.clone();
    let mod_short = ctx.modules[target_mod]
        .path
        .last()
        .cloned()
        .unwrap_or_default();

    if exports.is_empty() && requested_sets.is_empty() {
        return;
    }

    let expanded = collect_active_export_indices(ctx, &exports, &mod_short, requested_sets, import);

    let mut view_types = HashMap::new();
    let mut view_values = HashMap::new();
    let mut view_revealed_dts = HashSet::new();
    let mut view_revealed_traits = HashSet::new();
    let target_types = &ctx.modules[target_mod].types;
    let target_vals = &ctx.modules[target_mod].values;
    let target_subs = ctx.modules[target_mod].submodules.clone();

    for idx in expanded {
        let exp = &exports[idx];
        for item in &exp.provides {
            apply_export_provides_item(
                item,
                target_types,
                target_vals,
                ctx,
                &mut view_types,
                &mut view_values,
                &mut view_revealed_dts,
            );
        }
        for item in &exp.reveals {
            apply_export_reveals_item(
                item,
                target_types,
                target_vals,
                ctx,
                &mut view_types,
                &mut view_values,
                &mut view_revealed_dts,
                &mut view_revealed_traits,
            );
        }
    }

    finalize_export_view_scope(
        ctx,
        target_mod,
        view_idx,
        view_types,
        view_values,
        target_subs,
        view_revealed_dts,
        view_revealed_traits,
    );
}

#[allow(clippy::too_many_arguments)]
fn finalize_export_view_scope(
    ctx: &mut ResolverCtx,
    target_mod: usize,
    view_idx: usize,
    view_types: HashMap<String, TypeDef>,
    view_values: HashMap<String, ValueDef>,
    target_subs: HashMap<String, usize>,
    view_revealed_dts: HashSet<DefId>,
    view_revealed_traits: HashSet<DefId>,
) {
    let mut view_aliases = HashMap::new();
    for (k, v) in &view_values {
        if let ValueDef::Module(m_idx) = v {
            view_aliases.insert(k.clone(), *m_idx);
        }
    }
    let mut hidden_ids: HashSet<DefId> = view_types
        .values()
        .filter_map(|td| match td {
            TypeDef::Opaque(id) => Some(*id),
            _ => None,
        })
        .collect();
    let mut alias_stack: Vec<usize> = view_aliases.values().copied().collect();
    let mut visited_aliases = HashSet::new();
    while let Some(sub_idx) = alias_stack.pop() {
        if !visited_aliases.insert(sub_idx) {
            continue;
        }
        if let Some(sm) = ctx.modules.get(sub_idx) {
            for td in sm.types.values() {
                if let TypeDef::Opaque(id) = td {
                    hidden_ids.insert(*id);
                }
            }
            alias_stack.extend(sm.alias_imports.values().copied());
        }
    }
    let target_opaque_subst: Vec<(DefId, Ty)> = ctx.modules[target_mod]
        .opaque_subst
        .iter()
        .filter(|(oid, _)| !hidden_ids.contains(oid))
        .cloned()
        .collect();
    let target_param_opaque_subst: Vec<(DefId, Vec<u32>, Ty)> = ctx.modules[target_mod]
        .param_opaque_subst
        .iter()
        .filter(|(oid, _, _)| !hidden_ids.contains(oid))
        .cloned()
        .collect();
    if let Some(view) = ctx.modules.get_mut(view_idx) {
        view.types = view_types;
        view.values = view_values;
        view.submodules = target_subs;
        view.alias_imports = view_aliases;
        view.revealed_datatypes = view_revealed_dts;
        view.revealed_traits = view_revealed_traits;
        view.opaque_subst = target_opaque_subst;
        view.param_opaque_subst = target_param_opaque_subst;
    }
    re_resolve_export_synonyms(ctx, view_idx, &hidden_ids);
}

fn ty_has_error(ty: &Ty) -> bool {
    match ty {
        Ty::Error => true,
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Ghost(t) => ty_has_error(t),
        Ty::Map(k, v) | Ty::IMap(k, v) => ty_has_error(k) || ty_has_error(v),
        Ty::Tuple(ts) => ts.iter().any(ty_has_error),
        Ty::Arrow { params, ret, .. } => params.iter().any(ty_has_error) || ty_has_error(ret),
        Ty::Datatype { args, .. }
        | Ty::Class { args, .. }
        | Ty::Trait { args, .. }
        | Ty::Opaque { args, .. } => args.iter().any(ty_has_error),
        Ty::Subset { base, args, .. } => ty_has_error(base) || args.iter().any(ty_has_error),
        Ty::Newtype { base, .. } => ty_has_error(base),
        Ty::Array { elem, .. } => ty_has_error(elem),
        _ => false,
    }
}

fn collect_ast_type_names<'a>(te: &'a TypeExpr, skip_tps: &HashSet<&str>, out: &mut Vec<&'a str>) {
    match te {
        TypeExpr::Named { path, args, .. } => {
            if path.len() == 1
                && let Some(id) = path.first()
                && !skip_tps.contains(id.name.as_str())
            {
                out.push(id.name.as_str());
            }
            for a in args {
                collect_ast_type_names(a, skip_tps, out);
            }
        }
        TypeExpr::Tuple { elems, .. } => {
            for e in elems {
                collect_ast_type_names(e, skip_tps, out);
            }
        }
        TypeExpr::Arrow { params, ret, .. } => {
            for p in params {
                collect_ast_type_names(p, skip_tps, out);
            }
            collect_ast_type_names(ret, skip_tps, out);
        }
        TypeExpr::Primitive(..) | TypeExpr::Infer(_) => {}
    }
}

fn validate_all_exports(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    let mut errors = Vec::new();
    for (mod_idx, exp) in &pending.exports {
        validate_single_export(ctx, pending, *mod_idx, exp, &mut errors);
    }
    for (sp, msg) in errors {
        ctx.late_error(sp, msg);
    }
}

fn validate_single_export(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    mod_idx: usize,
    exp: &ExportDecl,
    errors: &mut Vec<(Span, String)>,
) {
    let mod_name = ctx.modules[mod_idx]
        .path
        .last()
        .cloned()
        .unwrap_or_default();
    for ext in &exp.extends {
        let exists = ctx.modules[mod_idx].exports.iter().any(|e| {
            e.name
                .as_ref()
                .map_or(ext.name == mod_name, |n| n.name == ext.name)
        });
        if !exists {
            errors.push((
                ext.span,
                format!(
                    "'{}' must be an export set of '{mod_name}' to be extended",
                    ext.name
                ),
            ));
        }
    }
    for item in exp.provides.iter().chain(exp.reveals.iter()) {
        if item.all_members && item.path.is_empty() {
            continue;
        }
        let Some(first) = item.path.first().map(|i| &i.name) else {
            continue;
        };
        let in_mod = ctx.modules[mod_idx].types.contains_key(first)
            || ctx.modules[mod_idx].values.contains_key(first)
            || ctx.modules[mod_idx].submodules.contains_key(first)
            || ctx.lookup_value_in_mod(mod_idx, first).is_some()
            || ctx
                .lookup_type_def(mod_idx, std::slice::from_ref(first))
                .is_some();
        if !in_mod {
            errors.push((
                item.span,
                format!("'{first}' must be a member of '{mod_name}' to be exported"),
            ));
        }
    }

    if !ctx.included_files.contains(&exp.span.file.source()) {
        check_export_self_contained(ctx, pending, mod_idx, exp, &mod_name, errors);
    }
}

fn collect_exported_names(
    mod_exps: &[ExportDecl],
    exp: &ExportDecl,
    mod_name: &str,
) -> Option<HashSet<String>> {
    let mut vis = HashSet::new();
    let mut stack = vec![exp.clone()];
    let mut exported_names: HashSet<String> = HashSet::new();
    while let Some(cur) = stack.pop() {
        let key = cur
            .name
            .as_ref()
            .map_or_else(String::new, |n| n.name.clone());
        if !vis.insert(key) {
            continue;
        }
        for item in cur.provides.iter().chain(cur.reveals.iter()) {
            if item.all_members && item.path.is_empty() {
                return None;
            }
            if let Some(first) = item.path.first() {
                exported_names.insert(first.name.clone());
            }
        }
        for ext in &cur.extends {
            if let Some(found) = mod_exps.iter().find(|e| {
                e.name
                    .as_ref()
                    .map_or(ext.name == mod_name, |n| n.name == ext.name)
            }) {
                stack.push(found.clone());
            }
        }
    }
    Some(exported_names)
}

fn check_export_self_contained(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    mod_idx: usize,
    exp: &ExportDecl,
    mod_name: &str,
    errors: &mut Vec<(Span, String)>,
) {
    let Some(exported_names) = collect_exported_names(&ctx.modules[mod_idx].exports, exp, mod_name)
    else {
        return;
    };
    let mod_types = &ctx.modules[mod_idx].types;
    for pf in &pending.functions {
        if pf.mod_idx != mod_idx || !exported_names.contains(&pf.decl.name.name) {
            continue;
        }
        let skip: HashSet<&str> = pf
            .decl
            .type_params
            .iter()
            .map(|tp| tp.name.name.as_str())
            .collect();
        let mut refs = Vec::new();
        for p in &pf.decl.params {
            if let Some(t) = &p.ty {
                collect_ast_type_names(t, &skip, &mut refs);
            }
        }
        if let Some(rt) = &pf.decl.return_type {
            collect_ast_type_names(rt, &skip, &mut refs);
        }
        for tname in refs {
            if mod_types.contains_key(tname) && !exported_names.contains(tname) {
                errors.push((
                    pf.decl.span,
                    format!(
                        "type '{tname}' must be exported because it is mentioned in exported function '{}'",
                        pf.decl.name.name
                    ),
                ));
            }
        }
    }
    check_exported_methods_and_consts(pending, mod_idx, mod_types, &exported_names, errors);
}

fn check_exported_methods_and_consts(
    pending: &PendingUnits,
    mod_idx: usize,
    mod_types: &HashMap<String, TypeDef>,
    exported_names: &HashSet<String>,
    errors: &mut Vec<(Span, String)>,
) {
    for pm in &pending.methods {
        if pm.mod_idx != mod_idx {
            continue;
        }
        let Some(mname) = pm.decl.name.as_ref().map(|n| n.name.as_str()) else {
            continue;
        };
        if !exported_names.contains(mname) {
            continue;
        }
        let skip: HashSet<&str> = pm
            .decl
            .type_params
            .iter()
            .map(|tp| tp.name.name.as_str())
            .collect();
        let mut refs = Vec::new();
        for p in pm.decl.params.iter().chain(pm.decl.returns.iter()) {
            if let Some(t) = &p.ty {
                collect_ast_type_names(t, &skip, &mut refs);
            }
        }
        for tname in refs {
            if mod_types.contains_key(tname) && !exported_names.contains(tname) {
                errors.push((
                    pm.decl.span,
                    format!(
                        "type '{tname}' must be exported because it is mentioned in exported method '{mname}'"
                    ),
                ));
            }
        }
    }
    for pc in &pending.consts {
        if pc.mod_idx != mod_idx || !exported_names.contains(&pc.decl.name.name) {
            continue;
        }
        if let Some(te) = &pc.decl.ty {
            let mut refs = Vec::new();
            collect_ast_type_names(te, &HashSet::new(), &mut refs);
            for tname in refs {
                if mod_types.contains_key(tname) && !exported_names.contains(tname) {
                    errors.push((
                        pc.decl.span,
                        format!(
                            "type '{tname}' must be exported because it is mentioned in exported const '{}'",
                            pc.decl.name.name
                        ),
                    ));
                }
            }
        }
    }
}

fn sync_revealed_synonym_substs(ctx: &mut ResolverCtx) {
    let synonyms: Vec<Vec<(DefId, Vec<u32>, Ty)>> =
        ctx.modules.iter().map(resolved_synonyms).collect();
    for (m, module) in ctx.modules.iter_mut().enumerate() {
        if module.is_export_view {
            continue;
        }
        let mut alias_sources: Vec<usize> = module.alias_imports.values().copied().collect();
        alias_sources.sort_unstable();
        let mut substs = Vec::new();
        let mut param_substs = Vec::new();
        for src in std::iter::once(m)
            .chain(module.opened_imports.iter().copied())
            .chain(alias_sources)
        {
            for (id, params, rhs) in synonyms.get(src).into_iter().flatten() {
                if params.is_empty() {
                    substs.push((*id, rhs));
                } else {
                    param_substs.push((*id, (params, rhs)));
                }
            }
        }
        update_by_id(
            &mut module.opaque_subst,
            substs,
            |(id, _)| *id,
            |id, rhs| (id, rhs.clone()),
        );
        update_by_id(
            &mut module.param_opaque_subst,
            param_substs,
            |(id, _, _)| *id,
            |id, (params, rhs)| (id, params.clone(), rhs.clone()),
        );
    }
}

/// The type synonyms of a module by name, with the ids of their type parameters.
fn resolved_synonyms(module: &ModuleScope) -> Vec<(DefId, Vec<u32>, Ty)> {
    let mut entries: Vec<(&String, &TypeDef)> = module.types.iter().collect();
    entries.sort_by_key(|(name, _)| *name);
    entries
        .into_iter()
        .filter_map(|(_, td)| match td {
            TypeDef::Synonym { id, params, rhs } if !matches!(rhs, Ty::Error) => {
                Some((*id, params.iter().map(|tp| tp.id).collect(), rhs.clone()))
            }
            _ => None,
        })
        .collect()
}

/// Replace the entries of `list` that have the id of an update, and append the other updates.
fn update_by_id<T, U>(
    list: &mut Vec<T>,
    updates: Vec<(DefId, U)>,
    id_of: impl Fn(&T) -> DefId,
    make: impl Fn(DefId, U) -> T,
) {
    let mut positions: HashMap<DefId, usize> = HashMap::new();
    for (i, entry) in list.iter().enumerate() {
        positions.entry(id_of(entry)).or_insert(i);
    }
    for (id, update) in updates {
        let entry = make(id, update);
        match positions.entry(id) {
            Entry::Occupied(at) => list[*at.get()] = entry,
            Entry::Vacant(at) => {
                at.insert(list.len());
                list.push(entry);
            }
        }
    }
}

type SynonymTypeParamMap = HashMap<DefId, (Vec<TypeParamHir>, HashMap<String, u32>)>;

pub fn resolve_type_synonyms_and_subsets(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    let syn_params = init_synonym_type_params(ctx, pending);
    // Iterate to fixed point in case type synonyms/newtypes/subsets reference later declarations.
    for pass in 0..4 {
        if pass == 3 {
            ctx.report_unresolved_types = true;
        }
        resolve_type_synonyms_pass(ctx, pending, &syn_params);
        sync_revealed_synonym_substs(ctx);
        refresh_cached_export_views(ctx);
    }

    resolve_datatype_ctors_and_extends(ctx, pending);

    let synonyms = pending.types.iter().map(|t| (t.id, &t.decl));
    let subsets = pending.subsets.iter().map(|t| (t.id, &t.decl));
    for (id, decl) in synonyms.chain(subsets) {
        let has = |c| decl.characteristics.contains(&c);
        if !decl.characteristics.is_empty() {
            ctx.program.type_characteristics.insert(
                id,
                crate::model::hir::TypeCharacteristics {
                    is_no_ref: has(TypeCharacteristic::NoReference),
                    is_auto_init: has(TypeCharacteristic::AutoInit),
                    is_nonempty: has(TypeCharacteristic::NonEmpty),
                },
            );
        }
    }
}

fn init_synonym_type_params(ctx: &mut ResolverCtx, pending: &PendingUnits) -> SynonymTypeParamMap {
    let mut syn_params = HashMap::new();
    for pt in &pending.types {
        if let Some(TypeSynonymRhs::Synonym(rhs_te)) = &pt.decl.rhs {
            let (tp_hirs, tp_map) = build_type_params(ctx, &pt.decl.type_params);
            ctx.synonym_tps.insert(pt.id, tp_hirs.clone());
            ctx.synonym_ast
                .insert(pt.id, (tp_hirs.clone(), tp_map.clone(), rhs_te.clone()));
            syn_params.insert(pt.id, (tp_hirs, tp_map));
        }
    }
    syn_params
}

fn resolve_type_synonyms_pass(
    ctx: &mut ResolverCtx,
    pending: &PendingUnits,
    syn_params: &SynonymTypeParamMap,
) {
    for pt in &pending.types {
        if let Some(TypeSynonymRhs::Synonym(rhs_te)) = &pt.decl.rhs
            && let Some((tp_hirs, tp_map)) = syn_params.get(&pt.id)
        {
            let params = &pt.decl.type_params;
            ctx.typed_name = pt.decl.name.span;
            let rhs = resolve_definition_type(ctx, pt.mod_idx, tp_map, params, rhs_te);
            ctx.modules[pt.mod_idx].types.insert(
                pt.decl.name.name.clone(),
                TypeDef::Synonym {
                    id: pt.id,
                    params: tp_hirs.clone(),
                    rhs,
                },
            );
        }
    }
    for pn in &pending.newtypes {
        ctx.typed_name = pn.decl.name.span;
        let base = if let Some(b) = &pn.decl.base {
            resolve_type_expr(ctx, pn.mod_idx, &pn.type_param_map, b)
        } else if let Some(nh) = ctx.newtype(pn.id) {
            nh.base.clone()
        } else {
            ctx.unifier.fresh_proxy()
        };
        let base = match base {
            Ty::Newtype { base: inner, .. } => *inner,
            other => other,
        };
        ctx.modules[pn.mod_idx].types.insert(
            pn.decl.name.name.clone(),
            TypeDef::Newtype {
                id: pn.id,
                name: pn.decl.name.name.clone(),
                base: base.clone(),
            },
        );
        if let Some(nh) = ctx.program.newtypes.iter_mut().find(|n| n.id == pn.id) {
            nh.base = base;
        }
    }
    for ps in &pending.subsets {
        if let Some(TypeSynonymRhs::Subset {
            base: Some(base), ..
        }) = &ps.decl.rhs
        {
            ctx.typed_name = ps.decl.name.span;
            let base_ty = resolve_definition_type(
                ctx,
                ps.mod_idx,
                &ps.type_param_map,
                &ps.decl.type_params,
                base,
            );
            if let Some(sub) = ctx.program.subsets.iter_mut().find(|s| s.id == ps.id) {
                sub.base = base_ty.clone();
                sub.binder.ty = base_ty;
            }
        }
    }
    record_replaced_types(ctx, pending);
    record_synonyms(ctx);
}

/// Keep `ty` for `id` only while every recorded type for that `id` agrees.
fn record_unique(map: &mut HashMap<DefId, Option<Ty>>, id: DefId, ty: &Ty) {
    let slot = map.entry(id).or_insert_with(|| Some(ty.clone()));
    if slot.as_ref() != Some(ty) {
        *slot = None;
    }
}

/// The unapplied type named by a datatype, subset type or newtype definition.
fn concrete_named_ty(ctx: &ResolverCtx, td: &TypeDef) -> Option<Ty> {
    match td {
        TypeDef::Datatype(did) => ctx.datatype(*did).map(|d| Ty::Datatype {
            id: d.id,
            name: d.name.clone(),
            args: Vec::new(),
        }),
        TypeDef::Subset(sid) => ctx.subset(*sid).map(|s| Ty::Subset {
            id: s.id,
            name: s.name.clone(),
            base: Box::new(s.base.clone()),
            args: Vec::new(),
        }),
        TypeDef::Newtype { id, name, base } => Some(Ty::Newtype {
            id: *id,
            name: name.clone(),
            base: Box::new(base.clone()),
        }),
        _ => None,
    }
}

/// Finds the types that a replacement gives to the abstract types of a replaceable module. Only
/// compiled code uses them.
fn record_replaced_types(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for po in &pending.opaques {
        let concrete = (pending.replacements.get(&po.mod_idx))
            .and_then(|&module| ctx.modules[module].types.get(&po.decl.name.name))
            .and_then(|definition| match definition {
                TypeDef::Synonym { rhs, .. } => {
                    Some(rhs.clone()).filter(|rhs| !matches!(rhs, Ty::Proxy(_) | Ty::Error))
                }
                other => concrete_named_ty(ctx, other),
            });
        if let Some(concrete) = concrete {
            ctx.program.refined_opaque_tys.insert(po.id, concrete);
        }
    }
}

fn record_synonyms(ctx: &mut ResolverCtx) {
    let mut syn_map: HashMap<DefId, Option<Ty>> = HashMap::new();
    for m in &ctx.modules {
        for td in m.types.values() {
            if let TypeDef::Synonym { id, rhs, .. } = td
                && !matches!(rhs, Ty::Proxy(_) | Ty::Error)
                && !matches!(rhs, Ty::Opaque { id: oid, .. } if oid == id)
            {
                record_unique(&mut syn_map, *id, rhs);
            }
        }
    }
    for (id, rhs) in syn_map {
        if let Some(ty) = rhs {
            ctx.program.synonym_tys.insert(id, ty);
        }
    }
}

fn resolve_datatype_ctors_and_extends(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for pd in &pending.datatypes {
        let pd_subst = ctx.modules[pd.mod_idx].opaque_subst.clone();
        let mut resolved_ctors = Vec::with_capacity(pd.decl.ctors.len());
        for c in &pd.decl.ctors {
            let mut fields = Vec::with_capacity(c.params.len());
            for (p_idx, p) in c.params.iter().enumerate() {
                ctx.typed_name = p.name.as_ref().map_or(p.span, |name| name.span);
                let ty =
                    p.ty.as_ref()
                        .map_or(Ty::Error, |t| {
                            let params = &pd.decl.type_params;
                            resolve_definition_type(ctx, pd.mod_idx, &pd.type_param_map, params, t)
                        })
                        .substitute_opaques(&pd_subst);
                let name = p.name.as_ref().map_or_else(
                    || format!("__anon_{}_{p_idx}", c.name.name),
                    |id_n| id_n.name.clone(),
                );
                fields.push(DatatypeFieldHir {
                    id: ctx.alloc_local(),
                    name,
                    ty,
                    is_ghost: c.is_ghost || p.is_ghost,
                    is_declared_ghost: p.is_ghost,
                    default: None,
                    span: p.span,
                });
            }
            resolved_ctors.push(DatatypeCtorHir {
                is_ghost: c.is_ghost,
                name: c.name.name.clone(),
                params: fields,
                span: c.span,
            });
        }
        let exts: Vec<Ty> = pd
            .decl
            .extends
            .iter()
            .map(|e| resolve_type_expr(ctx, pd.mod_idx, &pd.type_param_map, e))
            .collect();
        if let Some(dt) = ctx.program.datatypes.iter_mut().find(|d| d.id == pd.id) {
            dt.ctors = resolved_ctors;
            dt.extends = exts;
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn register_newtype(
    ctx: &mut ResolverCtx,
    nt: &NewtypeDecl,
    mod_idx: usize,
    file_id: FileId,
    is_included: bool,
    opts: &DafnyOptions,
    pending: &mut PendingUnits,
) {
    let id = ctx.alloc_def();
    let mod_path = ctx.modules[mod_idx].path.clone();
    let boogie_name = make_type_boogie_name(&mod_path, &nt.name.name);
    let init_base = ctx.unifier.fresh_proxy();
    ctx.modules[mod_idx].types.insert(
        nt.name.name.clone(),
        TypeDef::Newtype {
            id,
            name: nt.name.name.clone(),
            base: init_base.clone(),
        },
    );
    let binder = nt.constraint_binder.as_ref().map(|b| VarDeclHir {
        id: ctx.alloc_local(),
        name: b.name.clone(),
        ty: init_base.clone(),
        is_ghost: false,
        is_assumption: false,
        is_new: false,
        is_older: false,
        default: None,
        span: b.span,
    });
    let (tp_hirs, tp_map) = build_type_params(ctx, &nt.type_params);
    ctx.push_newtype(NewtypeHir {
        id,
        module_path: mod_path,
        name: nt.name.name.clone(),
        boogie_name,
        type_params: tp_hirs,
        extends: Vec::new(),
        base: init_base,
        binder,
        constraint: None,
        witness: crate::model::hir::TypedWitness::Default,
        file_id,
        consts: Vec::new(),
        functions: Vec::new(),
        methods: Vec::new(),
        span: nt.span,
    });
    ctx.datatype_owner_mod.insert(id, mod_idx);
    ctx.modules[mod_idx].declared_datatypes.insert(id);
    ctx.modules[mod_idx].revealed_datatypes.insert(id);
    pending.newtypes.push(PendingNewtype {
        id,
        mod_idx,
        type_param_map: tp_map,
        decl: nt.clone(),
    });
    register_top_decls(
        ctx,
        &nt.members,
        mod_idx,
        Some(id),
        file_id,
        is_included,
        opts,
        pending,
    );
}

#[allow(clippy::too_many_arguments)]
fn register_const(
    ctx: &mut ResolverCtx,
    c: &ConstDecl,
    mod_idx: usize,
    enclosing_type: Option<DefId>,
    file_id: FileId,
    is_included: bool,
    pending: &mut PendingUnits,
) {
    let id = ctx.alloc_def();
    let mod_path = ctx.modules[mod_idx].path.clone();
    let owner_name = enclosing_type.and_then(|eid| enclosing_type_name(ctx, eid));
    let boogie_name = make_boogie_name(&mod_path, owner_name.as_deref(), &c.name.name);
    let ty = match &c.ty {
        Some(te) => resolve_type_expr(ctx, mod_idx, &HashMap::new(), te),
        None => ctx.unifier.fresh_proxy(),
    };
    if let Some(owner) = enclosing_type {
        if let Some((consts, _, _)) = owner_members_mut(ctx, owner) {
            consts.push(id);
        }
    } else {
        ctx.modules[mod_idx].insert_value(c.name.name.clone(), ValueDef::Const(id));
    }
    record_verification_scope(ctx, &c.attrs, id, file_id, c.span);
    ctx.push_const(ConstHir {
        id,
        module_path: mod_path,
        name: c.name.name.clone(),
        boogie_name,
        enclosing_type,
        is_static: c.is_static || enclosing_type.is_none(),
        ty,
        is_ghost: c.is_ghost,
        is_opaque: c.is_opaque || has_attr(&c.attrs, "opaque"),
        is_axiom: has_attr(&c.attrs, "axiom"),
        init: None,
        file_id,
        is_included,
        span: c.span,
    });
    pending.consts.push(PendingConst {
        id,
        mod_idx,
        enclosing_type,
        decl: c.clone(),
    });
}

fn enclosing_type_name(ctx: &ResolverCtx, type_id: DefId) -> Option<String> {
    ctx.datatype(type_id)
        .map(|d| d.name.clone())
        .or_else(|| ctx.class_decl(type_id).map(|c| c.name.clone()))
        .or_else(|| ctx.trait_decl(type_id).map(|t| t.name.clone()))
        .or_else(|| ctx.newtype(type_id).map(|n| n.name.clone()))
        .or_else(|| ctx.opaque(type_id).map(|o| o.name.clone()))
}

fn validate_function_params(ctx: &mut ResolverCtx, f: &FunctionDecl) {
    check_incompatible_attrs(ctx, &f.attrs);
    let mut seen_params = HashSet::new();
    for p in &f.params {
        if let Some(n) = &p.name
            && !seen_params.insert(n.name.clone())
        {
            ctx.error(p.span, format!("Duplicate parameter name: {}", n.name));
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn register_function(
    ctx: &mut ResolverCtx,
    f: &FunctionDecl,
    mod_idx: usize,
    enclosing_datatype: Option<DefId>,
    file_id: FileId,
    is_included: bool,
    opts: &DafnyOptions,
    pending: &mut PendingUnits,
) {
    validate_function_params(ctx, f);

    let id = ctx.alloc_def();
    let mod_path = ctx.modules[mod_idx].path.clone();
    let owner_name = enclosing_datatype.and_then(|dt_id| enclosing_type_name(ctx, dt_id));
    let boogie_name = make_boogie_name(&mod_path, owner_name.as_deref(), &f.name.name);
    let full_name = owner_name.as_ref().map_or_else(
        || {
            if mod_path.is_empty() {
                f.name.name.clone()
            } else {
                format!("{}.{}", mod_path.join("."), f.name.name)
            }
        },
        |o| format!("{o}.{}", f.name.name),
    );
    let (tp_hirs, tp_map) = build_type_params(ctx, &f.type_params);
    if let Some(dt_id) = enclosing_datatype {
        if let Some((_, functions, _)) = owner_members_mut(ctx, dt_id) {
            functions.push(id);
        }
    } else {
        ctx.modules[mod_idx].insert_value(f.name.name.clone(), ValueDef::Function(id));
    }

    let fuel = extract_fuel_attr(&f.attrs);
    let is_ghost = f.is_ghost
        || matches!(
            f.kind,
            FunctionKind::LeastPredicate
                | FunctionKind::GreatestPredicate
                | FunctionKind::TwostateFunction
                | FunctionKind::TwostatePredicate
        )
        || (opts.function_syntax == bayleaf_core::FunctionSyntax::V3
            && matches!(f.kind, FunctionKind::Function | FunctionKind::Predicate));
    let is_opaque_by_default = opts.default_function_opacity.as_deref() == Some("Opaque")
        && !matches!(
            f.kind,
            FunctionKind::LeastPredicate | FunctionKind::GreatestPredicate
        )
        && !has_attr(&f.attrs, "transparent");
    let is_opaque = f.is_opaque || has_attr(&f.attrs, "opaque") || is_opaque_by_default;
    let is_abstemious = has_attr(&f.attrs, "abstemious");
    let is_axiom = has_attr(&f.attrs, "axiom");
    let is_concurrent = has_attr(&f.attrs, "concurrent");
    let verify_disabled = attr_bool(&f.attrs, "verify") == Some(false);
    let resource_limit = extract_resource_limit(&f.attrs, opts);
    let isolate_assertions = isolates_assertions(&f.attrs);
    let time_limit = extract_time_limit(&f.attrs, opts);
    let auto_reveal_depth = extract_auto_reveal_depth(&f.attrs);

    record_verification_scope(ctx, &f.attrs, id, file_id, f.span);
    ctx.push_function(FunctionHir {
        id,
        module_path: mod_path,
        name: f.name.name.clone(),
        full_name,
        boogie_name,
        enclosing_datatype,
        is_static: f.is_static || enclosing_datatype.is_none(),
        kind: f.kind,
        is_ghost,
        is_opaque,
        is_abstemious,
        is_axiom,
        is_concurrent,
        verify_disabled,
        is_recursive: false,
        scc_id: None,
        fuel,
        resource_limit,
        isolate_assertions,
        time_limit,
        auto_reveal_depth,
        type_params: tp_hirs,
        k_param: None,
        this_param: None,
        params: Vec::new(),
        return_var: None,
        return_ty: Ty::Bool,
        requires: Vec::new(),
        ensures: Vec::new(),
        reads: Vec::new(),
        reads_star: false,
        reads_star_star: false,
        decreases: Vec::new(),
        has_explicit_decreases: false,
        body: None,
        by_method: None,
        by_method_scc_id: None,
        by_span: None,
        file_id,
        is_included,
        span: f.span,
    });
    pending.functions.push(PendingFunction {
        id,
        mod_idx,
        enclosing_datatype,
        type_param_map: tp_map,
        decl: f.clone(),
    });
}

fn validate_method_decl_header(
    ctx: &mut ResolverCtx,
    m: &MethodDecl,
    is_lemma: bool,
    is_included: bool,
    opts: &DafnyOptions,
) {
    check_incompatible_attrs(ctx, &m.attrs);
    if (is_lemma || m.is_ghost) && has_attr(&m.attrs, "print") {
        ctx.error(m.span, ":print attribute is not allowed on ghost methods");
    }
    for sp in &m.specs {
        if let bayleaf_syntax::SpecClause::Reads { frames, .. } = sp {
            for frame in frames {
                let span = bayleaf_syntax::frame_span(frame);
                if is_lemma {
                    ctx.error(span, "lemmas are not allowed to have reads clauses");
                } else if !opts.reads_clauses_on_methods && !is_included {
                    ctx.error(
                        span,
                        "reads clauses on methods are forbidden without the command-line flag `--reads-clauses-on-methods`",
                    );
                }
            }
        }
    }
    let mut seen_params = HashSet::new();
    for p in m.params.iter().chain(m.returns.iter()) {
        if p.is_older {
            ctx.late_error(
                p.span,
                "only predicates and two-state predicates are allowed 'older' parameters",
            );
        }
        if let Some(n) = &p.name
            && !seen_params.insert(n.name.clone())
        {
            ctx.error(p.span, format!("Duplicate parameter name: {}", n.name));
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn register_method(
    ctx: &mut ResolverCtx,
    m: &MethodDecl,
    mod_idx: usize,
    enclosing_datatype: Option<DefId>,
    file_id: FileId,
    is_included: bool,
    opts: &DafnyOptions,
    pending: &mut PendingUnits,
) {
    let is_lemma = matches!(
        m.kind,
        MethodKind::Lemma
            | MethodKind::LeastLemma
            | MethodKind::GreatestLemma
            | MethodKind::TwostateLemma
    );
    validate_method_decl_header(ctx, m, is_lemma, is_included, opts);

    let id = ctx.alloc_def();
    let mod_path = ctx.modules[mod_idx].path.clone();
    let mname = m
        .name
        .as_ref()
        .map_or_else(|| "constructor".to_owned(), |n| n.name.clone());
    let owner_name = enclosing_datatype.and_then(|dt_id| enclosing_type_name(ctx, dt_id));
    let boogie_name = make_boogie_name(&mod_path, owner_name.as_deref(), &mname);
    let full_name = owner_name.as_ref().map_or_else(
        || {
            if mod_path.is_empty() {
                mname.clone()
            } else {
                format!("{}.{mname}", mod_path.join("."))
            }
        },
        |o| format!("{o}.{mname}"),
    );
    let (tp_hirs, tp_map) = build_type_params(ctx, &m.type_params);
    if let Some(dt_id) = enclosing_datatype {
        if let Some((_, _, methods)) = owner_members_mut(ctx, dt_id) {
            methods.push(id);
        }
    } else {
        ctx.modules[mod_idx].insert_value(mname.clone(), ValueDef::Method(id));
    }

    let is_opaque = m.is_opaque || has_attr(&m.attrs, "opaque");
    let is_axiom = has_attr(&m.attrs, "axiom");
    let is_concurrent = has_attr(&m.attrs, "concurrent");
    let verify_disabled = attr_bool(&m.attrs, "verify") == Some(false);
    let induction_disabled = attr_bool(&m.attrs, "induction") == Some(false);
    let is_ghost = is_lemma || m.is_ghost;
    let is_test = has_attr(&m.attrs, "test");
    let resource_limit = extract_resource_limit(&m.attrs, opts);
    let isolate_assertions = isolates_assertions(&m.attrs);
    let time_limit = extract_time_limit(&m.attrs, opts);
    let auto_reveal_depth = extract_auto_reveal_depth(&m.attrs);

    record_verification_scope(ctx, &m.attrs, id, file_id, m.span);
    ctx.push_method(MethodHir {
        id,
        module_path: mod_path,
        name: mname,
        full_name,
        boogie_name,
        enclosing_datatype,
        is_static: m.is_static || enclosing_datatype.is_none(),
        kind: m.kind,
        is_ghost,
        is_test,
        is_opaque,
        is_axiom,
        is_concurrent,
        verify_disabled,
        is_recursive: false,
        scc_id: None,
        induction_disabled,
        induction_vars: Vec::new(),
        resource_limit,
        isolate_assertions,
        time_limit,
        auto_reveal_depth,
        type_params: tp_hirs,
        k_param: None,
        k_is_nat: false,
        this_param: None,
        params: Vec::new(),
        returns: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        reads: Vec::new(),
        has_explicit_reads: false,
        reads_star: false,
        reads_star_star: false,
        modifies: Vec::new(),
        decreases: Vec::new(),
        has_explicit_decreases: false,
        body: None,
        file_id,
        body_start: m
            .body
            .as_ref()
            .map(|b| Span::new(b.span.file, b.span.start, b.span.start + 1)),
        is_included,
        span: m.span,
    });
    pending.methods.push(PendingMethod {
        id,
        mod_idx,
        enclosing_datatype,
        type_param_map: tp_map,
        decl: m.clone(),
    });
}

fn build_this_param(ctx: &mut ResolverCtx, type_id: DefId, span: Span) -> Option<VarDeclHir> {
    let ty = if let Some(dt) = ctx.datatype(type_id) {
        let args = type_param_args(&dt.type_params);
        Ty::Datatype {
            id: type_id,
            name: dt.name.clone(),
            args,
        }
    } else if let Some(cl) = ctx.class_decl(type_id) {
        let args = type_param_args(&cl.type_params);
        Ty::Class {
            id: type_id,
            name: cl.name.clone(),
            args,
            nullable: false,
        }
    } else if let Some(tr) = ctx.trait_decl(type_id) {
        let args = type_param_args(&tr.type_params);
        Ty::Trait {
            id: type_id,
            name: tr.name.clone(),
            args,
            nullable: false,
        }
    } else if let Some(nt) = ctx.newtype(type_id) {
        Ty::Newtype {
            id: type_id,
            name: nt.name.clone(),
            base: Box::new(nt.base.clone()),
        }
    } else {
        let op = ctx.opaque(type_id)?;
        let args = type_param_args(&op.type_params);
        Ty::Opaque {
            id: type_id,
            name: op.name.clone(),
            args,
        }
    };
    Some(VarDeclHir {
        id: ctx.alloc_local(),
        name: "this".to_owned(),
        ty,
        is_ghost: false,
        is_assumption: false,
        is_new: false,
        is_older: false,
        default: None,
        span,
    })
}

/// The declaration with this ID, if the declarations are in the order of their IDs.
pub fn find_sorted<T>(items: &[T], id: DefId, id_of: impl Fn(&T) -> DefId) -> Option<&T> {
    let position = items.binary_search_by_key(&id, id_of).ok()?;
    items.get(position)
}

fn type_param_map_for_owner(pending: &PendingUnits, owner: DefId) -> HashMap<String, u32> {
    let sorted = find_sorted(&pending.datatypes, owner, |d| d.id)
        .map(|d| &d.type_param_map)
        .or_else(|| find_sorted(&pending.classes, owner, |d| d.id).map(|d| &d.type_param_map))
        .or_else(|| find_sorted(&pending.traits, owner, |d| d.id).map(|d| &d.type_param_map))
        .or_else(|| find_sorted(&pending.newtypes, owner, |d| d.id).map(|d| &d.type_param_map))
        .or_else(|| find_sorted(&pending.opaques, owner, |d| d.id).map(|d| &d.type_param_map));
    if let Some(map) = sorted {
        return map.clone();
    }
    if let Some(d) = pending.datatypes.iter().find(|d| d.id == owner) {
        return d.type_param_map.clone();
    }
    if let Some(c) = pending.classes.iter().find(|c| c.id == owner) {
        return c.type_param_map.clone();
    }
    if let Some(t) = pending.traits.iter().find(|t| t.id == owner) {
        return t.type_param_map.clone();
    }
    if let Some(n) = pending.newtypes.iter().find(|n| n.id == owner) {
        return n.type_param_map.clone();
    }
    if let Some(o) = pending.opaques.iter().find(|o| o.id == owner) {
        return o.type_param_map.clone();
    }
    HashMap::new()
}

pub fn populate_signatures(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    populate_class_and_trait_signatures(ctx, pending);
    for pd in &pending.datatypes {
        register_type_param_bounds(ctx, pd.mod_idx, &pd.type_param_map, &pd.decl.type_params);
    }
    populate_newtype_and_opaque_signatures(ctx, pending);
    populate_iterator_signatures(ctx, pending);
    populate_subset_and_const_signatures(ctx, pending);
    populate_function_signatures(ctx, pending);
    populate_method_signatures(ctx, pending);
    for pf in &pending.functions {
        let combined_tp = combined_type_params(pending, pf.enclosing_datatype, &pf.type_param_map);
        register_type_param_bounds(ctx, pf.mod_idx, &combined_tp, &pf.decl.type_params);
    }
    for pt in &pending.traits {
        register_type_param_bounds(ctx, pt.mod_idx, &pt.type_param_map, &pt.decl.type_params);
    }
    for po in &pending.opaques {
        register_type_param_bounds(ctx, po.mod_idx, &po.type_param_map, &po.decl.type_params);
    }
    for ps in &pending.subsets {
        register_type_param_bounds(ctx, ps.mod_idx, &ps.type_param_map, &ps.decl.type_params);
    }
    for pn in &pending.newtypes {
        register_type_param_bounds(ctx, pn.mod_idx, &pn.type_param_map, &pn.decl.type_params);
    }
    for pt in &pending.types {
        let types = &ctx.modules[pt.mod_idx].types;
        if let Some(TypeDef::Synonym { params, .. }) = types.get(&pt.decl.name.name) {
            let ids = params.iter().map(|p| (p.name.clone(), p.id)).collect();
            register_type_param_bounds(ctx, pt.mod_idx, &ids, &pt.decl.type_params);
        }
    }
}

fn resolve_type_fields(
    ctx: &mut ResolverCtx,
    mod_idx: usize,
    tp_map: &HashMap<String, u32>,
    decl_fields: &[(FieldDecl, FileId, bool)],
    attrs: &[Attribute],
    span: Span,
) -> Vec<FieldHir> {
    let mut fields = Vec::new();
    for (fld, _, _) in decl_fields {
        for (name, ty_opt) in &fld.names {
            ctx.typed_name = name.span;
            let ty = match ty_opt {
                Some(t) => resolve_type_expr(ctx, mod_idx, tp_map, t),
                None => ctx.unifier.fresh_proxy(),
            };
            fields.push(FieldHir {
                name: name.name.clone(),
                ty,
                is_ghost: fld.is_ghost,
                span: name.span,
            });
        }
    }
    if has_attr(attrs, "autocontracts") && !fields.iter().any(|f| f.name == "Repr") {
        fields.push(FieldHir {
            name: "Repr".to_owned(),
            ty: Ty::Set(Box::new(Ty::Object { nullable: true })),
            is_ghost: true,
            span,
        });
    }
    fields
}

fn populate_class_and_trait_signatures(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for pc in &pending.classes {
        let exts: Vec<Ty> = pc
            .decl
            .extends
            .iter()
            .map(|e| resolve_type_expr(ctx, pc.mod_idx, &pc.type_param_map, e))
            .collect();
        let fields = resolve_type_fields(
            ctx,
            pc.mod_idx,
            &pc.type_param_map,
            &pc.fields,
            &pc.decl.attrs,
            pc.decl.span,
        );
        if let Some(ch) = ctx.program.classes.iter_mut().find(|c| c.id == pc.id) {
            ch.extends = exts;
            ch.fields = fields;
        }
        register_type_param_bounds(ctx, pc.mod_idx, &pc.type_param_map, &pc.decl.type_params);
    }
    for pt in &pending.traits {
        let exts: Vec<Ty> = pt
            .decl
            .extends
            .iter()
            .map(|e| resolve_type_expr(ctx, pt.mod_idx, &pt.type_param_map, e))
            .collect();
        let fields = resolve_type_fields(
            ctx,
            pt.mod_idx,
            &pt.type_param_map,
            &pt.fields,
            &pt.decl.attrs,
            pt.decl.span,
        );
        if let Some(th) = ctx.program.traits.iter_mut().find(|t| t.id == pt.id) {
            th.extends = exts;
            th.fields = fields;
        }
    }
}

fn populate_newtype_and_opaque_signatures(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for pn in &pending.newtypes {
        let exts: Vec<Ty> = pn
            .decl
            .extends
            .iter()
            .map(|e| resolve_type_expr(ctx, pn.mod_idx, &pn.type_param_map, e))
            .collect();
        let base_ty = match &pn.decl.base {
            Some(b) => {
                ctx.typed_name = pn.decl.name.span;
                resolve_type_expr(ctx, pn.mod_idx, &pn.type_param_map, b)
            }
            None => {
                if let Some(nh) = ctx.newtype(pn.id) {
                    nh.base.clone()
                } else {
                    ctx.unifier.fresh_proxy()
                }
            }
        };
        if let Some(nh) = ctx.program.newtypes.iter_mut().find(|n| n.id == pn.id) {
            nh.extends = exts;
            nh.base = base_ty.clone();
            if let Some(ref mut b) = nh.binder {
                b.ty = base_ty;
            }
        }
    }
    for po in &pending.opaques {
        let exts: Vec<Ty> = po
            .decl
            .extends
            .iter()
            .map(|e| resolve_type_expr(ctx, po.mod_idx, &po.type_param_map, e))
            .collect();
        if let Some(oh) = ctx.program.opaques.iter_mut().find(|o| o.id == po.id) {
            oh.extends = exts;
        }
    }
    let references =
        crate::model::datatypes::reference_traits(&ctx.program.traits, ctx.general_traits);
    let traits = ctx.program.traits.iter().map(|t| t.id);
    let value_traits: HashSet<DefId> = traits.filter(|id| !references.contains(id)).collect();
    ctx.unifier.value_traits.clone_from(&value_traits);
    ctx.program.value_traits = value_traits;
}

fn populate_iterator_signatures(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for it in &pending.iterators {
        let mut fields = Vec::new();
        let mut immutable_fields = Vec::new();
        let mut ctor_params = Vec::new();
        for p in &it.decl.params {
            if let Some(n) = &p.name {
                let ty = match &p.ty {
                    Some(t) => resolve_iterator_type(ctx, it, n.span, t),
                    None => ctx.unifier.fresh_proxy(),
                };
                immutable_fields.push(n.name.clone());
                fields.push(FieldHir {
                    name: n.name.clone(),
                    ty: ty.clone(),
                    is_ghost: p.is_ghost,
                    span: n.span,
                });
                ctor_params.push(VarDeclHir {
                    id: ctx.alloc_local(),
                    name: n.name.clone(),
                    ty,
                    is_ghost: p.is_ghost,
                    is_assumption: false,
                    is_new: p.is_new,
                    is_older: false,
                    default: None,
                    span: n.span,
                });
            }
        }
        for y in &it.decl.yields {
            if let Some(n) = &y.name {
                let ty = match &y.ty {
                    Some(t) => resolve_iterator_type(ctx, it, n.span, t),
                    None => ctx.unifier.fresh_proxy(),
                };
                fields.push(FieldHir {
                    name: n.name.clone(),
                    ty: ty.clone(),
                    is_ghost: y.is_ghost,
                    span: n.span,
                });
                let hist_name = format!("{}s", n.name);
                if !fields.iter().any(|f| f.name == hist_name) {
                    fields.push(FieldHir {
                        name: hist_name,
                        ty: Ty::Seq(Box::new(ty)),
                        is_ghost: true,
                        span: n.span,
                    });
                }
            }
        }
        for sys in ["_reads", "_modifies", "_new"] {
            fields.push(FieldHir {
                name: sys.to_owned(),
                ty: Ty::Set(Box::new(Ty::Object { nullable: true })),
                is_ghost: true,
                span: it.decl.span,
            });
        }
        immutable_fields.extend(["_reads", "_modifies"].map(str::to_owned));
        if let Some(ch) = ctx.program.classes.iter_mut().find(|c| c.id == it.class_id) {
            ch.fields = fields;
            ch.immutable_fields = immutable_fields;
        }
        let valid_this = build_this_param(ctx, it.class_id, it.decl.span);
        let ctor_this = build_this_param(ctx, it.class_id, it.decl.span);
        let mn_this = build_this_param(ctx, it.class_id, it.decl.span);
        if let Some(vf) = ctx.function_mut(it.valid_fn_id) {
            vf.this_param = valid_this;
        }
        if let Some(ctor_m) = ctx.method_mut(it.ctor_id) {
            ctor_m.params = ctor_params;
            ctor_m.this_param = ctor_this;
        }
        if let Some(mn_m) = ctx.method_mut(it.move_next_id) {
            mn_m.this_param = mn_this;
        }
    }
}

fn populate_subset_and_const_signatures(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for ps in &pending.subsets {
        if let Some(TypeSynonymRhs::Subset { base, .. }) = &ps.decl.rhs {
            ctx.typed_name = ps.decl.name.span;
            let base_ty = match base {
                Some(b) => resolve_definition_type(
                    ctx,
                    ps.mod_idx,
                    &ps.type_param_map,
                    &ps.decl.type_params,
                    b,
                ),
                None => ctx.unifier.fresh_proxy(),
            };
            if let Some(sub) = ctx.program.subsets.iter_mut().find(|s| s.id == ps.id) {
                sub.base = base_ty.clone();
                sub.binder.ty = base_ty;
            }
        }
    }
    for pc in &pending.consts {
        let owner_tp = pc
            .enclosing_type
            .map_or_else(HashMap::new, |eid| type_param_map_for_owner(pending, eid));
        ctx.typed_name = pc.decl.name.span;
        let ty = match &pc.decl.ty {
            Some(te) => resolve_type_expr(ctx, pc.mod_idx, &owner_tp, te),
            None => ctx.unifier.fresh_proxy(),
        };
        if let Some(c) = ctx.program.consts.iter_mut().find(|c| c.id == pc.id) {
            c.ty = ty;
        }
    }
}

/// Resolves the type of the parameter or result `name` of an iterator.
fn resolve_iterator_type(
    ctx: &mut ResolverCtx,
    iterator: &PendingIterator,
    name: Span,
    te: &TypeExpr,
) -> Ty {
    ctx.typed_name = name;
    let params = &iterator.decl.type_params;
    if params.is_empty() {
        resolve_local_type_expr(ctx, iterator.mod_idx, &iterator.type_param_map, te)
    } else {
        resolve_definition_type(ctx, iterator.mod_idx, &iterator.type_param_map, params, te)
    }
}

/// `(name, id)` of each explicitly declared type parameter, in declaration order.
fn declared_type_param_ids(
    params: &[TypeParam],
    tp_map: &HashMap<String, u32>,
) -> Vec<(String, u32)> {
    params
        .iter()
        .filter_map(|tp| {
            tp_map
                .get(&tp.name.name)
                .map(|&id| (tp.name.name.clone(), id))
        })
        .collect()
}

fn populate_function_signatures(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for pf in &pending.functions {
        let mut combined_tp =
            combined_type_params(pending, pf.enclosing_datatype, &pf.type_param_map);
        let allow_implicit = pf.decl.type_params.is_empty();
        let ordered_tps = declared_type_param_ids(&pf.decl.type_params, &combined_tp);
        let mut extra_tps: Vec<TypeParamHir> = Vec::new();
        let mut params = Vec::with_capacity(pf.decl.params.len());
        for p in &pf.decl.params {
            let id = ctx.alloc_local();
            ctx.typed_name = p.name.as_ref().map_or(p.span, |name| name.span);
            let ty = match &p.ty {
                Some(t) => resolve_type_expr_impl(
                    ctx,
                    pf.mod_idx,
                    &mut combined_tp,
                    allow_implicit.then_some(&mut extra_tps),
                    Some(&ordered_tps),
                    t,
                ),
                None => ctx.unifier.fresh_proxy(),
            };
            let name = p
                .name
                .as_ref()
                .map_or_else(|| format!("_arg{}", id.0), |n| n.name.clone());
            params.push(VarDeclHir {
                id,
                name,
                ty,
                is_ghost: p.is_ghost,
                is_assumption: false,
                is_new: p.is_new,
                is_older: p.is_older,
                default: None,
                span: p.span,
            });
        }
        ctx.typed_name = pf.decl.name.span;
        let return_ty = match &pf.decl.return_type {
            Some(t) if !is_predicate_kind(pf.decl.kind) => resolve_type_expr_impl(
                ctx,
                pf.mod_idx,
                &mut combined_tp,
                allow_implicit.then_some(&mut extra_tps),
                Some(&ordered_tps),
                t,
            ),
            _ => Ty::Bool,
        };
        let return_var = pf.decl.return_name.as_ref().map(|rn| VarDeclHir {
            id: ctx.alloc_local(),
            name: rn.name.clone(),
            ty: return_ty.clone(),
            is_ghost: false,
            is_assumption: false,
            is_new: false,
            is_older: false,
            default: None,
            span: rn.span,
        });
        let this_param = if pf.decl.is_static {
            None
        } else {
            pf.enclosing_datatype
                .and_then(|eid| build_this_param(ctx, eid, pf.decl.span))
        };
        if ctx.unifier.resolve(&return_ty) != Ty::Bool {
            for param in pf.decl.params.iter().filter(|param| param.is_older) {
                ctx.late_error(
                    param.name.as_ref().map_or(param.span, |name| name.span),
                    "only predicates and two-state predicates are allowed 'older' parameters",
                );
            }
        }
        if let Some(f) = ctx.function_mut(pf.id) {
            if !extra_tps.is_empty() {
                f.type_params.extend(extra_tps);
            }
            f.params = params;
            f.return_ty = return_ty;
            f.return_var = return_var;
            f.this_param = this_param;
        }
    }
}

fn resolve_method_param_list(
    ctx: &mut ResolverCtx,
    mod_idx: usize,
    combined_tp: &mut HashMap<String, u32>,
    mut extra_tps: Option<&mut Vec<TypeParamHir>>,
    ordered_tps: Option<&[(String, u32)]>,
    decls: &[bayleaf_syntax::Param],
    is_input: bool,
) -> Vec<VarDeclHir> {
    let anon_prefix = if is_input { "_arg" } else { "_ret" };
    let mut out = Vec::with_capacity(decls.len());
    for p in decls {
        let id = ctx.alloc_local();
        ctx.typed_name = p.name.as_ref().map_or(p.span, |name| name.span);
        let ty = match &p.ty {
            Some(t) => resolve_type_expr_impl(
                ctx,
                mod_idx,
                combined_tp,
                extra_tps.as_deref_mut(),
                ordered_tps,
                t,
            ),
            None => ctx.unifier.fresh_proxy(),
        };
        let name = p
            .name
            .as_ref()
            .map_or_else(|| format!("{anon_prefix}{}", id.0), |n| n.name.clone());
        out.push(VarDeclHir {
            id,
            name,
            ty,
            is_ghost: p.is_ghost,
            is_assumption: false,
            is_new: is_input && p.is_new,
            is_older: false,
            default: None,
            span: p.span,
        });
    }
    out
}

fn populate_method_signatures(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for pm in &pending.methods {
        let mut combined_tp =
            combined_type_params(pending, pm.enclosing_datatype, &pm.type_param_map);
        let allow_implicit = pm.decl.type_params.is_empty();
        let ordered_tps = declared_type_param_ids(&pm.decl.type_params, &combined_tp);
        let mut extra_tps: Vec<TypeParamHir> = Vec::new();
        let params = resolve_method_param_list(
            ctx,
            pm.mod_idx,
            &mut combined_tp,
            allow_implicit.then_some(&mut extra_tps),
            Some(&ordered_tps),
            &pm.decl.params,
            true,
        );
        let returns = resolve_method_param_list(
            ctx,
            pm.mod_idx,
            &mut combined_tp,
            allow_implicit.then_some(&mut extra_tps),
            Some(&ordered_tps),
            &pm.decl.returns,
            false,
        );
        let this_param = if pm.decl.is_static {
            None
        } else {
            pm.enclosing_datatype
                .and_then(|eid| build_this_param(ctx, eid, pm.decl.span))
        };
        if let Some(m) = ctx.method_mut(pm.id) {
            if !extra_tps.is_empty() {
                m.type_params.extend(extra_tps);
            }
            m.params = params;
            m.returns = returns;
            m.this_param = this_param;
        }
        register_type_param_bounds(ctx, pm.mod_idx, &combined_tp, &pm.decl.type_params);
    }
}

fn register_type_param_bounds(
    ctx: &mut ResolverCtx,
    mod_idx: usize,
    tp_map: &HashMap<String, u32>,
    params: &[TypeParam],
) {
    for tp in params {
        if !tp.bounds.is_empty()
            && let Some(&id) = tp_map.get(&tp.name.name)
        {
            let bounds: Vec<Ty> = tp
                .bounds
                .iter()
                .map(|b| resolve_type_expr(ctx, mod_idx, tp_map, b))
                .collect();
            ctx.program.type_param_bounds.insert(id, bounds);
        }
    }
}

pub fn check_extends_and_overrides(ctx: &mut ResolverCtx) {
    let mut errors: Vec<(Span, String)> = Vec::new();
    check_trait_cycles(ctx, &mut errors);

    for (sp, msg) in errors {
        ctx.error(sp, msg);
    }
}

fn check_trait_cycles(ctx: &ResolverCtx, errors: &mut Vec<(Span, String)>) {
    let trait_map: HashMap<DefId, Vec<DefId>> = ctx
        .program
        .traits
        .iter()
        .map(|t| {
            let parents = t
                .extends
                .iter()
                .filter_map(|ty| match ty {
                    Ty::Trait { id, .. } => Some(*id),
                    _ => None,
                })
                .collect();
            (t.id, parents)
        })
        .collect();
    let mut visited = HashSet::new();
    let mut visiting = HashSet::new();
    for tr in &ctx.program.traits {
        detect_trait_cycle(
            tr.id,
            tr.span,
            &trait_map,
            &mut visiting,
            &mut visited,
            errors,
        );
    }
}

pub(crate) fn type_param_args(type_params: &[TypeParamHir]) -> Vec<Ty> {
    type_params
        .iter()
        .map(|tp| Ty::TypeParam {
            id: tp.id,
            name: tp.name.clone(),
        })
        .collect()
}

fn detect_trait_cycle(
    tid: DefId,
    span: Span,
    edges: &HashMap<DefId, Vec<DefId>>,
    visiting: &mut HashSet<DefId>,
    visited: &mut HashSet<DefId>,
    errors: &mut Vec<(Span, String)>,
) {
    if visited.contains(&tid) {
        return;
    }
    if !visiting.insert(tid) {
        errors.push((span, "trait definitions contain a cycle".to_owned()));
        return;
    }
    if let Some(parents) = edges.get(&tid) {
        for &pid in parents {
            detect_trait_cycle(pid, span, edges, visiting, visited, errors);
        }
    }
    visiting.remove(&tid);
    visited.insert(tid);
}

pub fn resolve_type_expr<S: BuildHasher>(
    ctx: &mut ResolverCtx,
    mod_idx: usize,
    type_params: &HashMap<String, u32, S>,
    te: &TypeExpr,
) -> Ty {
    let mut tp_copy: HashMap<String, u32> =
        type_params.iter().map(|(k, v)| (k.clone(), *v)).collect();
    resolve_type_expr_impl(ctx, mod_idx, &mut tp_copy, None, Some(&[]), te)
}

/// Resolves a type in the definition of a datatype or a synonym. There, omitted type arguments are
/// the first type parameters of the definition.
fn resolve_definition_type<S: BuildHasher>(
    ctx: &mut ResolverCtx,
    mod_idx: usize,
    type_params: &HashMap<String, u32, S>,
    params: &[TypeParam],
    te: &TypeExpr,
) -> Ty {
    let mut tp_copy: HashMap<String, u32> =
        type_params.iter().map(|(k, v)| (k.clone(), *v)).collect();
    let ordered = declared_type_param_ids(params, &tp_copy);
    resolve_type_expr_impl(ctx, mod_idx, &mut tp_copy, None, Some(&ordered), te)
}

/// Resolves a type in a body or a specification. There, omitted type arguments are inferred. In
/// a declaration they are the type parameters of the declaration.
pub fn resolve_local_type_expr<S: BuildHasher>(
    ctx: &mut ResolverCtx,
    mod_idx: usize,
    type_params: &HashMap<String, u32, S>,
    te: &TypeExpr,
) -> Ty {
    let mut type_params: HashMap<String, u32> =
        type_params.iter().map(|(k, v)| (k.clone(), *v)).collect();
    resolve_type_expr_impl(ctx, mod_idx, &mut type_params, None, None, te)
}

/// The type parameter for the omitted type argument with this index in a signature. Dafny gives
/// the parameters `_T0`, `_T1`, ... to a declaration that has no type parameters.
fn implicit_type_param(
    ctx: &mut ResolverCtx,
    type_params: &mut HashMap<String, u32>,
    implicit_tps: &mut Vec<TypeParamHir>,
    index: usize,
) -> Ty {
    let name = format!("_T{index}");
    let id = *type_params.entry(name.clone()).or_insert_with(|| {
        let id = ctx.alloc_type_param();
        implicit_tps.push(TypeParamHir {
            id,
            name: name.clone(),
            is_no_ref: false,
            is_auto_init: false,
            is_nonempty: false,
        });
        id
    });
    Ty::TypeParam { id, name }
}

fn fill_omitted_named_args(
    ctx: &mut ResolverCtx,
    count: usize,
    resolved_args: &mut Vec<Ty>,
    type_params: &mut HashMap<String, u32>,
    mut implicit_tps: Option<&mut Vec<TypeParamHir>>,
    ordered_tps: Option<&[(String, u32)]>,
) {
    for index in resolved_args.len()..count {
        let declared = ordered_tps.and_then(|params| params.get(index));
        resolved_args.push(
            if let (Some(_), Some(extra)) = (ordered_tps, &mut implicit_tps) {
                implicit_type_param(ctx, type_params, extra, index)
            } else if let Some((name, id)) = declared {
                Ty::TypeParam {
                    id: *id,
                    name: name.clone(),
                }
            } else {
                ctx.unifier.fresh_proxy()
            },
        );
    }
}

/// Reports a wrong number of type arguments. Omitted arguments are inferred in a body, and they are
/// the type parameters of the declaration in a definition or signature.
fn check_type_arg_count(
    ctx: &mut ResolverCtx,
    (kind, name): (&str, &str),
    (given, wanted): (usize, usize),
    allows_omitted: bool,
    span: Span,
) {
    if given == wanted || given == 0 && allows_omitted || !reports_type_name(ctx, span) {
        return;
    }
    let message = format!(
        "Wrong number of type arguments ({given} instead of {wanted}) passed to {kind}: {name}"
    );
    // A receiver can be resolved more than once.
    let is_known = |d: &Diagnostic| d.span == span && d.message == message;
    if !ctx.diagnostics.iter().any(is_known) {
        ctx.error(span, message);
    }
}

/// What Dafny calls a type with this definition. `C?` is the class and `C` its non-null type.
fn type_def_kind(ctx: &ResolverCtx, td: &TypeDef, nullable: bool) -> &'static str {
    match td {
        TypeDef::Datatype(id) if ctx.datatype(*id).is_some_and(|d| d.is_codatatype) => "codatatype",
        TypeDef::Datatype(_) => "datatype",
        TypeDef::Subset(_) => "subset type",
        TypeDef::Opaque(id) if ctx.opaque(*id).is_some() => "abstract type",
        TypeDef::Opaque(id) => hidden_type(ctx, *id).map_or("abstract type", |(_, kind)| kind),
        TypeDef::Synonym { .. } => "type synonym",
        TypeDef::Newtype { .. } => "newtype",
        TypeDef::Class { .. } if nullable => "class",
        TypeDef::Trait { .. } if nullable => "trait",
        TypeDef::Class { .. } | TypeDef::Trait { .. } => "non-null type",
    }
}

/// The type parameters of a type that an export set hides, and what Dafny calls the type.
fn hidden_type(ctx: &ResolverCtx, id: DefId) -> Option<(&Vec<TypeParamHir>, &'static str)> {
    let datatype = |id| {
        let datatype = ctx.datatype(id)?;
        let kind = if datatype.is_codatatype {
            "codatatype"
        } else {
            "datatype"
        };
        Some((&datatype.type_params, kind))
    };
    (ctx.subset(id).map(|s| (&s.type_params, "subset type")))
        .or_else(|| datatype(id))
        .or_else(|| ctx.newtype(id).map(|n| (&n.type_params, "newtype")))
        .or_else(|| (ctx.class_decl(id)).map(|c| (&c.type_params, "non-null type")))
        .or_else(|| (ctx.trait_decl(id)).map(|t| (&t.type_params, "non-null type")))
        .or_else(|| (ctx.synonym_tps.get(&id)).map(|params| (params, "type synonym")))
}

/// Reports a wrong number of type arguments of a type that is the receiver of a static member.
pub(crate) fn check_receiver_type_args(
    ctx: &mut ResolverCtx,
    mod_idx: usize,
    path: &[String],
    given: usize,
    span: Span,
) {
    if let Some(td) = ctx.lookup_type_def(mod_idx, path)
        && let Some(name) = path.last()
    {
        let td = revealed_type(ctx, mod_idx, td);
        let kind = type_def_kind(ctx, &td, false);
        let wanted = type_def_params(ctx, &td).1.len();
        check_type_arg_count(ctx, (kind, name), (given, wanted), true, span);
    }
}

fn keyword_type(ctx: &ResolverCtx, name: &str) -> Option<Ty> {
    match name {
        "bool" => Some(Ty::Bool),
        "int" => Some(Ty::Int),
        "nat" => Some(Ty::Nat),
        "real" => Some(Ty::Real),
        "fp32" => Some(Ty::Fp32),
        "fp64" => Some(Ty::Fp64),
        "char" => Some(Ty::Char),
        "string" => Some(Ty::string()),
        "ORDINAL" => Some(Ty::Ordinal),
        "field" if ctx.referrers => Some(Ty::Field),
        "object" => Some(Ty::Object { nullable: false }),
        "object?" => Some(Ty::Object { nullable: true }),
        _ => None,
    }
}

/// Dafny's error for the name of a type that is not in scope.
pub(crate) fn undeclared_type(name: &str) -> String {
    format!(
        "Type or type parameter is not declared in this scope: {name} (did you forget to qualify a name or declare a module import 'opened'?) (note that names in outer modules are not visible in contained modules)"
    )
}

fn reports_type_name(ctx: &ResolverCtx, span: Span) -> bool {
    ctx.report_unresolved_types
        && span != Span::dummy()
        && !ctx.included_files.contains(&span.file.source())
}

/// The error for the first part of `path` that is not a module or a type, and its position.
fn unknown_type_name(
    ctx: &ResolverCtx,
    mod_idx: usize,
    path: &[bayleaf_syntax::Ident],
) -> Option<(Span, String)> {
    let segs: Vec<String> = path.iter().map(|part| part.name.clone()).collect();
    let is_module = |count: &usize| {
        let prefix = segs.get(..*count).unwrap_or_default();
        ctx.visible_module_path(mod_idx, prefix).is_some()
    };
    let modules = (0..path.len()).rev().find(is_module).unwrap_or(0);
    let unknown = path.get(modules)?;
    let is_type = |prefix: &[String]| ctx.lookup_type_def(mod_idx, prefix).is_some();
    if let Some(member) = path.get(modules + 1)
        && segs.get(..=modules).is_some_and(is_type)
    {
        let message = format!(
            "member '{}' does not exist in type '{}' or cannot be part of type name",
            member.name, unknown.name
        );
        return Some((member.span, message));
    }
    let module = modules.checked_sub(1).and_then(|index| path.get(index));
    let message = module.map_or_else(
        || undeclared_type(&unknown.name),
        |module| {
            format!(
                "module '{}' does not declare a type '{}'",
                module.name, unknown.name
            )
        },
    );
    Some((unknown.span, message))
}

/// The definition of a type that one import of the module hides and another import reveals.
fn revealed_type(ctx: &ResolverCtx, mod_idx: usize, td: TypeDef) -> TypeDef {
    let (TypeDef::Opaque(hidden), Some(module)) = (&td, ctx.modules.get(mod_idx)) else {
        return td;
    };
    let mut imports: Vec<usize> = (module.opened_imports.iter())
        .chain(module.alias_imports.values())
        .copied()
        .collect();
    imports.sort_unstable();
    let types = imports.iter().filter_map(|import| ctx.modules.get(*import));
    let revealed = types
        .flat_map(|import| import.types.values())
        .find(|other| matches!(other, TypeDef::Trait { id, .. } if id == hidden));
    revealed.cloned().unwrap_or(td)
}

fn resolve_primitive_type(ctx: &mut ResolverCtx, name: &str, span: Span) -> Ty {
    keyword_type(ctx, name)
        .or_else(|| parse_bv_type(name))
        .unwrap_or_else(|| {
            if reports_type_name(ctx, span) {
                ctx.error(span, undeclared_type(name));
            }
            Ty::Error
        })
}

fn arg_or_proxy(ctx: &mut ResolverCtx, resolved_args: &[Ty], idx: usize) -> Ty {
    resolved_args
        .get(idx)
        .cloned()
        .unwrap_or_else(|| ctx.unifier.fresh_proxy())
}

fn resolve_builtin_type_name(
    ctx: &mut ResolverCtx,
    name: &str,
    resolved_args: &[Ty],
) -> Option<Ty> {
    if let Some(ty) = keyword_type(ctx, name) {
        return Some(ty);
    }
    match name {
        "seq" => Some(Ty::Seq(Box::new(arg_or_proxy(ctx, resolved_args, 0)))),
        "set" => Some(Ty::Set(Box::new(arg_or_proxy(ctx, resolved_args, 0)))),
        "iset" => Some(Ty::ISet(Box::new(arg_or_proxy(ctx, resolved_args, 0)))),
        "multiset" => Some(Ty::MultiSet(Box::new(arg_or_proxy(ctx, resolved_args, 0)))),
        "map" => {
            let k = arg_or_proxy(ctx, resolved_args, 0);
            let v = arg_or_proxy(ctx, resolved_args, 1);
            Some(Ty::Map(Box::new(k), Box::new(v)))
        }
        "imap" => {
            let k = arg_or_proxy(ctx, resolved_args, 0);
            let v = arg_or_proxy(ctx, resolved_args, 1);
            Some(Ty::IMap(Box::new(k), Box::new(v)))
        }
        other => parse_bv_type(other).or_else(|| parse_array_type(ctx, other, resolved_args)),
    }
}

fn resolve_ref_type_def(
    ctx: &mut ResolverCtx,
    td: TypeDef,
    mut resolved_args: Vec<Ty>,
    nullable: bool,
    type_params: &mut HashMap<String, u32>,
    implicit_tps: Option<&mut Vec<TypeParamHir>>,
    ordered_tps: Option<&[(String, u32)]>,
) -> Ty {
    match td {
        TypeDef::Newtype { id, name, base } => {
            let tps = ctx
                .newtype(id)
                .map_or_else(Vec::new, |n| n.type_params.clone());
            let out_base = if tps.is_empty() {
                base
            } else {
                fill_omitted_named_args(
                    ctx,
                    tps.len(),
                    &mut resolved_args,
                    type_params,
                    implicit_tps,
                    ordered_tps,
                );
                base.substitute_params(&type_param_mapping(&tps, &resolved_args))
            };
            Ty::Newtype {
                id,
                name,
                base: Box::new(out_base),
            }
        }
        TypeDef::Class { id, name } => {
            let tps = ctx
                .class_decl(id)
                .map_or_else(Vec::new, |c| c.type_params.clone());
            fill_omitted_named_args(
                ctx,
                tps.len(),
                &mut resolved_args,
                type_params,
                implicit_tps,
                ordered_tps,
            );
            Ty::Class {
                id,
                name,
                args: resolved_args,
                nullable,
            }
        }
        TypeDef::Trait { id, name } => {
            let tps = ctx
                .trait_decl(id)
                .map_or_else(Vec::new, |t| t.type_params.clone());
            fill_omitted_named_args(
                ctx,
                tps.len(),
                &mut resolved_args,
                type_params,
                implicit_tps,
                ordered_tps,
            );
            Ty::Trait {
                id,
                name,
                args: resolved_args,
                nullable,
            }
        }
        _ => Ty::Error,
    }
}

#[allow(clippy::too_many_arguments)]
fn resolve_named_type_def(
    ctx: &mut ResolverCtx,
    td: TypeDef,
    lookup_segs: &[String],
    mut resolved_args: Vec<Ty>,
    nullable: bool,
    type_params: &mut HashMap<String, u32>,
    implicit_tps: Option<&mut Vec<TypeParamHir>>,
    ordered_tps: Option<&[(String, u32)]>,
) -> Ty {
    match td {
        TypeDef::Datatype(id) => {
            let (name, tps) = ctx.datatype(id).map_or_else(
                || (lookup_segs.join("."), Vec::new()),
                |d| (d.name.clone(), d.type_params.clone()),
            );
            fill_omitted_named_args(
                ctx,
                tps.len(),
                &mut resolved_args,
                type_params,
                implicit_tps,
                ordered_tps,
            );
            Ty::Datatype {
                id,
                name,
                args: resolved_args,
            }
        }
        TypeDef::Subset(id) => {
            let (name, base, tps) = ctx.subset(id).map_or_else(
                || (lookup_segs.join("."), Ty::Int, Vec::new()),
                |s| (s.name.clone(), s.base.clone(), s.type_params.clone()),
            );
            fill_omitted_named_args(
                ctx,
                tps.len(),
                &mut resolved_args,
                type_params,
                implicit_tps,
                ordered_tps,
            );
            let sub_base = base.substitute_params(&type_param_mapping(&tps, &resolved_args));
            Ty::Subset {
                id,
                name,
                base: Box::new(sub_base),
                args: resolved_args,
            }
        }
        TypeDef::Opaque(id) => {
            let (name, tps) = ctx.opaque(id).map_or_else(
                || {
                    (
                        lookup_segs.join("."),
                        ctx.synonym_tps.get(&id).cloned().unwrap_or_default(),
                    )
                },
                |o| (o.name.clone(), o.type_params.clone()),
            );
            fill_omitted_named_args(
                ctx,
                tps.len(),
                &mut resolved_args,
                type_params,
                implicit_tps,
                ordered_tps,
            );
            Ty::Opaque {
                id,
                name,
                args: resolved_args,
            }
        }
        TypeDef::Synonym { params, rhs, .. } => {
            fill_omitted_named_args(
                ctx,
                params.len(),
                &mut resolved_args,
                type_params,
                implicit_tps,
                ordered_tps,
            );
            rhs.substitute_params(&type_param_mapping(&params, &resolved_args))
        }
        other => resolve_ref_type_def(
            ctx,
            other,
            resolved_args,
            nullable,
            type_params,
            implicit_tps,
            ordered_tps,
        ),
    }
}

#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
fn resolve_named_type_expr(
    ctx: &mut ResolverCtx,
    mod_idx: usize,
    type_params: &mut HashMap<String, u32>,
    mut implicit_tps: Option<&mut Vec<TypeParamHir>>,
    ordered_tps: Option<&[(String, u32)]>,
    path: &[bayleaf_syntax::Ident],
    args: &[TypeExpr],
    span: Span,
) -> Ty {
    let segs: Vec<String> = path.iter().map(|i| i.name.clone()).collect();
    let has_implicit = implicit_tps.is_some();
    let allows_omitted =
        |count: usize| has_implicit || ordered_tps.is_none_or(|declared| declared.len() >= count);
    let mut resolved_args: Vec<Ty> = Vec::with_capacity(args.len());
    for a in args {
        resolved_args.push(resolve_type_expr_impl(
            ctx,
            mod_idx,
            type_params,
            implicit_tps.as_deref_mut(),
            ordered_tps,
            a,
        ));
    }
    if segs.len() == 1 {
        let first = segs[0].as_str();
        let built_in = if let Some(&tp_id) = type_params.get(first) {
            if !args.is_empty() && reports_type_name(ctx, span) {
                ctx.error(
                    span,
                    format!("Type parameter expects no type arguments: {first}"),
                );
            }
            Some(Ty::TypeParam {
                id: tp_id,
                name: first.to_owned(),
            })
        } else {
            let count = match first {
                "seq" | "set" | "iset" | "multiset" => 1,
                "map" | "imap" => 2,
                name => usize::from(parse_array_type(ctx, name, &[Ty::Error]).is_some()),
            };
            let is_array = !matches!(first, "seq" | "set" | "iset" | "multiset" | "map" | "imap");
            let kind = match first {
                name if is_array && name.ends_with('?') => "array type",
                _ if is_array => "non-null type",
                _ => "type",
            };
            if count > 0 {
                // Dafny reports a collection type at the name of the declaration.
                let is_at_name = !is_array && ctx.typed_name != Span::dummy();
                let at = if is_at_name { ctx.typed_name } else { span };
                let numbers = (args.len(), count);
                check_type_arg_count(ctx, (kind, first), numbers, allows_omitted(count), at);
            }
            fill_omitted_named_args(
                ctx,
                count,
                &mut resolved_args,
                type_params,
                implicit_tps.as_deref_mut(),
                ordered_tps,
            );
            resolve_builtin_type_name(ctx, first, &resolved_args)
        };
        if let Some(ty) = built_in {
            record_built_in_type(ctx, span, args, &ty);
            return ty;
        }
    }
    // A program can also declare a type with a name that ends in `?`.
    let nullable = segs.last().is_some_and(|last| last.ends_with('?'))
        && ctx.lookup_type_def(mod_idx, &segs).is_none();
    let mut lookup_segs = segs;
    if nullable
        && let Some(slot) = lookup_segs.last_mut()
        && let Some(stripped) = slot.strip_suffix('?')
    {
        *slot = stripped.to_owned();
    }
    // Only a reference type `T` has a type `T?`.
    let td = (ctx.lookup_type_def(mod_idx, &lookup_segs))
        .filter(|td| !nullable || matches!(td, TypeDef::Class { .. } | TypeDef::Trait { .. }));
    let Some(td) = td else {
        let is_synth_tp = lookup_segs.len() == 1 && lookup_segs[0].starts_with("_T");
        if !is_synth_tp
            && reports_type_name(ctx, span)
            && let Some((position, message)) = unknown_type_name(ctx, mod_idx, path)
        {
            ctx.error(position, message);
        }
        return Ty::Error;
    };
    let td = revealed_type(ctx, mod_idx, td);
    if let TypeDef::Trait { id, name } = &td
        && nullable
        && reports_type_name(ctx, span)
        && let Some((position, mut message)) = unknown_type_name(ctx, mod_idx, path)
    {
        if path.len() == 1 {
            let _ = write!(
                message,
                " (if you intended to refer to a possibly null '{name}', then you must declare that trait with 'extends object' to make it a reference type)"
            );
        }
        ctx.nullable_traits.push((*id, position, message));
    }
    ctx.check_type_ambiguity(mod_idx, &lookup_segs, span);
    let (def, params) = type_def_params(ctx, &td);
    if let Some(name) = path.last() {
        let kind = type_def_kind(ctx, &td, nullable);
        let numbers = (args.len(), params.len());
        let allows_omitted = allows_omitted(params.len());
        check_type_arg_count(ctx, (kind, &name.name), numbers, allows_omitted, name.span);
    }
    fill_omitted_named_args(
        ctx,
        params.len(),
        &mut resolved_args,
        type_params,
        implicit_tps.as_deref_mut(),
        ordered_tps,
    );
    let spans = args.iter().map(TypeExpr::span);
    let written_args = spans
        .chain(std::iter::repeat(Span::dummy()))
        .zip(resolved_args.iter().cloned())
        .collect();
    let ty = resolve_named_type_def(
        ctx,
        td,
        &lookup_segs,
        resolved_args,
        nullable,
        type_params,
        implicit_tps,
        ordered_tps,
    );
    ctx.written_types.push(WrittenType {
        span,
        name_span: path.last().map_or(span, |name| name.span),
        name: (path.iter().map(|i| i.name.as_str()))
            .collect::<Vec<_>>()
            .join("."),
        def: Some(def),
        args: written_args,
        ty: ty.clone(),
    });
    ty
}

/// The type parameters that a use of this type has arguments for.
///
/// The definition of a type that an export set hides is not known here, but its parameters are.
fn type_def_params(ctx: &ResolverCtx, td: &TypeDef) -> (DefId, Vec<TypeParamHir>) {
    let (id, params) = match td {
        TypeDef::Datatype(id) => (*id, ctx.datatype(*id).map(|d| &d.type_params)),
        TypeDef::Subset(id) => (*id, ctx.subset(*id).map(|s| &s.type_params)),
        TypeDef::Opaque(id) => {
            let declared = ctx.opaque(*id).map(|o| &o.type_params);
            (
                *id,
                declared.or_else(|| hidden_type(ctx, *id).map(|(params, _)| params)),
            )
        }
        TypeDef::Synonym { id, params, .. } => (*id, Some(params)),
        TypeDef::Newtype { id, .. } => (*id, ctx.newtype(*id).map(|n| &n.type_params)),
        TypeDef::Class { id, .. } => (*id, ctx.class_decl(*id).map(|c| &c.type_params)),
        TypeDef::Trait { id, .. } => (*id, ctx.trait_decl(*id).map(|t| &t.type_params)),
    };
    (id, params.cloned().unwrap_or_default())
}

/// Records a type without a declaration. `parts` are its written arguments, in the order of
/// `Ty::for_each_child`.
fn record_built_in_type(ctx: &mut ResolverCtx, span: Span, parts: &[TypeExpr], ty: &Ty) {
    let mut args = Vec::with_capacity(parts.len());
    let mut spans = parts.iter().map(TypeExpr::span);
    ty.for_each_child(&mut |child| {
        args.push((spans.next().unwrap_or_else(Span::dummy), child.clone()));
    });
    ctx.written_types.push(WrittenType {
        span,
        name_span: span,
        name: String::new(),
        def: None,
        args,
        ty: ty.clone(),
    });
}

fn resolve_type_expr_impl(
    ctx: &mut ResolverCtx,
    mod_idx: usize,
    type_params: &mut HashMap<String, u32>,
    mut implicit_tps: Option<&mut Vec<TypeParamHir>>,
    ordered_tps: Option<&[(String, u32)]>,
    te: &TypeExpr,
) -> Ty {
    match te {
        TypeExpr::Primitive(name, span) => {
            let ty = resolve_primitive_type(ctx, name, *span);
            record_built_in_type(ctx, *span, &[], &ty);
            ty
        }
        TypeExpr::Tuple {
            elems,
            ghost_elems,
            span,
        } => {
            if elems.len() == 1 && !ghost_elems.first().copied().unwrap_or(false) {
                return resolve_type_expr_impl(
                    ctx,
                    mod_idx,
                    type_params,
                    implicit_tps,
                    ordered_tps,
                    &elems[0],
                );
            }
            let mut resolved = Vec::with_capacity(elems.len());
            for (idx, e) in elems.iter().enumerate() {
                let r = resolve_type_expr_impl(
                    ctx,
                    mod_idx,
                    type_params,
                    implicit_tps.as_deref_mut(),
                    ordered_tps,
                    e,
                );
                if ghost_elems.get(idx).copied().unwrap_or(false) {
                    resolved.push(Ty::Ghost(Box::new(r)));
                } else {
                    resolved.push(r);
                }
            }
            let ty = Ty::Tuple(resolved);
            record_built_in_type(ctx, *span, elems, &ty);
            ty
        }
        TypeExpr::Arrow {
            kind,
            params,
            ret,
            span,
        } => {
            if *kind == bayleaf_syntax::ArrowKind::Total {
                ctx.has_reading_functions.set(true);
            }
            let mut r_params = Vec::with_capacity(params.len());
            for p in params {
                r_params.push(resolve_type_expr_impl(
                    ctx,
                    mod_idx,
                    type_params,
                    implicit_tps.as_deref_mut(),
                    ordered_tps,
                    p,
                ));
            }
            let r_ret =
                resolve_type_expr_impl(ctx, mod_idx, type_params, implicit_tps, ordered_tps, ret);
            let ty = Ty::Arrow {
                kind: *kind,
                params: r_params,
                ret: Box::new(r_ret),
            };
            let parts: Vec<TypeExpr> = params.iter().chain([ret.as_ref()]).cloned().collect();
            record_built_in_type(ctx, *span, &parts, &ty);
            ty
        }
        TypeExpr::Infer(_) => ctx.unifier.fresh_proxy(),
        TypeExpr::Named { path, args, span } => resolve_named_type_expr(
            ctx,
            mod_idx,
            type_params,
            implicit_tps,
            ordered_tps,
            path,
            args,
            *span,
        ),
    }
}

fn parse_bv_type(name: &str) -> Option<Ty> {
    let rest = name.strip_prefix("bv")?;
    let bits: u32 = rest.parse().ok()?;
    Some(Ty::BitVec(bits))
}

fn parse_array_type(ctx: &mut ResolverCtx, name: &str, args: &[Ty]) -> Option<Ty> {
    let rest = name.strip_prefix("array")?;
    let (dims_str, nullable) = rest.strip_suffix('?').map_or((rest, false), |s| (s, true));
    let dims: usize = if dims_str.is_empty() {
        1
    } else {
        dims_str.parse().ok()?
    };
    if dims == 0 {
        return None;
    }
    let elem = if let Some(first) = args.first() {
        first.clone()
    } else {
        ctx.unifier.fresh_proxy()
    };
    Some(Ty::Array {
        dims,
        elem: Box::new(elem),
        nullable,
    })
}

#[must_use]
#[allow(clippy::too_many_arguments)]
pub fn make_local_scope_for_callable(
    ctx: &ResolverCtx,
    mod_idx: usize,
    file_id: FileId,
    is_included: bool,
    type_params: &[TypeParamHir],
    this_param: Option<&VarDeclHir>,
    params: &[VarDeclHir],
    returns: &[VarDeclHir],
    enclosing_datatype: Option<DefId>,
) -> LocalScope {
    let mut scope = LocalScope::new(mod_idx, file_id, is_included);
    scope.enclosing_datatype = enclosing_datatype;
    if let Some(enc_id) = enclosing_datatype {
        let parent_tps: Vec<TypeParamHir> = ctx
            .class_decl(enc_id)
            .map(|c| c.type_params.clone())
            .or_else(|| ctx.trait_decl(enc_id).map(|t| t.type_params.clone()))
            .or_else(|| ctx.datatype(enc_id).map(|d| d.type_params.clone()))
            .or_else(|| ctx.newtype(enc_id).map(|n| n.type_params.clone()))
            .or_else(|| ctx.opaque(enc_id).map(|o| o.type_params.clone()))
            .unwrap_or_default();
        for tp in parent_tps {
            scope.type_params.insert(tp.name, tp.id);
        }
    }
    for tp in type_params {
        scope.type_params.insert(tp.name.clone(), tp.id);
    }
    if let Some(tp) = this_param {
        scope.this_binding = Some((tp.ty.clone(), tp.span));
        scope.insert(
            tp.name.clone(),
            LocalBinding {
                id: tp.id,
                ty: tp.ty.clone(),
                is_ghost: false,
                is_mutable: false,
            },
        );
    }
    for p in params {
        scope.insert(
            p.name.clone(),
            LocalBinding {
                id: p.id,
                ty: p.ty.clone(),
                is_ghost: p.is_ghost,
                is_mutable: false,
            },
        );
    }
    for r in returns {
        let b = LocalBinding {
            id: r.id,
            ty: r.ty.clone(),
            is_ghost: r.is_ghost,
            is_mutable: true,
        };
        scope.insert(r.name.clone(), b.clone());
        scope.return_vars.push(b);
    }
    scope
}

#[must_use]
pub fn has_attr(attrs: &[Attribute], name: &str) -> bool {
    attrs.iter().any(|a| a.name == name)
}

fn record_verification_scope(
    ctx: &mut ResolverCtx,
    attrs: &[Attribute],
    id: DefId,
    file_id: FileId,
    span: Span,
) {
    if has_attr(attrs, "fuel") {
        ctx.program.explicit_fuel_scopes.insert(span);
    }
    // Matches Dafny's member-level `@VerifyOnly` / `{:only}` detection (including when invalid
    // arguments are supplied; `shadow.rs` emits the corresponding warnings).
    let is_only = attrs.iter().any(|attr| {
        attr.name
            == if attr.is_at_attr {
                "VerifyOnly"
            } else {
                "only"
            }
    });
    if is_only {
        ctx.program.verify_only_files.insert(file_id.source());
        ctx.program.verify_only_defs.insert(id);
    }
}

#[must_use]
pub fn attr_bool(attrs: &[Attribute], name: &str) -> Option<bool> {
    let attr = attrs.iter().find(|a| a.name == name)?;
    if attr.args.is_empty() {
        return Some(true);
    }
    match attr.args.first()? {
        Expr::BoolLit(b, _) => Some(*b),
        _ => None,
    }
}

#[must_use]
pub fn extract_fuel_attr(attrs: &[Attribute]) -> Option<usize> {
    let attr = attrs.iter().find(|a| a.name == "fuel")?;
    match attr.args.first()? {
        Expr::IntLit(s, _) => s.parse().ok(),
        _ => None,
    }
}
