use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::hash::BuildHasher;

use bayleaf_core::{DafnyOptions, FileId, Span};
use bayleaf_syntax::{
    Attribute, ClassDecl, ConstDecl, DatatypeDecl, ExportDecl, Expr, FieldDecl, FunctionDecl,
    FunctionKind, ImportDecl, IteratorDecl, MethodDecl, MethodKind, ModuleDecl, NewtypeDecl,
    TopDecl, TraitDecl, TypeCharacteristic, TypeDecl, TypeExpr, TypeParam, TypeSynonymRhs,
    TypeVariance,
};

use crate::model::hir::{
    ClassHir, ConstHir, DatatypeCtorHir, DatatypeFieldHir, DatatypeHir, FieldHir, FunctionHir,
    MethodHir, NewtypeHir, OpaqueTypeHir, ResolvedProgram, SubsetTypeHir, TraitHir, TypeParamHir,
    TypedExpr, TypedExprKind, VarDeclHir,
};
use crate::model::scope::{LocalBinding, LocalScope, ResolverCtx, TypeDef, ValueDef};
use crate::model::types::{DefId, LocalId, Ty};

/// Pending body/spec items paired with their AST sources for Pass 2 & Pass 3 resolution.
#[derive(Debug)]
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
    pub resolved_refinements: Vec<(usize, usize)>,
    pub included_files: HashSet<FileId>,
    pub declared_modules: HashSet<usize>,
    pub inherited_imports: HashSet<(usize, Span)>,
    pub replaced_targets: HashMap<usize, usize>,
    pub pre_validation_diags: Vec<(Span, String)>,
}

impl PendingUnits {
    #[must_use]
    pub fn new() -> Self {
        Self {
            datatypes: Vec::new(),
            classes: Vec::new(),
            traits: Vec::new(),
            newtypes: Vec::new(),
            types: Vec::new(),
            subsets: Vec::new(),
            opaques: Vec::new(),
            consts: Vec::new(),
            functions: Vec::new(),
            methods: Vec::new(),
            iterators: Vec::new(),
            imports: Vec::new(),
            exports: Vec::new(),
            refinements: Vec::new(),
            resolved_refinements: Vec::new(),
            included_files: HashSet::new(),
            declared_modules: HashSet::new(),
            inherited_imports: HashSet::new(),
            replaced_targets: HashMap::new(),
            pre_validation_diags: Vec::new(),
        }
    }
}

impl Default for PendingUnits {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Debug, Clone)]
pub struct PendingRefinement {
    pub mod_idx: usize,
    pub parent_path: Vec<String>,
    pub is_replaces: bool,
    pub span: Span,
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

#[derive(Debug)]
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
fn register_top_decls(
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
                register_iterator(ctx, it, mod_idx, file_id, is_included, pending);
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
    if !is_included && !pending.declared_modules.insert(child_mod) {
        let leaf = segs.last().map_or("module", String::as_str);
        pending
            .pre_validation_diags
            .push((m.span, format!("Duplicate module name: {leaf}")));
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
                ctx.error(
                    m.span,
                    format!(
                        "modules '{sib_name}' and '{mod_short}' both have CompileName '{ext_name}'"
                    ),
                );
            }
        }
        ctx.modules[child_mod].compile_name = Some(ext_name);
    }
    if let Some(refines_path) = &m.refines {
        pending.refinements.push(PendingRefinement {
            mod_idx: child_mod,
            parent_path: refines_path.iter().map(|i| i.name.clone()).collect(),
            is_replaces: m.is_replaces,
            span: m.span,
        });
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
        ctx.error(
            attr.span,
            "the rlimit and resource_limit attributes cannot be used together",
        );
    }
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
        && let Some(base) = opts.verification_time_limit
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
        out.push(TypeParamHir {
            id,
            name: p.name.name.clone(),
            is_no_ref: p.characteristics.contains(&TypeCharacteristic::NoReference),
            is_auto_init: p.characteristics.contains(&TypeCharacteristic::AutoInit),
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
                ctx.error(p.span, format!("Duplicate parameter name: {name}"));
            }
            fields.push(DatatypeFieldHir {
                id: ctx.alloc_local(),
                name,
                ty: Ty::Error,
                is_ghost: c.is_ghost || p.is_ghost,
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
        iterator_yields: Vec::new(),
        yield_ensures: Vec::new(),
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
    if has_attr(&c.attrs, "autocontracts") && !c.is_refining && !c.members.iter().any(|m| {
        matches!(m, TopDecl::Function(f) if f.name.name == "Valid")
            || matches!(m, TopDecl::Method(m) if m.name.as_ref().is_some_and(|n| n.name == "Valid"))
    }) {
        let valid_fn = synthetic_valid_fn(c.span);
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
    if has_attr(&t.attrs, "autocontracts") && !t.is_refining && !t.members.iter().any(|m| {
        matches!(m, TopDecl::Function(f) if f.name.name == "Valid")
            || matches!(m, TopDecl::Method(m) if m.name.as_ref().is_some_and(|n| n.name == "Valid"))
    }) {
        let valid_fn = synthetic_valid_fn(t.span);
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
    ctx.error(
        f.span,
        "mutable fields are allowed only in reference types (consider declaring the field as `const`)",
    );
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
        decreases: Vec::new(),
        has_explicit_decreases: false,
        body: None,
        by_method: None,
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
        time_limit: None,
        auto_reveal_depth: None,
        type_params: Vec::new(),
        k_param: None,
        this_param: None,
        params: Vec::new(),
        returns: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        reads: Vec::new(),
        has_explicit_reads: false,
        reads_star: false,
        modifies: Vec::new(),
        decreases: Vec::new(),
        has_explicit_decreases: false,
        body: None,
        refined_own_body_span: None,
        file_id,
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
        time_limit: None,
        auto_reveal_depth: None,
        type_params: Vec::new(),
        k_param: None,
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
        modifies: Vec::new(),
        decreases: Vec::new(),
        has_explicit_decreases: false,
        body: None,
        refined_own_body_span: None,
        file_id,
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
        iterator_yields: Vec::new(),
        yield_ensures: Vec::new(),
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

    ctx.push_method(build_iterator_ctor_method(
        ctor_id,
        class_id,
        &mod_path,
        &it.name.name,
        file_id,
        it.span,
    ));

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
    ctx.push_opaque(OpaqueTypeHir {
        id,
        module_path: mod_path,
        name: td.name.name.clone(),
        boogie_name,
        type_params: tp_hirs,
        is_no_ref: td
            .characteristics
            .contains(&TypeCharacteristic::NoReference),
        is_auto_init: td.characteristics.contains(&TypeCharacteristic::AutoInit),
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

pub fn resolve_refinements(
    ctx: &mut ResolverCtx,
    pending: &mut PendingUnits,
    report_missing: bool,
) {
    let items = std::mem::take(&mut pending.refinements);
    let mut visited = HashSet::new();
    let mut visiting = HashSet::new();
    for item in &items {
        apply_refinement(
            ctx,
            pending,
            item,
            &items,
            &mut visiting,
            &mut visited,
            report_missing,
        );
    }
}

fn apply_refinement(
    ctx: &mut ResolverCtx,
    pending: &mut PendingUnits,
    item: &PendingRefinement,
    all: &[PendingRefinement],
    visiting: &mut HashSet<usize>,
    visited: &mut HashSet<usize>,
    report_missing: bool,
) {
    if visited.contains(&item.mod_idx) {
        return;
    }
    if !visiting.insert(item.mod_idx) {
        ctx.error(item.span, "cyclic module refinement");
        return;
    }
    let start_scope = ctx.modules[item.mod_idx].parent.unwrap_or(0);
    let Some(parent_mod) = ctx.lookup_module_path(start_scope, &item.parent_path) else {
        if report_missing {
            ctx.error(
                item.span,
                format!("refined module '{}' not found", item.parent_path.join(".")),
            );
            visited.insert(item.mod_idx);
        } else {
            pending.refinements.push(item.clone());
        }
        visiting.remove(&item.mod_idx);
        return;
    };
    if let Some(parent_ref) = all.iter().find(|r| r.mod_idx == parent_mod) {
        apply_refinement(
            ctx,
            pending,
            parent_ref,
            all,
            visiting,
            visited,
            report_missing,
        );
    }

    record_resolved_refinement(ctx, pending, item, parent_mod);
    let overrides_parent_import =
        inherit_refinement_imports_and_exports(ctx, pending, item.mod_idx, parent_mod);

    let owner_names = collect_owner_names(ctx);
    let ancestor_mods = collect_ancestor_mods(pending, parent_mod);

    refine_functions(
        pending,
        item.mod_idx,
        item.is_replaces,
        &ancestor_mods,
        &owner_names,
    );
    refine_methods(
        ctx,
        pending,
        item.mod_idx,
        item.is_replaces,
        &ancestor_mods,
        &owner_names,
    );
    check_refinement_redeclarations(pending, item.mod_idx, &ancestor_mods);
    if overrides_parent_import {
        clone_inherited_module_members(ctx, pending, item.mod_idx, &ancestor_mods);
    }
    refine_classes(ctx, pending, item.mod_idx, &ancestor_mods);
    refine_datatypes(ctx, pending, item.mod_idx, &ancestor_mods);
    refine_newtypes(ctx, pending, item.mod_idx, &ancestor_mods);
    refine_traits(ctx, pending, item.mod_idx, &ancestor_mods);
    refine_opaque_implementations(ctx, pending, item.mod_idx, parent_mod);

    visiting.remove(&item.mod_idx);
    visited.insert(item.mod_idx);
}

fn record_resolved_refinement(
    ctx: &ResolverCtx,
    pending: &mut PendingUnits,
    item: &PendingRefinement,
    parent_mod: usize,
) {
    if pending
        .resolved_refinements
        .contains(&(item.mod_idx, parent_mod))
    {
        return;
    }
    pending
        .resolved_refinements
        .push((item.mod_idx, parent_mod));
    if !item.is_replaces && ctx.modules[parent_mod].is_replaceable {
        pending
            .pre_validation_diags
            .push((item.span, "replaceable module cannot be refined".to_owned()));
    }
    if item.is_replaces {
        if let Some(&prev) = pending.replaced_targets.get(&parent_mod)
            && prev != item.mod_idx
        {
            pending.pre_validation_diags.push((
                item.span,
                "a replaceable module may only be replaced once".to_owned(),
            ));
        } else {
            pending.replaced_targets.insert(parent_mod, item.mod_idx);
        }
    }
}

fn inherit_refinement_imports_and_exports(
    ctx: &mut ResolverCtx,
    pending: &mut PendingUnits,
    child_mod: usize,
    parent_mod: usize,
) -> bool {
    let child_imports: Vec<(String, bool, Span)> = pending
        .imports
        .iter()
        .filter(|(dest, _, _)| *dest == child_mod)
        .filter_map(|(_, _, imp)| {
            imp.local_name
                .as_ref()
                .map(|i| i.name.clone())
                .or_else(|| imp.target.last().map(|i| i.name.clone()))
                .map(|a| (a, imp.opened, imp.span))
        })
        .collect();
    let child_import_aliases: HashSet<String> =
        child_imports.iter().map(|(a, _, _)| a.clone()).collect();

    let mut overrides_parent_import = false;
    for (dest, _, p_imp) in &pending.imports {
        if *dest != parent_mod {
            continue;
        }
        let p_alias = p_imp
            .local_name
            .as_ref()
            .map(|i| i.name.as_str())
            .or_else(|| p_imp.target.last().map(|i| i.name.as_str()));
        if let Some(pa) = p_alias
            && let Some((_, c_opened, c_span)) = child_imports.iter().find(|(a, _, _)| a == pa)
        {
            overrides_parent_import = true;
            if *c_opened != p_imp.opened {
                pending.pre_validation_diags.push((
                    *c_span,
                    format!(
                        "import '{pa}' in refining module must match parent's 'opened' modifier"
                    ),
                ));
            }
        }
    }

    let parent_imports: Vec<(usize, ImportDecl)> = pending
        .imports
        .iter()
        .filter(|(dest, _, imp)| {
            if *dest != parent_mod {
                return false;
            }
            let alias = imp
                .local_name
                .as_ref()
                .map(|i| i.name.clone())
                .or_else(|| imp.target.last().map(|i| i.name.clone()));
            !alias.is_some_and(|a| child_import_aliases.contains(&a))
        })
        .map(|(_, lookup, imp)| (*lookup, imp.clone()))
        .collect();
    for (lookup, imp) in parent_imports {
        pending.inherited_imports.insert((child_mod, imp.span));
        pending.imports.push((child_mod, lookup, imp));
    }

    inherit_refinement_exports(ctx, child_mod, parent_mod);

    let parent_types = ctx.modules[parent_mod].types.clone();
    for (k, v) in parent_types {
        ctx.modules[child_mod].types.entry(k).or_insert(v);
    }
    let parent_vals = ctx.modules[parent_mod].values.clone();
    for (k, v) in parent_vals {
        ctx.modules[child_mod].values.entry(k).or_insert(v);
    }
    overrides_parent_import
}

fn inherit_refinement_exports(ctx: &mut ResolverCtx, child_mod: usize, parent_mod: usize) {
    let parent_short = ctx.modules[parent_mod].path.last().cloned();
    let child_short = ctx.modules[child_mod].path.last().cloned();
    let parent_exports = ctx.modules[parent_mod].exports.clone();
    for mut exp in parent_exports {
        let parent_is_default = exp
            .name
            .as_ref()
            .is_none_or(|n| Some(&n.name) == parent_short.as_ref());
        if exp.name.is_none()
            && let Some(ref p_name) = parent_short
        {
            exp.name = Some(bayleaf_syntax::Ident {
                name: p_name.clone(),
                span: exp.span,
            });
        }
        let exp_name = exp.name.as_ref().map(|n| n.name.as_str());
        if let Some(existing) = ctx.modules[child_mod].exports.iter_mut().find(|e| {
            e.name.as_ref().map(|n| n.name.as_str()) == exp_name
                || (parent_is_default
                    && e.is_refining
                    && e.name
                        .as_ref()
                        .is_none_or(|n| Some(&n.name) == child_short.as_ref()))
        }) {
            if existing.is_refining {
                existing.extends.extend(exp.extends);
                existing.provides.extend(exp.provides);
                existing.reveals.extend(exp.reveals);
            }
        } else {
            ctx.modules[child_mod].exports.push(exp);
        }
    }
}

fn collect_owner_names(ctx: &ResolverCtx) -> HashMap<DefId, String> {
    let mut owner_names = HashMap::new();
    for d in &ctx.program.datatypes {
        owner_names.insert(d.id, d.name.clone());
    }
    for c in &ctx.program.classes {
        owner_names.insert(c.id, c.name.clone());
    }
    for t in &ctx.program.traits {
        owner_names.insert(t.id, t.name.clone());
    }
    for n in &ctx.program.newtypes {
        owner_names.insert(n.id, n.name.clone());
    }
    for o in &ctx.program.opaques {
        owner_names.insert(o.id, o.name.clone());
    }
    owner_names
}

fn collect_ancestor_mods(pending: &PendingUnits, parent_mod: usize) -> Vec<usize> {
    let mut ancestor_mods = Vec::new();
    let mut cur_anc = parent_mod;
    for _ in 0..16 {
        ancestor_mods.push(cur_anc);
        if let Some((_, p)) = pending
            .resolved_refinements
            .iter()
            .find(|&&(c, _)| c == cur_anc)
        {
            cur_anc = *p;
        } else {
            break;
        }
    }
    ancestor_mods
}

fn refine_functions(
    pending: &mut PendingUnits,
    child_mod: usize,
    is_replaces: bool,
    ancestor_mods: &[usize],
    owner_names: &HashMap<DefId, String>,
) {
    let mut parent_funcs: HashMap<(Option<String>, String), FunctionDecl> = HashMap::new();
    for &anc in ancestor_mods.iter().rev() {
        for f in &pending.functions {
            if f.mod_idx == anc {
                let oname = f
                    .enclosing_datatype
                    .and_then(|id| owner_names.get(&id).cloned());
                parent_funcs.insert((oname, f.decl.name.name.clone()), f.decl.clone());
            }
        }
    }
    for pf in &mut pending.functions {
        if pf.mod_idx != child_mod {
            continue;
        }
        let key = (
            pf.enclosing_datatype
                .and_then(|id| owner_names.get(&id).cloned()),
            pf.decl.name.name.clone(),
        );
        let Some(orig) = parent_funcs.get(&key) else {
            continue;
        };
        if orig.body.is_some() && pf.decl.body.is_some() {
            pending.pre_validation_diags.push((
                pf.decl.span,
                "a refining function is not allowed to extend/change the body".to_owned(),
            ));
        }
        if pf
            .decl
            .specs
            .iter()
            .any(|s| matches!(s, bayleaf_syntax::SpecClause::Requires { .. }))
        {
            pending.pre_validation_diags.push((
                pf.decl.span,
                "a refining function is not allowed to add preconditions".to_owned(),
            ));
        }
        let return_name_compatible = pf.decl.return_name.is_none()
            || orig.return_name.is_none()
            || pf.decl.return_name.as_ref().map(|i| &i.name)
                == orig.return_name.as_ref().map(|i| &i.name);
        let params_compatible = pf.decl.is_refining
            || (!is_replaces
                && pf.enclosing_datatype.is_none()
                && return_name_compatible
                && (pf.decl.params.is_empty()
                    || (pf.decl.params.len() == orig.params.len()
                        && pf.decl.params.iter().zip(&orig.params).all(|(a, b)| {
                            a.name.as_ref().map(|i| &i.name) == b.name.as_ref().map(|i| &i.name)
                        }))));
        if params_compatible {
            if pf.decl.params.is_empty() {
                pf.decl.params.clone_from(&orig.params);
            }
            if pf.decl.return_type.is_none() {
                pf.decl.return_type.clone_from(&orig.return_type);
            }
            if pf.decl.return_name.is_none() {
                pf.decl.return_name.clone_from(&orig.return_name);
            }
            if pf.decl.type_params.is_empty() {
                pf.decl.type_params.clone_from(&orig.type_params);
            }
            if pf.decl.body.is_none() {
                pf.decl.body.clone_from(&orig.body);
            }
            let mut merged_specs = orig.specs.clone();
            merged_specs.extend(pf.decl.specs.clone());
            pf.decl.specs = merged_specs;
        }
    }
}

fn refine_methods(
    ctx: &mut ResolverCtx,
    pending: &mut PendingUnits,
    child_mod: usize,
    is_replaces: bool,
    ancestor_mods: &[usize],
    owner_names: &HashMap<DefId, String>,
) {
    let mut parent_methods: HashMap<(Option<String>, String), MethodDecl> = HashMap::new();
    for &anc in ancestor_mods.iter().rev() {
        for m in &pending.methods {
            if m.mod_idx == anc
                && let Some(n) = m.decl.name.as_ref()
            {
                let oname = m
                    .enclosing_datatype
                    .and_then(|id| owner_names.get(&id).cloned());
                parent_methods.insert((oname, n.name.clone()), m.decl.clone());
            }
        }
    }
    let mut method_infos: Vec<(DefId, crate::model::scope::RefinedMethodInfo)> = Vec::new();
    for pm in &mut pending.methods {
        if pm.mod_idx != child_mod {
            continue;
        }
        let Some(name) = pm.decl.name.as_ref().map(|n| n.name.clone()) else {
            continue;
        };
        let key = (
            pm.enclosing_datatype
                .and_then(|id| owner_names.get(&id).cloned()),
            name.clone(),
        );
        let Some(orig) = parent_methods.get(&key) else {
            continue;
        };
        if orig.body.is_some() && pm.decl.body.is_some() && !pm.decl.is_refining {
            pending.pre_validation_diags.push((
                pm.decl.span,
                format!("member '{name}' already has a body in the refined module"),
            ));
        }
        if pm.decl.specs.iter().any(|s| {
            matches!(
                s,
                bayleaf_syntax::SpecClause::Requires { .. }
                    | bayleaf_syntax::SpecClause::Modifies { .. }
            )
        }) {
            pending.pre_validation_diags.push((
                pm.decl.span,
                "a refining method is not allowed to add preconditions or modifies clauses"
                    .to_owned(),
            ));
        }
        let params_match = pm.decl.params.is_empty()
            || (pm.decl.params.len() == orig.params.len()
                && pm.decl.params.iter().zip(&orig.params).all(|(a, b)| {
                    a.name.as_ref().map(|i| &i.name) == b.name.as_ref().map(|i| &i.name)
                }));
        let returns_match = pm.decl.returns.is_empty()
            || (pm.decl.returns.len() == orig.returns.len()
                && pm.decl.returns.iter().zip(&orig.returns).all(|(a, b)| {
                    a.name.as_ref().map(|i| &i.name) == b.name.as_ref().map(|i| &i.name)
                }));
        if !(pm.decl.is_refining
            || (!is_replaces
                && (pm.enclosing_datatype.is_none() || orig.body.is_none())
                && params_match
                && returns_match))
        {
            continue;
        }
        if orig.body.is_some()
            && let Some(child_blk) = &pm.decl.body
        {
            method_infos.push((
                pm.id,
                build_refined_method_info(
                    child_blk,
                    orig,
                    pm.enclosing_datatype,
                    ancestor_mods,
                    owner_names,
                    &pending.classes,
                    &pending.traits,
                ),
            ));
        }
        merge_refined_method_decl(&mut pm.decl, orig);
    }
    for (mid, info) in method_infos {
        if info.is_body_skeleton
            && let Some(m) = ctx.program.methods.iter_mut().find(|m| m.id == mid)
        {
            m.refined_own_body_span = Some(info.child_own_body_span);
        }
        ctx.refined_method_info.entry(mid).or_insert(info);
    }
}

fn build_refined_method_info(
    child_blk: &bayleaf_syntax::BlockStmt,
    orig: &MethodDecl,
    enclosing_datatype: Option<DefId>,
    ancestor_mods: &[usize],
    owner_names: &HashMap<DefId, String>,
    classes: &[PendingClass],
    traits: &[PendingTrait],
) -> crate::model::scope::RefinedMethodInfo {
    let mut inherited_var_names = HashSet::new();
    if block_has_skeleton(child_blk) {
        for r in &orig.returns {
            if let Some(rn) = &r.name {
                inherited_var_names.insert(rn.name.clone());
            }
        }
        if let Some(orig_blk) = &orig.body {
            collect_ast_var_decl_names(&orig_blk.stmts, &mut inherited_var_names);
        }
    }
    let mut parent_fields = HashSet::new();
    if let Some(oname) = enclosing_datatype.and_then(|id| owner_names.get(&id)) {
        for pc in classes {
            if ancestor_mods.contains(&pc.mod_idx) && pc.decl.name.name == *oname {
                for (fld, _, _) in &pc.fields {
                    for (fname, _) in &fld.names {
                        parent_fields.insert(fname.name.clone());
                    }
                }
            }
        }
        for pt in traits {
            if ancestor_mods.contains(&pt.mod_idx) && pt.decl.name.name == *oname {
                for (fld, _, _) in &pt.fields {
                    for (fname, _) in &fld.names {
                        parent_fields.insert(fname.name.clone());
                    }
                }
            }
        }
    }
    crate::model::scope::RefinedMethodInfo {
        child_own_body_span: child_blk.span,
        is_body_skeleton: orig.body.is_some() && block_has_skeleton(child_blk),
        parent_vars: inherited_var_names,
        parent_fields,
    }
}

fn merge_refined_method_decl(child: &mut MethodDecl, orig: &MethodDecl) {
    if child.params.is_empty() {
        child.params.clone_from(&orig.params);
    }
    if child.returns.is_empty() {
        child.returns.clone_from(&orig.returns);
    }
    if child.type_params.is_empty() {
        child.type_params.clone_from(&orig.type_params);
    }
    if child.body.is_none() {
        child.body.clone_from(&orig.body);
    } else if let (Some(child_blk), Some(orig_blk)) = (&mut child.body, &orig.body)
        && block_has_skeleton(child_blk)
    {
        merge_skeleton_block(child_blk, orig_blk);
    }
    child.specs = merge_refined_specs(&orig.specs, &child.specs);
}

fn check_refinement_redeclarations(
    pending: &mut PendingUnits,
    child_mod: usize,
    ancestor_mods: &[usize],
) {
    let parent_synonyms: HashSet<String> = pending
        .types
        .iter()
        .filter(|pt| {
            ancestor_mods.contains(&pt.mod_idx)
                && matches!(pt.decl.rhs, Some(TypeSynonymRhs::Synonym(_)))
        })
        .map(|pt| pt.decl.name.name.clone())
        .collect();
    for pt in &pending.types {
        if pt.mod_idx == child_mod
            && matches!(pt.decl.rhs, Some(TypeSynonymRhs::Synonym(_)))
            && parent_synonyms.contains(&pt.decl.name.name)
        {
            pending.pre_validation_diags.push((
                pt.decl.span,
                format!(
                    "a type synonym ({}) is not allowed to replace a type synonym from the refined module",
                    pt.decl.name.name
                ),
            ));
        }
    }
    let parent_newtype_names: HashSet<String> = pending
        .newtypes
        .iter()
        .filter(|pn| ancestor_mods.contains(&pn.mod_idx))
        .map(|pn| pn.decl.name.name.clone())
        .collect();
    for pn in &pending.newtypes {
        if pn.mod_idx == child_mod
            && !pn.decl.is_refining
            && parent_newtype_names.contains(&pn.decl.name.name)
        {
            pending.pre_validation_diags.push((
                pn.decl.span,
                format!(
                    "to redeclare and refine declaration '{}' from parent module, you must use refining notation",
                    pn.decl.name.name
                ),
            ));
        }
    }
}

fn extend_unique_ids(dst: &mut Vec<DefId>, src: &[DefId]) {
    for &id in src {
        if !dst.contains(&id) {
            dst.push(id);
        }
    }
}

fn inherit_refined_class_members(
    ctx: &mut ResolverCtx,
    child_mod: usize,
    pc: &PendingClass,
    orig: &PendingClass,
    pending_functions: &mut Vec<PendingFunction>,
) {
    let existing_fn_names: HashSet<String> = pending_functions
        .iter()
        .filter(|pf| pf.enclosing_datatype == Some(pc.id))
        .map(|pf| pf.decl.name.name.clone())
        .collect();
    let orig_pfs: Vec<PendingFunction> = pending_functions
        .iter()
        .filter(|pf| {
            pf.enclosing_datatype == Some(orig.id)
                && !existing_fn_names.contains(&pf.decl.name.name)
        })
        .cloned()
        .collect();
    let child_mod_path = ctx.modules[child_mod].path.clone();
    for orig_pf in orig_pfs {
        let Some(orig_f_hir) = ctx.function(orig_pf.id).cloned() else {
            continue;
        };
        let new_id = ctx.alloc_def();
        let mut cloned_decl = orig_pf.decl;
        cloned_decl.is_refining = false;
        let (tp_hirs, tp_map) = build_type_params(ctx, &cloned_decl.type_params);
        let boogie_name = make_boogie_name(
            &child_mod_path,
            Some(&pc.decl.name.name),
            &cloned_decl.name.name,
        );
        let full_name = format!("{}.{}", pc.decl.name.name, cloned_decl.name.name);
        push_function_to_owner(ctx, pc.id, new_id);
        ctx.push_function(FunctionHir {
            id: new_id,
            module_path: child_mod_path.clone(),
            name: orig_f_hir.name,
            full_name,
            boogie_name,
            enclosing_datatype: Some(pc.id),
            is_static: orig_f_hir.is_static,
            kind: orig_f_hir.kind,
            is_ghost: orig_f_hir.is_ghost,
            is_opaque: orig_f_hir.is_opaque,
            is_abstemious: orig_f_hir.is_abstemious,
            is_axiom: orig_f_hir.is_axiom,
            is_concurrent: orig_f_hir.is_concurrent,
            verify_disabled: orig_f_hir.verify_disabled,
            is_recursive: false,
            scc_id: None,
            fuel: orig_f_hir.fuel,
            resource_limit: orig_f_hir.resource_limit,
            time_limit: orig_f_hir.time_limit,
            auto_reveal_depth: orig_f_hir.auto_reveal_depth,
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
            decreases: Vec::new(),
            has_explicit_decreases: false,
            body: None,
            by_method: None,
            file_id: orig_f_hir.file_id,
            is_included: orig_f_hir.is_included,
            span: orig_f_hir.span,
        });
        pending_functions.push(PendingFunction {
            id: new_id,
            mod_idx: child_mod,
            enclosing_datatype: Some(pc.id),
            type_param_map: tp_map,
            decl: cloned_decl,
        });
    }
    let existing_child_fn_names: HashSet<String> =
        ctx.class_decl(pc.id).map_or_else(HashSet::new, |c| {
            c.functions
                .iter()
                .filter_map(|fid| ctx.function(*fid).map(|f| f.name.clone()))
                .collect()
        });
    if let Some(orig_hir) = ctx.class_decl(orig.id).cloned() {
        let extra_fids: Vec<DefId> = orig_hir
            .functions
            .into_iter()
            .filter(|&fid| {
                ctx.function(fid)
                    .is_none_or(|f| !existing_child_fn_names.contains(&f.name))
            })
            .collect();
        if let Some(child_hir) = ctx.program.classes.iter_mut().find(|c| c.id == pc.id) {
            extend_unique_ids(&mut child_hir.consts, &orig_hir.consts);
            extend_unique_ids(&mut child_hir.functions, &extra_fids);
            extend_unique_ids(&mut child_hir.methods, &orig_hir.methods);
        }
    }
}

fn refine_classes(
    ctx: &mut ResolverCtx,
    pending: &mut PendingUnits,
    child_mod: usize,
    ancestor_mods: &[usize],
) {
    let mut parent_classes_map: HashMap<String, PendingClass> = HashMap::new();
    for &anc in ancestor_mods.iter().rev() {
        for c in &pending.classes {
            if c.mod_idx == anc {
                parent_classes_map.insert(c.decl.name.name.clone(), c.clone());
            }
        }
    }
    let parent_classes: Vec<PendingClass> = parent_classes_map.into_values().collect();
    for pc in &mut pending.classes {
        if pc.mod_idx == child_mod
            && pc.decl.is_refining
            && let Some(orig) = parent_classes
                .iter()
                .find(|c| c.decl.name.name == pc.decl.name.name)
        {
            if pc.type_param_map.is_empty() && !orig.type_param_map.is_empty() {
                let tps = ctx
                    .class_decl(orig.id)
                    .map_or_else(Vec::new, |c| c.type_params.clone());
                pc.type_param_map = orig.type_param_map.clone();
                if let Some(ch) = ctx.program.classes.iter_mut().find(|c| c.id == pc.id) {
                    ch.type_params = tps;
                }
            }
            for a in &orig.decl.attrs {
                if !has_attr(&pc.decl.attrs, &a.name) {
                    pc.decl.attrs.push(a.clone());
                }
            }
            ctx.program.refined_type_parents.insert(pc.id, orig.id);
            let existing_fields: HashSet<String> = pc
                .fields
                .iter()
                .flat_map(|(f, _, _)| f.names.iter().map(|(n, _)| n.name.clone()))
                .collect();
            for (fld, fid, inc) in &orig.fields {
                if !fld
                    .names
                    .iter()
                    .all(|(n, _)| existing_fields.contains(&n.name))
                {
                    pc.fields.push((fld.clone(), *fid, *inc));
                }
            }
            if pc.decl.extends.is_empty() {
                pc.decl.extends = orig.decl.extends.clone();
            }
            inherit_refined_class_members(ctx, child_mod, pc, orig, &mut pending.functions);
        }
    }
}

fn refine_datatypes(
    ctx: &mut ResolverCtx,
    pending: &mut PendingUnits,
    child_mod: usize,
    ancestor_mods: &[usize],
) {
    let mut parent_dts_map: HashMap<String, PendingDatatype> = HashMap::new();
    for &anc in ancestor_mods.iter().rev() {
        for d in &pending.datatypes {
            if d.mod_idx == anc {
                parent_dts_map.insert(d.decl.name.name.clone(), d.clone());
            }
        }
    }
    let parent_dts: Vec<PendingDatatype> = parent_dts_map.into_values().collect();
    for pd in &mut pending.datatypes {
        if pd.mod_idx == child_mod
            && pd.decl.is_refining
            && let Some(orig) = parent_dts
                .iter()
                .find(|d| d.decl.name.name == pd.decl.name.name)
        {
            ctx.program.refined_type_parents.insert(pd.id, orig.id);
            if pd.type_param_map.is_empty() && !orig.type_param_map.is_empty() {
                let tps = ctx
                    .datatype(orig.id)
                    .map_or_else(Vec::new, |d| d.type_params.clone());
                pd.type_param_map = orig.type_param_map.clone();
                if let Some(dt) = ctx.program.datatypes.iter_mut().find(|d| d.id == pd.id) {
                    dt.type_params = tps;
                }
            }
            if pd.decl.ctors.is_empty() && !orig.decl.ctors.is_empty() {
                pd.decl.ctors = orig.decl.ctors.clone();
                for (cidx, c) in pd.decl.ctors.iter().enumerate() {
                    ctx.modules[child_mod].insert_value(
                        c.name.name.clone(),
                        ValueDef::DatatypeCtor {
                            datatype: pd.id,
                            ctor_idx: cidx,
                            ambiguous: false,
                        },
                    );
                }
            }
            if pd.decl.extends.is_empty() {
                pd.decl.extends = orig.decl.extends.clone();
            }
            if let (Some(orig_hir), Some(child_hir)) = (
                ctx.datatype(orig.id).cloned(),
                ctx.program.datatypes.iter_mut().find(|d| d.id == pd.id),
            ) {
                extend_unique_ids(&mut child_hir.consts, &orig_hir.consts);
                extend_unique_ids(&mut child_hir.functions, &orig_hir.functions);
                extend_unique_ids(&mut child_hir.methods, &orig_hir.methods);
            }
        }
    }
}

fn refine_newtypes(
    ctx: &mut ResolverCtx,
    pending: &mut PendingUnits,
    child_mod: usize,
    ancestor_mods: &[usize],
) {
    let mut parent_newtypes_map: HashMap<String, PendingNewtype> = HashMap::new();
    for &anc in ancestor_mods.iter().rev() {
        for n in &pending.newtypes {
            if n.mod_idx == anc {
                parent_newtypes_map.insert(n.decl.name.name.clone(), n.clone());
            }
        }
    }
    let parent_newtypes: Vec<PendingNewtype> = parent_newtypes_map.into_values().collect();
    for pn in &mut pending.newtypes {
        if pn.mod_idx == child_mod
            && pn.decl.is_refining
            && let Some(orig) = parent_newtypes
                .iter()
                .find(|n| n.decl.name.name == pn.decl.name.name)
        {
            ctx.program.refined_type_parents.insert(pn.id, orig.id);
            if pn.decl.base.is_none() {
                pn.decl.base = orig.decl.base.clone();
            }
            if pn.decl.constraint.is_none() {
                pn.decl.constraint = orig.decl.constraint.clone();
                pn.decl.constraint_binder = orig.decl.constraint_binder.clone();
            }
            if pn.decl.extends.is_empty() {
                pn.decl.extends = orig.decl.extends.clone();
            }
            if pn.decl.witness.is_none() {
                pn.decl.witness = orig.decl.witness.clone();
            }
            let orig_hir = ctx.newtype(orig.id).cloned();
            let allocated_binder = if let Some(b) = pn.decl.constraint_binder.clone()
                && let Some(child_base) = ctx
                    .newtype(pn.id)
                    .filter(|n| n.binder.is_none())
                    .map(|n| n.base.clone())
            {
                Some(VarDeclHir {
                    id: ctx.alloc_local(),
                    name: b.name,
                    ty: child_base,
                    is_ghost: false,
                    is_assumption: false,
                    is_new: false,
                    is_older: false,
                    default: None,
                    span: b.span,
                })
            } else {
                None
            };
            if let (Some(orig_hir), Some(child_hir)) = (
                orig_hir,
                ctx.program.newtypes.iter_mut().find(|n| n.id == pn.id),
            ) {
                if child_hir.binder.is_none() {
                    child_hir.binder = allocated_binder;
                }
                extend_unique_ids(&mut child_hir.consts, &orig_hir.consts);
                extend_unique_ids(&mut child_hir.functions, &orig_hir.functions);
                extend_unique_ids(&mut child_hir.methods, &orig_hir.methods);
            }
        }
    }
}

fn refine_traits(
    ctx: &mut ResolverCtx,
    pending: &mut PendingUnits,
    child_mod: usize,
    ancestor_mods: &[usize],
) {
    let mut parent_traits_map: HashMap<String, PendingTrait> = HashMap::new();
    for &anc in ancestor_mods.iter().rev() {
        for t in &pending.traits {
            if t.mod_idx == anc {
                parent_traits_map.insert(t.decl.name.name.clone(), t.clone());
            }
        }
    }
    let parent_traits: Vec<PendingTrait> = parent_traits_map.into_values().collect();
    for pt in &mut pending.traits {
        if pt.mod_idx == child_mod
            && pt.decl.is_refining
            && let Some(orig) = parent_traits
                .iter()
                .find(|t| t.decl.name.name == pt.decl.name.name)
        {
            if pt.type_param_map.is_empty() && !orig.type_param_map.is_empty() {
                let tps = ctx
                    .trait_decl(orig.id)
                    .map_or_else(Vec::new, |t| t.type_params.clone());
                pt.type_param_map = orig.type_param_map.clone();
                if let Some(tr) = ctx.program.traits.iter_mut().find(|t| t.id == pt.id) {
                    tr.type_params = tps;
                }
            }
            ctx.program.refined_type_parents.insert(pt.id, orig.id);
            let existing_fields: HashSet<String> = pt
                .fields
                .iter()
                .flat_map(|(f, _, _)| f.names.iter().map(|(n, _)| n.name.clone()))
                .collect();
            for (fld, fid, inc) in &orig.fields {
                if !fld
                    .names
                    .iter()
                    .all(|(n, _)| existing_fields.contains(&n.name))
                {
                    pt.fields.push((fld.clone(), *fid, *inc));
                }
            }
            if pt.decl.extends.is_empty() {
                pt.decl.extends = orig.decl.extends.clone();
            }
            if let (Some(orig_hir), Some(child_hir)) = (
                ctx.trait_decl(orig.id).cloned(),
                ctx.program.traits.iter_mut().find(|t| t.id == pt.id),
            ) {
                extend_unique_ids(&mut child_hir.consts, &orig_hir.consts);
                extend_unique_ids(&mut child_hir.functions, &orig_hir.functions);
                extend_unique_ids(&mut child_hir.methods, &orig_hir.methods);
            }
        }
    }
}

fn find_child_type_by_name(pending: &PendingUnits, child_mod: usize, pname: &str) -> Option<DefId> {
    pending
        .opaques
        .iter()
        .find(|po| po.mod_idx == child_mod && po.decl.name.name == pname)
        .map(|po| po.id)
        .or_else(|| {
            pending
                .datatypes
                .iter()
                .find(|pd| pd.mod_idx == child_mod && pd.decl.name.name == pname)
                .map(|pd| pd.id)
        })
        .or_else(|| {
            pending
                .newtypes
                .iter()
                .find(|pn| pn.mod_idx == child_mod && pn.decl.name.name == pname)
                .map(|pn| pn.id)
        })
        .or_else(|| {
            pending
                .classes
                .iter()
                .find(|pc| pc.mod_idx == child_mod && pc.decl.name.name == pname)
                .map(|pc| pc.id)
        })
        .or_else(|| {
            pending
                .traits
                .iter()
                .find(|pt| pt.mod_idx == child_mod && pt.decl.name.name == pname)
                .map(|pt| pt.id)
        })
}

fn owner_member_slices(ctx: &ResolverCtx, owner: DefId) -> (&[DefId], &[DefId], &[DefId]) {
    ctx.opaque(owner)
        .map(|o| {
            (
                o.consts.as_slice(),
                o.functions.as_slice(),
                o.methods.as_slice(),
            )
        })
        .or_else(|| {
            ctx.datatype(owner).map(|d| {
                (
                    d.consts.as_slice(),
                    d.functions.as_slice(),
                    d.methods.as_slice(),
                )
            })
        })
        .or_else(|| {
            ctx.newtype(owner).map(|n| {
                (
                    n.consts.as_slice(),
                    n.functions.as_slice(),
                    n.methods.as_slice(),
                )
            })
        })
        .or_else(|| {
            ctx.class_decl(owner).map(|c| {
                (
                    c.consts.as_slice(),
                    c.functions.as_slice(),
                    c.methods.as_slice(),
                )
            })
        })
        .or_else(|| {
            ctx.trait_decl(owner).map(|t| {
                (
                    t.consts.as_slice(),
                    t.functions.as_slice(),
                    t.methods.as_slice(),
                )
            })
        })
        .unwrap_or((&[], &[], &[]))
}

fn append_owner_members(
    ctx: &mut ResolverCtx,
    owner: DefId,
    consts: &[DefId],
    fns: &[DefId],
    methods: &[DefId],
) {
    if let Some(h) = ctx.program.opaques.iter_mut().find(|o| o.id == owner) {
        extend_unique_ids(&mut h.consts, consts);
        extend_unique_ids(&mut h.functions, fns);
        extend_unique_ids(&mut h.methods, methods);
    } else if let Some(h) = ctx.program.datatypes.iter_mut().find(|d| d.id == owner) {
        extend_unique_ids(&mut h.consts, consts);
        extend_unique_ids(&mut h.functions, fns);
        extend_unique_ids(&mut h.methods, methods);
    } else if let Some(h) = ctx.program.newtypes.iter_mut().find(|n| n.id == owner) {
        extend_unique_ids(&mut h.consts, consts);
        extend_unique_ids(&mut h.functions, fns);
        extend_unique_ids(&mut h.methods, methods);
    } else if let Some(h) = ctx.program.classes.iter_mut().find(|c| c.id == owner) {
        extend_unique_ids(&mut h.consts, consts);
        extend_unique_ids(&mut h.functions, fns);
        extend_unique_ids(&mut h.methods, methods);
    } else if let Some(h) = ctx.program.traits.iter_mut().find(|t| t.id == owner) {
        extend_unique_ids(&mut h.consts, consts);
        extend_unique_ids(&mut h.functions, fns);
        extend_unique_ids(&mut h.methods, methods);
    }
}

fn refine_opaque_implementations(
    ctx: &mut ResolverCtx,
    pending: &PendingUnits,
    child_mod: usize,
    parent_mod: usize,
) {
    let parent_opaques: Vec<(String, DefId)> = pending
        .opaques
        .iter()
        .filter(|po| po.mod_idx == parent_mod)
        .map(|po| (po.decl.name.name.clone(), po.id))
        .collect();
    for (pname, orig_id) in parent_opaques {
        let Some(orig_hir) = ctx.opaque(orig_id).cloned() else {
            continue;
        };
        let Some(child_id) = find_child_type_by_name(pending, child_mod, &pname) else {
            continue;
        };
        ctx.program.refined_type_parents.insert(child_id, orig_id);

        let (cids, fids, mids) = owner_member_slices(ctx, child_id);
        let existing_const_names: HashSet<String> = cids
            .iter()
            .filter_map(|cid| ctx.const_decl(*cid).map(|c| c.name.clone()))
            .collect();
        let existing_fn_names: HashSet<String> = fids
            .iter()
            .filter_map(|fid| ctx.function(*fid).map(|f| f.name.clone()))
            .collect();
        let existing_method_names: HashSet<String> = mids
            .iter()
            .filter_map(|mid| ctx.method(*mid).map(|m| m.name.clone()))
            .collect();

        let new_consts: Vec<DefId> = orig_hir
            .consts
            .iter()
            .copied()
            .filter(|cid| {
                ctx.const_decl(*cid)
                    .is_some_and(|c| !existing_const_names.contains(&c.name))
            })
            .collect();
        let new_fns: Vec<DefId> = orig_hir
            .functions
            .iter()
            .copied()
            .filter(|fid| {
                ctx.function(*fid)
                    .is_some_and(|f| !existing_fn_names.contains(&f.name))
            })
            .collect();
        let new_methods: Vec<DefId> = orig_hir
            .methods
            .iter()
            .copied()
            .filter(|mid| {
                ctx.method(*mid)
                    .is_some_and(|m| !existing_method_names.contains(&m.name))
            })
            .collect();
        append_owner_members(ctx, child_id, &new_consts, &new_fns, &new_methods);
    }
}

fn clone_inherited_module_members(
    ctx: &mut ResolverCtx,
    pending: &mut PendingUnits,
    child_mod_idx: usize,
    ancestor_mods: &[usize],
) {
    let child_mod_path = ctx.modules[child_mod_idx].path.clone();
    clone_inherited_module_functions(ctx, pending, child_mod_idx, ancestor_mods, &child_mod_path);
    clone_inherited_module_methods(ctx, pending, child_mod_idx, ancestor_mods, &child_mod_path);
}

fn clone_inherited_module_functions(
    ctx: &mut ResolverCtx,
    pending: &mut PendingUnits,
    child_mod_idx: usize,
    ancestor_mods: &[usize],
    child_mod_path: &[String],
) {
    let existing_fn_names: HashSet<String> = pending
        .functions
        .iter()
        .filter(|pf| pf.mod_idx == child_mod_idx && pf.enclosing_datatype.is_none())
        .map(|pf| pf.decl.name.name.clone())
        .collect();
    let mut anc_fns: HashMap<String, PendingFunction> = HashMap::new();
    for &anc in ancestor_mods.iter().rev() {
        for pf in &pending.functions {
            if pf.mod_idx == anc
                && pf.enclosing_datatype.is_none()
                && !existing_fn_names.contains(&pf.decl.name.name)
            {
                anc_fns.insert(pf.decl.name.name.clone(), pf.clone());
            }
        }
    }
    for (_, orig_pf) in anc_fns {
        let Some(orig_f_hir) = ctx.function(orig_pf.id).cloned() else {
            continue;
        };
        let new_id = ctx.alloc_def();
        let mut cloned_decl = orig_pf.decl;
        cloned_decl.is_refining = false;
        let (tp_hirs, tp_map) = build_type_params(ctx, &cloned_decl.type_params);
        let boogie_name = make_boogie_name(child_mod_path, None, &orig_f_hir.name);
        ctx.push_function(FunctionHir {
            id: new_id,
            module_path: child_mod_path.to_vec(),
            name: orig_f_hir.name.clone(),
            full_name: orig_f_hir.name.clone(),
            boogie_name,
            enclosing_datatype: None,
            is_static: orig_f_hir.is_static,
            kind: orig_f_hir.kind,
            is_ghost: orig_f_hir.is_ghost,
            is_opaque: orig_f_hir.is_opaque,
            is_abstemious: orig_f_hir.is_abstemious,
            is_axiom: orig_f_hir.is_axiom,
            is_concurrent: orig_f_hir.is_concurrent,
            verify_disabled: orig_f_hir.verify_disabled,
            is_recursive: false,
            scc_id: None,
            fuel: orig_f_hir.fuel,
            resource_limit: orig_f_hir.resource_limit,
            time_limit: orig_f_hir.time_limit,
            auto_reveal_depth: orig_f_hir.auto_reveal_depth,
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
            decreases: Vec::new(),
            has_explicit_decreases: false,
            body: None,
            by_method: None,
            file_id: orig_f_hir.file_id,
            is_included: orig_f_hir.is_included,
            span: orig_f_hir.span,
        });
        pending.functions.push(PendingFunction {
            id: new_id,
            mod_idx: child_mod_idx,
            enclosing_datatype: None,
            type_param_map: tp_map,
            decl: cloned_decl,
        });
        ctx.modules[child_mod_idx]
            .values
            .insert(orig_f_hir.name, ValueDef::Function(new_id));
    }
}

fn clone_inherited_module_methods(
    ctx: &mut ResolverCtx,
    pending: &mut PendingUnits,
    child_mod_idx: usize,
    ancestor_mods: &[usize],
    child_mod_path: &[String],
) {
    let existing_m_names: HashSet<String> = pending
        .methods
        .iter()
        .filter(|pm| pm.mod_idx == child_mod_idx && pm.enclosing_datatype.is_none())
        .filter_map(|pm| pm.decl.name.as_ref().map(|n| n.name.clone()))
        .collect();
    let mut anc_methods: HashMap<String, PendingMethod> = HashMap::new();
    for &anc in ancestor_mods.iter().rev() {
        for pm in &pending.methods {
            if pm.mod_idx == anc
                && pm.enclosing_datatype.is_none()
                && let Some(mname) = pm.decl.name.as_ref().map(|n| &n.name)
                && !existing_m_names.contains(mname)
            {
                anc_methods.insert(mname.clone(), pm.clone());
            }
        }
    }
    for (_, orig_pm) in anc_methods {
        let Some(orig_m_hir) = ctx.method(orig_pm.id).cloned() else {
            continue;
        };
        let new_id = ctx.alloc_def();
        let mut cloned_decl = orig_pm.decl;
        cloned_decl.is_refining = false;
        let (tp_hirs, tp_map) = build_type_params(ctx, &cloned_decl.type_params);
        let boogie_name = make_boogie_name(child_mod_path, None, &orig_m_hir.name);
        ctx.push_method(MethodHir {
            id: new_id,
            module_path: child_mod_path.to_vec(),
            name: orig_m_hir.name.clone(),
            full_name: orig_m_hir.name.clone(),
            boogie_name,
            enclosing_datatype: None,
            is_static: orig_m_hir.is_static,
            kind: orig_m_hir.kind,
            is_ghost: orig_m_hir.is_ghost,
            is_test: orig_m_hir.is_test,
            is_opaque: orig_m_hir.is_opaque,
            is_axiom: orig_m_hir.is_axiom,
            is_concurrent: orig_m_hir.is_concurrent,
            verify_disabled: orig_m_hir.verify_disabled,
            is_recursive: false,
            scc_id: None,
            induction_disabled: orig_m_hir.induction_disabled,
            induction_vars: Vec::new(),
            resource_limit: orig_m_hir.resource_limit,
            time_limit: orig_m_hir.time_limit,
            auto_reveal_depth: orig_m_hir.auto_reveal_depth,
            type_params: tp_hirs,
            k_param: None,
            this_param: None,
            params: Vec::new(),
            returns: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            reads: Vec::new(),
            has_explicit_reads: false,
            reads_star: false,
            modifies: Vec::new(),
            decreases: Vec::new(),
            has_explicit_decreases: false,
            body: None,
            refined_own_body_span: None,
            file_id: orig_m_hir.file_id,
            is_included: orig_m_hir.is_included,
            span: orig_m_hir.span,
        });
        pending.methods.push(PendingMethod {
            id: new_id,
            mod_idx: child_mod_idx,
            enclosing_datatype: None,
            type_param_map: tp_map,
            decl: cloned_decl,
        });
        ctx.modules[child_mod_idx]
            .values
            .insert(orig_m_hir.name, ValueDef::Method(new_id));
    }
}

fn merge_refined_specs(
    parent_specs: &[bayleaf_syntax::SpecClause],
    child_specs: &[bayleaf_syntax::SpecClause],
) -> Vec<bayleaf_syntax::SpecClause> {
    let child_has_decreases = child_specs
        .iter()
        .any(|s| matches!(s, bayleaf_syntax::SpecClause::Decreases { .. }));
    let mut merged: Vec<bayleaf_syntax::SpecClause> = parent_specs
        .iter()
        .filter(|s| {
            !(child_has_decreases
                && matches!(
                    s,
                    bayleaf_syntax::SpecClause::Decreases { items, .. }
                        if items
                            .iter()
                            .any(|item| matches!(item, bayleaf_syntax::DecreasesItem::Star(_)))
                ))
        })
        .cloned()
        .collect();
    merged.extend(child_specs.iter().cloned());
    merged
}

fn is_assert_skeleton(stmt: &bayleaf_syntax::Stmt) -> bool {
    matches!(
        stmt,
        bayleaf_syntax::Stmt::Assert {
            expr: bayleaf_syntax::Expr::Wildcard(_),
            ..
        }
    )
}

fn is_assume_skeleton(stmt: &bayleaf_syntax::Stmt) -> bool {
    matches!(
        stmt,
        bayleaf_syntax::Stmt::Assume {
            expr: bayleaf_syntax::Expr::Wildcard(_),
            ..
        }
    )
}

fn stmt_has_skeleton(stmt: &bayleaf_syntax::Stmt) -> bool {
    if is_assert_skeleton(stmt) || is_assume_skeleton(stmt) {
        return true;
    }
    match stmt {
        bayleaf_syntax::Stmt::Skeleton(_) | bayleaf_syntax::Stmt::New(_) => true,
        bayleaf_syntax::Stmt::Block(b) => block_has_skeleton(b),
        bayleaf_syntax::Stmt::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            matches!(cond, Some(bayleaf_syntax::Expr::Wildcard(_)))
                || block_has_skeleton(then_branch)
                || else_branch.as_deref().is_some_and(stmt_has_skeleton)
        }
        bayleaf_syntax::Stmt::IfCase { cases, .. } => cases
            .iter()
            .any(|(_, _, body, _)| body.iter().any(stmt_has_skeleton)),
        bayleaf_syntax::Stmt::While { body, .. } | bayleaf_syntax::Stmt::For { body, .. } => {
            body.as_ref().is_some_and(block_has_skeleton)
        }
        _ => false,
    }
}

fn block_has_skeleton(blk: &bayleaf_syntax::BlockStmt) -> bool {
    blk.stmts.iter().any(stmt_has_skeleton)
}

fn merge_skeleton_stmt(child: &mut bayleaf_syntax::Stmt, parent: &bayleaf_syntax::Stmt) {
    match (child, parent) {
        (bayleaf_syntax::Stmt::Block(cb), bayleaf_syntax::Stmt::Block(pb)) => {
            merge_skeleton_block(cb, pb);
        }
        (
            bayleaf_syntax::Stmt::If {
                cond: cc,
                then_branch: ct,
                else_branch: ce,
                ..
            },
            bayleaf_syntax::Stmt::If {
                cond: pc,
                then_branch: pt,
                else_branch: pe,
                ..
            },
        ) => {
            if cc.is_none() || matches!(cc, Some(bayleaf_syntax::Expr::Wildcard(_))) {
                cc.clone_from(pc);
            }
            merge_skeleton_block(ct, pt);
            if let (Some(ce_s), Some(pe_s)) = (ce.as_deref_mut(), pe.as_deref()) {
                merge_skeleton_stmt(ce_s, pe_s);
            } else if ce.is_none() {
                ce.clone_from(pe);
            }
        }
        (
            bayleaf_syntax::Stmt::While {
                cond: cc,
                specs: cs,
                body: cb,
                ..
            },
            bayleaf_syntax::Stmt::While {
                cond: pc,
                specs: ps,
                body: pb,
                ..
            },
        ) => {
            if cc.is_none() || matches!(cc, Some(bayleaf_syntax::Expr::Wildcard(_))) {
                cc.clone_from(pc);
            }
            *cs = merge_refined_specs(ps, cs);
            if let (Some(cb_blk), Some(pb_blk)) = (cb.as_mut(), pb.as_ref()) {
                merge_skeleton_block(cb_blk, pb_blk);
            } else if cb.is_none() {
                cb.clone_from(pb);
            }
        }
        _ => {}
    }
}

fn is_control_match(a: &bayleaf_syntax::Stmt, b: &bayleaf_syntax::Stmt) -> bool {
    matches!(
        (a, b),
        (
            bayleaf_syntax::Stmt::If { .. },
            bayleaf_syntax::Stmt::If { .. }
        ) | (
            bayleaf_syntax::Stmt::IfCase { .. },
            bayleaf_syntax::Stmt::IfCase { .. }
        ) | (
            bayleaf_syntax::Stmt::While { .. },
            bayleaf_syntax::Stmt::While { .. }
        ) | (
            bayleaf_syntax::Stmt::For { .. },
            bayleaf_syntax::Stmt::For { .. }
        )
    )
}

fn collect_ast_var_decl_names(stmts: &[bayleaf_syntax::Stmt], out: &mut HashSet<String>) {
    for stmt in stmts {
        match stmt {
            bayleaf_syntax::Stmt::Block(b)
            | bayleaf_syntax::Stmt::Opaque { body: b, .. }
            | bayleaf_syntax::Stmt::While { body: Some(b), .. }
            | bayleaf_syntax::Stmt::For { body: Some(b), .. }
            | bayleaf_syntax::Stmt::Modify { body: Some(b), .. } => {
                collect_ast_var_decl_names(&b.stmts, out);
            }
            bayleaf_syntax::Stmt::VarDecl { vars, .. } => {
                for v in vars {
                    out.insert(v.name.name.clone());
                }
            }
            bayleaf_syntax::Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                collect_ast_var_decl_names(&then_branch.stmts, out);
                if let Some(eb) = else_branch {
                    collect_ast_var_decl_names(std::slice::from_ref(eb.as_ref()), out);
                }
            }
            bayleaf_syntax::Stmt::IfCase { cases, .. } => {
                for (_, _, b, _) in cases {
                    collect_ast_var_decl_names(b, out);
                }
            }
            bayleaf_syntax::Stmt::Match { cases, .. } => {
                for c in cases {
                    collect_ast_var_decl_names(&c.body, out);
                }
            }
            bayleaf_syntax::Stmt::Label { stmt, .. } => {
                collect_ast_var_decl_names(std::slice::from_ref(stmt.as_ref()), out);
            }
            _ => {}
        }
    }
}

fn merge_skeleton_block(child: &mut bayleaf_syntax::BlockStmt, parent: &bayleaf_syntax::BlockStmt) {
    if let Some(c_new) = child
        .stmts
        .iter()
        .position(|s| matches!(s, bayleaf_syntax::Stmt::New(_)))
        && let Some(p_new) = parent
            .stmts
            .iter()
            .position(|s| matches!(s, bayleaf_syntax::Stmt::New(_)))
    {
        let p_pre = &parent.stmts[..p_new];
        let p_post = &parent.stmts[p_new + 1..];
        let c_pre = &child.stmts[..c_new];
        let c_post = &child.stmts[c_new + 1..];
        let new_stmt = child.stmts[c_new].clone();
        let merged_pre = if c_pre.iter().any(stmt_has_skeleton) {
            merge_skeleton_stmts(c_pre, p_pre)
        } else {
            let mut v = p_pre.to_vec();
            v.extend(c_pre.iter().cloned());
            v
        };
        let merged_post = merge_skeleton_stmts(c_post, p_post);
        let mut out = merged_pre;
        out.push(new_stmt);
        out.extend(merged_post);
        child.stmts = out;
        return;
    }
    child.stmts = merge_skeleton_stmts(&child.stmts, &parent.stmts);
}

fn copy_parent_stmts_until(
    parent_stmts: &[bayleaf_syntax::Stmt],
    p_idx: &mut usize,
    end: usize,
    out: &mut Vec<bayleaf_syntax::Stmt>,
) {
    while *p_idx < end {
        let ps = &parent_stmts[*p_idx];
        if !matches!(ps, bayleaf_syntax::Stmt::Skeleton(_)) {
            out.push(ps.clone());
        }
        *p_idx += 1;
    }
}

fn merge_skeleton_stmts(
    child_stmts: &[bayleaf_syntax::Stmt],
    parent_stmts: &[bayleaf_syntax::Stmt],
) -> Vec<bayleaf_syntax::Stmt> {
    let mut out = Vec::with_capacity(child_stmts.len() + parent_stmts.len());
    let mut p_idx = 0_usize;
    let p_len = parent_stmts.len();
    for (idx, mut stmt) in child_stmts.iter().cloned().enumerate() {
        if matches!(stmt, bayleaf_syntax::Stmt::Skeleton(_)) {
            let next_non_skel = child_stmts.get(idx + 1..).and_then(|rest| {
                rest.iter()
                    .find(|s| !matches!(s, bayleaf_syntax::Stmt::Skeleton(_)))
            });
            let stop_at = next_non_skel.and_then(|next| {
                if is_assert_skeleton(next) {
                    (p_idx..p_len).find(|&j| {
                        matches!(
                            parent_stmts[j],
                            bayleaf_syntax::Stmt::Assume { .. }
                                | bayleaf_syntax::Stmt::Assert { .. }
                        )
                    })
                } else if is_assume_skeleton(next) {
                    (p_idx..p_len)
                        .find(|&j| matches!(parent_stmts[j], bayleaf_syntax::Stmt::Assume { .. }))
                } else if stmt_has_skeleton(next) {
                    (p_idx..p_len).find(|&j| is_control_match(next, &parent_stmts[j]))
                } else {
                    None
                }
            });
            copy_parent_stmts_until(parent_stmts, &mut p_idx, stop_at.unwrap_or(p_len), &mut out);
            continue;
        }
        if let bayleaf_syntax::Stmt::Assert {
            attrs,
            label,
            expr: bayleaf_syntax::Expr::Wildcard(_),
            by_block,
            span,
        } = &stmt
        {
            if let Some(pos) = (p_idx..p_len).find(|&j| {
                matches!(
                    parent_stmts[j],
                    bayleaf_syntax::Stmt::Assume { .. } | bayleaf_syntax::Stmt::Assert { .. }
                )
            }) {
                copy_parent_stmts_until(parent_stmts, &mut p_idx, pos, &mut out);
                let p_expr = match &parent_stmts[pos] {
                    bayleaf_syntax::Stmt::Assume { expr: p_expr, .. }
                    | bayleaf_syntax::Stmt::Assert { expr: p_expr, .. } => Some(p_expr),
                    _ => None,
                };
                if let Some(p_expr) = p_expr {
                    out.push(bayleaf_syntax::Stmt::Assert {
                        attrs: attrs.clone(),
                        label: label.clone(),
                        expr: p_expr.clone(),
                        by_block: by_block.clone(),
                        span: *span,
                    });
                    p_idx = pos + 1;
                    continue;
                }
            }
            out.push(stmt);
            continue;
        }
        if let bayleaf_syntax::Stmt::Assume {
            attrs,
            expr: bayleaf_syntax::Expr::Wildcard(_),
            span,
        } = &stmt
        {
            if let Some(pos) = (p_idx..p_len)
                .find(|&j| matches!(parent_stmts[j], bayleaf_syntax::Stmt::Assume { .. }))
            {
                copy_parent_stmts_until(parent_stmts, &mut p_idx, pos, &mut out);
                if let bayleaf_syntax::Stmt::Assume { expr: p_expr, .. } = &parent_stmts[pos] {
                    out.push(bayleaf_syntax::Stmt::Assume {
                        attrs: attrs.clone(),
                        expr: p_expr.clone(),
                        span: *span,
                    });
                    p_idx = pos + 1;
                    continue;
                }
            }
            out.push(stmt);
            continue;
        }
        if stmt_has_skeleton(&stmt)
            && let Some(pos) = (p_idx..p_len).find(|&j| is_control_match(&stmt, &parent_stmts[j]))
        {
            merge_skeleton_stmt(&mut stmt, &parent_stmts[pos]);
            p_idx = pos + 1;
        }
        out.push(stmt);
    }
    copy_parent_stmts_until(parent_stmts, &mut p_idx, p_len, &mut out);
    out
}

pub fn resolve_all_imports_and_exports(ctx: &mut ResolverCtx, pending: &mut PendingUnits) {
    let imports = pending.imports.clone();
    let (resolved_flags, pending_abstract_isolations) =
        resolve_imports_fixed_point(ctx, pending, &imports);

    report_unresolved_imports(ctx, &imports, &resolved_flags);
    apply_abstract_import_isolations(ctx, pending_abstract_isolations);

    // Precompute default export views for submodules accessed directly without an explicit import.
    let raw_mod_count = ctx.modules.len();
    for m in 0..raw_mod_count {
        if !ctx.modules[m].is_export_view && !ctx.modules[m].exports.is_empty() {
            let def_v = build_export_view_for_module_opt(ctx, m, &[], None);
            ctx.modules[m].default_export_view = Some(def_v);
        }
    }

    check_import_cycles(ctx, &imports);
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
                    build_export_view_for_module(ctx, target_idx, &set_names, imp.span)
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
                ctx.modules[*dest_mod].revealed_datatypes.extend(dec_dts);
                ctx.modules[*dest_mod].revealed_datatypes.extend(rev_dts);
            } else {
                let rev_dts = ctx.modules[view_idx].revealed_datatypes.clone();
                ctx.modules[*dest_mod].revealed_datatypes.extend(rev_dts);
            }
            resolved_flags[idx] = true;
            progress = true;
        }
        // Rebuild any export views if opened imports in a module grew during this pass.
        if progress {
            refresh_cached_export_views(ctx);
        } else {
            break;
        }
    }

    (resolved_flags, pending_abstract_isolations)
}

fn report_unresolved_imports(
    ctx: &mut ResolverCtx,
    imports: &[(usize, usize, ImportDecl)],
    resolved_flags: &[bool],
) {
    for (idx, (_, lookup_mod, imp)) in imports.iter().enumerate() {
        if !resolved_flags[idx] {
            let target_segs: Vec<String> = imp.target.iter().map(|i| i.name.clone()).collect();
            let missing_pos = find_first_missing_segment(ctx, *lookup_mod, &target_segs);
            let seg = target_segs
                .get(missing_pos.saturating_sub(1))
                .cloned()
                .unwrap_or_default();
            ctx.error(
                imp.span,
                format!(
                    "module {seg} does not exist (position {missing_pos} in path {})",
                    target_segs.join(".")
                ),
            );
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
        ctx.modules[dest_mod].revealed_datatypes.extend(rev_dts);
    }
}

fn find_first_missing_segment(ctx: &ResolverCtx, mod_idx: usize, segs: &[String]) -> usize {
    for len in 1..=segs.len() {
        if let Some(prefix) = segs.get(..len)
            && ctx.lookup_module_path(mod_idx, prefix).is_none()
        {
            return len;
        }
    }
    segs.len().max(1)
}

fn check_import_cycles(ctx: &mut ResolverCtx, imports: &[(usize, usize, ImportDecl)]) {
    let mut adj: BTreeMap<usize, Vec<(usize, Span)>> = BTreeMap::new();
    for (dest_mod, lookup_mod, imp) in imports {
        let target_segs: Vec<String> = imp.target.iter().map(|i| i.name.clone()).collect();
        if let Some(target_idx) = ctx.lookup_module_path(*lookup_mod, &target_segs) {
            adj.entry(*dest_mod)
                .or_default()
                .push((target_idx, imp.span));
        }
    }
    let mut state: HashMap<usize, u8> = HashMap::new();
    for &start in adj.keys() {
        detect_import_cycle_dfs(ctx, start, &adj, &mut state);
    }
}

fn detect_import_cycle_dfs(
    ctx: &mut ResolverCtx,
    node: usize,
    adj: &BTreeMap<usize, Vec<(usize, Span)>>,
    state: &mut HashMap<usize, u8>,
) {
    if state.get(&node).copied() == Some(2) {
        return;
    }
    state.insert(node, 1);
    if let Some(neighbors) = adj.get(&node) {
        for &(next, sp) in neighbors {
            if state.get(&next).copied() == Some(1) {
                let name = ctx.modules[next].path.join(".");
                ctx.error(sp, format!("module import cycle involving '{name}'"));
            } else if !state.contains_key(&next) {
                detect_import_cycle_dfs(ctx, next, adj, state);
            }
        }
    }
    state.insert(node, 2);
}

pub fn refresh_cached_export_views(ctx: &mut ResolverCtx) {
    let mod_count = ctx.modules.len();
    for mod_idx in 0..mod_count {
        if ctx.modules[mod_idx].exports.is_empty() {
            continue;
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
            for &((vm, fid), ref sig) in &fn_sigs_snapshot {
                if vm == view_idx {
                    ctx.export_fn_sigs
                        .entry((mod_idx, fid))
                        .or_insert_with(|| sig.clone());
                }
            }
        }
    }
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
    let mut combined_tp = pf
        .enclosing_datatype
        .map_or_else(HashMap::new, |eid| type_param_map_for_owner(pending, eid));
    combined_tp.extend(pf.type_param_map.clone());
    let mut params = Vec::with_capacity(pf.decl.params.len());
    for p in &pf.decl.params {
        let mut ty = match &p.ty {
            Some(t) => resolve_type_expr(ctx, view_idx, &combined_tp, t),
            None => ctx.unifier.fresh_proxy(),
        };
        if !osubst.is_empty() {
            ty = ty.substitute_opaques(osubst);
        }
        params.push(ty);
    }
    let mut ret_ty = match pf.decl.kind {
        FunctionKind::Predicate
        | FunctionKind::PredicateMethod
        | FunctionKind::LeastPredicate
        | FunctionKind::GreatestPredicate
        | FunctionKind::TwostatePredicate => Ty::Bool,
        _ => pf.decl.return_type.as_ref().map_or(Ty::Bool, |t| {
            resolve_type_expr(ctx, view_idx, &combined_tp, t)
        }),
    };
    if !osubst.is_empty() {
        ret_ty = ret_ty.substitute_opaques(osubst);
    }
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
    let mut combined_tp = pm
        .enclosing_datatype
        .map_or_else(HashMap::new, |eid| type_param_map_for_owner(pending, eid));
    combined_tp.extend(pm.type_param_map.clone());
    let mut params = Vec::with_capacity(pm.decl.params.len());
    for p in &pm.decl.params {
        let mut ty = match &p.ty {
            Some(t) => resolve_type_expr(ctx, view_idx, &combined_tp, t),
            None => ctx.unifier.fresh_proxy(),
        };
        if !osubst.is_empty() {
            ty = ty.substitute_opaques(osubst);
        }
        params.push(ty);
    }
    let mut rets = Vec::with_capacity(pm.decl.returns.len());
    for r in &pm.decl.returns {
        let mut ty = match &r.ty {
            Some(t) => resolve_type_expr(ctx, view_idx, &combined_tp, t),
            None => ctx.unifier.fresh_proxy(),
        };
        if !osubst.is_empty() {
            ty = ty.substitute_opaques(osubst);
        }
        rets.push(ty);
    }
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
    let mut ty = resolve_type_expr(ctx, view_idx, &owner_tp, te);
    if !osubst.is_empty() {
        ty = ty.substitute_opaques(osubst);
    }
    ctx.export_const_tys.insert((view_idx, cid), ty);
}

fn build_export_view_for_module(
    ctx: &mut ResolverCtx,
    target_mod: usize,
    requested_sets: &[String],
    imp_span: Span,
) -> usize {
    build_export_view_for_module_opt(ctx, target_mod, requested_sets, Some(imp_span))
}

fn isolate_abstract_import_view(ctx: &mut ResolverCtx, source_idx: usize) -> usize {
    let cloned = ctx.modules[source_idx].clone();
    let new_idx = ctx.modules.len();
    ctx.modules.push(crate::model::scope::ModuleScope {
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
    if !id_remap.is_empty() {
        let val_keys: Vec<String> = ctx.modules[new_idx].values.keys().cloned().collect();
        for vk in val_keys {
            if let Some(vd) = ctx.modules[new_idx].values.get_mut(&vk) {
                match vd {
                    ValueDef::DatatypeCtor { datatype, .. } => {
                        if let Some(&nid) = id_remap.get(datatype) {
                            *datatype = nid;
                        }
                    }
                    ValueDef::Overloaded(cands) => {
                        for c in cands {
                            if let ValueDef::DatatypeCtor { datatype, .. } = c
                                && let Some(&nid) = id_remap.get(datatype)
                            {
                                *datatype = nid;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    new_idx
}

fn build_export_view_for_module_opt(
    ctx: &mut ResolverCtx,
    target_mod: usize,
    requested_sets: &[String],
    imp_span: Option<Span>,
) -> usize {
    if let Some(&cached) = ctx.modules[target_mod]
        .cached_export_views
        .get(requested_sets)
    {
        return cached;
    }
    let view_idx = ctx.modules.len();
    let target_path = ctx.modules[target_mod].path.clone();
    ctx.modules.push(crate::model::scope::ModuleScope {
        path: target_path,
        parent: ctx.modules[target_mod].parent,
        is_export_view: true,
        export_source_mod: Some(target_mod),
        ..Default::default()
    });
    ctx.modules[target_mod]
        .cached_export_views
        .insert(requested_sets.to_vec(), view_idx);
    populate_export_view(ctx, target_mod, view_idx, requested_sets, imp_span);
    view_idx
}

fn collect_active_export_indices(
    ctx: &mut ResolverCtx,
    exports: &[ExportDecl],
    mod_short: &str,
    requested_sets: &[String],
    imp_span: Option<Span>,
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
            && let Some(sp) = imp_span
            && !ctx.included_files.contains(&sp.file)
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
            if !matched && let Some(sp) = imp_span {
                ctx.error(
                    sp,
                    format!("module '{mod_short}' does not declare an export set '{req}'"),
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

fn apply_export_provides_item(
    item: &bayleaf_syntax::ExportItem,
    target_types: &HashMap<String, TypeDef>,
    target_vals: &HashMap<String, ValueDef>,
    dts: &[DatatypeHir],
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
                | TypeDef::Newtype { id, .. }
                | TypeDef::Trait { id, .. } => TypeDef::Opaque(*id),
                TypeDef::Class { id, name } => TypeDef::Class {
                    id: *id,
                    name: name.clone(),
                },
                TypeDef::Synonym { .. } => continue,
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
            TypeDef::Synonym { id, .. } | TypeDef::Subset(id) | TypeDef::Trait { id, .. } => {
                TypeDef::Opaque(*id)
            }
            other => other.clone(),
        };
        view_types.insert(first.clone(), hidden);
        if item.all_members
            && let TypeDef::Datatype(dt_id) = td
            && let Some(dt) = dts.iter().find(|d| d.id == *dt_id)
        {
            view_revealed_dts.insert(*dt_id);
            for c in &dt.ctors {
                if let Some(cv) = target_vals.get(&c.name) {
                    view_values.insert(c.name.clone(), cv.clone());
                }
            }
        }
    }
    if let Some(vd) = target_vals.get(first) {
        view_values.insert(first.clone(), vd.clone());
    }
}

fn apply_export_reveals_item(
    item: &bayleaf_syntax::ExportItem,
    target_types: &HashMap<String, TypeDef>,
    target_vals: &HashMap<String, ValueDef>,
    dts: &[DatatypeHir],
    view_types: &mut HashMap<String, TypeDef>,
    view_values: &mut HashMap<String, ValueDef>,
    view_revealed_dts: &mut HashSet<DefId>,
) {
    if item.all_members && item.path.is_empty() {
        for (k, v) in target_types {
            if let TypeDef::Datatype(dt_id) = v {
                view_revealed_dts.insert(*dt_id);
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
        if let TypeDef::Datatype(dt_id) = td {
            view_revealed_dts.insert(*dt_id);
            if let Some(dt) = dts.iter().find(|d| d.id == *dt_id) {
                for c in &dt.ctors {
                    if let Some(cv) = target_vals.get(&c.name) {
                        view_values.insert(c.name.clone(), cv.clone());
                    }
                }
            }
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
    imp_span: Option<Span>,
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

    let expanded =
        collect_active_export_indices(ctx, &exports, &mod_short, requested_sets, imp_span);

    let mut view_types = HashMap::new();
    let mut view_values = HashMap::new();
    let mut view_revealed_dts = HashSet::new();
    let target_types = ctx.modules[target_mod].types.clone();
    let target_vals = ctx.modules[target_mod].values.clone();
    let target_subs = ctx.modules[target_mod].submodules.clone();
    let dts = ctx.program.datatypes.clone();

    for idx in expanded {
        let exp = &exports[idx];
        for item in &exp.provides {
            apply_export_provides_item(
                item,
                &target_types,
                &target_vals,
                &dts,
                &mut view_types,
                &mut view_values,
                &mut view_revealed_dts,
            );
        }
        for item in &exp.reveals {
            apply_export_reveals_item(
                item,
                &target_types,
                &target_vals,
                &dts,
                &mut view_types,
                &mut view_values,
                &mut view_revealed_dts,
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
    );
}

fn finalize_export_view_scope(
    ctx: &mut ResolverCtx,
    target_mod: usize,
    view_idx: usize,
    view_types: HashMap<String, TypeDef>,
    view_values: HashMap<String, ValueDef>,
    target_subs: HashMap<String, usize>,
    view_revealed_dts: HashSet<DefId>,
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
        ctx.error(sp, msg);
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

    if !ctx.included_files.contains(&exp.span.file) {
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
    let mod_count = ctx.modules.len();
    for m in 0..mod_count {
        if ctx.modules[m].is_export_view {
            continue;
        }
        let mut alias_sources: Vec<usize> =
            ctx.modules[m].alias_imports.values().copied().collect();
        alias_sources.sort_unstable();
        let mut sources = vec![m];
        sources.extend(ctx.modules[m].opened_imports.iter().copied());
        sources.extend(alias_sources);
        let mut substs = Vec::new();
        let mut param_substs: Vec<(DefId, Vec<u32>, Ty)> = Vec::new();
        for src in sources {
            let Some(sm) = ctx.modules.get(src) else {
                continue;
            };
            let mut type_entries: Vec<(&String, &TypeDef)> = sm.types.iter().collect();
            type_entries.sort_by(|a, b| a.0.cmp(b.0));
            for (_name, td) in type_entries {
                if let TypeDef::Synonym { id, params, rhs } = td
                    && !matches!(rhs, Ty::Error)
                {
                    if params.is_empty() {
                        substs.push((*id, rhs.clone()));
                    } else {
                        param_substs.push((
                            *id,
                            params.iter().map(|tp| tp.id).collect(),
                            rhs.clone(),
                        ));
                    }
                }
            }
        }
        let list = &mut ctx.modules[m].opaque_subst;
        for (oid, ty) in substs {
            if let Some(existing) = list.iter_mut().find(|(id, _)| *id == oid) {
                existing.1 = ty;
            } else {
                list.push((oid, ty));
            }
        }
        let plist = &mut ctx.modules[m].param_opaque_subst;
        for (oid, tp_ids, ty) in param_substs {
            if let Some(existing) = plist.iter_mut().find(|(id, _, _)| *id == oid) {
                existing.1 = tp_ids;
                existing.2 = ty;
            } else {
                plist.push((oid, tp_ids, ty));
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

    let child_own_type_names = collect_child_own_type_names(pending);
    for _rpass in 0..3 {
        resync_refined_module_types(ctx, pending, &syn_params, &child_own_type_names);
        sync_revealed_synonym_substs(ctx);
        refresh_cached_export_views(ctx);
    }

    resolve_datatype_ctors_and_extends(ctx, pending);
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
            let rhs = resolve_type_expr(ctx, pt.mod_idx, tp_map, rhs_te);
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
            let base_ty = resolve_type_expr(ctx, ps.mod_idx, &ps.type_param_map, base);
            if let Some(sub) = ctx.program.subsets.iter_mut().find(|s| s.id == ps.id) {
                sub.base = base_ty.clone();
                sub.binder.ty = base_ty;
            }
        }
    }
    record_refined_opaque_tys(ctx, pending);
}

fn record_refined_opaque_tys(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    let mut refiners_of: HashMap<usize, usize> = HashMap::new();
    for &(_child_mod, parent_mod) in &pending.resolved_refinements {
        *refiners_of.entry(parent_mod).or_insert(0) += 1;
    }
    let mut multi_refined_opaques: HashSet<DefId> = HashSet::new();
    let mut refined: HashMap<DefId, Option<Ty>> = HashMap::new();
    for &(child_mod, parent_mod) in &pending.resolved_refinements {
        for po in &pending.opaques {
            if po.mod_idx != parent_mod {
                continue;
            }
            if refiners_of.get(&parent_mod).copied().unwrap_or(0) > 1 {
                multi_refined_opaques.insert(po.id);
                refined.insert(po.id, None);
                continue;
            }
            let Some(td) = ctx.modules[child_mod].types.get(&po.decl.name.name) else {
                continue;
            };
            let rhs_opt = match td {
                TypeDef::Synonym { rhs, .. } => {
                    if matches!(rhs, Ty::Opaque { id, .. } if *id == po.id)
                        || matches!(rhs, Ty::Proxy(_) | Ty::Error)
                    {
                        continue;
                    }
                    Some(rhs.clone())
                }
                TypeDef::Opaque(oid) if *oid == po.id => continue,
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
            };
            let Some(rhs) = rhs_opt else {
                refined.insert(po.id, None);
                continue;
            };
            match refined.get_mut(&po.id) {
                None => {
                    refined.insert(po.id, Some(rhs));
                }
                Some(slot) if slot.as_ref() != Some(&rhs) => {
                    *slot = None;
                }
                Some(_) => {}
            }
        }
    }
    for (orig_id, concrete) in refined {
        if let Some(rhs) = concrete {
            ctx.program.refined_opaque_tys.insert(orig_id, rhs);
        }
    }
    let mut syn_map: HashMap<DefId, Option<Ty>> = HashMap::new();
    for m in &ctx.modules {
        for td in m.types.values() {
            if let TypeDef::Synonym { id, rhs, .. } = td
                && !matches!(rhs, Ty::Proxy(_) | Ty::Error)
                && !matches!(rhs, Ty::Opaque { id: oid, .. } if oid == id)
            {
                match syn_map.get_mut(id) {
                    None => {
                        syn_map.insert(*id, Some(rhs.clone()));
                    }
                    Some(slot) if slot.as_ref() != Some(rhs) => {
                        *slot = None;
                    }
                    Some(_) => {}
                }
            }
        }
    }
    for (id, rhs) in syn_map {
        if !multi_refined_opaques.contains(&id)
            && let Some(ty) = rhs
        {
            ctx.program.synonym_tys.insert(id, ty);
        }
    }
}

fn collect_child_own_type_names(pending: &PendingUnits) -> HashSet<(usize, String)> {
    pending
        .types
        .iter()
        .map(|pt| (pt.mod_idx, pt.decl.name.name.clone()))
        .chain(
            pending
                .subsets
                .iter()
                .map(|ps| (ps.mod_idx, ps.decl.name.name.clone())),
        )
        .chain(
            pending
                .newtypes
                .iter()
                .map(|pn| (pn.mod_idx, pn.decl.name.name.clone())),
        )
        .chain(
            pending
                .datatypes
                .iter()
                .map(|pd| (pd.mod_idx, pd.decl.name.name.clone())),
        )
        .chain(
            pending
                .opaques
                .iter()
                .map(|po| (po.mod_idx, po.decl.name.name.clone())),
        )
        .chain(
            pending
                .classes
                .iter()
                .map(|pc| (pc.mod_idx, pc.decl.name.name.clone())),
        )
        .chain(
            pending
                .traits
                .iter()
                .map(|pt| (pt.mod_idx, pt.decl.name.name.clone())),
        )
        .collect()
}

fn record_refined_opaque_subst(
    ctx: &mut ResolverCtx,
    child_mod: usize,
    opaque_id: DefId,
    concrete_td: &TypeDef,
) {
    match concrete_td {
        TypeDef::Opaque(oid) if *oid == opaque_id => {}
        TypeDef::Synonym { params, rhs, .. } if !params.is_empty() => {
            let tp_ids: Vec<u32> = params.iter().map(|tp| tp.id).collect();
            let plist = &mut ctx.modules[child_mod].param_opaque_subst;
            if !plist.iter().any(|(id, _, _)| *id == opaque_id) {
                plist.push((opaque_id, tp_ids, rhs.clone()));
            }
        }
        TypeDef::Synonym { rhs, .. } => {
            let list = &mut ctx.modules[child_mod].opaque_subst;
            if !list.iter().any(|(id, _)| *id == opaque_id) {
                list.push((opaque_id, rhs.clone()));
            }
        }
        TypeDef::Subset(sid) => {
            if let Some(ty) = ctx.subset(*sid).map(|s| Ty::Subset {
                id: s.id,
                name: s.name.clone(),
                base: Box::new(s.base.clone()),
                args: Vec::new(),
            }) {
                let list = &mut ctx.modules[child_mod].opaque_subst;
                if !list.iter().any(|(id, _)| *id == opaque_id) {
                    list.push((opaque_id, ty));
                }
            }
        }
        TypeDef::Newtype { id, name, base } => {
            let ty = Ty::Newtype {
                id: *id,
                name: name.clone(),
                base: Box::new(base.clone()),
            };
            let list = &mut ctx.modules[child_mod].opaque_subst;
            if !list.iter().any(|(id, _)| *id == opaque_id) {
                list.push((opaque_id, ty));
            }
        }
        TypeDef::Datatype(did) => {
            if let Some(ty) = ctx.datatype(*did).map(|d| Ty::Datatype {
                id: d.id,
                name: d.name.clone(),
                args: Vec::new(),
            }) {
                let list = &mut ctx.modules[child_mod].opaque_subst;
                if !list.iter().any(|(id, _)| *id == opaque_id) {
                    list.push((opaque_id, ty));
                }
            }
        }
        _ => {}
    }
}

fn resync_refined_module_types(
    ctx: &mut ResolverCtx,
    pending: &PendingUnits,
    syn_params: &SynonymTypeParamMap,
    child_own_type_names: &HashSet<(usize, String)>,
) {
    for &(child_mod, parent_mod) in &pending.resolved_refinements {
        for po in &pending.opaques {
            if po.mod_idx == parent_mod
                && let Some(concrete_td) = ctx.modules[child_mod]
                    .types
                    .get(&po.decl.name.name)
                    .cloned()
            {
                record_refined_opaque_subst(ctx, child_mod, po.id, &concrete_td);
            }
        }
        for pt in &pending.types {
            if pt.mod_idx == parent_mod
                && !child_own_type_names.contains(&(child_mod, pt.decl.name.name.clone()))
                && let Some(TypeSynonymRhs::Synonym(rhs_te)) = &pt.decl.rhs
                && let Some((tp_hirs, tp_map)) = syn_params.get(&pt.id)
            {
                let mut rhs = resolve_type_expr(ctx, child_mod, tp_map, rhs_te);
                let subst = ctx.modules[child_mod].opaque_subst.clone();
                rhs = rhs.substitute_opaques(&subst);
                ctx.modules[child_mod].types.insert(
                    pt.decl.name.name.clone(),
                    TypeDef::Synonym {
                        id: pt.id,
                        params: tp_hirs.clone(),
                        rhs,
                    },
                );
            }
        }
        let parent_types = ctx.modules[parent_mod].types.clone();
        for (k, v) in parent_types {
            if !child_own_type_names.contains(&(child_mod, k.clone()))
                && !matches!(v, TypeDef::Synonym { .. })
            {
                ctx.modules[child_mod].types.insert(k, v);
            }
        }
        let parent_subst = ctx.modules[parent_mod].opaque_subst.clone();
        for (oid, ty) in parent_subst {
            let list = &mut ctx.modules[child_mod].opaque_subst;
            if !list.iter().any(|(id, _)| *id == oid) {
                list.push((oid, ty));
            }
        }
        let parent_param_subst = ctx.modules[parent_mod].param_opaque_subst.clone();
        for (oid, tp_ids, ty) in parent_param_subst {
            let plist = &mut ctx.modules[child_mod].param_opaque_subst;
            if !plist.iter().any(|(id, _, _)| *id == oid) {
                plist.push((oid, tp_ids, ty));
            }
        }
    }
    inherit_refined_import_substs(ctx, pending);
}

fn inherit_refined_import_substs(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for &(child_mod, parent_mod) in &pending.resolved_refinements {
        let mut inherited = Vec::new();
        let mut inherited_param = Vec::new();
        let mut alias_keys: Vec<(&String, &usize)> = ctx.modules[child_mod]
            .alias_imports
            .iter()
            .filter(|(alias_name, _)| {
                ctx.modules[parent_mod]
                    .alias_imports
                    .contains_key(*alias_name)
            })
            .collect();
        alias_keys.sort_by_key(|(a, _)| *a);
        let sources: Vec<usize> = ctx.modules[child_mod]
            .opened_imports
            .iter()
            .copied()
            .chain(alias_keys.into_iter().map(|(_, &src)| src))
            .collect();
        for src in sources {
            if let Some(m) = ctx.modules.get(src) {
                inherited.extend(m.opaque_subst.iter().cloned());
                inherited_param.extend(m.param_opaque_subst.iter().cloned());
            }
        }
        let list = &mut ctx.modules[child_mod].opaque_subst;
        for (oid, ty) in inherited {
            if !list.iter().any(|(id, _)| *id == oid) {
                list.push((oid, ty));
            }
        }
        let plist = &mut ctx.modules[child_mod].param_opaque_subst;
        for (oid, tp_ids, ty) in inherited_param {
            if !plist.iter().any(|(id, _, _)| *id == oid) {
                plist.push((oid, tp_ids, ty));
            }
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
                let mut ty = p.ty.as_ref().map_or(Ty::Error, |t| {
                    resolve_type_expr(ctx, pd.mod_idx, &pd.type_param_map, t)
                });
                if !pd_subst.is_empty() {
                    ty = ty.substitute_opaques(&pd_subst);
                }
                let name = p.name.as_ref().map_or_else(
                    || format!("__anon_{}_{p_idx}", c.name.name),
                    |id_n| id_n.name.clone(),
                );
                fields.push(DatatypeFieldHir {
                    id: ctx.alloc_local(),
                    name,
                    ty,
                    is_ghost: c.is_ghost || p.is_ghost,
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
        push_const_to_owner(ctx, owner, id);
    } else {
        ctx.modules[mod_idx].insert_value(c.name.name.clone(), ValueDef::Const(id));
    }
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

fn push_const_to_owner(ctx: &mut ResolverCtx, owner: DefId, id: DefId) {
    if let Some(d) = ctx.program.datatypes.iter_mut().find(|d| d.id == owner) {
        d.consts.push(id);
    } else if let Some(c) = ctx.program.classes.iter_mut().find(|c| c.id == owner) {
        c.consts.push(id);
    } else if let Some(t) = ctx.program.traits.iter_mut().find(|t| t.id == owner) {
        t.consts.push(id);
    } else if let Some(n) = ctx.program.newtypes.iter_mut().find(|n| n.id == owner) {
        n.consts.push(id);
    } else if let Some(o) = ctx.program.opaques.iter_mut().find(|o| o.id == owner) {
        o.consts.push(id);
    }
}

fn push_function_to_owner(ctx: &mut ResolverCtx, owner: DefId, id: DefId) {
    if let Some(d) = ctx.program.datatypes.iter_mut().find(|d| d.id == owner) {
        d.functions.push(id);
    } else if let Some(c) = ctx.program.classes.iter_mut().find(|c| c.id == owner) {
        c.functions.push(id);
    } else if let Some(t) = ctx.program.traits.iter_mut().find(|t| t.id == owner) {
        t.functions.push(id);
    } else if let Some(n) = ctx.program.newtypes.iter_mut().find(|n| n.id == owner) {
        n.functions.push(id);
    } else if let Some(o) = ctx.program.opaques.iter_mut().find(|o| o.id == owner) {
        o.functions.push(id);
    }
}

fn push_method_to_owner(ctx: &mut ResolverCtx, owner: DefId, id: DefId) {
    if let Some(d) = ctx.program.datatypes.iter_mut().find(|d| d.id == owner) {
        d.methods.push(id);
    } else if let Some(c) = ctx.program.classes.iter_mut().find(|c| c.id == owner) {
        c.methods.push(id);
    } else if let Some(t) = ctx.program.traits.iter_mut().find(|t| t.id == owner) {
        t.methods.push(id);
    } else if let Some(n) = ctx.program.newtypes.iter_mut().find(|n| n.id == owner) {
        n.methods.push(id);
    } else if let Some(o) = ctx.program.opaques.iter_mut().find(|o| o.id == owner) {
        o.methods.push(id);
    }
}

fn validate_function_params(ctx: &mut ResolverCtx, f: &FunctionDecl) {
    check_incompatible_attrs(ctx, &f.attrs);
    let is_pred = matches!(
        f.kind,
        FunctionKind::Predicate
            | FunctionKind::PredicateMethod
            | FunctionKind::LeastPredicate
            | FunctionKind::GreatestPredicate
            | FunctionKind::TwostatePredicate
    );
    let mut seen_params = HashSet::new();
    for p in &f.params {
        if p.is_older && !is_pred {
            ctx.error(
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
        push_function_to_owner(ctx, dt_id, id);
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
    let is_opaque = f.is_opaque || has_attr(&f.attrs, "opaque");
    let is_abstemious = has_attr(&f.attrs, "abstemious");
    let is_axiom = has_attr(&f.attrs, "axiom");
    let is_concurrent = has_attr(&f.attrs, "concurrent");
    let verify_disabled = attr_bool(&f.attrs, "verify") == Some(false);
    let resource_limit = extract_resource_limit(&f.attrs, opts);
    let time_limit = extract_time_limit(&f.attrs, opts);
    let auto_reveal_depth = extract_auto_reveal_depth(&f.attrs);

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
        decreases: Vec::new(),
        has_explicit_decreases: false,
        body: None,
        by_method: None,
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
        if let bayleaf_syntax::SpecClause::Reads { span, .. } = sp {
            if is_lemma {
                ctx.error(*span, "lemmas are not allowed to have reads clauses");
            } else if !opts.reads_clauses_on_methods && !is_included {
                ctx.error(
                    *span,
                    "reads clauses on methods are forbidden without the command-line flag `--reads-clauses-on-methods`",
                );
            }
        }
    }
    let mut seen_params = HashSet::new();
    for p in m.params.iter().chain(m.returns.iter()) {
        if p.is_older {
            ctx.error(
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
        push_method_to_owner(ctx, dt_id, id);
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
    let time_limit = extract_time_limit(&m.attrs, opts);
    let auto_reveal_depth = extract_auto_reveal_depth(&m.attrs);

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
        time_limit,
        auto_reveal_depth,
        type_params: tp_hirs,
        k_param: None,
        this_param: None,
        params: Vec::new(),
        returns: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        reads: Vec::new(),
        has_explicit_reads: false,
        reads_star: false,
        modifies: Vec::new(),
        decreases: Vec::new(),
        has_explicit_decreases: false,
        body: None,
        refined_own_body_span: None,
        file_id,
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
        let args = dt
            .type_params
            .iter()
            .map(|tp| Ty::TypeParam {
                id: tp.id,
                name: tp.name.clone(),
            })
            .collect();
        Ty::Datatype {
            id: type_id,
            name: dt.name.clone(),
            args,
        }
    } else if let Some(cl) = ctx.class_decl(type_id) {
        let args = cl
            .type_params
            .iter()
            .map(|tp| Ty::TypeParam {
                id: tp.id,
                name: tp.name.clone(),
            })
            .collect();
        Ty::Class {
            id: type_id,
            name: cl.name.clone(),
            args,
            nullable: false,
        }
    } else if let Some(tr) = ctx.trait_decl(type_id) {
        let args = tr
            .type_params
            .iter()
            .map(|tp| Ty::TypeParam {
                id: tp.id,
                name: tp.name.clone(),
            })
            .collect();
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
        let args = op
            .type_params
            .iter()
            .map(|tp| Ty::TypeParam {
                id: tp.id,
                name: tp.name.clone(),
            })
            .collect();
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

fn type_param_map_for_owner(pending: &PendingUnits, owner: DefId) -> HashMap<String, u32> {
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
        let mut combined_tp = pf
            .enclosing_datatype
            .map_or_else(HashMap::new, |eid| type_param_map_for_owner(pending, eid));
        combined_tp.extend(pf.type_param_map.clone());
        register_type_param_bounds(ctx, pf.mod_idx, &combined_tp, &pf.decl.type_params);
    }
    for pt in &pending.traits {
        register_type_param_bounds(ctx, pt.mod_idx, &pt.type_param_map, &pt.decl.type_params);
    }
    for po in &pending.opaques {
        register_type_param_bounds(ctx, po.mod_idx, &po.type_param_map, &po.decl.type_params);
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
            Some(b) => resolve_type_expr(ctx, pn.mod_idx, &pn.type_param_map, b),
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
}

fn populate_iterator_signatures(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for it in &pending.iterators {
        let mut fields = Vec::new();
        let mut immutable_fields = Vec::new();
        let mut ctor_params = Vec::new();
        for p in &it.decl.params {
            if let Some(n) = &p.name {
                let ty = match &p.ty {
                    Some(t) => resolve_type_expr(ctx, it.mod_idx, &it.type_param_map, t),
                    None => ctx.unifier.fresh_proxy(),
                };
                immutable_fields.push(n.name.clone());
                fields.push(FieldHir {
                    name: n.name.clone(),
                    ty: ty.clone(),
                    is_ghost: p.is_ghost,
                    span: n.span,
                });
                let hist_name = format!("{}s", n.name);
                if !fields.iter().any(|f| f.name == hist_name) {
                    fields.push(FieldHir {
                        name: hist_name,
                        ty: Ty::Seq(Box::new(ty.clone())),
                        is_ghost: true,
                        span: n.span,
                    });
                }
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
                    Some(t) => resolve_type_expr(ctx, it.mod_idx, &it.type_param_map, t),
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
                        ty: Ty::Seq(Box::new(ty.clone())),
                        is_ghost: true,
                        span: n.span,
                    });
                }
                if !fields.iter().any(|f| f.name == "ys") {
                    fields.push(FieldHir {
                        name: "ys".to_owned(),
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
            let base_ty = match base {
                Some(b) => resolve_type_expr(ctx, ps.mod_idx, &ps.type_param_map, b),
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
        let ty = match &pc.decl.ty {
            Some(te) => resolve_type_expr(ctx, pc.mod_idx, &owner_tp, te),
            None => ctx.unifier.fresh_proxy(),
        };
        if let Some(c) = ctx.program.consts.iter_mut().find(|c| c.id == pc.id) {
            c.ty = ty;
        }
    }
}

fn populate_function_signatures(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for pf in &pending.functions {
        let mut combined_tp = pf
            .enclosing_datatype
            .map_or_else(HashMap::new, |eid| type_param_map_for_owner(pending, eid));
        combined_tp.extend(pf.type_param_map.clone());
        let allow_implicit = pf.decl.type_params.is_empty();
        let ordered_tps: Vec<(String, u32)> = pf
            .decl
            .type_params
            .iter()
            .filter_map(|tp| {
                combined_tp
                    .get(&tp.name.name)
                    .map(|&id| (tp.name.name.clone(), id))
            })
            .collect();
        let mut extra_tps: Vec<TypeParamHir> = Vec::new();
        let mut params = Vec::with_capacity(pf.decl.params.len());
        for p in &pf.decl.params {
            let id = ctx.alloc_local();
            let ty = match &p.ty {
                Some(t) => resolve_type_expr_impl(
                    ctx,
                    pf.mod_idx,
                    &mut combined_tp,
                    allow_implicit.then_some(&mut extra_tps),
                    &ordered_tps,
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
        let return_ty = match pf.decl.kind {
            FunctionKind::Predicate
            | FunctionKind::PredicateMethod
            | FunctionKind::LeastPredicate
            | FunctionKind::GreatestPredicate
            | FunctionKind::TwostatePredicate => Ty::Bool,
            _ => pf.decl.return_type.as_ref().map_or(Ty::Bool, |t| {
                resolve_type_expr_impl(
                    ctx,
                    pf.mod_idx,
                    &mut combined_tp,
                    allow_implicit.then_some(&mut extra_tps),
                    &ordered_tps,
                    t,
                )
            }),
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
    ordered_tps: &[(String, u32)],
    decls: &[bayleaf_syntax::Param],
    is_input: bool,
) -> Vec<VarDeclHir> {
    let anon_prefix = if is_input { "_arg" } else { "_ret" };
    let mut out = Vec::with_capacity(decls.len());
    for p in decls {
        let id = ctx.alloc_local();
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
        let mut combined_tp = pm
            .enclosing_datatype
            .map_or_else(HashMap::new, |eid| type_param_map_for_owner(pending, eid));
        combined_tp.extend(pm.type_param_map.clone());
        let allow_implicit = pm.decl.type_params.is_empty();
        let ordered_tps: Vec<(String, u32)> = pm
            .decl
            .type_params
            .iter()
            .filter_map(|tp| {
                combined_tp
                    .get(&tp.name.name)
                    .map(|&id| (tp.name.name.clone(), id))
            })
            .collect();
        let mut extra_tps: Vec<TypeParamHir> = Vec::new();
        let params = resolve_method_param_list(
            ctx,
            pm.mod_idx,
            &mut combined_tp,
            allow_implicit.then_some(&mut extra_tps),
            &ordered_tps,
            &pm.decl.params,
            true,
        );
        let returns = resolve_method_param_list(
            ctx,
            pm.mod_idx,
            &mut combined_tp,
            allow_implicit.then_some(&mut extra_tps),
            &ordered_tps,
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

pub fn check_extends_and_overrides(
    ctx: &mut ResolverCtx,
    pending: &PendingUnits,
    _opts: &DafnyOptions,
) {
    let mut errors: Vec<(Span, String)> = Vec::new();
    check_trait_cycles_and_revealed_extends(ctx, pending, &mut errors);

    for ch in &ctx.program.classes {
        check_type_trait_overrides(
            ctx,
            ch.span,
            &ch.extends,
            &ch.functions,
            &ch.methods,
            &mut errors,
        );
    }
    for dt in &ctx.program.datatypes {
        check_type_trait_overrides(
            ctx,
            dt.span,
            &dt.extends,
            &dt.functions,
            &dt.methods,
            &mut errors,
        );
    }
    for nt in &ctx.program.newtypes {
        check_type_trait_overrides(
            ctx,
            nt.span,
            &nt.extends,
            &nt.functions,
            &nt.methods,
            &mut errors,
        );
    }
    for op in &ctx.program.opaques {
        check_type_trait_overrides(
            ctx,
            op.span,
            &op.extends,
            &op.functions,
            &op.methods,
            &mut errors,
        );
    }
    for tr in &ctx.program.traits {
        check_type_trait_overrides(
            ctx,
            tr.span,
            &tr.extends,
            &tr.functions,
            &tr.methods,
            &mut errors,
        );
    }

    check_variance_constraints(ctx, pending, &mut errors);

    for (sp, msg) in errors {
        ctx.error(sp, msg);
    }
}

fn check_trait_cycles_and_revealed_extends(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    errors: &mut Vec<(Span, String)>,
) {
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

    for pt in &pending.traits {
        if ctx.included_files.contains(&pt.decl.span.file) {
            continue;
        }
        let Some(tr) = ctx.trait_decl(pt.id) else {
            continue;
        };
        for ext in &tr.extends {
            if let Ty::Opaque { id: oid, name, .. } = ext {
                let is_known_trait = |m_idx: usize| {
                    ctx.modules.get(m_idx).is_some_and(|m| {
                        m.types
                            .values()
                            .any(|td| matches!(td, TypeDef::Trait { id, .. } if id == oid))
                    })
                };
                let revealed_in_mod = is_known_trait(pt.mod_idx)
                    || ctx.modules[pt.mod_idx]
                        .opened_imports
                        .iter()
                        .any(|&m| is_known_trait(m))
                    || ctx.modules[pt.mod_idx]
                        .alias_imports
                        .values()
                        .any(|&m| is_known_trait(m));
                if !revealed_in_mod {
                    errors.push((
                        pt.decl.span,
                        format!("parent type '{name}' is not known to be a trait"),
                    ));
                }
            }
        }
    }
}

fn check_type_trait_overrides(
    ctx: &ResolverCtx,
    span: Span,
    extends: &[Ty],
    functions: &[DefId],
    methods: &[DefId],
    errors: &mut Vec<(Span, String)>,
) {
    if ctx.included_files.contains(&span.file) {
        return;
    }
    for ext in extends {
        let Ty::Trait {
            id: tid,
            args: ext_args,
            ..
        } = ext
        else {
            continue;
        };
        let Some(tr) = ctx.trait_decl(*tid) else {
            continue;
        };
        let ext_map: Vec<(u32, Ty)> = tr
            .type_params
            .iter()
            .map(|tp| tp.id)
            .zip(ext_args.iter().cloned())
            .collect();
        check_trait_fn_overrides(ctx, &tr.functions, functions, &ext_map, errors);
        check_trait_method_overrides(ctx, &tr.methods, methods, &ext_map, errors);
    }
}

fn check_trait_fn_overrides(
    ctx: &ResolverCtx,
    trait_fns: &[DefId],
    impl_fns: &[DefId],
    ext_map: &[(u32, Ty)],
    errors: &mut Vec<(Span, String)>,
) {
    for &tfn_id in trait_fns {
        let Some(tfn) = ctx.function(tfn_id) else {
            continue;
        };
        for &cfn_id in impl_fns {
            let Some(cfn) = ctx.function(cfn_id) else {
                continue;
            };
            if cfn.name != tfn.name {
                continue;
            }
            if cfn.params.len() != tfn.params.len() {
                errors.push((
                    cfn.span,
                    format!(
                        "function '{}' is declared with a different number of parameters ({} instead of {})",
                        cfn.name,
                        cfn.params.len(),
                        tfn.params.len()
                    ),
                ));
                continue;
            }
            let mut fn_map = ext_map.to_vec();
            for (ttp, ctp) in tfn.type_params.iter().zip(cfn.type_params.iter()) {
                fn_map.push((
                    ttp.id,
                    Ty::TypeParam {
                        id: ctp.id,
                        name: ctp.name.clone(),
                    },
                ));
            }
            for (idx, (cp, tp)) in cfn.params.iter().zip(tfn.params.iter()).enumerate() {
                let c_ty = ctx.unifier.resolve(&cp.ty);
                let t_ty = ctx.unifier.resolve(&tp.ty.substitute_params(&fn_map));
                if c_ty != t_ty {
                    errors.push((
                        cp.span,
                        format!(
                            "parameter {idx} of '{}' has type '{c_ty}', which does not match trait type '{t_ty}'",
                            cfn.name
                        ),
                    ));
                }
            }
            let c_ret = ctx.unifier.resolve(&cfn.return_ty);
            let t_ret = ctx
                .unifier
                .resolve(&tfn.return_ty.substitute_params(&fn_map));
            if !is_override_return_compat(ctx, &c_ret, &t_ret) {
                errors.push((
                    cfn.span,
                    format!(
                        "return type of '{}' ({c_ret}) is not assignable to trait return type ({t_ret})",
                        cfn.name
                    ),
                ));
            }
        }
    }
}

fn check_trait_method_overrides(
    ctx: &ResolverCtx,
    trait_methods: &[DefId],
    impl_methods: &[DefId],
    ext_map: &[(u32, Ty)],
    errors: &mut Vec<(Span, String)>,
) {
    for &tm_id in trait_methods {
        let Some(tm) = ctx.method(tm_id) else {
            continue;
        };
        if tm.name.is_empty() {
            continue;
        }
        for &cm_id in impl_methods {
            let Some(cm) = ctx.method(cm_id) else {
                continue;
            };
            if cm.name != tm.name {
                continue;
            }
            if cm.params.len() != tm.params.len() {
                errors.push((
                    cm.span,
                    format!(
                        "method '{}' is declared with a different number of parameters ({} instead of {})",
                        cm.name,
                        cm.params.len(),
                        tm.params.len()
                    ),
                ));
                continue;
            }
            let mut m_map = ext_map.to_vec();
            for (ttp, ctp) in tm.type_params.iter().zip(cm.type_params.iter()) {
                m_map.push((
                    ttp.id,
                    Ty::TypeParam {
                        id: ctp.id,
                        name: ctp.name.clone(),
                    },
                ));
            }
            for (idx, (cp, tp)) in cm.params.iter().zip(tm.params.iter()).enumerate() {
                let c_ty = ctx.unifier.resolve(&cp.ty);
                let t_ty = ctx.unifier.resolve(&tp.ty.substitute_params(&m_map));
                if c_ty != t_ty {
                    errors.push((
                        cp.span,
                        format!(
                            "in-parameter {idx} of '{}' has type '{c_ty}', which does not match trait type '{t_ty}'",
                            cm.name
                        ),
                    ));
                }
            }
            if cm.returns.len() == tm.returns.len() {
                for (idx, (cr, tr_p)) in cm.returns.iter().zip(tm.returns.iter()).enumerate() {
                    let c_ty = ctx.unifier.resolve(&cr.ty);
                    let t_ty = ctx.unifier.resolve(&tr_p.ty.substitute_params(&m_map));
                    if !is_override_return_compat(ctx, &c_ty, &t_ty) {
                        errors.push((
                            cr.span,
                            format!(
                                "out-parameter {idx} of '{}' has type '{c_ty}', which does not match trait type '{t_ty}'",
                                cm.name
                            ),
                        ));
                    }
                }
            } else {
                errors.push((
                    cm.span,
                    format!(
                        "method '{}' is declared with a different number of out-parameters ({} instead of {})",
                        cm.name,
                        cm.returns.len(),
                        tm.returns.len()
                    ),
                ));
            }
        }
    }
}

fn check_variance_constraints(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    variance_errors: &mut Vec<(Span, String)>,
) {
    for pd in &pending.datatypes {
        for tp in &pd.decl.type_params {
            if matches!(tp.variance, TypeVariance::Covariant) {
                for c in &pd.decl.ctors {
                    for p in &c.params {
                        if let Some(ty) = &p.ty
                            && type_expr_uses_in_arrow_domain(ty, &tp.name.name)
                        {
                            variance_errors.push((
                                tp.span,
                                format!(
                                    "formal type parameter '{}' is not used according to its variance specification",
                                    tp.name.name
                                ),
                            ));
                        }
                    }
                }
            }
        }
        if !ctx.included_files.contains(&pd.decl.span.file)
            && let Some(hir) = ctx.datatype(pd.id)
        {
            check_extends_variance(
                ctx,
                &pd.decl.type_params,
                &hir.type_params,
                &hir.extends,
                variance_errors,
            );
        }
    }
    for po in &pending.opaques {
        if !ctx.included_files.contains(&po.decl.span.file)
            && let Some(hir) = ctx.opaque(po.id)
        {
            check_extends_variance(
                ctx,
                &po.decl.type_params,
                &hir.type_params,
                &hir.extends,
                variance_errors,
            );
        }
    }
    for pc in &pending.classes {
        if !ctx.included_files.contains(&pc.decl.span.file)
            && let Some(hir) = ctx.class_decl(pc.id)
        {
            check_extends_variance(
                ctx,
                &pc.decl.type_params,
                &hir.type_params,
                &hir.extends,
                variance_errors,
            );
        }
    }
    for pt in &pending.traits {
        if !ctx.included_files.contains(&pt.decl.span.file)
            && let Some(hir) = ctx.trait_decl(pt.id)
        {
            check_extends_variance(
                ctx,
                &pt.decl.type_params,
                &hir.type_params,
                &hir.extends,
                variance_errors,
            );
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum VarPolarity {
    Pos,
    Neg,
    Strict,
}

impl VarPolarity {
    fn flip(self) -> Self {
        match self {
            Self::Pos => Self::Neg,
            Self::Neg => Self::Pos,
            Self::Strict => Self::Strict,
        }
    }

    fn combine(self, inner: TypeVariance) -> Self {
        match (self, inner) {
            (Self::Strict, _) | (_, TypeVariance::Invariant | TypeVariance::Nonvariant) => {
                Self::Strict
            }
            (p, TypeVariance::Covariant) => p,
            (p, TypeVariance::Contravariant) => p.flip(),
        }
    }
}

fn check_extends_variance(
    ctx: &ResolverCtx,
    ast_tps: &[bayleaf_syntax::TypeParam],
    hir_tps: &[TypeParamHir],
    extends: &[Ty],
    out: &mut Vec<(Span, String)>,
) {
    for (ast_tp, hir_tp) in ast_tps.iter().zip(hir_tps.iter()) {
        if !matches!(
            ast_tp.variance,
            TypeVariance::Covariant | TypeVariance::Contravariant
        ) {
            continue;
        }
        let violated = extends.iter().any(|ext| {
            ty_violates_variance(ctx, ext, VarPolarity::Pos, hir_tp.id, ast_tp.variance)
        });
        if violated {
            out.push((
                ast_tp.span,
                format!(
                    "formal type parameter '{}' is not used according to its variance specification",
                    ast_tp.name.name
                ),
            ));
        }
    }
}

fn ty_violates_variance(
    ctx: &ResolverCtx,
    ty: &Ty,
    pol: VarPolarity,
    tp_id: u32,
    decl_var: TypeVariance,
) -> bool {
    match ty {
        Ty::TypeParam { id, .. } if *id == tp_id => match decl_var {
            TypeVariance::Covariant => pol != VarPolarity::Pos,
            TypeVariance::Contravariant => pol != VarPolarity::Neg,
            _ => false,
        },
        Ty::Seq(a) | Ty::Set(a) | Ty::ISet(a) | Ty::MultiSet(a) => {
            ty_violates_variance(ctx, a, pol, tp_id, decl_var)
        }
        Ty::Array { elem, .. } | Ty::Ghost(elem) => {
            ty_violates_variance(ctx, elem, VarPolarity::Strict, tp_id, decl_var)
        }
        Ty::Tuple(ts) => ts
            .iter()
            .any(|t| ty_violates_variance(ctx, t, pol, tp_id, decl_var)),
        Ty::Arrow { params, ret, .. } => {
            params
                .iter()
                .any(|p| ty_violates_variance(ctx, p, pol.flip(), tp_id, decl_var))
                || ty_violates_variance(ctx, ret, pol, tp_id, decl_var)
        }
        Ty::Trait { id, args, .. } => {
            let tps = ctx
                .trait_decl(*id)
                .map_or(&[][..], |t| t.type_params.as_slice());
            args.iter().enumerate().any(|(i, a)| {
                let pv = tps
                    .get(i)
                    .and_then(|tp| ctx.program.type_param_variances.get(&tp.id).copied())
                    .unwrap_or(TypeVariance::Nonvariant);
                ty_violates_variance(ctx, a, pol.combine(pv), tp_id, decl_var)
            })
        }
        Ty::Datatype { id, args, .. } => {
            let tps = ctx
                .datatype(*id)
                .map_or(&[][..], |d| d.type_params.as_slice());
            args.iter().enumerate().any(|(i, a)| {
                let pv = tps
                    .get(i)
                    .and_then(|tp| ctx.program.type_param_variances.get(&tp.id).copied())
                    .unwrap_or(TypeVariance::Nonvariant);
                ty_violates_variance(ctx, a, pol.combine(pv), tp_id, decl_var)
            })
        }
        Ty::Class { id, args, .. } => {
            let tps = ctx
                .class_decl(*id)
                .map_or(&[][..], |c| c.type_params.as_slice());
            args.iter().enumerate().any(|(i, a)| {
                let pv = tps
                    .get(i)
                    .and_then(|tp| ctx.program.type_param_variances.get(&tp.id).copied())
                    .unwrap_or(TypeVariance::Nonvariant);
                ty_violates_variance(ctx, a, pol.combine(pv), tp_id, decl_var)
            })
        }
        Ty::Opaque { id, args, .. } => {
            let tps = ctx
                .opaque(*id)
                .map_or(&[][..], |o| o.type_params.as_slice());
            args.iter().enumerate().any(|(i, a)| {
                let pv = tps
                    .get(i)
                    .and_then(|tp| ctx.program.type_param_variances.get(&tp.id).copied())
                    .unwrap_or(TypeVariance::Nonvariant);
                ty_violates_variance(ctx, a, pol.combine(pv), tp_id, decl_var)
            })
        }
        _ => false,
    }
}

fn is_override_return_compat(ctx: &ResolverCtx, sub: &Ty, sup: &Ty) -> bool {
    if sub == sup
        || matches!(sub, Ty::Error | Ty::Proxy(_))
        || matches!(sup, Ty::Error | Ty::Proxy(_))
    {
        return true;
    }
    match (sub, sup) {
        (Ty::Nat, Ty::Int) => true,
        (Ty::Subset { base, .. }, _) => is_override_return_compat(ctx, base, sup),
        (
            Ty::Class {
                id: i1,
                args: a1,
                nullable: n1,
                ..
            },
            Ty::Class {
                id: i2,
                args: a2,
                nullable: n2,
                ..
            },
        ) if i1 == i2 && a1 == a2 => !*n1 || *n2,
        (
            Ty::Trait {
                id: i1,
                args: a1,
                nullable: n1,
                ..
            },
            Ty::Trait {
                id: i2,
                args: a2,
                nullable: n2,
                ..
            },
        ) if i1 == i2 && a1 == a2 => !*n1 || *n2,
        _ => {
            crate::passes::expr_resolve::is_assignable_subtype(&ctx.program, sub, sup)
                && !matches!((sub, sup), (Ty::Int, Ty::Nat) | (_, Ty::Subset { .. }))
        }
    }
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

fn type_expr_uses_in_arrow_domain(te: &TypeExpr, tp_name: &str) -> bool {
    match te {
        TypeExpr::Arrow { params, ret, .. } => {
            params.iter().any(|p| type_expr_mentions(p, tp_name))
                || type_expr_uses_in_arrow_domain(ret, tp_name)
        }
        TypeExpr::Tuple { elems, .. } => elems
            .iter()
            .any(|e| type_expr_uses_in_arrow_domain(e, tp_name)),
        TypeExpr::Named { args, .. } => args
            .iter()
            .any(|a| type_expr_uses_in_arrow_domain(a, tp_name)),
        _ => false,
    }
}

fn type_expr_mentions(te: &TypeExpr, tp_name: &str) -> bool {
    match te {
        TypeExpr::Named { path, args, .. } => {
            (path.len() == 1 && path[0].name == tp_name)
                || args.iter().any(|a| type_expr_mentions(a, tp_name))
        }
        TypeExpr::Tuple { elems, .. } => elems.iter().any(|e| type_expr_mentions(e, tp_name)),
        TypeExpr::Arrow { params, ret, .. } => {
            params.iter().any(|p| type_expr_mentions(p, tp_name))
                || type_expr_mentions(ret, tp_name)
        }
        _ => false,
    }
}

pub fn resolve_type_expr<S: BuildHasher>(
    ctx: &mut ResolverCtx,
    mod_idx: usize,
    type_params: &HashMap<String, u32, S>,
    te: &TypeExpr,
) -> Ty {
    let mut tp_copy: HashMap<String, u32> =
        type_params.iter().map(|(k, v)| (k.clone(), *v)).collect();
    resolve_type_expr_impl(ctx, mod_idx, &mut tp_copy, None, &[], te)
}

fn fill_omitted_named_args(
    ctx: &mut ResolverCtx,
    expected_tps: &[TypeParamHir],
    resolved_args: &mut Vec<Ty>,
    type_params: &mut HashMap<String, u32>,
    mut implicit_tps: Option<&mut Vec<TypeParamHir>>,
    ordered_tps: &[(String, u32)],
) {
    for (arg_idx, tp) in expected_tps.iter().enumerate().skip(resolved_args.len()) {
        if let Some(&id) = type_params.get(&tp.name) {
            resolved_args.push(Ty::TypeParam {
                id,
                name: tp.name.clone(),
            });
        } else if let Some(ref mut extra) = implicit_tps {
            let id = ctx.alloc_type_param();
            type_params.insert(tp.name.clone(), id);
            extra.push(TypeParamHir {
                id,
                name: tp.name.clone(),
                is_no_ref: tp.is_no_ref,
                is_auto_init: tp.is_auto_init,
            });
            resolved_args.push(Ty::TypeParam {
                id,
                name: tp.name.clone(),
            });
        } else if let Some((pname, pid)) = ordered_tps.get(arg_idx) {
            resolved_args.push(Ty::TypeParam {
                id: *pid,
                name: pname.clone(),
            });
        } else {
            resolved_args.push(ctx.unifier.fresh_proxy());
        }
    }
}

fn resolve_primitive_type(ctx: &mut ResolverCtx, name: &str, span: Span) -> Ty {
    match name {
        "bool" => Ty::Bool,
        "int" => Ty::Int,
        "nat" => Ty::Nat,
        "real" => Ty::Real,
        "char" => Ty::Char,
        "string" => Ty::string(),
        "ORDINAL" => Ty::Ordinal,
        "field" if ctx.referrers => Ty::Field,
        "object" => Ty::Object { nullable: false },
        "object?" => Ty::Object { nullable: true },
        other => parse_bv_type(other).unwrap_or_else(|| {
            if ctx.report_unresolved_types
                && span != Span::dummy()
                && !ctx.included_files.contains(&span.file)
            {
                ctx.error(
                    span,
                    format!("Type or type parameter is not declared in this scope: {other}"),
                );
            }
            Ty::Error
        }),
    }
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
    implicit_tps: Option<&mut Vec<TypeParamHir>>,
) -> Option<Ty> {
    match name {
        "bool" => Some(Ty::Bool),
        "int" => Some(Ty::Int),
        "nat" => Some(Ty::Nat),
        "real" => Some(Ty::Real),
        "char" => Some(Ty::Char),
        "string" => Some(Ty::string()),
        "ORDINAL" => Some(Ty::Ordinal),
        "field" if ctx.referrers => Some(Ty::Field),
        "object" => Some(Ty::Object { nullable: false }),
        "object?" => Some(Ty::Object { nullable: true }),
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
        other => parse_bv_type(other)
            .or_else(|| parse_array_type(ctx, other, resolved_args, implicit_tps)),
    }
}

fn resolve_ref_type_def(
    ctx: &mut ResolverCtx,
    td: TypeDef,
    mut resolved_args: Vec<Ty>,
    nullable: bool,
    type_params: &mut HashMap<String, u32>,
    implicit_tps: Option<&mut Vec<TypeParamHir>>,
    ordered_tps: &[(String, u32)],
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
                    &tps,
                    &mut resolved_args,
                    type_params,
                    implicit_tps,
                    ordered_tps,
                );
                let mapping: Vec<(u32, Ty)> =
                    tps.into_iter().map(|tp| tp.id).zip(resolved_args).collect();
                base.substitute_params(&mapping)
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
                &tps,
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
                &tps,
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
    ordered_tps: &[(String, u32)],
) -> Ty {
    match td {
        TypeDef::Datatype(id) => {
            let (name, tps) = ctx.datatype(id).map_or_else(
                || (lookup_segs.join("."), Vec::new()),
                |d| (d.name.clone(), d.type_params.clone()),
            );
            fill_omitted_named_args(
                ctx,
                &tps,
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
                &tps,
                &mut resolved_args,
                type_params,
                implicit_tps,
                ordered_tps,
            );
            let mapping: Vec<(u32, Ty)> = tps
                .iter()
                .map(|tp| tp.id)
                .zip(resolved_args.iter().cloned())
                .collect();
            let sub_base = base.substitute_params(&mapping);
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
                &tps,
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
                &params,
                &mut resolved_args,
                type_params,
                implicit_tps,
                ordered_tps,
            );
            let mapping: Vec<(u32, Ty)> = params
                .into_iter()
                .map(|tp| tp.id)
                .zip(resolved_args)
                .collect();
            rhs.substitute_params(&mapping)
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

#[allow(clippy::too_many_arguments)]
fn resolve_named_type_expr(
    ctx: &mut ResolverCtx,
    mod_idx: usize,
    type_params: &mut HashMap<String, u32>,
    mut implicit_tps: Option<&mut Vec<TypeParamHir>>,
    ordered_tps: &[(String, u32)],
    path: &[bayleaf_syntax::Ident],
    args: &[TypeExpr],
    span: Span,
) -> Ty {
    let segs: Vec<String> = path.iter().map(|i| i.name.clone()).collect();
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
        if let Some(&tp_id) = type_params.get(first) {
            return Ty::TypeParam {
                id: tp_id,
                name: first.to_owned(),
            };
        }
        if let Some(builtin) =
            resolve_builtin_type_name(ctx, first, &resolved_args, implicit_tps.as_deref_mut())
        {
            return builtin;
        }
    }
    let nullable = segs.last().is_some_and(|last| last.ends_with('?'));
    let mut lookup_segs = segs;
    if nullable
        && let Some(slot) = lookup_segs.last_mut()
        && let Some(stripped) = slot.strip_suffix('?')
    {
        *slot = stripped.to_owned();
    }
    let Some(td) = ctx.lookup_type_def(mod_idx, &lookup_segs) else {
        let is_synth_tp = lookup_segs.len() == 1 && lookup_segs[0].starts_with("_T");
        if !is_synth_tp
            && ctx.report_unresolved_types
            && span != Span::dummy()
            && !ctx.included_files.contains(&span.file)
        {
            ctx.error(
                span,
                format!(
                    "Type or type parameter is not declared in this scope: {}",
                    lookup_segs.join(".")
                ),
            );
        }
        return Ty::Error;
    };
    ctx.check_type_ambiguity(mod_idx, &lookup_segs, span);
    resolve_named_type_def(
        ctx,
        td,
        &lookup_segs,
        resolved_args,
        nullable,
        type_params,
        implicit_tps,
        ordered_tps,
    )
}

fn resolve_type_expr_impl(
    ctx: &mut ResolverCtx,
    mod_idx: usize,
    type_params: &mut HashMap<String, u32>,
    mut implicit_tps: Option<&mut Vec<TypeParamHir>>,
    ordered_tps: &[(String, u32)],
    te: &TypeExpr,
) -> Ty {
    match te {
        TypeExpr::Primitive(name, span) => resolve_primitive_type(ctx, name, *span),
        TypeExpr::Tuple {
            elems, ghost_elems, ..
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
            Ty::Tuple(resolved)
        }
        TypeExpr::Arrow {
            kind, params, ret, ..
        } => {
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
            Ty::Arrow {
                kind: *kind,
                params: r_params,
                ret: Box::new(r_ret),
            }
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

fn parse_array_type(
    ctx: &mut ResolverCtx,
    name: &str,
    args: &[Ty],
    implicit_tps: Option<&mut Vec<TypeParamHir>>,
) -> Option<Ty> {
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
    } else if let Some(imp) = implicit_tps {
        let tp_id = ctx.alloc_type_param();
        let tp_name = format!("_T_arr_{tp_id}");
        imp.push(TypeParamHir {
            id: tp_id,
            name: tp_name.clone(),
            is_no_ref: false,
            is_auto_init: false,
        });
        Ty::TypeParam {
            id: tp_id,
            name: tp_name,
        }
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

fn extended_trait_ids(prog: &ResolvedProgram, owner: DefId) -> Vec<DefId> {
    let extends: &[Ty] = prog
        .classes
        .iter()
        .find(|c| c.id == owner)
        .map(|c| c.extends.as_slice())
        .or_else(|| {
            prog.datatypes
                .iter()
                .find(|d| d.id == owner)
                .map(|d| d.extends.as_slice())
        })
        .or_else(|| {
            prog.newtypes
                .iter()
                .find(|n| n.id == owner)
                .map(|n| n.extends.as_slice())
        })
        .or_else(|| {
            prog.opaques
                .iter()
                .find(|o| o.id == owner)
                .map(|o| o.extends.as_slice())
        })
        .or_else(|| {
            prog.traits
                .iter()
                .find(|t| t.id == owner)
                .map(|t| t.extends.as_slice())
        })
        .unwrap_or(&[]);
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    let mut stack: Vec<&[Ty]> = vec![extends];
    while let Some(cur) = stack.pop() {
        for ty in cur {
            if let Ty::Trait { id, .. } = ty.unwrap_subset_base()
                && seen.insert(*id)
            {
                out.push(*id);
                if let Some(tr) = prog.traits.iter().find(|t| t.id == *id) {
                    stack.push(&tr.extends);
                }
            }
        }
    }
    out
}

fn add_trait_override_func_edges(
    prog: &ResolvedProgram,
    id_to_idx: &HashMap<DefId, usize>,
    func_edges: &mut [Vec<usize>],
) {
    for (idx, func) in prog.functions.iter().enumerate() {
        if !func.is_static
            && let Some(owner) = func.enclosing_datatype
        {
            for tid in extended_trait_ids(prog, owner) {
                if let Some(tr) = prog.traits.iter().find(|t| t.id == tid) {
                    for pfid in &tr.functions {
                        if let Some(&pidx) = id_to_idx.get(pfid)
                            && !prog.functions[pidx].is_static
                            && prog.functions[pidx].name == func.name
                            && pidx != idx
                        {
                            func_edges[pidx].push(idx);
                        }
                    }
                }
            }
        }
    }
}

fn add_trait_override_meth_edges(
    prog: &ResolvedProgram,
    id_to_idx: &HashMap<DefId, usize>,
    meth_edges: &mut [Vec<usize>],
) {
    for (idx, meth) in prog.methods.iter().enumerate() {
        if !meth.is_static
            && let Some(owner) = meth.enclosing_datatype
        {
            for tid in extended_trait_ids(prog, owner) {
                if let Some(tr) = prog.traits.iter().find(|t| t.id == tid) {
                    for pmid in &tr.methods {
                        if let Some(&pidx) = id_to_idx.get(pmid)
                            && !prog.methods[pidx].is_static
                            && prog.methods[pidx].name == meth.name
                            && pidx != idx
                        {
                            meth_edges[pidx].push(idx);
                        }
                    }
                }
            }
        }
    }
}

/// Tarjan SCC recursion analysis over function and method call graphs.
pub fn compute_recursion_sccs(ctx: &mut ResolverCtx) {
    let n_funcs = ctx.program.functions.len();
    let mut func_edges: Vec<Vec<usize>> = vec![Vec::new(); n_funcs];
    let id_to_idx: HashMap<DefId, usize> = ctx
        .program
        .functions
        .iter()
        .enumerate()
        .map(|(i, f)| (f.id, i))
        .collect();

    for (idx, func) in ctx.program.functions.iter().enumerate() {
        let mut called = BTreeSet::new();
        for req in &func.requires {
            collect_expr_calls(&req.expr, &mut called, None);
        }
        let expected_param_ids: Vec<LocalId> = func
            .this_param
            .iter()
            .chain(func.params.iter())
            .map(|p| p.id)
            .collect();
        let skip_self = Some((
            func.id,
            expected_param_ids.as_slice(),
            func.this_param.is_some(),
        ));
        for ens in &func.ensures {
            collect_expr_calls_with_skip(&ens.expr, &mut called, None, skip_self);
        }
        for r in &func.reads {
            collect_expr_calls(r, &mut called, None);
        }
        if let Some(body) = &func.body {
            collect_expr_calls(body, &mut called, None);
        }
        for cid in called {
            if let Some(&cidx) = id_to_idx.get(&cid) {
                func_edges[idx].push(cidx);
            }
        }
    }
    add_trait_override_func_edges(&ctx.program, &id_to_idx, &mut func_edges);

    let sccs = tarjan_scc(n_funcs, &func_edges);
    for (scc_id, comp) in sccs.iter().enumerate() {
        let is_rec = comp.len() > 1 || (comp.len() == 1 && func_edges[comp[0]].contains(&comp[0]));
        for &idx in comp {
            if is_rec {
                ctx.program.functions[idx].is_recursive = true;
                ctx.program.functions[idx].scc_id = Some(scc_id);
            }
        }
    }

    let n_methods = ctx.program.methods.len();
    let mut meth_edges: Vec<Vec<usize>> = vec![Vec::new(); n_methods];
    let m_id_to_idx: HashMap<DefId, usize> = ctx
        .program
        .methods
        .iter()
        .enumerate()
        .map(|(i, m)| (m.id, i))
        .collect();

    for (idx, meth) in ctx.program.methods.iter().enumerate() {
        let mut called = BTreeSet::new();
        let mut dummy_funcs = BTreeSet::new();
        if let Some(body) = &meth.body {
            for s in body {
                collect_stmt_calls(s, &mut dummy_funcs, Some(&mut called));
            }
        }
        for cid in called {
            if let Some(&cidx) = m_id_to_idx.get(&cid) {
                meth_edges[idx].push(cidx);
            }
        }
    }
    add_trait_override_meth_edges(&ctx.program, &m_id_to_idx, &mut meth_edges);

    let m_sccs = tarjan_scc(n_methods, &meth_edges);
    for (scc_id, comp) in m_sccs.iter().enumerate() {
        let is_rec = comp.len() > 1 || (comp.len() == 1 && meth_edges[comp[0]].contains(&comp[0]));
        for &idx in comp {
            if is_rec {
                ctx.program.methods[idx].is_recursive = true;
                ctx.program.methods[idx].scc_id = Some(scc_id);
            }
        }
    }
}

fn is_exact_self_result_call(
    self_id: DefId,
    param_ids: &[LocalId],
    has_this_param: bool,
    callee: DefId,
    receiver: Option<&TypedExpr>,
    prefix_k: Option<&TypedExpr>,
    args: &[TypedExpr],
) -> bool {
    if callee != self_id || prefix_k.is_some() {
        return false;
    }
    let matches_slice = |exprs: &[&TypedExpr], pids: &[LocalId], allow_this_first: bool| {
        exprs.len() == pids.len()
            && exprs
                .iter()
                .zip(pids.iter())
                .enumerate()
                .all(|(idx, (a, pid))| {
                    (idx == 0 && allow_this_first && matches!(&a.kind, TypedExprKind::This))
                        || matches!(&a.kind, TypedExprKind::Local(id, _) if *id == *pid)
                })
    };
    let all_args: Vec<&TypedExpr> = receiver.into_iter().chain(args.iter()).collect();
    if matches_slice(&all_args, param_ids, has_this_param) {
        return true;
    }
    if has_this_param && receiver.is_none() && !param_ids.is_empty() {
        let arg_refs: Vec<&TypedExpr> = args.iter().collect();
        return matches_slice(&arg_refs, &param_ids[1..], false);
    }
    false
}

type SkipSelfCall<'a> = Option<(DefId, &'a [LocalId], bool)>;

fn collect_expr_slice_calls(
    exprs: &[TypedExpr],
    funcs: &mut BTreeSet<DefId>,
    methods: Option<&mut BTreeSet<DefId>>,
) {
    collect_expr_slice_calls_with_skip(exprs, funcs, methods, None);
}

fn collect_expr_slice_calls_with_skip(
    exprs: &[TypedExpr],
    funcs: &mut BTreeSet<DefId>,
    mut methods: Option<&mut BTreeSet<DefId>>,
    skip_self: SkipSelfCall<'_>,
) {
    for e in exprs {
        collect_expr_calls_with_skip(e, funcs, methods.as_deref_mut(), skip_self);
    }
}

fn collect_expr_calls(
    expr: &TypedExpr,
    funcs: &mut BTreeSet<DefId>,
    methods: Option<&mut BTreeSet<DefId>>,
) {
    collect_expr_calls_with_skip(expr, funcs, methods, None);
}

fn collect_expr_calls_with_skip(
    expr: &TypedExpr,
    funcs: &mut BTreeSet<DefId>,
    mut methods: Option<&mut BTreeSet<DefId>>,
    skip_self: SkipSelfCall<'_>,
) {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            receiver,
            prefix_k,
            args,
            ..
        } => {
            if let Some((self_id, param_ids, has_this)) = skip_self
                && is_exact_self_result_call(
                    self_id,
                    param_ids,
                    has_this,
                    *func,
                    receiver.as_deref(),
                    prefix_k.as_deref(),
                    args,
                )
            {
                return;
            }
            funcs.insert(*func);
            if let Some(r) = receiver {
                collect_expr_calls_with_skip(r, funcs, methods.as_deref_mut(), skip_self);
            }
            if let Some(k) = prefix_k {
                collect_expr_calls_with_skip(k, funcs, methods.as_deref_mut(), skip_self);
            }
            collect_expr_slice_calls_with_skip(args, funcs, methods, skip_self);
        }
        TypedExprKind::NewObject { ctor_id, args, .. } => {
            if let Some(cid) = ctor_id
                && let Some(m) = methods.as_deref_mut()
            {
                m.insert(*cid);
            }
            collect_expr_slice_calls_with_skip(args, funcs, methods, skip_self);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            collect_expr_calls_with_skip(k, funcs, methods.as_deref_mut(), skip_self);
            collect_expr_calls_with_skip(left, funcs, methods.as_deref_mut(), skip_self);
            collect_expr_calls_with_skip(right, funcs, methods, skip_self);
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. }
        | TypedExprKind::Unchanged { exprs: xs, .. } => {
            collect_expr_slice_calls_with_skip(xs, funcs, methods, skip_self);
        }
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cardinality(e)
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::IsType { expr: e, .. }
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e)
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. }
        | TypedExprKind::ConstRef(_, _, Some(e)) => {
            collect_expr_calls_with_skip(e, funcs, methods, skip_self);
        }
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => {
            collect_expr_calls_with_skip(left, funcs, methods.as_deref_mut(), skip_self);
            collect_expr_calls_with_skip(right, funcs, methods, skip_self);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            collect_expr_calls_with_skip(first, funcs, methods.as_deref_mut(), skip_self);
            for (_, rhs) in ops {
                collect_expr_calls_with_skip(rhs, funcs, methods.as_deref_mut(), skip_self);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                collect_expr_calls_with_skip(k, funcs, methods.as_deref_mut(), skip_self);
                collect_expr_calls_with_skip(v, funcs, methods.as_deref_mut(), skip_self);
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            collect_expr_calls_with_skip(receiver, funcs, methods.as_deref_mut(), skip_self);
            for (_, v) in updates {
                collect_expr_calls_with_skip(v, funcs, methods.as_deref_mut(), skip_self);
            }
        }
        _ => collect_compound_expr_calls(expr, funcs, methods, skip_self),
    }
}

fn collect_stmt_slice_calls(
    stmts: &[crate::model::hir::TypedStmt],
    funcs: &mut BTreeSet<DefId>,
    mut methods: Option<&mut BTreeSet<DefId>>,
) {
    for s in stmts {
        collect_stmt_calls(s, funcs, methods.as_deref_mut());
    }
}

fn collect_compound_expr_calls(
    expr: &TypedExpr,
    funcs: &mut BTreeSet<DefId>,
    mut methods: Option<&mut BTreeSet<DefId>>,
    skip_self: SkipSelfCall<'_>,
) {
    match &expr.kind {
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            collect_expr_calls_with_skip(callee, funcs, methods.as_deref_mut(), skip_self);
            collect_expr_slice_calls_with_skip(args, funcs, methods, skip_self);
        }
        TypedExprKind::Index { receiver, indices }
        | TypedExprKind::MemLoc {
            receiver: Some(receiver),
            indices,
            ..
        } => {
            collect_expr_calls_with_skip(receiver, funcs, methods.as_deref_mut(), skip_self);
            collect_expr_slice_calls_with_skip(indices, funcs, methods, skip_self);
        }
        TypedExprKind::MemLoc {
            receiver: None,
            indices,
            ..
        } => collect_expr_slice_calls_with_skip(indices, funcs, methods, skip_self),
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        }
        | TypedExprKind::If {
            cond: receiver,
            then_branch: index,
            else_branch: value,
        } => {
            collect_expr_calls_with_skip(receiver, funcs, methods.as_deref_mut(), skip_self);
            collect_expr_calls_with_skip(index, funcs, methods.as_deref_mut(), skip_self);
            collect_expr_calls_with_skip(value, funcs, methods, skip_self);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            collect_expr_calls_with_skip(receiver, funcs, methods.as_deref_mut(), skip_self);
            if let Some(s) = start {
                collect_expr_calls_with_skip(s, funcs, methods.as_deref_mut(), skip_self);
            }
            if let Some(e) = end {
                collect_expr_calls_with_skip(e, funcs, methods, skip_self);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            collect_expr_slice_calls_with_skip(dims, funcs, methods.as_deref_mut(), skip_self);
            if let Some(i) = init {
                collect_expr_calls_with_skip(i, funcs, methods, skip_self);
            }
        }
        _ => collect_binder_expr_calls(expr, funcs, methods, skip_self),
    }
}

fn collect_binder_expr_calls(
    expr: &TypedExpr,
    funcs: &mut BTreeSet<DefId>,
    mut methods: Option<&mut BTreeSet<DefId>>,
    skip_self: SkipSelfCall<'_>,
) {
    match &expr.kind {
        TypedExprKind::SetComprehension {
            range,
            term,
            map_val,
            ..
        } => {
            if let Some(r) = range {
                collect_expr_calls_with_skip(r, funcs, methods.as_deref_mut(), skip_self);
            }
            if let Some(t) = term {
                collect_expr_calls_with_skip(t, funcs, methods.as_deref_mut(), skip_self);
            }
            if let Some(v) = map_val {
                collect_expr_calls_with_skip(v, funcs, methods, skip_self);
            }
        }
        TypedExprKind::Let { rhs, body, .. } => {
            collect_expr_slice_calls_with_skip(rhs, funcs, methods.as_deref_mut(), skip_self);
            collect_expr_calls_with_skip(body, funcs, methods, skip_self);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            collect_expr_calls_with_skip(scrutinee, funcs, methods.as_deref_mut(), skip_self);
            for c in cases {
                collect_expr_calls_with_skip(&c.body, funcs, methods.as_deref_mut(), skip_self);
            }
        }
        TypedExprKind::Quantifier { range, body, .. } => {
            if let Some(r) = range {
                collect_expr_calls_with_skip(r, funcs, methods.as_deref_mut(), skip_self);
            }
            collect_expr_calls_with_skip(body, funcs, methods, skip_self);
        }
        TypedExprKind::Lambda {
            requires,
            reads,
            body,
            ..
        } => {
            collect_expr_slice_calls_with_skip(requires, funcs, methods.as_deref_mut(), skip_self);
            collect_expr_slice_calls_with_skip(reads, funcs, methods.as_deref_mut(), skip_self);
            collect_expr_calls_with_skip(body, funcs, methods, skip_self);
        }
        TypedExprKind::StmtExpr { stmt, expr } => {
            collect_stmt_calls(stmt, funcs, methods.as_deref_mut());
            collect_expr_calls_with_skip(expr, funcs, methods, skip_self);
        }
        _ => {}
    }
}

fn collect_assign_lhs_calls(
    lhs: &[crate::model::hir::TypedAssignLhs],
    funcs: &mut BTreeSet<DefId>,
    mut methods: Option<&mut BTreeSet<DefId>>,
) {
    for l in lhs {
        match l {
            crate::model::hir::TypedAssignLhs::Local(..) => {}
            crate::model::hir::TypedAssignLhs::Field { receiver, .. } => {
                collect_expr_calls(receiver, funcs, methods.as_deref_mut());
            }
            crate::model::hir::TypedAssignLhs::Index {
                receiver, indices, ..
            } => {
                collect_expr_calls(receiver, funcs, methods.as_deref_mut());
                collect_expr_slice_calls(indices, funcs, methods.as_deref_mut());
            }
        }
    }
}

fn collect_assign_rhs_calls(
    rhs: &[crate::model::hir::TypedAssignRhs],
    funcs: &mut BTreeSet<DefId>,
    mut methods: Option<&mut BTreeSet<DefId>>,
) {
    for r in rhs {
        if let crate::model::hir::TypedAssignRhs::Expr(e) = r {
            collect_expr_calls(e, funcs, methods.as_deref_mut());
        }
    }
}

fn collect_loop_spec_calls(
    invariants: &[crate::model::hir::SpecClauseHir],
    decreases: &[crate::model::hir::TypedDecreases],
    modifies: &[TypedExpr],
    funcs: &mut BTreeSet<DefId>,
    mut methods: Option<&mut BTreeSet<DefId>>,
) {
    for inv in invariants {
        collect_expr_calls(&inv.expr, funcs, methods.as_deref_mut());
    }
    for d in decreases {
        if let crate::model::hir::TypedDecreases::Expr(e) = d {
            collect_expr_calls(e, funcs, methods.as_deref_mut());
        }
    }
    collect_expr_slice_calls(modifies, funcs, methods);
}

fn collect_stmt_calls(
    stmt: &crate::model::hir::TypedStmt,
    funcs: &mut BTreeSet<DefId>,
    mut methods: Option<&mut BTreeSet<DefId>>,
) {
    use crate::model::hir::TypedStmtKind;
    match &stmt.kind {
        TypedStmtKind::Block(xs) => {
            for s in xs {
                collect_stmt_calls(s, funcs, methods.as_deref_mut());
            }
        }
        TypedStmtKind::Opaque { ensures, body } => {
            for e in ensures {
                collect_expr_calls(&e.expr, funcs, methods.as_deref_mut());
            }
            for s in body {
                collect_stmt_calls(s, funcs, methods.as_deref_mut());
            }
        }
        TypedStmtKind::VarDecl { vars, init } => {
            for v in vars {
                if let Some(def) = &v.default {
                    collect_expr_calls(def, funcs, methods.as_deref_mut());
                }
            }
            match init {
                Some(crate::model::hir::TypedVarInit::Assign(rhs)) => {
                    collect_assign_rhs_calls(rhs, funcs, methods);
                }
                Some(crate::model::hir::TypedVarInit::SuchThat { predicate: e, .. }) => {
                    collect_expr_calls(e, funcs, methods);
                }
                None => {}
            }
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            collect_assign_lhs_calls(lhs, funcs, methods.as_deref_mut());
            collect_assign_rhs_calls(rhs, funcs, methods);
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            collect_assign_lhs_calls(lhs, funcs, methods.as_deref_mut());
            collect_expr_calls(predicate, funcs, methods);
        }
        TypedStmtKind::MethodCall {
            method,
            receiver,
            prefix_k,
            args,
            outs,
            ..
        } => {
            if let Some(m) = methods.as_deref_mut() {
                m.insert(*method);
            }
            if let Some(r) = receiver {
                collect_expr_calls(r, funcs, methods.as_deref_mut());
            }
            if let Some(k) = prefix_k {
                collect_expr_calls(k, funcs, methods.as_deref_mut());
            }
            collect_expr_slice_calls(args, funcs, methods.as_deref_mut());
            collect_assign_lhs_calls(outs, funcs, methods);
        }
        TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e, .. }
        | TypedStmtKind::AssumeWf { expr: e } => {
            collect_expr_calls(e, funcs, methods);
        }
        TypedStmtKind::Expect { expr, msg } => {
            collect_expr_calls(expr, funcs, methods.as_deref_mut());
            if let Some(m) = msg {
                collect_expr_calls(m, funcs, methods);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            collect_stmt_calls(inner, funcs, methods);
        }
        TypedStmtKind::Return { values }
        | TypedStmtKind::Print(values)
        | TypedStmtKind::Yield(values) => {
            collect_expr_slice_calls(values, funcs, methods);
        }
        TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => {}
        _ => collect_control_stmt_calls(stmt, funcs, methods),
    }
}

fn collect_control_stmt_calls(
    stmt: &crate::model::hir::TypedStmt,
    funcs: &mut BTreeSet<DefId>,
    mut methods: Option<&mut BTreeSet<DefId>>,
) {
    use crate::model::hir::TypedStmtKind;
    match &stmt.kind {
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                collect_expr_calls(c, funcs, methods.as_deref_mut());
            }
            collect_stmt_slice_calls(then_branch, funcs, methods.as_deref_mut());
            if let Some(el) = else_branch {
                collect_stmt_calls(el, funcs, methods);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                collect_expr_calls(g, funcs, methods.as_deref_mut());
                collect_stmt_slice_calls(b, funcs, methods.as_deref_mut());
            }
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            collect_expr_calls(scrutinee, funcs, methods.as_deref_mut());
            for c in cases {
                collect_stmt_slice_calls(&c.body, funcs, methods.as_deref_mut());
            }
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            collect_expr_calls(expr, funcs, methods.as_deref_mut());
            if let Some(b) = by_block {
                collect_stmt_slice_calls(b, funcs, methods);
            }
        }
        TypedStmtKind::Calc {
            default_op_k,
            lines,
            ..
        } => {
            if let Some(k) = default_op_k {
                collect_expr_calls(k, funcs, methods.as_deref_mut());
            }
            for line in lines {
                collect_expr_calls(&line.expr, funcs, methods.as_deref_mut());
                if let Some(k) = &line.op_k {
                    collect_expr_calls(k, funcs, methods.as_deref_mut());
                }
                for hint in &line.hints {
                    collect_stmt_slice_calls(hint, funcs, methods.as_deref_mut());
                }
            }
        }
        _ => collect_loop_stmt_calls(stmt, funcs, methods),
    }
}

fn collect_loop_stmt_calls(
    stmt: &crate::model::hir::TypedStmt,
    funcs: &mut BTreeSet<DefId>,
    mut methods: Option<&mut BTreeSet<DefId>>,
) {
    use crate::model::hir::TypedStmtKind;
    match &stmt.kind {
        TypedStmtKind::While {
            cond,
            invariants,
            decreases,
            modifies,
            body,
        } => {
            if let Some(c) = cond {
                collect_expr_calls(c, funcs, methods.as_deref_mut());
            }
            collect_loop_spec_calls(
                invariants,
                decreases,
                modifies,
                funcs,
                methods.as_deref_mut(),
            );
            if let Some(b) = body {
                collect_stmt_slice_calls(b, funcs, methods);
            }
        }
        TypedStmtKind::For {
            start,
            end,
            invariants,
            decreases,
            modifies,
            body,
            ..
        } => {
            collect_expr_calls(start, funcs, methods.as_deref_mut());
            if let Some(e) = end {
                collect_expr_calls(e, funcs, methods.as_deref_mut());
            }
            collect_loop_spec_calls(
                invariants,
                decreases,
                modifies,
                funcs,
                methods.as_deref_mut(),
            );
            if let Some(b) = body {
                collect_stmt_slice_calls(b, funcs, methods);
            }
        }
        TypedStmtKind::Forall {
            range,
            ensures,
            body,
            ..
        } => {
            if let Some(r) = range {
                collect_expr_calls(r, funcs, methods.as_deref_mut());
            }
            collect_expr_slice_calls(ensures, funcs, methods.as_deref_mut());
            if let Some(b) = body {
                collect_stmt_slice_calls(b, funcs, methods);
            }
        }
        _ => {}
    }
}

struct TarjanState<'a> {
    edges: &'a [Vec<usize>],
    index: usize,
    indices: Vec<Option<usize>>,
    lowlink: Vec<usize>,
    on_stack: Vec<bool>,
    stack: Vec<usize>,
    sccs: Vec<Vec<usize>>,
}

fn tarjan_scc(n: usize, edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut state = TarjanState {
        edges,
        index: 0,
        indices: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        sccs: Vec::new(),
    };
    for v in 0..n {
        if state.indices[v].is_none() {
            strongconnect(v, &mut state);
        }
    }
    state.sccs
}

fn strongconnect(v: usize, st: &mut TarjanState<'_>) {
    st.indices[v] = Some(st.index);
    st.lowlink[v] = st.index;
    st.index += 1;
    st.stack.push(v);
    st.on_stack[v] = true;

    for &w in &st.edges[v] {
        if st.indices[w].is_none() {
            strongconnect(w, st);
            st.lowlink[v] = st.lowlink[v].min(st.lowlink[w]);
        } else if st.on_stack[w]
            && let Some(wi) = st.indices[w]
        {
            st.lowlink[v] = st.lowlink[v].min(wi);
        }
    }

    if Some(st.lowlink[v]) == st.indices[v] {
        let mut comp = Vec::new();
        while let Some(w) = st.stack.pop() {
            st.on_stack[w] = false;
            comp.push(w);
            if w == v {
                break;
            }
        }
        st.sccs.push(comp);
    }
}
