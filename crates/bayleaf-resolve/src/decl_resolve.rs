use std::collections::{HashMap, HashSet};
use std::hash::BuildHasher;

use bayleaf_core::FileId;
use bayleaf_syntax::{
    Attribute, ConstDecl, DatatypeDecl, Expr, FunctionDecl, ImportDecl, MethodDecl, MethodKind,
    ModuleDecl, NewtypeDecl, TopDecl, TypeDecl, TypeExpr, TypeParam, TypeSynonymRhs,
};

use crate::hir::{
    ConstHir, DatatypeCtorHir, DatatypeFieldHir, DatatypeHir, FunctionHir, MethodHir,
    OpaqueTypeHir, SubsetTypeHir, TypeParamHir, TypedExpr, TypedExprKind, VarDeclHir,
};
use crate::scope::{LocalBinding, LocalScope, ResolverCtx, TypeDef, ValueDef};
use crate::types::{DefId, Ty};

/// Pending body/spec items paired with their AST sources for Pass 2 & Pass 3 resolution.
#[derive(Debug)]
pub struct PendingUnits {
    pub datatypes: Vec<PendingDatatype>,
    pub newtypes: Vec<PendingNewtype>,
    pub types: Vec<PendingType>,
    pub subsets: Vec<PendingSubset>,
    pub consts: Vec<PendingConst>,
    pub functions: Vec<PendingFunction>,
    pub methods: Vec<PendingMethod>,
}

#[derive(Debug)]
pub struct PendingDatatype {
    pub id: DefId,
    pub mod_idx: usize,
    pub type_param_map: HashMap<String, u32>,
    pub decl: DatatypeDecl,
}

#[derive(Debug)]
pub struct PendingNewtype {
    pub id: DefId,
    pub mod_idx: usize,
    pub decl: NewtypeDecl,
}

#[derive(Debug)]
pub struct PendingType {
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
    pub decl: ConstDecl,
}

#[derive(Debug)]
pub struct PendingFunction {
    pub id: DefId,
    pub mod_idx: usize,
    pub enclosing_datatype: Option<DefId>,
    pub type_param_map: HashMap<String, u32>,
    pub decl: FunctionDecl,
}

#[derive(Debug)]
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

pub fn register_declarations(
    ctx: &mut ResolverCtx,
    decls: &[TopDecl],
    mod_idx: usize,
    file_id: FileId,
    is_included: bool,
    pending: &mut PendingUnits,
) {
    let mut imports: Vec<(usize, ImportDecl)> = Vec::new();
    register_top_decls(
        ctx,
        decls,
        mod_idx,
        None,
        file_id,
        is_included,
        pending,
        &mut imports,
    );
    for (imp_mod, imp) in imports {
        resolve_import(ctx, imp_mod, &imp);
    }
}

#[allow(clippy::too_many_arguments)]
fn register_top_decls(
    ctx: &mut ResolverCtx,
    decls: &[TopDecl],
    mod_idx: usize,
    enclosing_dt: Option<DefId>,
    file_id: FileId,
    is_included: bool,
    pending: &mut PendingUnits,
    imports: &mut Vec<(usize, ImportDecl)>,
) {
    for decl in decls {
        match decl {
            TopDecl::Module(m) => {
                register_module(ctx, m, mod_idx, file_id, is_included, pending, imports);
            }
            TopDecl::Import(imp) => {
                imports.push((mod_idx, imp.clone()));
            }
            TopDecl::Datatype(dt) => {
                register_datatype(ctx, dt, mod_idx, file_id, is_included, pending, imports);
            }
            TopDecl::TypeDecl(td) => {
                register_type_decl(ctx, td, mod_idx, pending);
            }
            TopDecl::Newtype(nt) => {
                register_newtype(ctx, nt, mod_idx, pending);
            }
            TopDecl::Const(c) => {
                register_const(ctx, c, mod_idx, file_id, is_included, pending);
            }
            TopDecl::Function(f) => {
                register_function(ctx, f, mod_idx, enclosing_dt, file_id, is_included, pending);
            }
            TopDecl::Method(m) => {
                register_method(ctx, m, mod_idx, enclosing_dt, file_id, is_included, pending);
            }
            TopDecl::Export(_)
            | TopDecl::Class(_)
            | TopDecl::Trait(_)
            | TopDecl::Field(_)
            | TopDecl::Iterator(_) => {}
        }
    }
}

fn register_module(
    ctx: &mut ResolverCtx,
    m: &ModuleDecl,
    parent_mod: usize,
    file_id: FileId,
    is_included: bool,
    pending: &mut PendingUnits,
    imports: &mut Vec<(usize, ImportDecl)>,
) {
    let segs: Vec<String> = m.name.iter().map(|i| i.name.clone()).collect();
    let child_mod = ctx.get_or_create_module(parent_mod, &segs);
    register_top_decls(
        ctx,
        &m.decls,
        child_mod,
        None,
        file_id,
        is_included,
        pending,
        imports,
    );
}

fn resolve_import(ctx: &mut ResolverCtx, mod_idx: usize, imp: &ImportDecl) {
    let target_segs: Vec<String> = imp.target.iter().map(|i| i.name.clone()).collect();
    let Some(target_idx) = ctx.lookup_module_path(mod_idx, &target_segs) else {
        return;
    };
    let local_name = imp
        .local_name
        .as_ref()
        .map(|i| i.name.clone())
        .or_else(|| target_segs.last().cloned());
    if let Some(alias) = local_name {
        ctx.modules[mod_idx]
            .alias_imports
            .insert(alias.clone(), target_idx);
        ctx.modules[mod_idx]
            .values
            .insert(alias, ValueDef::Module(target_idx));
    }
    if imp.opened {
        ctx.modules[mod_idx].opened_imports.push(target_idx);
    }
}

fn build_type_params(
    ctx: &mut ResolverCtx,
    params: &[TypeParam],
) -> (Vec<TypeParamHir>, HashMap<String, u32>) {
    let mut out = Vec::with_capacity(params.len());
    let mut map = HashMap::new();
    for p in params {
        let id = ctx.alloc_type_param();
        map.insert(p.name.name.clone(), id);
        out.push(TypeParamHir {
            id,
            name: p.name.name.clone(),
        });
    }
    (out, map)
}

fn register_datatype(
    ctx: &mut ResolverCtx,
    dt: &DatatypeDecl,
    mod_idx: usize,
    file_id: FileId,
    is_included: bool,
    pending: &mut PendingUnits,
    imports: &mut Vec<(usize, ImportDecl)>,
) {
    let id = ctx.alloc_def();
    let mod_path = ctx.modules[mod_idx].path.clone();
    let boogie_name = make_type_boogie_name(&mod_path, &dt.name.name);
    let (tp_hirs, tp_map) = build_type_params(ctx, &dt.type_params);

    let mut ctor_hirs = Vec::with_capacity(dt.ctors.len());
    for (idx, c) in dt.ctors.iter().enumerate() {
        let mut fields = Vec::with_capacity(c.params.len());
        for (p_idx, p) in c.params.iter().enumerate() {
            let name = p
                .name
                .as_ref()
                .map_or_else(|| format!("_{p_idx}"), |id_n| id_n.name.clone());
            fields.push(DatatypeFieldHir {
                name,
                ty: Ty::Error,
                span: p.span,
            });
        }
        ctor_hirs.push(DatatypeCtorHir {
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

    ctx.program.datatypes.push(DatatypeHir {
        id,
        module_path: mod_path,
        name: dt.name.name.clone(),
        boogie_name,
        is_codatatype: dt.is_codatatype,
        type_params: tp_hirs,
        ctors: ctor_hirs,
        methods: Vec::new(),
        functions: Vec::new(),
        span: dt.span,
    });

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
        pending,
        imports,
    );
}

fn register_type_decl(
    ctx: &mut ResolverCtx,
    td: &TypeDecl,
    mod_idx: usize,
    pending: &mut PendingUnits,
) {
    let mod_path = ctx.modules[mod_idx].path.clone();
    match &td.rhs {
        None => {
            let id = ctx.alloc_def();
            let (tp_hirs, _) = build_type_params(ctx, &td.type_params);
            let boogie_name = make_type_boogie_name(&mod_path, &td.name.name);
            ctx.modules[mod_idx]
                .types
                .insert(td.name.name.clone(), TypeDef::Opaque(id));
            ctx.program.opaques.push(OpaqueTypeHir {
                id,
                module_path: mod_path,
                name: td.name.name.clone(),
                boogie_name,
                type_params: tp_hirs,
                span: td.span,
            });
        }
        Some(TypeSynonymRhs::Synonym(_)) => {
            pending.types.push(PendingType {
                mod_idx,
                decl: td.clone(),
            });
        }
        Some(TypeSynonymRhs::Subset { binder, .. }) => {
            let id = ctx.alloc_def();
            let (tp_hirs, tp_map) = build_type_params(ctx, &td.type_params);
            let boogie_name = make_type_boogie_name(&mod_path, &td.name.name);
            ctx.modules[mod_idx]
                .types
                .insert(td.name.name.clone(), TypeDef::Subset(id));
            let binder_id = ctx.alloc_local();
            ctx.program.subsets.push(SubsetTypeHir {
                id,
                module_path: mod_path,
                name: td.name.name.clone(),
                boogie_name,
                type_params: tp_hirs,
                binder: VarDeclHir {
                    id: binder_id,
                    name: binder.name.clone(),
                    ty: Ty::Int,
                    is_ghost: false,
                    span: binder.span,
                },
                base: Ty::Int,
                constraint: TypedExpr {
                    kind: TypedExprKind::BoolLit(true),
                    ty: Ty::Bool,
                    span: td.span,
                },
                span: td.span,
            });
            pending.subsets.push(PendingSubset {
                id,
                mod_idx,
                type_param_map: tp_map,
                decl: td.clone(),
            });
        }
    }
}

pub fn resolve_type_synonyms_and_subsets(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    // Iterate to fixed point in case type synonyms/newtypes reference later declarations.
    for _pass in 0..3 {
        for pt in &pending.types {
            if let Some(TypeSynonymRhs::Synonym(rhs_te)) = &pt.decl.rhs {
                let (tp_hirs, tp_map) = build_type_params(ctx, &pt.decl.type_params);
                let rhs = resolve_type_expr(ctx, pt.mod_idx, &tp_map, rhs_te);
                let param_ids = tp_hirs.into_iter().map(|t| t.id).collect();
                ctx.modules[pt.mod_idx].types.insert(
                    pt.decl.name.name.clone(),
                    TypeDef::Synonym { param_ids, rhs },
                );
            }
        }
        for pn in &pending.newtypes {
            let base = pn.decl.base.as_ref().map_or(Ty::Int, |b| {
                resolve_type_expr(ctx, pn.mod_idx, &HashMap::new(), b)
            });
            ctx.modules[pn.mod_idx].types.insert(
                pn.decl.name.name.clone(),
                TypeDef::Newtype {
                    id: pn.id,
                    name: pn.decl.name.name.clone(),
                    base,
                },
            );
        }
    }

    for pd in &pending.datatypes {
        let mut resolved_ctors = Vec::with_capacity(pd.decl.ctors.len());
        for c in &pd.decl.ctors {
            let mut fields = Vec::with_capacity(c.params.len());
            for (p_idx, p) in c.params.iter().enumerate() {
                let ty = p.ty.as_ref().map_or(Ty::Error, |t| {
                    resolve_type_expr(ctx, pd.mod_idx, &pd.type_param_map, t)
                });
                let name = p
                    .name
                    .as_ref()
                    .map_or_else(|| format!("_{p_idx}"), |id_n| id_n.name.clone());
                fields.push(DatatypeFieldHir {
                    name,
                    ty,
                    span: p.span,
                });
            }
            resolved_ctors.push(DatatypeCtorHir {
                name: c.name.name.clone(),
                params: fields,
                span: c.span,
            });
        }
        if let Some(dt) = ctx.program.datatypes.iter_mut().find(|d| d.id == pd.id) {
            dt.ctors = resolved_ctors;
        }
    }
}

fn register_newtype(
    ctx: &mut ResolverCtx,
    nt: &NewtypeDecl,
    mod_idx: usize,
    pending: &mut PendingUnits,
) {
    let id = ctx.alloc_def();
    ctx.modules[mod_idx].types.insert(
        nt.name.name.clone(),
        TypeDef::Newtype {
            id,
            name: nt.name.name.clone(),
            base: Ty::Int,
        },
    );
    pending.newtypes.push(PendingNewtype {
        id,
        mod_idx,
        decl: nt.clone(),
    });
}

fn register_const(
    ctx: &mut ResolverCtx,
    c: &ConstDecl,
    mod_idx: usize,
    file_id: FileId,
    is_included: bool,
    pending: &mut PendingUnits,
) {
    let id = ctx.alloc_def();
    let mod_path = ctx.modules[mod_idx].path.clone();
    let boogie_name = make_boogie_name(&mod_path, None, &c.name.name);
    let ty = match &c.ty {
        Some(te) => resolve_type_expr(ctx, mod_idx, &HashMap::new(), te),
        None => ctx.unifier.fresh_proxy(),
    };
    ctx.modules[mod_idx].insert_value(c.name.name.clone(), ValueDef::Const(id));
    ctx.program.consts.push(ConstHir {
        id,
        module_path: mod_path,
        name: c.name.name.clone(),
        boogie_name,
        ty,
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
        decl: c.clone(),
    });
}

fn register_function(
    ctx: &mut ResolverCtx,
    f: &FunctionDecl,
    mod_idx: usize,
    enclosing_datatype: Option<DefId>,
    file_id: FileId,
    is_included: bool,
    pending: &mut PendingUnits,
) {
    let id = ctx.alloc_def();
    let mod_path = ctx.modules[mod_idx].path.clone();
    let owner_name = enclosing_datatype
        .and_then(|dt_id| ctx.datatype(dt_id))
        .map(|d| d.name.clone());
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
    if enclosing_datatype.is_none() {
        ctx.modules[mod_idx].insert_value(f.name.name.clone(), ValueDef::Function(id));
    } else if let Some(dt_id) = enclosing_datatype
        && let Some(dt) = ctx.program.datatypes.iter_mut().find(|d| d.id == dt_id)
    {
        dt.functions.push(id);
    }

    let fuel = extract_fuel_attr(&f.attrs);
    let is_opaque = f.is_opaque || has_attr(&f.attrs, "opaque");
    let is_axiom = has_attr(&f.attrs, "axiom");
    let verify_disabled = attr_bool(&f.attrs, "verify") == Some(false);

    ctx.program.functions.push(FunctionHir {
        id,
        module_path: mod_path,
        name: f.name.name.clone(),
        full_name,
        boogie_name,
        enclosing_datatype,
        kind: f.kind,
        is_opaque,
        is_axiom,
        verify_disabled,
        is_recursive: false,
        scc_id: None,
        fuel,
        type_params: tp_hirs,
        this_param: None,
        params: Vec::new(),
        return_var: None,
        return_ty: Ty::Bool,
        requires: Vec::new(),
        ensures: Vec::new(),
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

fn register_method(
    ctx: &mut ResolverCtx,
    m: &MethodDecl,
    mod_idx: usize,
    enclosing_datatype: Option<DefId>,
    file_id: FileId,
    is_included: bool,
    pending: &mut PendingUnits,
) {
    let id = ctx.alloc_def();
    let mod_path = ctx.modules[mod_idx].path.clone();
    let mname = m
        .name
        .as_ref()
        .map_or_else(|| "constructor".to_owned(), |n| n.name.clone());
    let owner_name = enclosing_datatype
        .and_then(|dt_id| ctx.datatype(dt_id))
        .map(|d| d.name.clone());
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
    if enclosing_datatype.is_none() {
        ctx.modules[mod_idx].insert_value(mname.clone(), ValueDef::Method(id));
    } else if let Some(dt_id) = enclosing_datatype
        && let Some(dt) = ctx.program.datatypes.iter_mut().find(|d| d.id == dt_id)
    {
        dt.methods.push(id);
    }

    let is_opaque = m.is_opaque || has_attr(&m.attrs, "opaque");
    let is_axiom = has_attr(&m.attrs, "axiom");
    let verify_disabled = attr_bool(&m.attrs, "verify") == Some(false);
    let induction_disabled = attr_bool(&m.attrs, "induction") == Some(false);

    ctx.program.methods.push(MethodHir {
        id,
        module_path: mod_path,
        name: mname,
        full_name,
        boogie_name,
        enclosing_datatype,
        kind: m.kind,
        is_opaque,
        is_axiom,
        verify_disabled,
        is_recursive: false,
        scc_id: None,
        induction_disabled,
        induction_vars: Vec::new(),
        type_params: tp_hirs,
        this_param: None,
        params: Vec::new(),
        returns: Vec::new(),
        requires: Vec::new(),
        ensures: Vec::new(),
        decreases: Vec::new(),
        has_explicit_decreases: false,
        body: None,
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

#[allow(clippy::too_many_lines)]
pub fn populate_signatures(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for ps in &pending.subsets {
        if let Some(TypeSynonymRhs::Subset { binder, base, .. }) = &ps.decl.rhs {
            let base_ty = base.as_ref().map_or(Ty::Int, |b| {
                resolve_type_expr(ctx, ps.mod_idx, &ps.type_param_map, b)
            });
            if let Some(sub) = ctx.program.subsets.iter_mut().find(|s| s.id == ps.id) {
                sub.base = base_ty.clone();
                sub.binder.ty = base_ty;
                let _ = binder;
            }
        }
    }

    for pc in &pending.consts {
        let ty = match &pc.decl.ty {
            Some(te) => resolve_type_expr(ctx, pc.mod_idx, &HashMap::new(), te),
            None => ctx.unifier.fresh_proxy(),
        };
        if let Some(c) = ctx.program.consts.iter_mut().find(|c| c.id == pc.id) {
            c.ty = ty;
        }
    }

    for pf in &pending.functions {
        let mut params = Vec::with_capacity(pf.decl.params.len());
        for p in &pf.decl.params {
            let id = ctx.alloc_local();
            let ty = match &p.ty {
                Some(t) => resolve_type_expr(ctx, pf.mod_idx, &pf.type_param_map, t),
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
                span: p.span,
            });
        }
        let return_ty = match pf.decl.kind {
            bayleaf_syntax::FunctionKind::Predicate
            | bayleaf_syntax::FunctionKind::PredicateMethod
            | bayleaf_syntax::FunctionKind::LeastPredicate
            | bayleaf_syntax::FunctionKind::GreatestPredicate
            | bayleaf_syntax::FunctionKind::TwostatePredicate => Ty::Bool,
            _ => pf.decl.return_type.as_ref().map_or(Ty::Bool, |t| {
                resolve_type_expr(ctx, pf.mod_idx, &pf.type_param_map, t)
            }),
        };
        let return_var = pf.decl.return_name.as_ref().map(|rn| VarDeclHir {
            id: ctx.alloc_local(),
            name: rn.name.clone(),
            ty: return_ty.clone(),
            is_ghost: false,
            span: rn.span,
        });
        let this_param = pf.enclosing_datatype.and_then(|dt_id| {
            let dt = ctx.datatype(dt_id)?.clone();
            let args = dt
                .type_params
                .iter()
                .map(|tp| Ty::TypeParam {
                    id: tp.id,
                    name: tp.name.clone(),
                })
                .collect();
            Some(VarDeclHir {
                id: ctx.alloc_local(),
                name: "this".to_owned(),
                ty: Ty::Datatype {
                    id: dt_id,
                    name: dt.name,
                    args,
                },
                is_ghost: false,
                span: pf.decl.span,
            })
        });
        if let Some(f) = ctx.function_mut(pf.id) {
            f.params = params;
            f.return_ty = return_ty;
            f.return_var = return_var;
            f.this_param = this_param;
        }
    }

    for pm in &pending.methods {
        let mut params = Vec::with_capacity(pm.decl.params.len());
        for p in &pm.decl.params {
            let id = ctx.alloc_local();
            let ty = match &p.ty {
                Some(t) => resolve_type_expr(ctx, pm.mod_idx, &pm.type_param_map, t),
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
                span: p.span,
            });
        }
        let mut returns = Vec::with_capacity(pm.decl.returns.len());
        for r in &pm.decl.returns {
            let id = ctx.alloc_local();
            let ty = match &r.ty {
                Some(t) => resolve_type_expr(ctx, pm.mod_idx, &pm.type_param_map, t),
                None => ctx.unifier.fresh_proxy(),
            };
            let name = r
                .name
                .as_ref()
                .map_or_else(|| format!("_ret{}", id.0), |n| n.name.clone());
            returns.push(VarDeclHir {
                id,
                name,
                ty,
                is_ghost: r.is_ghost,
                span: r.span,
            });
        }
        let this_param = pm.enclosing_datatype.and_then(|dt_id| {
            let dt = ctx.datatype(dt_id)?.clone();
            let args = dt
                .type_params
                .iter()
                .map(|tp| Ty::TypeParam {
                    id: tp.id,
                    name: tp.name.clone(),
                })
                .collect();
            Some(VarDeclHir {
                id: ctx.alloc_local(),
                name: "this".to_owned(),
                ty: Ty::Datatype {
                    id: dt_id,
                    name: dt.name,
                    args,
                },
                is_ghost: false,
                span: pm.decl.span,
            })
        });
        if let Some(m) = ctx.method_mut(pm.id) {
            m.params = params;
            m.returns = returns;
            m.this_param = this_param;
        }
    }
    let _ = MethodKind::Method;
}

#[must_use]
#[allow(clippy::too_many_lines)]
pub fn resolve_type_expr<S: BuildHasher>(
    ctx: &ResolverCtx,
    mod_idx: usize,
    type_params: &HashMap<String, u32, S>,
    te: &TypeExpr,
) -> Ty {
    match te {
        TypeExpr::Primitive(name, _) => match name.as_str() {
            "bool" => Ty::Bool,
            "int" => Ty::Int,
            "nat" => Ty::Nat,
            "real" => Ty::Real,
            "char" => Ty::Char,
            "string" => Ty::string(),
            "ORDINAL" => Ty::Ordinal,
            "object" => Ty::Object { nullable: false },
            "object?" => Ty::Object { nullable: true },
            other => parse_bv_type(other).unwrap_or(Ty::Error),
        },
        TypeExpr::Tuple { elems, .. } => {
            if elems.len() == 1 {
                return resolve_type_expr(ctx, mod_idx, type_params, &elems[0]);
            }
            let resolved = elems
                .iter()
                .map(|e| resolve_type_expr(ctx, mod_idx, type_params, e))
                .collect();
            Ty::Tuple(resolved)
        }
        TypeExpr::Arrow {
            kind, params, ret, ..
        } => Ty::Arrow {
            kind: *kind,
            params: params
                .iter()
                .map(|p| resolve_type_expr(ctx, mod_idx, type_params, p))
                .collect(),
            ret: Box::new(resolve_type_expr(ctx, mod_idx, type_params, ret)),
        },
        TypeExpr::Infer(_) => Ty::Error,
        TypeExpr::Named { path, args, .. } => {
            let segs: Vec<String> = path.iter().map(|i| i.name.clone()).collect();
            let resolved_args: Vec<Ty> = args
                .iter()
                .map(|a| resolve_type_expr(ctx, mod_idx, type_params, a))
                .collect();
            if segs.len() == 1 {
                let first = segs[0].as_str();
                if let Some(&tp_id) = type_params.get(first) {
                    return Ty::TypeParam {
                        id: tp_id,
                        name: first.to_owned(),
                    };
                }
                match first {
                    "bool" => return Ty::Bool,
                    "int" => return Ty::Int,
                    "nat" => return Ty::Nat,
                    "real" => return Ty::Real,
                    "char" => return Ty::Char,
                    "string" => return Ty::string(),
                    "ORDINAL" => return Ty::Ordinal,
                    "object" => return Ty::Object { nullable: false },
                    "object?" => return Ty::Object { nullable: true },
                    "seq" => {
                        return Ty::Seq(Box::new(
                            resolved_args.into_iter().next().unwrap_or(Ty::Error),
                        ));
                    }
                    "set" => {
                        return Ty::Set(Box::new(
                            resolved_args.into_iter().next().unwrap_or(Ty::Error),
                        ));
                    }
                    "iset" => {
                        return Ty::ISet(Box::new(
                            resolved_args.into_iter().next().unwrap_or(Ty::Error),
                        ));
                    }
                    "multiset" => {
                        return Ty::MultiSet(Box::new(
                            resolved_args.into_iter().next().unwrap_or(Ty::Error),
                        ));
                    }
                    "map" => {
                        let mut it = resolved_args.into_iter();
                        let k = it.next().unwrap_or(Ty::Error);
                        let v = it.next().unwrap_or(Ty::Error);
                        return Ty::Map(Box::new(k), Box::new(v));
                    }
                    "imap" => {
                        let mut it = resolved_args.into_iter();
                        let k = it.next().unwrap_or(Ty::Error);
                        let v = it.next().unwrap_or(Ty::Error);
                        return Ty::IMap(Box::new(k), Box::new(v));
                    }
                    other => {
                        if let Some(bv) = parse_bv_type(other) {
                            return bv;
                        }
                        if let Some(arr) = parse_array_type(other, &resolved_args) {
                            return arr;
                        }
                    }
                }
            }
            let Some(td) = ctx.lookup_type_def(mod_idx, &segs) else {
                return Ty::Error;
            };
            match td {
                TypeDef::Datatype(id) => {
                    let name = ctx
                        .datatype(id)
                        .map_or_else(|| segs.join("."), |d| d.name.clone());
                    Ty::Datatype {
                        id,
                        name,
                        args: resolved_args,
                    }
                }
                TypeDef::Subset(id) => {
                    let (name, base) = ctx.subset(id).map_or_else(
                        || (segs.join("."), Ty::Int),
                        |s| (s.name.clone(), s.base.clone()),
                    );
                    Ty::Subset {
                        id,
                        name,
                        base: Box::new(base),
                        args: resolved_args,
                    }
                }
                TypeDef::Opaque(id) => {
                    let name = ctx
                        .opaque(id)
                        .map_or_else(|| segs.join("."), |o| o.name.clone());
                    Ty::Opaque {
                        id,
                        name,
                        args: resolved_args,
                    }
                }
                TypeDef::Synonym { param_ids, rhs } => {
                    let mapping: Vec<(u32, Ty)> =
                        param_ids.into_iter().zip(resolved_args).collect();
                    rhs.substitute_params(&mapping)
                }
                TypeDef::Newtype { id, name, base } => Ty::Newtype {
                    id,
                    name,
                    base: Box::new(base),
                },
                TypeDef::Class { id, name } => Ty::Class {
                    id,
                    name,
                    args: resolved_args,
                    nullable: false,
                },
                TypeDef::Trait { id, name } => Ty::Trait {
                    id,
                    name,
                    args: resolved_args,
                    nullable: false,
                },
            }
        }
    }
}

fn parse_bv_type(name: &str) -> Option<Ty> {
    let rest = name.strip_prefix("bv")?;
    let bits: u32 = rest.parse().ok()?;
    Some(Ty::BitVec(bits))
}

fn parse_array_type(name: &str, args: &[Ty]) -> Option<Ty> {
    let rest = name.strip_prefix("array")?;
    let (dims_str, nullable) = rest.strip_suffix('?').map_or((rest, false), |s| (s, true));
    let dims: usize = if dims_str.is_empty() {
        1
    } else {
        dims_str.parse().ok()?
    };
    let elem = args.first().cloned().unwrap_or(Ty::Error);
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
            },
        );
    }
    for r in returns {
        let b = LocalBinding {
            id: r.id,
            ty: r.ty.clone(),
            is_ghost: r.is_ghost,
        };
        scope.insert(r.name.clone(), b.clone());
        scope.return_vars.push(b);
    }
    let _ = ctx;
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
        let mut called = HashSet::new();
        for req in &func.requires {
            collect_func_calls(&req.expr, &mut called);
        }
        for ens in &func.ensures {
            collect_func_calls(&ens.expr, &mut called);
        }
        if let Some(body) = &func.body {
            collect_func_calls(body, &mut called);
        }
        for cid in called {
            if let Some(&cidx) = id_to_idx.get(&cid) {
                func_edges[idx].push(cidx);
            }
        }
    }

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
        let mut called = HashSet::new();
        if let Some(body) = &meth.body {
            for s in body {
                collect_method_calls(s, &mut called);
            }
        }
        for cid in called {
            if let Some(&cidx) = m_id_to_idx.get(&cid) {
                meth_edges[idx].push(cidx);
            }
        }
    }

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

#[allow(clippy::too_many_lines)]
fn collect_func_calls(expr: &TypedExpr, out: &mut HashSet<DefId>) {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            ..
        } => {
            out.insert(*func);
            if let Some(r) = receiver {
                collect_func_calls(r, out);
            }
            for a in args {
                collect_func_calls(a, out);
            }
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs) => {
            for x in xs {
                collect_func_calls(x, out);
            }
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
        | TypedExprKind::Fresh { expr: e, .. } => collect_func_calls(e, out),
        TypedExprKind::Binary { left, right, .. } => {
            collect_func_calls(left, out);
            collect_func_calls(right, out);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            collect_func_calls(first, out);
            for (_, rhs) in ops {
                collect_func_calls(rhs, out);
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            collect_func_calls(len, out);
            collect_func_calls(init, out);
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                collect_func_calls(k, out);
                collect_func_calls(v, out);
            }
        }
        TypedExprKind::SetComprehension {
            range,
            term,
            map_val,
            ..
        } => {
            if let Some(r) = range {
                collect_func_calls(r, out);
            }
            if let Some(t) = term {
                collect_func_calls(t, out);
            }
            if let Some(v) = map_val {
                collect_func_calls(v, out);
            }
        }
        TypedExprKind::DatatypeCtor { args, .. } => {
            for a in args {
                collect_func_calls(a, out);
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            collect_func_calls(receiver, out);
            for (_, v) in updates {
                collect_func_calls(v, out);
            }
        }
        TypedExprKind::Apply { callee, args } => {
            collect_func_calls(callee, out);
            for a in args {
                collect_func_calls(a, out);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            collect_func_calls(receiver, out);
            for i in indices {
                collect_func_calls(i, out);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            collect_func_calls(receiver, out);
            collect_func_calls(index, out);
            collect_func_calls(value, out);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            collect_func_calls(receiver, out);
            if let Some(s) = start {
                collect_func_calls(s, out);
            }
            if let Some(e) = end {
                collect_func_calls(e, out);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_func_calls(cond, out);
            collect_func_calls(then_branch, out);
            collect_func_calls(else_branch, out);
        }
        TypedExprKind::Let { rhs, body, .. } => {
            for r in rhs {
                collect_func_calls(r, out);
            }
            collect_func_calls(body, out);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            collect_func_calls(scrutinee, out);
            for c in cases {
                collect_func_calls(&c.body, out);
            }
        }
        TypedExprKind::Quantifier { range, body, .. } => {
            if let Some(r) = range {
                collect_func_calls(r, out);
            }
            collect_func_calls(body, out);
        }
        TypedExprKind::Lambda { requires, body, .. } => {
            for r in requires {
                collect_func_calls(r, out);
            }
            collect_func_calls(body, out);
        }
        TypedExprKind::StmtExpr { stmt, expr } => {
            let mut m = HashSet::new();
            collect_method_calls_and_funcs(stmt, out, &mut m);
            collect_func_calls(expr, out);
        }
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::CharLit(_)
        | TypedExprKind::StringLit(_)
        | TypedExprKind::Local(_, _)
        | TypedExprKind::ConstRef(_, _)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Error => {}
    }
}

fn collect_method_calls(stmt: &crate::hir::TypedStmt, out: &mut HashSet<DefId>) {
    let mut f = HashSet::new();
    collect_method_calls_and_funcs(stmt, &mut f, out);
}

#[allow(clippy::too_many_lines)]
fn collect_method_calls_and_funcs(
    stmt: &crate::hir::TypedStmt,
    funcs: &mut HashSet<DefId>,
    methods: &mut HashSet<DefId>,
) {
    use crate::hir::TypedStmtKind;
    match &stmt.kind {
        TypedStmtKind::Block(xs) | TypedStmtKind::Opaque { body: xs, .. } => {
            for s in xs {
                collect_method_calls_and_funcs(s, funcs, methods);
            }
        }
        TypedStmtKind::MethodCall {
            method,
            receiver,
            args,
            ..
        } => {
            methods.insert(*method);
            if let Some(r) = receiver {
                collect_func_calls(r, funcs);
            }
            for a in args {
                collect_func_calls(a, funcs);
            }
        }
        TypedStmtKind::ExprStmt(e) | TypedStmtKind::Assume { expr: e } => {
            collect_func_calls(e, funcs);
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                collect_func_calls(c, funcs);
            }
            for s in then_branch {
                collect_method_calls_and_funcs(s, funcs, methods);
            }
            if let Some(el) = else_branch {
                collect_method_calls_and_funcs(el, funcs, methods);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                collect_func_calls(g, funcs);
                for s in b {
                    collect_method_calls_and_funcs(s, funcs, methods);
                }
            }
        }
        TypedStmtKind::While { cond, body, .. } => {
            if let Some(c) = cond {
                collect_func_calls(c, funcs);
            }
            if let Some(b) = body {
                for s in b {
                    collect_method_calls_and_funcs(s, funcs, methods);
                }
            }
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            collect_func_calls(scrutinee, funcs);
            for c in cases {
                for s in &c.body {
                    collect_method_calls_and_funcs(s, funcs, methods);
                }
            }
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            collect_func_calls(expr, funcs);
            if let Some(b) = by_block {
                for s in b {
                    collect_method_calls_and_funcs(s, funcs, methods);
                }
            }
        }
        TypedStmtKind::Forall {
            range,
            ensures,
            body,
            ..
        } => {
            if let Some(r) = range {
                collect_func_calls(r, funcs);
            }
            for e in ensures {
                collect_func_calls(e, funcs);
            }
            if let Some(b) = body {
                for s in b {
                    collect_method_calls_and_funcs(s, funcs, methods);
                }
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            collect_method_calls_and_funcs(inner, funcs, methods);
        }
        TypedStmtKind::VarDecl { .. }
        | TypedStmtKind::Assign { .. }
        | TypedStmtKind::AssignSuchThat { .. }
        | TypedStmtKind::For { .. }
        | TypedStmtKind::Expect { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Return { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. }
        | TypedStmtKind::Print => {}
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
