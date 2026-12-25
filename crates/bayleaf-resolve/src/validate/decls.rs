use std::collections::{BTreeMap, HashMap, HashSet};

use bayleaf_core::Span;
use bayleaf_syntax::{Attribute, Expr, MethodKind, Param, TopDecl};

use crate::model::hir::{FieldHir, TypedExpr, TypedExprKind};
use crate::model::scope::ResolverCtx;
use crate::model::types::{DefId, Ty};
use crate::passes::decl_resolve::PendingUnits;

use super::meta::{ValidationMeta, is_inc};
use super::types::{supports_auto_init, supports_auto_init_in_mod, supports_nonempty};
use super::visitor::{HirVisitor, walk_expr};

pub(super) fn validate_declarations(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    diags: &mut Vec<(Span, String)>,
) {
    check_modules_and_duplicates(ctx, pending, diags);
    check_module_cycles_and_names(ctx, pending, diags);
    check_decl_cycles(ctx, pending, diags);
    check_duplicate_members(pending, diags);
    check_default_param_order(pending, diags);
    validate_at_attributes(pending, diags);
}

#[allow(clippy::too_many_lines)]
fn check_modules_and_duplicates(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    diags: &mut Vec<(Span, String)>,
) {
    for (sp, msg) in &pending.pre_validation_diags {
        if !is_inc(pending, *sp) {
            diags.push((*sp, msg.clone()));
        }
    }

    // Duplicate top-level type declarations per module (skipping refining decls & included files).
    let mut type_names: HashMap<usize, HashMap<String, Span>> = HashMap::new();
    let mut check_top_type = |mod_idx: usize, name: &str, is_refining: bool, span: Span| {
        if is_inc(pending, span) || is_refining {
            return;
        }
        let seen = type_names.entry(mod_idx).or_default();
        if seen.insert(name.to_owned(), span).is_some()
            || ctx
                .modules
                .get(mod_idx)
                .is_some_and(|m| m.submodules.contains_key(name))
        {
            diags.push((
                span,
                format!("duplicate name of top-level declaration: {name}"),
            ));
        }
    };
    for pd in &pending.datatypes {
        check_top_type(
            pd.mod_idx,
            &pd.decl.name.name,
            pd.decl.is_refining,
            pd.decl.span,
        );
    }
    for pc in &pending.classes {
        check_top_type(
            pc.mod_idx,
            &pc.decl.name.name,
            pc.decl.is_refining,
            pc.decl.span,
        );
    }
    for pt in &pending.traits {
        check_top_type(
            pt.mod_idx,
            &pt.decl.name.name,
            pt.decl.is_refining,
            pt.decl.span,
        );
    }
    for pn in &pending.newtypes {
        check_top_type(
            pn.mod_idx,
            &pn.decl.name.name,
            pn.decl.is_refining,
            pn.decl.span,
        );
    }
    for po in &pending.opaques {
        check_top_type(
            po.mod_idx,
            &po.decl.name.name,
            po.decl.is_refining,
            po.decl.span,
        );
    }
    for ps in &pending.subsets {
        check_top_type(
            ps.mod_idx,
            &ps.decl.name.name,
            ps.decl.is_refining,
            ps.decl.span,
        );
    }
    for pt in &pending.types {
        check_top_type(
            pt.mod_idx,
            &pt.decl.name.name,
            pt.decl.is_refining,
            pt.decl.span,
        );
    }

    // Duplicate top-level value members per module (const / function / method).
    let mut top_vals: HashMap<usize, HashMap<String, Span>> = HashMap::new();
    let mut check_top_val = |mod_idx: usize, name: &str, is_refining: bool, span: Span| {
        if is_inc(pending, span) || is_refining {
            return;
        }
        let seen = top_vals.entry(mod_idx).or_default();
        if seen.insert(name.to_owned(), span).is_some()
            || ctx
                .modules
                .get(mod_idx)
                .is_some_and(|m| m.submodules.contains_key(name))
        {
            diags.push((span, format!("Duplicate member name: {name}")));
        }
    };
    for pc in &pending.consts {
        if pc.enclosing_type.is_none() {
            check_top_val(pc.mod_idx, &pc.decl.name.name, false, pc.decl.span);
        }
    }
    for pf in &pending.functions {
        if pf.enclosing_datatype.is_none() {
            check_top_val(
                pf.mod_idx,
                &pf.decl.name.name,
                pf.decl.is_refining,
                pf.decl.span,
            );
        }
    }
    for pm in &pending.methods {
        if pm.enclosing_datatype.is_none()
            && let Some(n) = &pm.decl.name
        {
            check_top_val(pm.mod_idx, &n.name, pm.decl.is_refining, pm.decl.span);
        }
    }

    // Abstract `:` import only allowed inside abstract/replaceable modules, and compiled modules cannot import non-replaceable abstract modules.
    for &(dest_mod, lookup_mod, ref imp) in &pending.imports {
        if is_inc(pending, imp.span) || pending.inherited_imports.contains(&(dest_mod, imp.span)) {
            continue;
        }
        let dest_abs = ctx.modules.get(dest_mod).is_some_and(|m| m.is_abstract);
        if imp.is_abstract && !dest_abs {
            let alias = imp.local_name.as_ref().map_or_else(
                || imp.target.last().map_or("import", |i| i.name.as_str()),
                |i| i.name.as_str(),
            );
            diags.push((
                imp.span,
                format!(
                    "The abstract import named {alias} (using :) may only be used in an abstract or replaceable module"
                ),
            ));
        }
        if !imp.is_abstract && !dest_abs {
            let path: Vec<String> = imp.target.iter().map(|i| i.name.clone()).collect();
            if let Some(target_mod) = ctx.lookup_module_path(lookup_mod, &path)
                && ctx
                    .modules
                    .get(target_mod)
                    .is_some_and(|m| m.is_abstract && !m.is_replaceable)
            {
                let dest_name = ctx
                    .modules
                    .get(dest_mod)
                    .map_or("module", |m| m.path.last().map_or("module", String::as_str));
                let tgt_name = ctx.modules.get(target_mod).map_or("abstract", |m| {
                    m.path.last().map_or("abstract", String::as_str)
                });
                diags.push((
                    imp.span,
                    format!(
                        "a compiled module ({dest_name}) is not allowed to import an abstract module ({tgt_name})"
                    ),
                ));
            }
        }
    }
}

fn check_module_cycles_and_names(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    diags: &mut Vec<(Span, String)>,
) {
    // 1. Duplicate export set names and duplicate import names within a module.
    let mut exports_by_mod: HashMap<usize, HashMap<&str, Span>> = HashMap::new();
    for (mod_idx, exp) in &pending.exports {
        if is_inc(pending, exp.span) {
            continue;
        }
        let map = exports_by_mod.entry(*mod_idx).or_default();
        let name = exp.name.as_ref().map_or("", |i| i.name.as_str());
        if !name.is_empty() && map.insert(name, exp.span).is_some() {
            diags.push((exp.span, format!("duplicate name of export set: {name}")));
        }
    }

    let mut import_spans: HashMap<usize, HashMap<&str, Span>> = HashMap::new();
    let mut import_edges: BTreeMap<usize, Vec<(usize, Span)>> = BTreeMap::new();
    for &(mod_idx, lookup_mod, ref imp) in &pending.imports {
        if is_inc(pending, imp.span) || mod_idx != lookup_mod {
            continue;
        }
        let local_name = imp
            .local_name
            .as_ref()
            .or_else(|| imp.target.last())
            .map_or("", |i| i.name.as_str());
        if !local_name.is_empty() {
            let mod_scope = &ctx.modules[mod_idx];
            if !imp.opened && mod_idx != 0 && mod_scope.submodules.contains_key(local_name) {
                diags.push((
                    imp.span,
                    format!(
                        "Import declaration uses same name as a module in the same scope: {local_name}"
                    ),
                ));
            }
            let seen = import_spans.entry(mod_idx).or_default();
            if seen.insert(local_name, imp.span).is_some() {
                diags.push((imp.span, format!("Duplicate name of import: {local_name}")));
            }
        }
        let path: Vec<String> = imp.target.iter().map(|i| i.name.clone()).collect();
        if let Some(target_mod) = ctx.lookup_module_path(lookup_mod, &path) {
            import_edges
                .entry(mod_idx)
                .or_default()
                .push((target_mod, imp.span));
            let mut anc = ctx.modules[target_mod].parent;
            while let Some(p) = anc {
                if p == 0 {
                    break;
                }
                if !is_mod_descendant(ctx, mod_idx, p) {
                    import_edges.entry(mod_idx).or_default().push((p, imp.span));
                }
                anc = ctx.modules[p].parent;
            }
        }
    }

    // 2. Module dependency cycle detection: parent -> child submodule, importer -> imported.
    // Skip export views.
    let mut state: HashMap<usize, u8> = HashMap::new(); // 1=visiting, 2=done
    for (&mod_idx, edges) in &import_edges {
        if ctx.modules[mod_idx].is_export_view {
            continue;
        }
        if !edges.is_empty() {
            dfs_mod_cycle(ctx, mod_idx, &import_edges, &mut state, diags);
        }
    }
}

fn is_mod_descendant(ctx: &ResolverCtx, node: usize, ancestor: usize) -> bool {
    let mut cur = Some(node);
    while let Some(c) = cur {
        if c == ancestor {
            return true;
        }
        cur = ctx.modules.get(c).and_then(|m| m.parent);
    }
    false
}

fn dfs_mod_cycle(
    ctx: &ResolverCtx,
    u: usize,
    import_edges: &BTreeMap<usize, Vec<(usize, Span)>>,
    state: &mut HashMap<usize, u8>,
    diags: &mut Vec<(Span, String)>,
) -> bool {
    match state.get(&u).copied() {
        Some(1) => return true,
        Some(2) => return false,
        _ => {}
    }
    state.insert(u, 1);
    if let Some(edges) = import_edges.get(&u) {
        for &(v, span) in edges {
            if !ctx.modules[v].is_export_view && dfs_mod_cycle(ctx, v, import_edges, state, diags) {
                diags.push((
                    span,
                    "module definition contains a cycle (note: parent modules implicitly depend on submodules)".to_owned(),
                ));
                state.insert(u, 2);
                return false;
            }
        }
    }
    let mut subs: Vec<usize> = ctx.modules[u].submodules.values().copied().collect();
    subs.sort_unstable();
    for sub in subs {
        if !ctx.modules[sub].is_export_view && dfs_mod_cycle(ctx, sub, import_edges, state, diags) {
            state.insert(u, 2);
            return true;
        }
    }
    state.insert(u, 2);
    false
}

fn check_decl_cycles(ctx: &ResolverCtx, pending: &PendingUnits, diags: &mut Vec<(Span, String)>) {
    let mut adj: HashMap<DefId, Vec<DefId>> = HashMap::new();
    let mut spans: HashMap<DefId, Span> = HashMap::new();
    let mut names: HashMap<DefId, &str> = HashMap::new();
    let mut fn_ids: HashSet<DefId> = HashSet::new();

    for st in &ctx.program.subsets {
        if is_inc(pending, st.span) {
            continue;
        }
        spans.insert(st.id, st.span);
        names.insert(st.id, st.name.as_str());
        let deps = adj.entry(st.id).or_default();
        collect_ty_def_ids(&st.base, deps);
        collect_expr_decl_refs(&st.constraint, deps);
    }
    for nt in &ctx.program.newtypes {
        if is_inc(pending, nt.span) {
            continue;
        }
        spans.insert(nt.id, nt.span);
        names.insert(nt.id, nt.name.as_str());
        let deps = adj.entry(nt.id).or_default();
        collect_ty_def_ids(&nt.base, deps);
        if let Some(c) = &nt.constraint {
            collect_expr_decl_refs(c, deps);
        }
    }
    for c in &ctx.program.consts {
        if c.is_included || is_inc(pending, c.span) {
            continue;
        }
        spans.insert(c.id, c.span);
        names.insert(c.id, c.name.as_str());
        let deps = adj.entry(c.id).or_default();
        collect_ty_def_ids(&c.ty, deps);
        if let Some(init) = &c.init {
            collect_expr_decl_refs(init, deps);
        }
    }
    for f in &ctx.program.functions {
        if f.is_included || is_inc(pending, f.span) {
            continue;
        }
        fn_ids.insert(f.id);
        spans.insert(f.id, f.span);
        names.insert(f.id, f.name.as_str());
        let deps = adj.entry(f.id).or_default();
        for p in &f.params {
            collect_ty_def_ids(&p.ty, deps);
        }
        collect_ty_def_ids(&f.return_ty, deps);
    }

    let mut color: HashMap<DefId, u8> = HashMap::new();
    let mut keys: Vec<DefId> = adj.keys().copied().collect();
    keys.sort_unstable();
    for id in keys {
        if color.get(&id).copied().unwrap_or(0) == 0 {
            dfs_decl_cycle(id, &adj, &spans, &names, &fn_ids, &mut color, diags);
        }
    }
}

fn dfs_decl_cycle(
    u: DefId,
    adj: &HashMap<DefId, Vec<DefId>>,
    spans: &HashMap<DefId, Span>,
    names: &HashMap<DefId, &str>,
    fn_ids: &HashSet<DefId>,
    color: &mut HashMap<DefId, u8>,
    diags: &mut Vec<(Span, String)>,
) {
    color.insert(u, 1);
    if let Some(neighbors) = adj.get(&u) {
        for &v in neighbors {
            if !adj.contains_key(&v) {
                continue;
            }
            match color.get(&v).copied().unwrap_or(0) {
                1 => {
                    if let (Some(&sp), Some(&uname), Some(&vname)) =
                        (spans.get(&u), names.get(&u), names.get(&v))
                    {
                        if fn_ids.contains(&u) && u == v {
                            continue;
                        }
                        diags.push((
                            sp,
                            format!("Cyclic dependency among declarations: {uname} -> {vname}"),
                        ));
                    }
                }
                0 => dfs_decl_cycle(v, adj, spans, names, fn_ids, color, diags),
                _ => {}
            }
        }
    }
    color.insert(u, 2);
}

fn collect_ty_def_ids(ty: &Ty, out: &mut Vec<DefId>) {
    match ty {
        Ty::Subset { id, base, args, .. } => {
            out.push(*id);
            collect_ty_def_ids(base, out);
            for a in args {
                collect_ty_def_ids(a, out);
            }
        }
        Ty::Newtype { id, base, .. } => {
            out.push(*id);
            collect_ty_def_ids(base, out);
        }
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Array { elem: t, .. } => {
            collect_ty_def_ids(t, out);
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            collect_ty_def_ids(k, out);
            collect_ty_def_ids(v, out);
        }
        Ty::Tuple(es) => {
            for e in es {
                collect_ty_def_ids(e, out);
            }
        }
        Ty::Arrow { params, ret, .. } => {
            for p in params {
                collect_ty_def_ids(p, out);
            }
            collect_ty_def_ids(ret, out);
        }
        Ty::Datatype { args, .. }
        | Ty::Opaque { args, .. }
        | Ty::Class { args, .. }
        | Ty::Trait { args, .. } => {
            for a in args {
                collect_ty_def_ids(a, out);
            }
        }
        _ => {}
    }
}

fn collect_expr_decl_refs(expr: &TypedExpr, out: &mut Vec<DefId>) {
    struct DeclRefCollector<'a> {
        out: &'a mut Vec<DefId>,
    }
    impl HirVisitor for DeclRefCollector<'_> {
        fn visit_expr(&mut self, expr: &TypedExpr) {
            match &expr.kind {
                TypedExprKind::ConstRef(id, _, _) => self.out.push(*id),
                TypedExprKind::FunctionCall {
                    func, type_args, ..
                } => {
                    self.out.push(*func);
                    for t in type_args {
                        collect_ty_def_ids(t, self.out);
                    }
                }
                TypedExprKind::DatatypeCtor { type_args, .. }
                | TypedExprKind::NewObject { type_args, .. } => {
                    for t in type_args {
                        collect_ty_def_ids(t, self.out);
                    }
                }
                TypedExprKind::Cast { to, .. } => collect_ty_def_ids(to, self.out),
                TypedExprKind::IsType { target, .. } => collect_ty_def_ids(target, self.out),
                _ => {}
            }
            walk_expr(self, expr);
        }
    }
    let mut collector = DeclRefCollector { out };
    collector.visit_expr(expr);
}

fn check_duplicate_members(pending: &PendingUnits, diags: &mut Vec<(Span, String)>) {
    let check_members = |members: &[TopDecl], diags: &mut Vec<(Span, String)>| {
        let mut seen: HashSet<&str> = HashSet::new();
        for d in members {
            match d {
                TopDecl::Field(f) => {
                    for (name, _) in &f.names {
                        if !seen.insert(name.name.as_str()) {
                            diags
                                .push((name.span, format!("Duplicate member name: {}", name.name)));
                        }
                    }
                }
                TopDecl::Const(c) => {
                    if !seen.insert(c.name.name.as_str()) {
                        diags.push((c.span, format!("Duplicate member name: {}", c.name.name)));
                    }
                }
                TopDecl::Function(f) => {
                    if !seen.insert(f.name.name.as_str()) {
                        diags.push((f.span, format!("Duplicate member name: {}", f.name.name)));
                    }
                }
                TopDecl::Method(m) => {
                    if m.kind != MethodKind::Constructor
                        && let Some(mname) = &m.name
                        && !mname.name.is_empty()
                        && !seen.insert(mname.name.as_str())
                    {
                        diags.push((m.span, format!("Duplicate member name: {}", mname.name)));
                    }
                }
                _ => {}
            }
        }
    };

    for pc in &pending.classes {
        if !is_inc(pending, pc.decl.span) {
            check_members(&pc.decl.members, diags);
        }
    }
    for pt in &pending.traits {
        if !is_inc(pending, pt.decl.span) {
            check_members(&pt.decl.members, diags);
        }
    }
    for pd in &pending.datatypes {
        if is_inc(pending, pd.decl.span) {
            continue;
        }
        let mut seen: HashSet<&str> = HashSet::new();
        for c in &pd.decl.ctors {
            if !seen.insert(c.name.name.as_str()) {
                diags.push((
                    c.span,
                    format!("Duplicate constructor name: {}", c.name.name),
                ));
            }
        }
        check_members(&pd.decl.members, diags);
    }
}

fn check_param_defaults(params: &[Param], diags: &mut Vec<(Span, String)>) {
    let mut seen_default = false;
    for p in params {
        if p.default.is_some() {
            seen_default = true;
        } else if seen_default {
            diags.push((
                p.span,
                "a parameter without a default value cannot follow a parameter with a default value"
                    .to_owned(),
            ));
        }
    }
}

fn check_default_param_order(pending: &PendingUnits, diags: &mut Vec<(Span, String)>) {
    for pf in &pending.functions {
        if !is_inc(pending, pf.decl.span) {
            check_param_defaults(&pf.decl.params, diags);
        }
    }
    for pm in &pending.methods {
        if !is_inc(pending, pm.decl.span) {
            check_param_defaults(&pm.decl.params, diags);
        }
    }
    for pd in &pending.datatypes {
        if !is_inc(pending, pd.decl.span) {
            for c in &pd.decl.ctors {
                check_param_defaults(&c.params, diags);
            }
        }
    }
}

/// Constants and fields that have no value and no known value to start with.
pub(super) fn check_initial_values(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
) -> Vec<(Span, String)> {
    let mut diags = Vec::new();
    check_uninit_consts(ctx, pending, meta, &mut diags);
    check_classes_without_constructor(ctx, pending, meta, &mut diags);
    diags
}

fn check_uninit_consts(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
    diags: &mut Vec<(Span, String)>,
) {
    let const_in_abstract_mod: HashSet<DefId> = pending
        .consts
        .iter()
        .filter(|pc| ctx.modules.get(pc.mod_idx).is_some_and(|m| m.is_abstract))
        .map(|pc| pc.id)
        .collect();
    let const_mod: HashMap<DefId, usize> = pending
        .consts
        .iter()
        .map(|pc| (pc.id, pc.mod_idx))
        .collect();
    let name_spans: HashMap<DefId, Span> = (pending.consts.iter())
        .map(|pc| (pc.id, pc.decl.name.span))
        .collect();
    for c in &ctx.program.consts {
        if c.is_included
            || is_inc(pending, c.span)
            || c.init.is_some()
            || meta.extern_consts.contains(&c.id)
            || const_in_abstract_mod.contains(&c.id)
        {
            continue;
        }
        let is_ghost = meta.ghost_consts.contains(&c.id);
        let needs_check = c.is_static
            || c.enclosing_type.is_none_or(|owner| {
                ctx.trait_decl(owner).is_none() && ctx.class_decl(owner).is_none()
            });
        if !needs_check {
            continue;
        }
        let (kind, reason, has_value) = if is_ghost {
            let has_value = supports_nonempty(ctx, meta, &c.ty);
            ("ghost", "which may be empty", has_value)
        } else {
            let module = const_mod.get(&c.id).copied();
            let has_value = supports_auto_init_in_mod(ctx, meta, module, &c.ty);
            (
                "non-ghost",
                "which does not have a default compiled value",
                has_value,
            )
        };
        if !has_value {
            let scope = if c.is_static || c.enclosing_type.is_none() {
                "static "
            } else {
                ""
            };
            diags.push((
                name_spans.get(&c.id).copied().unwrap_or(c.span),
                format!(
                    "{scope}{kind} const field '{}' of type '{}' ({reason}) must give a defining value",
                    c.name, c.ty
                ),
            ));
        }
    }
}

/// A class needs a constructor if one of its fields has no value that the compiler can choose.
fn check_classes_without_constructor(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
    diags: &mut Vec<(Span, String)>,
) {
    let name_spans: HashMap<DefId, Span> = (pending.classes.iter())
        .map(|class| (class.id, class.decl.name.span))
        .collect();
    for class in &ctx.program.classes {
        if class.is_iterator
            || is_inc(pending, class.span)
            || meta.class_has_ctor.contains(&class.id)
        {
            continue;
        }
        let mut seen = HashSet::new();
        let field =
            field_without_initializer(ctx, meta, &class.fields, &class.consts, &[], &mut seen)
                .or_else(|| {
                    inherited_field_without_initializer(
                        ctx,
                        meta,
                        &class.extends,
                        &[],
                        &mut seen,
                        &mut HashSet::new(),
                    )
                });
        if let Some((name, ty)) = field {
            diags.push((
                name_spans.get(&class.id).copied().unwrap_or(class.span),
                format!(
                    "class '{}' with fields without known initializers, like '{name}' of type '{ty}', must declare a constructor",
                    class.name
                ),
            ));
        }
    }
}

/// The first field in the order of declaration that has no known initial value. Names in `seen` are
/// declared again closer to the class.
fn field_without_initializer(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    fields: &[FieldHir],
    consts: &[DefId],
    type_args: &[(u32, Ty)],
    seen: &mut HashSet<String>,
) -> Option<(String, Ty)> {
    let mut members: Vec<(Span, &str, &Ty, bool, bool)> = fields
        .iter()
        .map(|f| (f.span, f.name.as_str(), &f.ty, f.is_ghost, false))
        .collect();
    members.extend(
        consts
            .iter()
            .filter_map(|&id| ctx.const_decl(id))
            .filter(|c| !c.is_static)
            .map(|c| {
                let is_ghost = c.is_ghost || meta.ghost_consts.contains(&c.id);
                (c.span, c.name.as_str(), &c.ty, is_ghost, c.init.is_some())
            }),
    );
    members.sort_by_key(|(span, ..)| (span.file, span.start));
    for (_, name, ty, is_ghost, has_value) in members {
        if !seen.insert(name.to_owned()) || has_value {
            continue;
        }
        let ty = ty.substitute_params(type_args);
        let is_known = if is_ghost {
            supports_nonempty(ctx, meta, &ty)
        } else {
            supports_auto_init(ctx, meta, &ty)
        };
        if !is_known {
            return Some((name.to_owned(), ty));
        }
    }
    None
}

fn inherited_field_without_initializer(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    extends: &[Ty],
    type_args: &[(u32, Ty)],
    seen: &mut HashSet<String>,
    visited: &mut HashSet<DefId>,
) -> Option<(String, Ty)> {
    extends.iter().find_map(|parent| {
        let Ty::Trait { id, args, .. } = parent.unwrap_subset_base() else {
            return None;
        };
        if !visited.insert(*id) {
            return None;
        }
        let decl = ctx.trait_decl(*id)?;
        let mapping: Vec<(u32, Ty)> = decl
            .type_params
            .iter()
            .map(|tp| tp.id)
            .zip(args.iter().map(|arg| arg.substitute_params(type_args)))
            .collect();
        field_without_initializer(ctx, meta, &decl.fields, &decl.consts, &mapping, seen).or_else(
            || {
                inherited_field_without_initializer(
                    ctx,
                    meta,
                    &decl.extends,
                    &mapping,
                    seen,
                    visited,
                )
            },
        )
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AttrTarget {
    Function,
    Method,
    TypeDecl,
    ClassOrTrait,
    ValueMember,
}

fn validate_at_attributes(pending: &PendingUnits, diags: &mut Vec<(Span, String)>) {
    for pf in &pending.functions {
        if !is_inc(pending, pf.decl.span) {
            check_at_attrs_on(&pf.decl.attrs, AttrTarget::Function, diags);
        }
    }
    for pm in &pending.methods {
        if !is_inc(pending, pm.decl.span) {
            check_at_attrs_on(&pm.decl.attrs, AttrTarget::Method, diags);
        }
    }
    for pd in &pending.datatypes {
        if !is_inc(pending, pd.decl.span) {
            check_at_attrs_on(&pd.decl.attrs, AttrTarget::TypeDecl, diags);
        }
    }
    for pt in &pending.types {
        if !is_inc(pending, pt.decl.span) {
            check_at_attrs_on(&pt.decl.attrs, AttrTarget::TypeDecl, diags);
        }
    }
    for ps in &pending.subsets {
        if !is_inc(pending, ps.decl.span) {
            check_at_attrs_on(&ps.decl.attrs, AttrTarget::TypeDecl, diags);
        }
    }
    for pn in &pending.newtypes {
        if !is_inc(pending, pn.decl.span) {
            check_at_attrs_on(&pn.decl.attrs, AttrTarget::TypeDecl, diags);
        }
    }
    for po in &pending.opaques {
        if !is_inc(pending, po.decl.span) {
            check_at_attrs_on(&po.decl.attrs, AttrTarget::TypeDecl, diags);
        }
    }
    for pc in &pending.classes {
        if !is_inc(pending, pc.decl.span) {
            check_at_attrs_on(&pc.decl.attrs, AttrTarget::ClassOrTrait, diags);
        }
    }
    for pt in &pending.traits {
        if !is_inc(pending, pt.decl.span) {
            check_at_attrs_on(&pt.decl.attrs, AttrTarget::ClassOrTrait, diags);
        }
    }
    for pc in &pending.consts {
        if !is_inc(pending, pc.decl.span) {
            check_at_attrs_on(&pc.decl.attrs, AttrTarget::ValueMember, diags);
        }
    }
}

#[allow(clippy::too_many_lines)]
fn check_at_attrs_on(attrs: &[Attribute], target: AttrTarget, diags: &mut Vec<(Span, String)>) {
    for attr in attrs {
        if !attr.is_at_attr {
            continue;
        }
        let name = attr.name.as_str();
        let valid_for_target = match name {
            "AutoContracts" | "NativeIntOrReal" | "NativeInt" | "NativeNone" | "NativeUInt8"
            | "NativeInt8" | "NativeUInt16" | "NativeInt16" | "NativeUInt32" | "NativeInt32"
            | "NativeInt53" | "NativeUInt64" | "NativeInt64" | "NativeUInt128" | "NativeInt128" => {
                !matches!(target, AttrTarget::Function)
            }
            "DisableNonlinearArithmetic"
            | "Print"
            | "Test"
            | "TestInline"
            | "TestEntry"
            | "Synthesize"
            | "Concurrent" => matches!(target, AttrTarget::Method),
            "Fuel"
            | "Transparent"
            | "Opaque"
            | "AutoRequires"
            | "AutoRevealDependenciesAll"
            | "AutoRevealDependencies" => matches!(target, AttrTarget::Function),
            "VerifyOnly"
            | "Priority"
            | "ResourceLimit"
            | "TimeLimit"
            | "TimeLimitMultiplier"
            | "Verify"
            | "VcsMaxCost"
            | "VcsMaxKeepGoingSplits"
            | "VcsMaxSplits"
            | "IsolateAssertions"
            | "TailRecursion"
            | "Axiom" => matches!(target, AttrTarget::Function | AttrTarget::Method),
            "AssumeCrossModuleTermination" => matches!(target, AttrTarget::ClassOrTrait),
            "Compile" | "Options" | "Extern" => true,
            other => {
                diags.push((attr.span, format!("unresolved identifier: {other}")));
                continue;
            }
        };
        if !valid_for_target {
            diags.push((
                attr.span,
                format!("@{name} attribute cannot be applied to declaration"),
            ));
        }
        if name == "IsolateAssertions" && !attr.args.is_empty() {
            diags.push((
                attr.span,
                format!(
                    "wrong number of arguments (got {}, but attribute 'IsolateAssertions' expects 0)",
                    attr.args.len()
                ),
            ));
        }
        if name == "Compile" {
            if attr.args.len() > 1 {
                diags.push((
                    attr.span,
                    format!(
                        "wrong number of arguments (got {}, but attribute 'Compile' expects at most 1)",
                        attr.args.len()
                    ),
                ));
            }
            if let Some(a) = attr.args.first()
                && !matches!(a, Expr::BoolLit(..))
            {
                diags.push((
                    attr.span,
                    "Argument to attribute Compile must be a literal boolean".to_owned(),
                ));
            }
        }
        let mut saw_named = false;
        let mut pos_count = 0_usize;
        for arg in &attr.args {
            if let Expr::NamedArg { name: n, .. } = arg {
                saw_named = true;
                if name == "Fuel" && n.name == "low" && pos_count >= 1 {
                    diags.push((
                        n.span,
                        "the parameter named 'low' is already given positionally".to_owned(),
                    ));
                }
            } else if !saw_named {
                pos_count += 1;
            }
        }
    }
}
