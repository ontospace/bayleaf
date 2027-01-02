//! Finds the module that each refining module refines, and registers the merged declarations.

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

use bayleaf_core::{DafnyOptions, Diagnostic, FileId, FunctionSyntax, Span};
use bayleaf_syntax::{Ident, ImportDecl, LoadedUnit, ModuleDecl, Program, TopDecl};

use crate::model::hir::ResolvedProgram;
use crate::model::scope::{ModuleScope, ResolverCtx};
use crate::model::types::DefId;
use crate::passes::decl_resolve::{
    PendingRefinement, PendingUnits, Replacing, find_first_missing_segment, register_top_decls,
};
use crate::passes::module_dependencies::missing_module;
use crate::passes::refine::{Base, merge_module, superfluous_marks};

/// Merges each refining module with the module that it refines, and registers the result.
pub fn resolve_refinements(
    ctx: &mut ResolverCtx,
    pending: &mut PendingUnits,
    units: &[LoadedUnit],
    opts: &DafnyOptions,
) {
    let items = std::mem::take(&mut pending.refinements);
    report_superfluous_marks(ctx, units);
    if !items.is_empty() {
        merge_modules(ctx, pending, items, units, opts);
    }
    pending.merge_errors = ctx.diagnostics.len();
}

fn merge_modules(
    ctx: &mut ResolverCtx,
    pending: &mut PendingUnits,
    items: Vec<PendingRefinement>,
    units: &[LoadedUnit],
    opts: &DafnyOptions,
) {
    let mut decls = HashMap::new();
    for unit in units {
        collect_modules(ctx, &unit.program.decls, 0, &mut decls);
    }
    // Dafny looks for a refined module among the modules of the program text only.
    let targets: Vec<Option<usize>> = items
        .iter()
        .map(|item| find_target(ctx, pending, item))
        .collect();
    let places: HashMap<usize, usize> = (items.iter().enumerate())
        .map(|(i, item)| (item.mod_idx, i))
        .collect();

    let mut merged = HashMap::new();
    for i in merge_order(&targets, &places) {
        let (Some(item), Some(target)) = (items.get(i), targets.get(i).copied().flatten()) else {
            continue;
        };
        merge_item(ctx, pending, item, target, &decls, &mut merged, opts);
    }
    // A module whose refined module does not exist keeps its own declarations.
    for (item, target) in items.iter().zip(&targets) {
        if target.is_none() {
            for (span, message) in superfluous_marks(&item.decl.decls) {
                ctx.error(span, message);
            }
            register(ctx, pending, item, &item.decl.decls, opts);
        }
    }
    let by_span = items.into_iter().filter_map(|item| {
        let decls = merged.remove(&item.mod_idx)?;
        Some((item.decl.span, decls))
    });
    ctx.program.refined_modules = by_span.collect();
}

fn collect_modules<'a>(
    ctx: &ResolverCtx,
    decls: &'a [TopDecl],
    scope: usize,
    out: &mut HashMap<usize, &'a [TopDecl]>,
) {
    for decl in decls {
        if let TopDecl::Module(module) = decl {
            let found = module.name.iter().try_fold(scope, |at, part| {
                ctx.modules.get(at)?.submodules.get(&part.name).copied()
            });
            if let Some(idx) = found {
                out.entry(idx).or_insert(&module.decls);
                collect_modules(ctx, &module.decls, idx, out);
            }
        }
    }
}

fn report_superfluous_marks(ctx: &mut ResolverCtx, units: &[LoadedUnit]) {
    fn visit(decls: &[TopDecl], out: &mut Vec<(Span, String)>) {
        for decl in decls {
            if let TopDecl::Module(module) = decl {
                if module.refines.is_none() {
                    out.extend(superfluous_marks(&module.decls));
                }
                visit(&module.decls, out);
            }
        }
    }
    let mut errors = Vec::new();
    for unit in units {
        errors.extend(superfluous_marks(&unit.program.decls));
        visit(&unit.program.decls, &mut errors);
    }
    for (span, message) in errors {
        ctx.error(span, message);
    }
}

fn target_names(decl: &ModuleDecl) -> Vec<String> {
    let names = decl.refines.iter().flatten();
    names.map(|part| part.name.clone()).collect()
}

fn find_target(
    ctx: &mut ResolverCtx,
    pending: &PendingUnits,
    item: &PendingRefinement,
) -> Option<usize> {
    let scope = ctx.modules[item.mod_idx].parent.unwrap_or(0);
    let names = target_names(&item.decl);
    let found = find_module(ctx, &pending.imports, scope, &names, &mut HashSet::new());
    if found.is_none() {
        let position = find_first_missing_segment(ctx, scope, &names).saturating_sub(1);
        let path = item.decl.refines.as_deref().unwrap_or_default();
        let at = path.get(position).map_or(item.decl.span, |part| part.span);
        ctx.error(at, missing_module(path, position));
    }
    found
}

fn first_name(decl: &ModuleDecl) -> Option<&Ident> {
    decl.refines.as_ref()?.first()
}

type Imports = [(usize, usize, ImportDecl)];

/// Finds a module by its path before the imports are resolved.
fn find_module(
    ctx: &ResolverCtx,
    imports: &Imports,
    scope: usize,
    path: &[String],
    seen: &mut HashSet<(usize, String)>,
) -> Option<usize> {
    if let Some(found) = ctx.lookup_module_path(scope, path) {
        return Some(found);
    }
    let (first, rest) = path.split_first()?;
    if !seen.insert((scope, first.clone())) {
        return None;
    }
    let scopes = std::iter::successors(Some(scope), |&at| ctx.modules.get(at)?.parent);
    for at in scopes {
        for (_, lookup, import) in imports.iter().filter(|(dest, _, _)| *dest == at) {
            let alias = import.local_name.as_ref().or_else(|| import.target.last());
            let target: Vec<String> = import.target.iter().map(|p| p.name.clone()).collect();
            if alias.is_some_and(|a| a.name == *first) {
                let start = find_module(ctx, imports, *lookup, &target, seen)?;
                return if rest.is_empty() {
                    Some(start)
                } else {
                    find_module(ctx, imports, start, rest, seen)
                };
            }
            if import.opened
                && let Some(opened) = find_module(ctx, imports, *lookup, &target, seen)
                && let Some(found) = ctx.modules[opened].submodules.get(first)
            {
                return ctx.lookup_module_path(*found, rest);
            }
        }
    }
    None
}

/// The order of the merges: a refined module comes before the modules that refine it.
fn merge_order(targets: &[Option<usize>], places: &HashMap<usize, usize>) -> Vec<usize> {
    let mut order = Vec::with_capacity(targets.len());
    let mut done = vec![false; targets.len()];
    for start in 0..targets.len() {
        let mut chain = Vec::new();
        let mut next = Some(start);
        while let Some(i) = next.filter(|&i| !done[i]) {
            done[i] = true;
            chain.push(i);
            next = targets[i].and_then(|target| places.get(&target).copied());
        }
        order.extend(chain.into_iter().rev());
    }
    order
}

fn register(
    ctx: &mut ResolverCtx,
    pending: &mut PendingUnits,
    item: &PendingRefinement,
    decls: &[TopDecl],
    opts: &DafnyOptions,
) {
    let own = (decls.iter())
        .filter(|d| !matches!(d, TopDecl::Module(_) | TopDecl::Import(_)))
        .cloned()
        .collect::<Vec<_>>();
    register_top_decls(
        ctx,
        &own,
        item.mod_idx,
        None,
        item.file_id,
        item.is_included,
        opts,
        pending,
    );
}

fn merge_item(
    ctx: &mut ResolverCtx,
    pending: &mut PendingUnits,
    item: &PendingRefinement,
    target: usize,
    decls: &HashMap<usize, &[TopDecl]>,
    merged: &mut HashMap<usize, Vec<TopDecl>>,
    opts: &DafnyOptions,
) {
    let child = item.mod_idx;
    let Some(name) = item.decl.name.last() else {
        return;
    };
    if !item.decl.is_replaces && ctx.modules[target].is_replaceable {
        let at = first_name(&item.decl).map_or(name.span, |n| n.span);
        ctx.error(at, "replaceable module cannot be refined");
        return register(ctx, pending, item, &item.decl.decls, opts);
    }
    if item.decl.is_replaces {
        pending.replacements.insert(target, child);
        pending.replacing.push(Replacing {
            module: child,
            target,
            at: name.span,
        });
    }
    let base_path = ctx.modules[target].path.join(".");
    let base_name = target_names(&item.decl).join(".");
    let base_decls = (merged.get(&target).map(Vec::as_slice))
        .or_else(|| decls.get(&target).copied())
        .unwrap_or_default();
    check_opened_imports(ctx, &item.decl, name, base_decls, &base_name);

    ctx.program.refining_modules.push(name.span);
    pending.refining.push(item.decl.span);
    pending.module_spans.add_copy(child, target);
    let path = ctx.modules[child].path.clone();
    ctx.program.refining_module_paths.push(path);
    let copy = u32::try_from(ctx.program.refining_modules.len()).unwrap_or(u32::MAX);
    if copy > FileId::MAX_COPY {
        return ctx.error(name.span, "the program has too many refining modules");
    }
    let base = Base {
        target: &base_name,
        path: &base_path,
        decls: base_decls,
    };
    let ghost_functions = opts.function_syntax == FunctionSyntax::V3;
    let (result, out) = merge_module(&item.decl, name, base, copy, ghost_functions);
    for (span, message) in out.errors {
        ctx.error(span, message);
        if let (Some(id), Some(last)) = (out.error_ids.get(&span), ctx.diagnostics.last_mut()) {
            last.id = Some(id);
        }
    }
    (pending.type_replacements).extend(out.replacements.into_iter().map(|r| (child, r)));
    pending.added_assignments.extend(out.added_assignments);
    ctx.program
        .refining_iterator_origins
        .extend(out.refining_iterators);
    inherit_modules(ctx, pending, child, target);
    register(ctx, pending, item, &result, opts);
    merged.insert(child, result);
}

/// Checks that each module has at most one replacement. A replacement compiles to the name of the
/// module that it replaces.
pub fn check_replacements(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    let items = &pending.replacing;
    let replaced: HashMap<usize, usize> = items.iter().map(|r| (r.module, r.target)).collect();
    let mut last: HashMap<usize, Span> = HashMap::new();
    for item in items.iter().rev() {
        if let Some(&other) = last.get(&item.target) {
            let error =
                Diagnostic::error(item.at, "a replaceable module may only be replaced once");
            ctx.diagnostics
                .push(error.with_related(other, "other replacing module"));
        } else {
            last.insert(item.target, item.at);
        }
    }
    let mut first: HashMap<usize, String> = HashMap::new();
    let is_compiled = |m: &ModuleScope| !m.is_abstract && !m.is_replaceable;
    for item in items {
        if !is_compiled(&ctx.modules[item.module]) {
            continue;
        }
        let mut target = item.module;
        // The number of steps has a limit, because the modules can be a cycle.
        for _ in 0..items.len() {
            let Some(&next) = replaced.get(&target) else {
                break;
            };
            target = next;
        }
        let module = &ctx.modules[target];
        let short = |module: &ModuleScope| module.path.last().cloned().unwrap_or_default();
        let compile_name = (module.compile_name.clone()).unwrap_or_else(|| module.path.join("."));
        let name = short(&ctx.modules[item.module]);
        let other = if is_compiled(module) {
            first.entry(target).or_insert_with(|| short(module)).clone()
        } else {
            first.entry(target).or_insert_with(|| name.clone()).clone()
        };
        if other != name {
            let message =
                format!("modules '{other}' and '{name}' both have CompileName '{compile_name}'");
            ctx.error(item.at, message);
        }
    }
}

/// The name that an import or a nested module gives, and whether it is opened.
fn module_name(decl: &TopDecl) -> Option<(&str, bool)> {
    match decl {
        TopDecl::Module(m) => Some((&m.name.first()?.name, false)),
        TopDecl::Import(i) => {
            let name = i.local_name.as_ref().or_else(|| i.target.last())?;
            Some((&name.name, i.opened))
        }
        _ => None,
    }
}

fn check_opened_imports(
    ctx: &mut ResolverCtx,
    child: &ModuleDecl,
    name: &Ident,
    base: &[TopDecl],
    target: &str,
) {
    let base: HashMap<&str, bool> = base.iter().filter_map(module_name).collect();
    for (import, opened) in child.decls.iter().filter_map(module_name) {
        let message = match base.get(import) {
            Some(false) if opened => format!(
                "{import} in {} cannot be imported with \"opened\" because it does not match the corresponding import in the refinement base {target}.",
                name.name
            ),
            Some(true) if !opened => format!(
                "{import} in {} must be imported with \"opened\"  to match the corresponding import in its refinement base {target}.",
                name.name
            ),
            _ => continue,
        };
        ctx.error(name.span, message);
    }
}

/// A refining module shares the nested modules and the imports of the module that it refines.
fn inherit_modules(ctx: &mut ResolverCtx, pending: &mut PendingUnits, child: usize, target: usize) {
    let name = |import: &ImportDecl| {
        let name = import.local_name.as_ref().or_else(|| import.target.last());
        name.map(|n| n.name.clone())
    };
    let own: HashSet<Option<String>> = (pending.imports.iter())
        .filter(|(dest, _, _)| *dest == child)
        .map(|(_, _, import)| name(import))
        .collect();
    let imports: Vec<_> = (pending.imports.iter())
        .filter(|(dest, _, import)| *dest == target && !own.contains(&name(import)))
        .map(|(_, lookup, import)| (child, *lookup, import.clone()))
        .collect();
    let spans = imports.iter().map(|(_, _, import)| (child, import.span));
    pending.inherited_imports.extend(spans);
    pending.imports.extend(imports);
    ctx.modules[child].refined_module = Some(target);
    let submodules = ctx.modules[target].submodules.clone();
    for (name, idx) in submodules {
        let child = &mut ctx.modules[child];
        if !own.contains(&Some(name.clone())) && !child.submodules.contains_key(&name) {
            child.inherited_submodules.insert(name.clone());
            child.submodules.insert(name, idx);
        }
    }
}

impl ResolvedProgram {
    /// The program with the inherited declarations of its refining modules.
    #[must_use]
    pub fn with_inherited<'a>(&self, program: &'a Program) -> Cow<'a, Program> {
        fn fill(modules: &HashMap<Span, Vec<TopDecl>>, decls: &mut [TopDecl]) {
            for decl in decls {
                if let TopDecl::Module(module) = decl {
                    if let Some(merged) = modules.get(&module.span) {
                        module.decls.clone_from(merged);
                    }
                    fill(modules, &mut module.decls);
                }
            }
        }
        if self.refined_modules.is_empty() {
            return Cow::Borrowed(program);
        }
        let mut program = program.clone();
        fill(&self.refined_modules, &mut program.decls);
        Cow::Owned(program)
    }
}

/// Finds the declaration that compiled code uses for each declaration of a replaced module.
pub fn record_replaced_defs(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    if pending.replacements.is_empty() {
        return;
    }
    let mut places: HashMap<(&[String], &str, &str), DefId> = HashMap::new();
    let program = &ctx.program;
    let datatypes = (program.datatypes.iter()).map(|d| (d.id, &d.module_path, &d.name));
    let types: Vec<_> = datatypes
        .chain((program.classes.iter()).map(|c| (c.id, &c.module_path, &c.name)))
        .chain((program.traits.iter()).map(|t| (t.id, &t.module_path, &t.name)))
        .chain((program.newtypes.iter()).map(|n| (n.id, &n.module_path, &n.name)))
        .chain((program.subsets.iter()).map(|s| (s.id, &s.module_path, &s.name)))
        .chain((program.opaques.iter()).map(|o| (o.id, &o.module_path, &o.name)))
        .collect();
    let owners: HashMap<DefId, &str> = types.iter().map(|(id, _, n)| (*id, n.as_str())).collect();
    let owner = |id: Option<DefId>| {
        id.and_then(|id| owners.get(&id).copied())
            .unwrap_or_default()
    };
    let functions = (program.functions.iter())
        .map(|f| (f.id, &f.module_path, owner(f.enclosing_datatype), &f.name));
    let methods = (program.methods.iter())
        .map(|m| (m.id, &m.module_path, owner(m.enclosing_datatype), &m.name));
    let consts =
        (program.consts.iter()).map(|c| (c.id, &c.module_path, owner(c.enclosing_type), &c.name));
    let all: Vec<_> = (types.iter().map(|(id, path, name)| (*id, *path, "", *name)))
        .chain(functions)
        .chain(methods)
        .chain(consts)
        .collect();
    for (id, path, owner, name) in &all {
        places.insert((path.as_slice(), *owner, name.as_str()), *id);
    }
    let modules: HashMap<&[String], &[String]> = (pending.replacements.iter())
        .map(|(&from, &to)| {
            (
                ctx.modules[from].path.as_slice(),
                ctx.modules[to].path.as_slice(),
            )
        })
        .collect();
    let mut replaced = HashMap::new();
    for (id, path, owner, name) in &all {
        if let Some(to) = modules.get(path.as_slice())
            && let Some(new) = places.get(&(*to, *owner, name.as_str()))
        {
            replaced.insert(*id, *new);
        }
    }
    let replaced_modules = modules.keys().map(|path| path.to_vec()).collect();
    ctx.program.replaced_modules = replaced_modules;
    ctx.program.replaced_defs = replaced;
}
