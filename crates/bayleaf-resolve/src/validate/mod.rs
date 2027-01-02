mod bodyless;
mod bound_inference;
mod bounds;
mod call_graph;
mod casts;
mod constructor_init;
mod constructor_variables;
mod decls;
mod determinism;
mod duplicate_names;
mod exprs;
pub(crate) mod floats;
mod frames;
mod ghost;
mod locality;
mod meta;
mod numeric_pretypes;
mod overrides;
mod refinement;
mod required_equality;
mod skipped_modules;
mod stmts;
mod termination;
mod traits;
mod type_args;
mod type_identity;
mod types;
mod underspecified;
mod variance;
mod written_types;

use bayleaf_core::{DafnyOptions, Severity, Span};
pub use skipped_modules::skip_dependent_modules;

use std::collections::HashSet;

use crate::model::scope::ResolverCtx;
use crate::passes::decl_resolve::PendingUnits;

pub use crate::model::visitor;
pub use crate::model::visitor::{HirVisitor, walk_expr, walk_stmt};
pub(crate) use bound_inference::solve_type_bounds;
pub use types::validate_pre_finalize;
pub use underspecified::underspecified_types;

/// Dafny checks the types of yield parameters with the signatures, before all bodies.
fn add_yield_type_errors(
    ctx: &mut ResolverCtx,
    pending: &PendingUnits,
    meta: &meta::ValidationMeta,
) {
    let mut errors = Vec::new();
    for it in &pending.iterators {
        let Some(class) = ctx.class_decl(it.class_id) else {
            continue;
        };
        if meta::is_inc(pending, it.decl.span) {
            continue;
        }
        for param in &it.decl.yields {
            let name = param.name.as_ref().map(|name| &name.name);
            let Some(field) = class.fields.iter().find(|field| Some(&field.name) == name) else {
                continue;
            };
            let has_value = if param.is_ghost {
                types::supports_nonempty(ctx, meta, &field.ty)
            } else {
                types::supports_auto_init(ctx, meta, &field.ty)
            };
            if !has_value {
                let message = format!(
                    "type of yield-parameter must support auto-initialization (got '{}')",
                    field.ty
                );
                errors.push((
                    param.name.as_ref().map_or(param.span, |name| name.span),
                    message,
                ));
            }
        }
    }
    // Dafny does not check the bodies of a module after an error in a signature.
    let failed: HashSet<usize> = (errors.iter())
        .map(|(span, _)| pending.module_spans.module_at(*span))
        .collect();
    let bodies = ctx.diagnostics.split_off(ctx.declaration_error_count);
    ctx.diagnostics.extend((bodies.into_iter()).filter(|error| {
        error.severity != Severity::Error
            || !failed.contains(&pending.module_spans.module_at(error.span))
    }));
    for (span, message) in errors {
        let count = ctx.diagnostics.len();
        ctx.error(span, message);
        if ctx.diagnostics.len() > count
            && let Some(error) = ctx.diagnostics.pop()
        {
            ctx.diagnostics.insert(ctx.declaration_error_count, error);
            ctx.declaration_error_count += 1;
        }
    }
}

/// Post-resolution semantic validation pass over non-included user declarations.
#[allow(clippy::too_many_lines)]
pub fn validate_program(ctx: &mut ResolverCtx, pending: &PendingUnits, opts: &DafnyOptions) {
    let mut meta = meta::ValidationMeta::collect(ctx, pending, opts);
    let mut diags: Vec<(Span, String)> = Vec::new();
    add_yield_type_errors(ctx, pending, &meta);

    decls::validate_declarations(ctx, pending, &mut diags);
    traits::validate_traits_and_overrides(ctx, pending, opts, &mut diags);
    traits::check_general_traits(ctx, pending, &meta, opts, &mut diags);
    types::validate_types(ctx, pending, &mut diags);
    // Dafny checks a module in stages and stops after a stage with errors.
    let mut expr_errors = Vec::new();
    let mut cast_errors = exprs::validate_expressions(ctx, pending, &meta, &mut expr_errors);
    let failed_names = modules_of_early_errors(ctx, pending, usize::MAX);
    let failed_declarations = modules_of_early_errors(ctx, pending, ctx.declaration_error_count);
    cast_errors
        .retain(|(span, _)| !failed_declarations.contains(&pending.module_spans.module_at(*span)));
    let nullable_errors = traits::check_nullable_traits(ctx, &meta);
    meta.fail_modules(&nullable_errors);
    diags.extend(nullable_errors);
    let mut trait_field_errors = Vec::new();
    traits::check_trait_fields(pending, &meta, &mut trait_field_errors);
    trait_field_errors.retain(|(span, _)| {
        let module = pending.module_spans.module_at(*span);
        !failed_names.contains(&module)
            && !diags
                .iter()
                .any(|(other, _)| pending.module_spans.module_at(*other) == module)
    });
    meta.fail_modules(&trait_field_errors);
    diags.extend(trait_field_errors);
    let termination_errors = termination::validate_termination(ctx, pending);
    meta.fail_modules(&termination_errors);
    diags.extend(termination_errors);
    let mut member_errors = overrides::check_implementations(ctx, pending);
    let redeclared = member_errors.iter().map(|(span, _)| *span).collect();
    member_errors.extend(overrides::check_signatures(ctx, pending, &redeclared));
    member_errors
        .retain(|(span, _)| !failed_declarations.contains(&pending.module_spans.module_at(*span)));
    meta.fail_modules(&member_errors);
    diags.extend(member_errors);
    let frame_errors = frames::validate_frames(ctx, pending, &meta);
    meta.fail_modules(&frame_errors);
    diags.extend(frame_errors);
    meta.fail_modules(&cast_errors);
    diags.extend(cast_errors);
    let bounds_errors = bounds::validate_bounds(ctx, pending, &meta);
    meta.fail_modules(&bounds_errors);
    diags.extend(bounds_errors);
    let constructor_errors = decls::check_direct_allocations(ctx, pending, &meta);
    meta.fail_modules(&constructor_errors);
    diags.extend(constructor_errors);
    let mut ghost_errors = Vec::new();
    let ghost = ghost::validate_ghost_and_frames(ctx, pending, &meta, opts, &mut ghost_errors);
    let proof_errors = locality::validate_locality(ctx, pending, &meta);
    ghost_errors.retain(|(span, msg)| !proof_errors.replaces(*span, msg));
    for (span, msg) in proof_errors.diags {
        let pos = ghost_errors
            .iter()
            .position(|(other, _)| other.file == span.file && other.start > span.start)
            .unwrap_or(ghost_errors.len());
        ghost_errors.insert(pos, (span, msg));
    }
    ctx.program.by_method_calls = meta.by_method_calls.take();
    let graph = call_graph::CallGraph::new(&ctx.program, &ctx.typed_locals);
    let mut reported_cycles = HashSet::new();
    let cycle_errors = graph.type_cycle_errors(ctx, pending, &mut reported_cycles);
    meta.fail_modules(&cycle_errors);
    diags.extend(cycle_errors);
    let mut statement_errors = Vec::new();
    stmts::validate_statements(ctx, pending, &meta, opts, &mut statement_errors);
    let mut initial_value_errors = decls::check_initial_values(ctx, pending, &meta);
    let mut skipped: HashSet<usize> = (diags.iter())
        .chain((ghost_errors.iter()).filter(|(_, msg)| ghost::precedes_type_args(msg)))
        .map(|(span, _)| pending.module_spans.module_at(*span))
        .chain(failed_names.iter().copied())
        .collect();
    add_dependent_modules(ctx, pending, &mut skipped);
    let (type_arg_errors, nat_synonyms) =
        type_args::check_type_args(ctx, pending, &meta, &ghost, &skipped);
    ctx.program.nat_synonym_checks = nat_synonyms.checks;
    ctx.program.inferred_binder_types = nat_synonyms.binders;
    ghost_errors.retain(|(span, msg)| {
        let module = pending.module_spans.module_at(*span);
        !ghost::follows_type_args(msg) || type_arg_errors.iter().all(|error| error.module != module)
    });
    let earlier_errors = (ghost_errors.iter())
        .filter(|(span, msg)| ghost::precedes_initial_values(msg) && !meta.has_failed(*span));
    let label_errors =
        (statement_errors.iter()).filter(|(_, msg)| stmts::precedes_initial_values(msg));
    let mut failed: HashSet<usize> = (diags.iter())
        .chain(earlier_errors)
        .chain(label_errors)
        .map(|(span, _)| pending.module_spans.module_at(*span))
        .chain(failed_names)
        .chain(type_arg_errors.iter().map(|error| error.module))
        .collect();
    add_dependent_modules(ctx, pending, &mut failed);
    initial_value_errors.retain(|(span, _)| {
        !meta.has_failed(*span) && !failed.contains(&pending.module_spans.module_at(*span))
    });
    let modules_without_initial_errors = meta.failed_modules();
    meta.fail_modules(&initial_value_errors);
    ghost_errors.retain(|(span, msg)| ghost::is_resolution_error(msg) || !meta.has_failed(*span));
    diags.extend(ghost_errors);
    let type_arg_errors = type_arg_errors.into_iter();
    diags.extend(type_arg_errors.map(|error| (error.span, error.message)));
    diags.extend(expr_errors);
    exprs::check_recursion(ctx, pending, &meta, &graph, &mut diags);
    if ctx.diagnostics.is_empty() {
        floats::check_fp_literals(ctx, &mut diags);
    }
    diags.extend(statement_errors);
    refinement::validate_refinements(ctx, pending, &meta, &mut diags);
    meta.fail_modules(&diags);
    let module_of = |span: Span| pending.module_spans.module_at(span);
    let mut before_variance = modules_without_initial_errors;
    before_variance.extend(diags.iter().map(|(span, _)| module_of(*span)));
    let mut const_errors = graph.const_cycle_errors(ctx, pending, &mut reported_cycles);
    const_errors.extend(graph.extreme_lemma_errors(ctx, pending));
    const_errors.retain(|(span, _)| !meta.has_failed(*span));
    let mut variance_errors = variance::check_variance(ctx, pending, &meta, &graph, &failed);
    before_variance.extend(const_errors.iter().map(|(span, _)| module_of(*span)));
    variance_errors.retain(|(span, _)| !before_variance.contains(&module_of(*span)));
    // Dafny looks at the constructors only if the variance has no errors.
    let wrong_variance: HashSet<usize> = (variance_errors.iter())
        .map(|(span, _)| module_of(*span))
        .collect();
    initial_value_errors.retain(|(span, _)| !wrong_variance.contains(&module_of(*span)));
    diags.extend(initial_value_errors);
    diags.extend(const_errors);
    diags.extend(variance_errors);
    graph.store(&mut ctx.program);
    ctx.program.ghost_locals = ghost.into_locals();
    ctx.program.ghost_witnesses = meta.ghost_witnesses();
    ctx.program.has_reading_functions = ctx.has_reading_functions.get();
    ctx.program.type_system_refresh = ctx.type_system_refresh;
    ctx.program.ghost_frames = meta.ghost_frames.into_inner();
    bodyless::find_missing_bodies(ctx);

    for (span, msg) in diags {
        ctx.error(span, msg);
    }
}

/// The modules of the first `count` errors of the resolver, without the errors of a later stage.
fn modules_of_early_errors(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    count: usize,
) -> HashSet<usize> {
    (ctx.diagnostics.iter().take(count))
        .filter(|d| !ctx.late_error_spans.contains(&d.span))
        .map(|d| pending.module_spans.module_at(d.span))
        .collect()
}

/// Adds the modules that import, contain or refine a module with errors. Dafny does not check them.
fn add_dependent_modules(ctx: &ResolverCtx, pending: &PendingUnits, failed: &mut HashSet<usize>) {
    if failed.is_empty() {
        return;
    }
    loop {
        let has_failed = |module: &usize| {
            failed.contains(module)
                || (ctx.modules[*module].export_source_mod)
                    .is_some_and(|source| failed.contains(&source))
        };
        let dependents: Vec<usize> = (ctx.modules.iter().enumerate())
            .filter(|(index, module)| {
                !failed.contains(index)
                    && ((module.alias_imports.values())
                        .chain(&module.opened_imports)
                        .any(has_failed)
                        || (*index != 0 && module.submodules.values().any(has_failed))
                        || pending.module_spans.refines(*index, has_failed))
            })
            .map(|(index, _)| index)
            .collect();
        if dependents.is_empty() {
            return;
        }
        failed.extend(dependents);
    }
}
