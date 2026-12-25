mod bounds;
mod casts;
mod decls;
mod exprs;
mod ghost;
mod meta;
mod stmts;
mod traits;
mod types;
pub mod visitor;

use bayleaf_core::{DafnyOptions, Span};

use std::collections::HashSet;

use crate::model::scope::ResolverCtx;
use crate::passes::decl_resolve::PendingUnits;

pub use types::validate_pre_finalize;

/// Post-resolution semantic validation pass over non-included user declarations.
pub fn validate_program(ctx: &mut ResolverCtx, pending: &PendingUnits, opts: &DafnyOptions) {
    let mut meta = meta::ValidationMeta::collect(ctx, pending, opts);
    let mut diags: Vec<(Span, String)> = Vec::new();

    decls::validate_declarations(ctx, pending, &meta, opts, &mut diags);
    traits::validate_traits_and_overrides(ctx, pending, opts, &mut diags);
    traits::check_general_traits(ctx, pending, &meta, opts, &mut diags);
    types::validate_types(ctx, pending, &meta, &mut diags);
    // Dafny checks a module in stages and stops after a stage with errors.
    let mut expr_errors = Vec::new();
    let mut cast_errors = exprs::validate_expressions(ctx, pending, &meta, &mut expr_errors);
    let failed_declarations: HashSet<usize> = (ctx.diagnostics.iter())
        .take(ctx.declaration_error_count)
        .filter(|d| !ctx.late_error_spans.contains(&d.span))
        .map(|d| pending.module_spans.module_at(d.span))
        .collect();
    cast_errors
        .retain(|(span, _)| !failed_declarations.contains(&pending.module_spans.module_at(*span)));
    meta.fail_modules(&cast_errors);
    diags.extend(cast_errors);
    let bounds_errors = bounds::validate_bounds(ctx, pending, &meta);
    meta.fail_modules(&bounds_errors);
    diags.extend(bounds_errors);
    let mut ghost_errors = Vec::new();
    ghost::validate_ghost_and_frames(ctx, pending, &meta, opts, &mut ghost_errors);
    ghost_errors.retain(|(span, msg)| ghost::is_resolution_error(msg) || !meta.has_failed(*span));
    diags.extend(ghost_errors);
    diags.extend(expr_errors);
    stmts::validate_statements(ctx, pending, &meta, opts, &mut diags);

    for (span, msg) in diags {
        ctx.error(span, msg);
    }
}
