mod bodyless;
mod decls;
mod exprs;
mod ghost;
mod meta;
mod modify;
mod stmts;
mod traits;
mod types;
mod visitor;

use bayleaf_core::{DafnyOptions, Span};

use crate::model::scope::ResolverCtx;
use crate::passes::decl_resolve::PendingUnits;

pub use types::validate_pre_finalize;

/// Post-resolution semantic validation pass over non-included user declarations.
pub fn validate_program(ctx: &mut ResolverCtx, pending: &PendingUnits, opts: &DafnyOptions) {
    let meta = meta::ValidationMeta::collect(ctx, pending, opts);
    let mut diags: Vec<(Span, String)> = Vec::new();

    decls::validate_declarations(ctx, pending, &meta, opts, &mut diags);
    traits::validate_traits_and_overrides(ctx, pending, opts, &mut diags);
    types::validate_types(ctx, pending, &mut diags);
    let ghost_locals = ghost::validate_ghost_and_frames(ctx, pending, &meta, opts, &mut diags);
    exprs::validate_expressions(ctx, pending, &meta, &mut diags);
    stmts::validate_statements(ctx, pending, &meta, opts, &mut diags);
    modify::check_modified_frames(ctx, pending, &meta, &mut diags);
    ctx.program.ghost_locals = ghost_locals;
    ctx.program.ghost_witnesses = meta.ghost_witnesses();
    ctx.program.ghost_frames = meta.ghost_frames.into_inner();
    bodyless::find_missing_bodies(ctx);

    for (span, msg) in diags {
        ctx.error(span, msg);
    }
}
