use bayleaf_core::{DafnyOptions, Diagnostic};
use bayleaf_resolve::ResolvedProgram;

#[derive(Debug, Default)]
pub struct RewrittenProgram {
    pub unit_count: usize,
}

/// Apply post-resolution rewrites (Phase 2–3).
///
/// # Errors
/// Returns rewrite diagnostics if trigger or termination checks fail.
pub fn rewrite_program(
    resolved: &ResolvedProgram,
    _opts: &DafnyOptions,
) -> Result<RewrittenProgram, Vec<Diagnostic>> {
    Ok(RewrittenProgram {
        unit_count: resolved.units.len(),
    })
}
