use bayleaf_core::{DafnyOptions, Diagnostic};
use bayleaf_syntax::LoadedUnit;

#[derive(Debug, Default)]
pub struct ResolvedProgram {
    pub units: Vec<LoadedUnit>,
}

/// Resolve parsed Dafny compilation units (stubbed in Phase 1; full resolution lands in Phase 2–3).
///
/// # Errors
/// Returns resolution diagnostics when semantic checking fails.
pub fn resolve_units(
    units: Vec<LoadedUnit>,
    _opts: &DafnyOptions,
) -> Result<ResolvedProgram, Vec<Diagnostic>> {
    Ok(ResolvedProgram { units })
}
