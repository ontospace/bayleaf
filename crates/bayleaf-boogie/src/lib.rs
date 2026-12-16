use bayleaf_core::DafnyOptions;
use bayleaf_rewrite::RewrittenProgram;

#[derive(Debug, Default)]
pub struct BoogieProgram {
    pub unit_count: usize,
}

/// Lower rewritten Dafny HIR into Boogie 3.5.5 declarations (Phase 2–4).
#[must_use]
pub fn translate_to_boogie(program: &RewrittenProgram, _opts: &DafnyOptions) -> BoogieProgram {
    BoogieProgram {
        unit_count: program.unit_count,
    }
}
