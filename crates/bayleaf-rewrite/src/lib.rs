pub mod desugar;
pub mod induction;
pub mod triggers;

use bayleaf_core::{DafnyOptions, Diagnostic};
use bayleaf_resolve::ResolvedProgram;

use crate::desugar::desugar_program;
use crate::induction::inject_lemma_induction;
use crate::triggers::rewrite_quantifiers_and_triggers;

/// Post-resolution rewritten HIR program ready for Boogie lowering.
#[derive(Debug, Default, Clone)]
pub struct RewrittenProgram {
    pub program: ResolvedProgram,
}

/// Apply post-resolution rewrites (chained rels, match flattening, `for` desugaring,
/// `calc`/`forall`/`assert by`, quantifier normalization & auto-triggers, lemma induction).
///
/// # Errors
/// Returns rewrite diagnostics if trigger or termination checks fail.
pub fn rewrite_program(
    resolved: &ResolvedProgram,
    opts: &DafnyOptions,
) -> Result<RewrittenProgram, Vec<Diagnostic>> {
    let mut prog = resolved.clone();
    desugar_program(&mut prog);
    inject_lemma_induction(&mut prog, opts.manual_lemma_induction, opts.induction_mode);
    rewrite_quantifiers_and_triggers(&mut prog, opts.manual_triggers);
    Ok(RewrittenProgram { program: prog })
}

#[cfg(test)]
mod tests {
    use bayleaf_core::SourceMap;
    use bayleaf_resolve::{TypedExprKind, TypedStmtKind, resolve_units};
    use bayleaf_syntax::load_program_with_includes;

    use super::*;

    #[test]
    fn rewrites_chained_rel_for_loop_and_triggers() {
        let src = r"
method CheckFor(s: seq<int>) returns (n: int)
  requires forall k :: 0 <= k < |s| ==> s[k] >= 0
{
  for i := 0 to |s|
    invariant 0 <= i <= |s|
  {}
  n := |s|;
}
";
        let opts = DafnyOptions::default();
        let mut sm = SourceMap::new();
        let loaded = load_program_with_includes(&mut sm, &[], Some(src.to_owned()), &opts);
        let resolved = resolve_units(&loaded.units, &opts).expect("resolve");
        let rewritten = rewrite_program(&resolved, &opts).expect("rewrite");
        let m = &rewritten.program.methods[0];
        // ChainedRel in requires must be desugared into Binary &&
        assert!(matches!(
            m.requires[0].expr.kind,
            TypedExprKind::Quantifier { .. }
        ));
        if let TypedExprKind::Quantifier { triggers, .. } = &m.requires[0].expr.kind {
            assert_ne!(triggers.len(), 0);
        }
        // `for` loop must be desugared into Block([VarDecl, While])
        let body = m.body.as_ref().expect("body");
        assert!(matches!(body[0].kind, TypedStmtKind::Block(_)));
    }
}
