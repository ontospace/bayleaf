pub mod ir;
pub mod lower;

pub use ir::ast::{
    AssertMeta, BBinOp, BUnOp, BoogieCmd, BoogieDecl, BoogieExpr, BoogieProc, BoogieProgram,
    BoogieSort, RevealCmd,
};
pub use ir::prelude::{build_core_theory, preprocess_prelude};
pub use ir::print::format_boogie_program;
pub use ir::proof_dep::{ProofDep, ProofDepKind};
pub use ir::{ast, prelude, print, proof_dep};
pub use lower::{
    ReachabilityLowering, WIDE_NUMERAL_DIGITS, length_limit_axiom, translate_for_reachability,
    translate_to_boogie,
};

#[cfg(test)]
mod tests {
    use bayleaf_core::{DafnyOptions, SourceMap};
    use bayleaf_resolve::resolve_units;
    use bayleaf_rewrite::rewrite_program;
    use bayleaf_syntax::load_program_with_includes;

    use super::*;

    #[test]
    fn preprocesses_prelude_in_both_unicode_modes() {
        let u_true = preprocess_prelude(true, None);
        let u_false = preprocess_prelude(false, None);
        assert!(u_true.contains("55296"));
        assert!(u_false.contains("65536"));
        assert!(!u_false.contains("55296"));
    }

    #[test]
    fn lowers_function_and_lemma_to_boogie() {
        let src = r"
function Abs(x: int): nat {
  if x < 0 then -x else x
}
lemma AbsNonNeg(x: int)
  ensures Abs(x) >= 0
{}
";
        let opts = DafnyOptions::default();
        let mut sm = SourceMap::new();
        let loaded = load_program_with_includes(&mut sm, &[], Some(src.to_owned()), &opts);
        let resolved = resolve_units(&loaded.units, &opts).expect("resolve");
        let rewritten = rewrite_program(&resolved, &opts);
        let bpl = translate_to_boogie(&rewritten, &opts);
        let text = format_boogie_program(&bpl);
        assert!(text.contains("CheckWellformed$$_module.__default.Abs"));
        assert!(text.contains("Impl$$_module.__default.AbsNonNeg"));
    }

    #[test]
    fn recursive_seq_fn_consequence_uses_ly_and_def_uses_primitive_eq() {
        let src = r"
function TailWhileZero(s: seq<int>): seq<int>
  ensures |TailWhileZero(s)| <= |s|
{
  if |s| == 0 then []
  else if s[0] == 0 then TailWhileZero(s[1..])
  else s
}
";
        let opts = DafnyOptions::default();
        let mut sm = SourceMap::new();
        let loaded = load_program_with_includes(&mut sm, &[], Some(src.to_owned()), &opts);
        let resolved = resolve_units(&loaded.units, &opts).expect("resolve");
        let rewritten = rewrite_program(&resolved, &opts);
        let bpl = translate_to_boogie(&rewritten, &opts);
        let text = format_boogie_program(&bpl);
        let conseq_line = text
            .lines()
            .find(|l| {
                l.contains("{ _module.__default.TailWhileZero($ly,")
                    && l.contains("Seq#Length(_module.__default.TailWhileZero(")
            })
            .expect("consequence axiom line");
        assert!(
            conseq_line.contains("Seq#Length(_module.__default.TailWhileZero($ly,"),
            "conseq={conseq_line}"
        );
        assert!(
            !conseq_line.contains("TailWhileZero($LS($LZ)"),
            "conseq={conseq_line}"
        );
        let def_line = text
            .lines()
            .find(|l| {
                l.contains("{ _module.__default.TailWhileZero($LS($ly), v_")
                    && l.contains("#canCall")
            })
            .expect("definition axiom line");
        assert!(def_line.contains(") == (if"), "def={def_line}");
        assert!(
            !def_line.contains("Seq#Equal(_module.__default.TailWhileZero($LS($ly)"),
            "def={def_line}"
        );
    }
}
