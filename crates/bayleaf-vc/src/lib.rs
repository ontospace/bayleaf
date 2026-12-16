pub mod cfg;
pub mod dsa;
pub mod prune;
pub mod smt2;
pub mod wp;

pub use bayleaf_boogie::AssertMeta;
use bayleaf_boogie::{BoogieProc, BoogieProgram};
use bayleaf_core::{DafnyOptions, SourceMap, Span};

use crate::cfg::build_cfg;
use crate::dsa::passify_cfg;
use crate::prune::prune_decls;
use crate::smt2::emit_smt2;
use crate::wp::generate_vc_plans;

#[derive(Debug, Clone)]
pub struct VerificationCondition {
    pub name: String,
    pub verbose_name: String,
    pub member_name: String,
    pub kind: &'static str,
    pub span: Span,
    pub smt2: String,
    pub assertions: Vec<AssertMeta>,
    pub flag_names: Vec<String>,
}

/// Generate SMT-LIB2 verification conditions from a [`BoogieProgram`].
#[must_use]
pub fn generate_vcs(
    boogie: &BoogieProgram,
    opts: &DafnyOptions,
    sources: &SourceMap,
) -> Vec<VerificationCondition> {
    let mut out = Vec::new();
    for proc_decl in &boogie.procs {
        if !should_verify_proc(proc_decl, opts, sources) {
            continue;
        }
        let cfg = build_cfg(&proc_decl.body);
        let dsa = passify_cfg(&cfg, &proc_decl.params, &proc_decl.locals);
        let plans = generate_vc_plans(&dsa, opts.isolate_assertions);
        for (idx, plan) in plans.into_iter().enumerate() {
            let pruned = prune_decls(&boogie.decls, &plan);
            let smt2 = emit_smt2(&plan, &pruned, opts);
            let vc_name = if idx == 0 {
                proc_decl.name.clone()
            } else {
                format!("{}#split{idx}", proc_decl.name)
            };
            let (assertions, flag_names): (Vec<_>, Vec<_>) = plan.assertions.into_iter().unzip();
            out.push(VerificationCondition {
                name: vc_name,
                verbose_name: proc_decl.verbose_name.clone(),
                member_name: proc_decl.member_name.clone(),
                kind: proc_decl.kind,
                span: proc_decl.span,
                smt2,
                assertions,
                flag_names,
            });
        }
    }
    out
}

fn should_verify_proc(proc_decl: &BoogieProc, opts: &DafnyOptions, sources: &SourceMap) -> bool {
    if proc_decl.is_included && !opts.verify_included_files {
        return false;
    }
    if !opts.filter_symbol.is_empty()
        && !opts
            .filter_symbol
            .iter()
            .any(|pat| proc_decl.member_name.contains(pat) || proc_decl.name.contains(pat))
    {
        return false;
    }
    if !opts.filter_position.is_empty()
        && let Some(file) = sources.get(proc_decl.span.file)
    {
        let lc = file.line_col(proc_decl.span.start);
        let pos_str = format!("{}:{}", file.basename(), lc.line);
        let matches_pos = opts.filter_position.iter().any(|fp| {
            fp == &lc.line.to_string()
                || pos_str.ends_with(fp)
                || file
                    .path
                    .to_string_lossy()
                    .ends_with(fp.split(':').next().unwrap_or(""))
        });
        if !matches_pos {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use bayleaf_boogie::{BoogieCmd, BoogieExpr, BoogieSort};
    use bayleaf_core::{FileId, SourceMap};

    use super::*;

    #[test]
    fn generates_smt2_vcs_for_proc() {
        let opts = DafnyOptions::default();
        let sm = SourceMap::new();
        let mut bpl = BoogieProgram {
            decls: bayleaf_boogie::build_core_theory(true),
            ..BoogieProgram::default()
        };
        bpl.procs.push(BoogieProc {
            name: "Impl$$Test".to_owned(),
            verbose_name: "Test (correctness)".to_owned(),
            member_name: "Test".to_owned(),
            kind: "correctness",
            file_id: FileId(0),
            is_included: false,
            span: Span::dummy(),
            params: vec![("x".to_owned(), BoogieSort::Int)],
            locals: Vec::new(),
            body: vec![
                BoogieCmd::Assume(BoogieExpr::bin(
                    bayleaf_boogie::BBinOp::Le,
                    BoogieExpr::int(0),
                    BoogieExpr::var("x"),
                )),
                BoogieCmd::Assert(
                    AssertMeta {
                        id: 0,
                        span: Span::dummy(),
                        related: None,
                        message: "x nonneg".to_owned(),
                        kind: "assertion violation",
                    },
                    BoogieExpr::bin(
                        bayleaf_boogie::BBinOp::Le,
                        BoogieExpr::int(0),
                        BoogieExpr::var("x"),
                    ),
                ),
            ],
        });
        let vcs = generate_vcs(&bpl, &opts, &sm);
        assert_eq!(vcs.len(), 1);
        assert!(vcs[0].smt2.contains("(check-sat)"));
        assert!(vcs[0].smt2.contains("bayleaf_fail_0"));
    }
}
