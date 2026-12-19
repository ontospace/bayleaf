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
    pub time_limit: Option<u64>,
    pub smt2: String,
    pub assertions: Vec<AssertMeta>,
    pub flag_names: Vec<String>,
}

fn lower_proc_to_vcs(
    boogie: &BoogieProgram,
    proc_decl: &BoogieProc,
    opts: &DafnyOptions,
    split_every_assert: bool,
    out: &mut Vec<VerificationCondition>,
) {
    let cfg = build_cfg(&proc_decl.body);
    let dsa = passify_cfg(&cfg, &proc_decl.params, &proc_decl.locals);
    let plans = generate_vc_plans(&dsa, split_every_assert);
    for (idx, mut plan) in plans.into_iter().enumerate() {
        plan.resource_limit = proc_decl.resource_limit;
        plan.time_limit = proc_decl.time_limit;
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
            time_limit: plan.time_limit,
            smt2,
            assertions,
            flag_names,
        });
    }
}

/// Generate SMT-LIB2 verification conditions from a [`BoogieProgram`].
#[must_use]
pub fn generate_vcs(
    boogie: &BoogieProgram,
    opts: &DafnyOptions,
    sources: &SourceMap,
) -> Vec<VerificationCondition> {
    let split_every_assert = opts.isolate_assertions
        || opts
            .boogie_options
            .iter()
            .any(|b| b == "/vcsSplitOnEveryAssert" || b == "-vcsSplitOnEveryAssert");
    let mut out = Vec::new();
    for proc_decl in &boogie.procs {
        if !should_verify_proc(proc_decl, opts, sources) {
            continue;
        }
        lower_proc_to_vcs(boogie, proc_decl, opts, split_every_assert, &mut out);
    }
    out
}

/// Generate isolated per-assertion SMT-LIB2 verification conditions for a single Boogie procedure.
#[must_use]
pub fn generate_isolated_vcs_for_proc(
    program: &BoogieProgram,
    proc_name: &str,
    opts: &DafnyOptions,
) -> Vec<VerificationCondition> {
    let mut out = Vec::new();
    if let Some(proc_decl) = program.procs.iter().find(|p| p.name == proc_name) {
        lower_proc_to_vcs(program, proc_decl, opts, true, &mut out);
    }
    out
}

fn should_verify_proc(proc_decl: &BoogieProc, opts: &DafnyOptions, sources: &SourceMap) -> bool {
    if proc_decl.is_included && !opts.verify_included_files {
        return false;
    }
    let boogie_procs: Vec<&str> = opts
        .boogie_options
        .iter()
        .filter_map(|b| {
            b.strip_prefix("/proc:")
                .or_else(|| b.strip_prefix("-proc:"))
        })
        .collect();
    let matches_symbol =
        |pat: &str| proc_decl.member_name.contains(pat) || proc_decl.name.contains(pat);
    if (!opts.filter_symbol.is_empty() && !opts.filter_symbol.iter().any(|p| matches_symbol(p)))
        || (!boogie_procs.is_empty() && !boogie_procs.iter().any(|p| matches_symbol(p)))
    {
        return false;
    }
    if !opts.filter_position.is_empty() {
        let Some(file) = sources.get(proc_decl.span.file) else {
            return false;
        };
        let start_lc = file.line_col(proc_decl.span.start);
        let end_lc = file.line_col(proc_decl.span.end.max(proc_decl.span.start));
        let matches_pos = opts
            .filter_position
            .iter()
            .any(|fp| matches_filter_position(fp, file, start_lc.line, end_lc.line));
        if !matches_pos {
            return false;
        }
    }
    true
}

fn matches_filter_position(
    fp: &str,
    file: &bayleaf_core::SourceFile,
    start_line: u32,
    end_line: u32,
) -> bool {
    if let Ok(line) = fp.parse::<u32>() {
        return start_line <= line && line <= end_line;
    }
    let path_matches = |fpart: &str| {
        let path_str = file.path.to_string_lossy();
        let norm_fp = fpart.replace('\\', "/");
        let norm_path = path_str.replace('\\', "/");
        norm_path == norm_fp
            || norm_path.ends_with(&format!("/{norm_fp}"))
            || file.basename() == fpart
    };
    // Strip optional trailing `:col` if preceded by `:line`, then parse `:line` or `:start-end`.
    if let Some((left, right)) = fp.rsplit_once(':') {
        if let Ok(col_or_line) = right.parse::<u32>() {
            if let Some((file_part, line_part)) = left.rsplit_once(':')
                && let Ok(line) = line_part.parse::<u32>()
            {
                let _ = col_or_line;
                return path_matches(file_part) && start_line <= line && line <= end_line;
            }
            return path_matches(left) && start_line <= col_or_line && col_or_line <= end_line;
        }
        if let Some((s_str, e_str)) = right.split_once('-')
            && let (Ok(s), Ok(e)) = (s_str.parse::<u32>(), e_str.parse::<u32>())
        {
            return path_matches(left) && start_line <= e && s <= end_line;
        }
        return false;
    }
    path_matches(fp)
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
            resource_limit: None,
            time_limit: None,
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
                        related_message: None,
                        message: "x nonneg".to_owned(),
                        kind: "assertion violation",
                        is_split_here: false,
                        is_focus: false,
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

    #[test]
    fn split_here_and_focus_partition_vcs() {
        let mut opts = DafnyOptions::default();
        let mut sm = SourceMap::new();
        let fid = sm.add_file("test.dfy", false, "a\nb\nc\nd\n".to_owned());
        let mut bpl = BoogieProgram {
            decls: bayleaf_boogie::build_core_theory(true),
            ..BoogieProgram::default()
        };
        let make_assert = |id: usize, split: bool, focus: bool| {
            BoogieCmd::Assert(
                AssertMeta {
                    id,
                    span: Span::new(fid, 2, 3),
                    related: None,
                    related_message: None,
                    message: format!("a{id}"),
                    kind: "assertion violation",
                    is_split_here: split,
                    is_focus: focus,
                },
                BoogieExpr::bin(
                    bayleaf_boogie::BBinOp::Le,
                    BoogieExpr::int(0),
                    BoogieExpr::var("x"),
                ),
            )
        };
        bpl.procs.push(BoogieProc {
            name: "Impl$$SplitFocus".to_owned(),
            verbose_name: "SplitFocus (correctness)".to_owned(),
            member_name: "SplitFocus".to_owned(),
            kind: "correctness",
            file_id: fid,
            is_included: false,
            resource_limit: None,
            time_limit: None,
            span: Span::new(fid, 2, 3), // line 2
            params: vec![("x".to_owned(), BoogieSort::Int)],
            locals: Vec::new(),
            body: vec![
                make_assert(0, false, false),
                make_assert(1, true, false),
                make_assert(2, false, false),
            ],
        });

        let vcs_split = generate_vcs(&bpl, &opts, &sm);
        assert_eq!(vcs_split.len(), 2);

        bpl.procs[0].body = vec![make_assert(0, false, false), make_assert(1, false, true)];
        let vcs_focus = generate_vcs(&bpl, &opts, &sm);
        assert_eq!(vcs_focus.len(), 1);
        assert_eq!(vcs_focus[0].assertions.len(), 1);
        assert_eq!(vcs_focus[0].assertions[0].id, 1);

        opts.boogie_options = vec!["/vcsSplitOnEveryAssert".to_owned()];
        bpl.procs[0].body = vec![make_assert(0, false, false), make_assert(1, false, false)];
        let vcs_iso = generate_vcs(&bpl, &opts, &sm);
        assert_eq!(vcs_iso.len(), 2);

        opts.filter_position = vec!["test.dfy:2".to_owned()];
        assert_eq!(generate_vcs(&bpl, &opts, &sm).len(), 2);
        opts.filter_position = vec!["test.dfy:99".to_owned()];
        assert_eq!(generate_vcs(&bpl, &opts, &sm).len(), 0);
    }
}
