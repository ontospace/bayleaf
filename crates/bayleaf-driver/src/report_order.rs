//! The order in which Dafny reports the results of the verifier.

use bayleaf_boogie::{AssertMeta, BoogieProc};
use bayleaf_core::{FileId, SourceMap, Span};
use bayleaf_resolve::ResolvedProgram;

/// The procedures in the order of their declarations: those of a module come together, and the
/// modules have the order of their names in the text.
pub fn in_text_order<'a>(
    procs: &'a [BoogieProc],
    program: &ResolvedProgram,
    sources: &SourceMap,
) -> Vec<&'a BoogieProc> {
    let mut modules = program.module_spans.clone();
    modules.sort_by_key(|m| (m.file, m.start));
    let mut ordered: Vec<&BoogieProc> = procs.iter().collect();
    ordered.sort_by_cached_key(|proc| {
        let module = module_offset(proc.span, &modules, program, sources);
        (module, sources.reported(proc.span).start)
    });
    ordered
}

/// The offset of the name of the module that the declaration at `at` belongs to.
#[allow(clippy::suspicious_operation_groupings)]
fn module_offset(
    at: Span,
    modules: &[Span],
    program: &ResolvedProgram,
    sources: &SourceMap,
) -> Option<u32> {
    if let Some(copy) = (at.file.copy() as usize).checked_sub(1) {
        return program.refining_modules.get(copy).map(|name| name.start);
    }
    let until = modules.partition_point(|m| (m.file, m.start) <= (at.file, at.start));
    modules
        .iter()
        .take(until)
        .rev()
        .find(|m| m.file == at.file && m.end > at.start)
        .map(|m| sources.reported(*m).start)
}

/// At the same return, order errors by the location of the failed
/// postcondition. Direct failures precede nested failures of that same
/// clause, including when each assertion has its own verification task.
pub fn exit_key(meta: &AssertMeta, sources: &SourceMap) -> Option<(FileId, u32, usize)> {
    if !meta.is_at_exit() {
        return None;
    }
    let at = sources.reported(meta.related?);
    Some((at.file.source(), at.start, meta.nested.len()))
}

/// Sorts the numbers of the assertions that failed by position. At the same position, an error on
/// a shorter path comes first, and then the order is that of the messages.
pub fn sort_failures(failing: &mut [usize], assertions: &[AssertMeta], sources: &SourceMap) {
    failing.sort_by_cached_key(|&idx| {
        assertions.get(idx).map(|meta| {
            let at = sources.reported(meta.span);
            let is_at_end = ["this invariant could not", "a postcondition could not"]
                .iter()
                .any(|text| meta.message.starts_with(text));
            (
                at.file.source(),
                at.start,
                is_at_end,
                meta.message.clone(),
                exit_key(meta, sources),
            )
        })
    });
}

/// Keeps one error for each postcondition: a procedure has one end in Boogie, where each
/// postcondition fails for one of the return paths. The paths are at different positions. A
/// `return {:isolate}` has its own end.
pub fn one_return_path(
    failing: &mut Vec<usize>,
    assertions: &[AssertMeta],
    sources: &SourceMap,
    program: &ResolvedProgram,
) {
    if failing.len() < 2 {
        return;
    }
    let return_text = |at: Span| {
        sources
            .get(at.file)
            .and_then(|f| f.text.get(at.start as usize..at.end as usize))
            .filter(|s| s.starts_with("return"))
    };
    // An else-if chain shares its closing brace. Only a lexically
    // nested conditional introduces another scope.
    let depth = |at: Span| {
        let scopes = program
            .then_blocks
            .keys()
            .filter(|branch| {
                branch.file == at.file && (branch.start..branch.end).contains(&at.start)
            })
            .map(|branch| branch.end)
            .collect::<std::collections::HashSet<_>>();
        scopes.len() + usize::from(return_text(at).is_some())
    };
    let is_shared = |meta: &&AssertMeta| {
        meta.is_at_exit() && !return_text(meta.span).is_some_and(|s| s.contains("{:isolate"))
    };
    let same_goal = |a: &AssertMeta, b: &AssertMeta| {
        (a.related, &a.nested, &a.message) == (b.related, &b.nested, &b.message)
    };
    // Among the failing exits prefer the path with fewer branches and
    // transfers. Break ties in reverse source order, preserving the
    // original diagnostic order for all the selected obligations.
    let mut paths: Vec<&AssertMeta> = Vec::new();
    for &idx in failing.iter().rev() {
        let Some(meta) = assertions.get(idx).filter(is_shared) else {
            continue;
        };
        if let Some(best) = paths.iter_mut().find(|m| same_goal(m, meta)) {
            if depth(meta.span) < depth(best.span) {
                *best = meta;
            }
        } else {
            paths.push(meta);
        }
    }
    failing.retain(|&idx| {
        assertions.get(idx).filter(is_shared).is_none_or(|meta| {
            paths
                .iter()
                .any(|other| same_goal(other, meta) && other.span == meta.span)
        })
    });
}
