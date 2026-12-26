//! The order in which Dafny reports the results of the verifier.

use bayleaf_boogie::{AssertMeta, BoogieProc};
use bayleaf_core::{SourceMap, Span};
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

/// Sorts the numbers of the assertions that failed by position. At the same position, an error on
/// a shorter path comes first, and then the order is that of the messages.
pub fn sort_failures(failing: &mut [usize], assertions: &[AssertMeta], sources: &SourceMap) {
    failing.sort_by_cached_key(|&idx| {
        assertions.get(idx).map(|meta| {
            let at = sources.reported(meta.span);
            let is_at_end = ["this invariant could not", "a postcondition could not"]
                .iter()
                .any(|text| meta.message.starts_with(text));
            (at.file.source(), at.start, is_at_end, meta.message.clone())
        })
    });
}

/// Keeps one error for each postcondition: a procedure has one end in Boogie, where each
/// postcondition fails for one of the return paths. The paths are at different positions. A
/// `return {:isolate}` has its own end.
pub fn one_return_path(failing: &mut Vec<usize>, assertions: &[AssertMeta], sources: &SourceMap) {
    let is_isolated = |at: Span| {
        let text =
            (sources.get(at.file)).and_then(|f| f.text.get(at.start as usize..at.end as usize));
        text.is_some_and(|text| text.starts_with("return") && text.contains("{:isolate"))
    };
    let mut paths: Vec<&AssertMeta> = Vec::new();
    failing.reverse();
    failing.retain(|&idx| {
        let Some(meta) = assertions.get(idx) else {
            return true;
        };
        if meta.kind != "postcondition violation" || is_isolated(meta.span) {
            return true;
        }
        let other = paths.iter().find(|other| {
            (other.related, &other.nested, &other.message)
                == (meta.related, &meta.nested, &meta.message)
        });
        let is_kept = other.is_none_or(|other| other.span == meta.span);
        paths.push(meta);
        is_kept
    });
    failing.reverse();
}
