//! The lines of `verify --progress`: which declaration comes next, and how each part ended.

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::io;

use bayleaf_core::{DafnyOptions, LogMemberOutcome, LogMemberResult, Progress, SourceMap, Span};
use bayleaf_resolve::{DefId, ResolvedProgram};
use bayleaf_syntax::{LoadedUnit, TopDecl};

use crate::task_names::{dafny_name, name_offset};

/// The place of a declaration in Dafny's order: the position of its module, its own position, and
/// the index of its file. Dafny compares positions of different files too.
type Position = (u32, u32, u32);

/// The names of the declarations that Dafny verifies, in its order.
pub struct ProgressPlan {
    symbols: Vec<String>,
}

fn module_positions(
    decls: &[TopDecl],
    prefix: &[String],
    positions: &mut HashMap<Vec<String>, u32>,
) {
    for decl in decls {
        if let TopDecl::Module(module) = decl {
            let mut path = prefix.to_vec();
            path.extend(module.name.iter().map(|part| part.name.clone()));
            let start = module.name.last().map_or(module.span, |part| part.span);
            module_positions(&module.decls, &path, positions);
            positions.insert(path, start.start);
        }
    }
}

struct Collector<'a> {
    program: &'a ResolvedProgram,
    sources: &'a SourceMap,
    opts: &'a DafnyOptions,
    modules: HashMap<Vec<String>, u32>,
    found: Vec<(Position, String)>,
}

impl Collector<'_> {
    fn add(&mut self, name: String, module_path: &[String], span: Span) {
        let position_name = name.clone();
        self.add_member(name, &position_name, module_path, span);
    }

    /// Adds a declaration that has the position of the declaration `position_name`.
    fn add_member(
        &mut self,
        name: String,
        position_name: &str,
        module_path: &[String],
        span: Span,
    ) {
        if span.is_copy() {
            return;
        }
        let Some(file) = self.sources.get(span.file) else {
            return;
        };
        let is_verified = self.opts.verify_included_files
            || !self.program.included_files.contains(&span.file.source());
        let lines = || (file.line_col(span.start).line, file.line_col(span.end).line);
        if !is_verified || !self.has_symbol_name(&name) || !self.has_position(span, lines()) {
            return;
        }
        let module = self.modules.get(module_path).copied().unwrap_or(0);
        let start = name_offset(file, span.start, position_name);
        let file_order = u32::try_from(self.found.len()).unwrap_or(u32::MAX);
        self.found.push(((module, start, file_order), name));
    }

    fn has_symbol_name(&self, name: &str) -> bool {
        self.opts.filter_symbol.is_empty()
            || (self.opts.filter_symbol.iter()).any(|filter| {
                filter
                    .strip_suffix('.')
                    .map_or_else(|| name.contains(filter.as_str()), |end| name.ends_with(end))
            })
    }

    fn has_position(&self, span: Span, (start, end): (u32, u32)) -> bool {
        self.opts.filter_position.is_empty()
            || self.sources.get(span.file).is_some_and(|file| {
                (self.opts.filter_position.iter())
                    .any(|filter| bayleaf_vc::matches_filter_position(filter, file, start, end))
            })
    }
}

impl ProgressPlan {
    pub fn new(
        program: &ResolvedProgram,
        units: &[LoadedUnit],
        sources: &SourceMap,
        opts: &DafnyOptions,
    ) -> Self {
        let mut modules = HashMap::new();
        for unit in units {
            module_positions(&unit.program.decls, &[], &mut modules);
        }
        let mut all = Collector {
            program,
            sources,
            opts,
            modules,
            found: Vec::new(),
        };
        let mut in_iterator: HashSet<DefId> = HashSet::new();
        for class in program.classes.iter().filter(|class| class.is_iterator) {
            in_iterator.extend(class.methods.iter().chain(&class.functions));
            let name = dafny_name(&class.boogie_name);
            for member in ["", ".MoveNext", ".Valid", "._ctor"] {
                let full_name = format!("{name}{member}");
                all.add_member(full_name, &name, &class.module_path, class.span);
            }
        }
        for datatype in &program.datatypes {
            let has_default = |ctor: &&bayleaf_resolve::DatatypeCtorHir| {
                ctor.params.iter().any(|param| param.default.is_some())
            };
            for ctor in datatype.ctors.iter().filter(has_default) {
                let module = if datatype.module_path.is_empty() {
                    "_module.".to_owned()
                } else {
                    String::new()
                };
                let datatype_name = dafny_name(&datatype.boogie_name);
                let name = format!("#{module}{datatype_name}.{}", ctor.name);
                all.add(name, &datatype.module_path, ctor.span);
            }
        }
        for f in (program.functions.iter()).filter(|f| !in_iterator.contains(&f.id)) {
            all.add(dafny_name(&f.boogie_name), &f.module_path, f.span);
        }
        for m in (program.methods.iter()).filter(|m| !in_iterator.contains(&m.id)) {
            all.add(dafny_name(&m.boogie_name), &m.module_path, m.span);
        }
        for c in program.consts.iter().filter(|c| c.init.is_some()) {
            all.add(dafny_name(&c.boogie_name), &c.module_path, c.span);
        }
        for s in &program.subsets {
            all.add(dafny_name(&s.boogie_name), &s.module_path, s.span);
        }
        for n in &program.newtypes {
            all.add(dafny_name(&n.boogie_name), &n.module_path, n.span);
        }
        all.found.sort_by_key(|(position, _)| *position);
        let mut names = HashSet::new();
        let symbols = (all.found.into_iter())
            .map(|(_, name)| name)
            .filter(|name| names.insert(name.clone()))
            .collect();
        Self { symbols }
    }
}

/// Collects the diagnostics of each declaration, and writes them below its line of the progress.
/// Without a plan, it writes them immediately.
pub struct ProgressWriter<'a, W: io::Write> {
    out: &'a mut W,
    plan: Option<&'a ProgressPlan>,
    current: String,
    diagnostics: HashMap<String, Vec<u8>>,
}

impl<'a, W: io::Write> ProgressWriter<'a, W> {
    pub fn new(out: &'a mut W, plan: Option<&'a ProgressPlan>) -> Self {
        Self {
            out,
            plan,
            current: String::new(),
            diagnostics: HashMap::new(),
        }
    }

    /// The next diagnostics belong to the declaration that this member verifies.
    pub fn start_member(&mut self, member_name: &str) {
        if self.plan.is_some() {
            member_name
                .trim_end_matches('#')
                .clone_into(&mut self.current);
        }
    }

    /// Writes the lines of the progress, with the diagnostics of each declaration.
    pub fn finish(mut self, level: Progress, parts: &[LogMemberResult], isolated: bool) {
        let Some(plan) = self.plan else {
            return;
        };
        let count = plan.symbols.len();
        for (done, name) in plan.symbols.iter().enumerate() {
            let mut text =
                format!("Verified {done}/{count} symbols. Waiting for {name} to verify.\n");
            if level == Progress::Batch {
                let own: Vec<_> = (parts.iter())
                    .filter(|part| part.name.trim_end_matches('#') == name)
                    .collect();
                for (index, part) in own.iter().enumerate() {
                    let _ = writeln!(
                        text,
                        "Verified {}/{} of {name}: {} - {} (time: {}, resource count: {})",
                        index + 1,
                        own.len(),
                        describe_part(part, isolated),
                        describe_outcome(part.outcome),
                        format_time(part.duration_micros),
                        part.resource_count
                    );
                }
            }
            let _ = self.out.write_all(text.as_bytes());
            if let Some(diagnostics) = self.diagnostics.remove(name) {
                let _ = self.out.write_all(&diagnostics);
            }
        }
        // No diagnostic gets lost if a member has no declaration in the plan.
        let mut rest: Vec<_> = self.diagnostics.into_iter().collect();
        rest.sort();
        for (_, diagnostics) in rest {
            let _ = self.out.write_all(&diagnostics);
        }
    }
}

impl<W: io::Write> io::Write for ProgressWriter<'_, W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if self.plan.is_none() {
            return self.out.write(bytes);
        }
        let own = self.diagnostics.entry(self.current.clone()).or_default();
        own.extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        self.out.flush()
    }
}

fn describe_part(part: &LogMemberResult, isolated: bool) -> String {
    if isolated && let [assertion] = part.assertion_details.as_slice() {
        return format!("assertion at line {}", assertion.line);
    }
    if part.kind == "well-formedness" {
        "contract consistency".to_owned()
    } else {
        "entire body".to_owned()
    }
}

const fn describe_outcome(outcome: LogMemberOutcome) -> &'static str {
    match outcome {
        LogMemberOutcome::Correct => "verified successfully",
        LogMemberOutcome::Errors => "could not be verified",
        LogMemberOutcome::Inconclusive => "was inconclusive",
        LogMemberOutcome::TimedOut => "timed out",
        LogMemberOutcome::OutOfResource => "ran out of resources",
    }
}

/// The format `g` of a .NET `TimeSpan`: `h:mm:ss`, and a fraction without zeros at its end.
fn format_time(micros: u64) -> String {
    let seconds = micros / 1_000_000;
    let mut text = format!(
        "{}:{:02}:{:02}",
        seconds / 3600,
        seconds / 60 % 60,
        seconds % 60
    );
    let fraction = micros % 1_000_000;
    if fraction > 0 {
        let digits = format!("{fraction:06}");
        let _ = write!(text, ".{}", digits.trim_end_matches('0'));
    }
    text
}

#[cfg(test)]
mod tests {
    use super::format_time;

    #[test]
    fn a_time_has_the_general_format_of_dotnet() {
        assert_eq!(format_time(0), "0:00:00");
        assert_eq!(format_time(123_400), "0:00:00.1234");
        assert_eq!(format_time(3_725_000_001), "1:02:05.000001");
    }
}
