//! `find-dead-code`: asks the solver for each basic block whether an execution can reach its end.
//!
//! The command follows Dafny 4.11.0 (`DafnyTestGeneration`): it checks the program, gives each
//! short-circuiting expression its own branches, inlines `{:testInline}` members into the
//! `{:testEntry}` members, assumes all checks and then probes the blocks in reverse order.
//!
//! # Known differences to Dafny
//!
//! Dafny changes its Boogie program for each probe and uses the same program for the next one. This
//! gives wrong results, which `apply_first_query` also gives:
//!
//! - The change for the first probe can stay in the program. All later probes of the same method
//!   then fail, so Dafny reports dead blocks as reachable.
//! - The block at the end of a loop body gets `assume false`. If it is not the first block that
//!   is probed, Dafny reports the end of a live loop body as potentially unreachable.
//! - With `--loop-unroll`, the change for the first probe always stays and later ones have no
//!   effect, so all blocks of a method have the result of the first one.
//!
//! Boogie also adds the results of its abstract interpretation to the program in the first query,
//! where the first probed block counts as dead. If this block is in the last branch of a loop body,
//! other blocks of the body can become dead in Dafny. This module does not do this.
//!
//! The states that a probe covers are those of the blocks that each execution passes before the
//! probed block. Dafny takes them from the counterexample, which can also pass other blocks. This
//! can change the order of the lines, but not the lines.
//!
//! If blocks have the same first state, Dafny prints the states of only one of them, which is the
//! last in its program. Dafny has a copy of the body of a match case for each test that leads to
//! it, and this module has only one. If Dafny's last copy is dead, the counterexample passes
//! another block, and Dafny prints the states of both. This module then prints one state less.

mod checks;
mod coverage;
mod order;
mod patterns;
mod probe;
mod rewrite;

use std::collections::{HashMap, HashSet};
use std::io;

use bayleaf_boogie::{
    AssertMeta, BoogieCmd, BoogieProgram, ReachabilityLowering, format_boogie_program,
    translate_for_reachability,
};
use bayleaf_core::{DafnyOptions, Diagnostic, ExitValue, SourceMap, Span};
use bayleaf_resolve::hir::ResolvedProgram;
use bayleaf_resolve::resolve_units;
use bayleaf_resolve::types::DefId;
use bayleaf_smt::{
    Z3Status, can_use_ast_path, failing_checks, parallel_map_with, solve_vcs_detailed,
};
use bayleaf_syntax::{
    Attribute, ExportDecl, LoadedUnit, MethodKind, ModuleDecl, TopDecl, load_program_with_includes,
};
use bayleaf_vc::{Division, VerificationCondition, generate_vcs_for_procs};

use crate::pipeline::{
    read_stdin_if_requested, validate_options, write_diagnostic, write_file_creating_parents,
};
use checks::{Finding, inline_limit};
use coverage::CoverageReport;
use order::member_order;
use probe::{Block, CALL_CHECK_IDS, InlineBodies, ProbedProc, add_probes};
use rewrite::{ENTRY, INLINE, Tokens, has_attr};

/// Seconds for each probe, if the user gives no limit.
const DEFAULT_TIME_LIMIT: u64 = 30;

/// Execute `bayleaf find-dead-code`.
pub fn run_find_dead_code(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let mut coverage = CoverageReport::default();
    let result = find_dead_code(opts, stdin_override, &mut coverage, stdout);
    let exit = result.err().unwrap_or(ExitValue::Success);
    if let Some(directory) = &opts.coverage_report
        && matches!(exit, ExitValue::Success | ExitValue::DafnyError)
        && let Err(e) = coverage.write(directory, stdout)
    {
        eprintln!("*** Error: cannot write {}: {e}", directory.display());
        return ExitValue::PreprocessingError;
    }
    exit
}

/// Dafny takes exactly one file.
fn check_inputs(
    opts: &DafnyOptions,
    has_override: bool,
    stdout: &mut impl io::Write,
) -> Result<(), ExitValue> {
    let has_stdin = opts.stdin || has_override;
    if opts.inputs.is_empty() && !has_stdin {
        let args: Vec<String> = std::env::args().skip(1).collect();
        eprintln!(
            "*** Error: No input files were specified in command-line. Command-line arguments: {}",
            args.join(" ")
        );
        return Err(ExitValue::PreprocessingError);
    }
    if opts.inputs.len() + opts.libraries.len() + usize::from(has_stdin) > 1 {
        let _ = writeln!(
            stdout,
            "*** Error: Only one .dfy file can be specified for testing"
        );
        return Err(ExitValue::PreprocessingError);
    }
    if let Some(missing) = opts.inputs.iter().find(|p| !p.exists()) {
        let path = std::path::absolute(missing).unwrap_or_else(|_| missing.clone());
        let _ = writeln!(stdout, "CLI: Error: file {} not found", path.display());
        return Err(ExitValue::PreprocessingError);
    }
    Ok(())
}

fn find_dead_code(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    coverage: &mut CoverageReport,
    stdout: &mut impl io::Write,
) -> Result<(), ExitValue> {
    validate_options(opts, stdout)?;
    let opts = &DafnyOptions {
        enforce_determinism: true,
        relax_definite_assignment: false,
        show_snippets: false,
        verify_included_files: true,
        use_basename_for_filename: false,
        verification_time_limit: Some(opts.verification_time_limit.unwrap_or(DEFAULT_TIME_LIMIT)),
        ..opts.clone()
    };
    check_inputs(opts, stdin_override.is_some(), stdout)?;

    let stdin_text = read_stdin_if_requested(opts, stdin_override, stdout)?;
    let mut sources = SourceMap::new();
    let mut loaded = load_program_with_includes(&mut sources, &opts.inputs, stdin_text, opts);
    let original = sources;
    let sources = with_relative_paths(&original);
    if !loaded.diagnostics.is_empty() {
        write_all(&loaded.diagnostics, &sources, opts, stdout);
        return Err(loaded.exit_override.unwrap_or(ExitValue::DafnyError));
    }
    write_all(&loaded.warnings, &sources, opts, stdout);
    let resolved = resolve_units(&loaded.units, opts).map_err(|diags| {
        write_all(&diags, &sources, opts, stdout);
        ExitValue::DafnyError
    })?;
    write_all(&resolved.warnings, &sources, opts, stdout);
    let has_warnings = !loaded.warnings.is_empty() || !resolved.warnings.is_empty();
    if !opts.allow_warnings && has_warnings {
        return Err(ExitValue::DafnyError);
    }

    let tokens = Tokens::new(&sources, opts.unicode_char);
    let findings = checks::check(&loaded.units, &resolved, opts, &tokens);
    write_findings(&findings, &sources, stdout);
    if findings.iter().any(|f| f.is_error || !opts.allow_warnings) {
        return Err(ExitValue::DafnyError);
    }

    *coverage = CoverageReport::new(&loaded.units, &original, &sources);
    let captured = rewrite::rewrite(&mut loaded.units, &tokens);
    let Ok(resolved) = resolve_units(&loaded.units, opts) else {
        let _ = writeln!(stdout, "Out of 0 basic blocks, 0 are reachable.");
        eprintln!("*** Error: Failed at resolving or translating the inlined Dafny code.");
        return Err(ExitValue::DafnyError);
    };
    let roles = Roles::new(&loaded.units, &resolved);
    let lowering = ReachabilityLowering {
        inline: roles.inline_ids.clone().into(),
        captured,
        loop_unroll: opts.loop_unroll,
    };
    let mut boogie = translate_for_reachability(
        &bayleaf_rewrite::rewrite_program_owned(resolved, opts),
        opts,
        lowering,
    );
    for proc in &mut boogie.procs {
        name_states(&mut proc.body, &sources, &tokens);
    }
    if let Some(limit) = opts.length_limit {
        boogie.decls.push(bayleaf_boogie::length_limit_axiom(limit));
    }

    if let Some(path) = &opts.bprint
        && let Err(e) = write_file_creating_parents(path, &format_boogie_program(&boogie))
    {
        eprintln!("*** Error: cannot write {}: {e}", path.display());
        return Err(ExitValue::PreprocessingError);
    }

    let probed = probe_entries(&boogie, &roles);
    let entries: Vec<(String, Vec<Block>)> = probed
        .into_iter()
        .map(|(slot, probed)| {
            boogie.procs[slot] = probed.proc;
            (boogie.procs[slot].name.clone(), probed.blocks)
        })
        .collect();
    let mut report = Report::default();
    for ((_, blocks), mut is_reachable) in entries.iter().zip(solve(&boogie, &entries, opts)) {
        apply_first_query(blocks, &mut is_reachable, opts.loop_unroll.is_some());
        report.add(blocks, &is_reachable, opts.loop_unroll.is_some(), stdout);
    }
    let states = report.printed.iter().map(String::as_str);
    coverage.add_states(states.map(|state| (state, report.reached.contains(state))));
    let total = report.printed.len();
    let _ = writeln!(
        stdout,
        "Out of {total} basic blocks, {} are reachable.",
        total - report.dead.len()
    );
    Ok(())
}

/// The same files, with the paths that Dafny prints: relative for a file below the current
/// directory, absolute for the others.
fn with_relative_paths(sources: &SourceMap) -> SourceMap {
    let base = std::env::current_dir().and_then(std::fs::canonicalize);
    let base = base.unwrap_or_default();
    let mut out = SourceMap::new();
    for file in sources.files() {
        let path = file.path.strip_prefix(&base).unwrap_or(&file.path);
        out.add_file(path, file.is_stdin, file.text.clone());
    }
    out
}

fn write_all(
    diags: &[Diagnostic],
    sources: &SourceMap,
    opts: &DafnyOptions,
    stdout: &mut impl io::Write,
) {
    for diag in diags {
        write_diagnostic(diag, sources, opts, stdout);
    }
}

/// Dafny prints the errors and then the warnings. Each group has a header without a file name.
fn write_findings(findings: &[Finding], sources: &SourceMap, stdout: &mut impl io::Write) {
    for (is_error, kind, header) in [
        (true, "Error", "errors. Fix them to proceed:"),
        (false, "Warning", "warnings:"),
    ] {
        let group: Vec<&Finding> = findings.iter().filter(|f| f.is_error == is_error).collect();
        if group.is_empty() {
            continue;
        }
        let count = group.len();
        let _ = writeln!(
            stdout,
            "(0,-1): {kind}: Test generation returned {count} {header}"
        );
        for finding in group {
            let at = finding.at.and_then(|span| {
                let file = sources.get(span.file)?;
                let pos = file.line_col(span.start);
                let path = file.display_path(false);
                Some(format!("{path}({},{})", pos.line, pos.col_zero_based))
            });
            let at = at.unwrap_or_else(|| "(0,-1)".to_owned());
            let message = finding.message.replace('\n', "\n ");
            let _ = writeln!(stdout, "{at}: {kind}: {message}");
        }
    }
}

/// The Boogie procedures of the members that have a test attribute.
struct Roles {
    /// In the order of the program.
    entries: Vec<String>,
    inline_ids: HashSet<DefId>,
    /// The recursion limits of the procedures to inline.
    limits: HashMap<String, usize>,
}

impl Roles {
    fn new(units: &[LoadedUnit], program: &ResolvedProgram) -> Self {
        let mut attrs: HashMap<Span, Marked<'_>> = HashMap::new();
        for unit in units {
            for decl in &unit.program.decls {
                let exports = match decl {
                    TopDecl::Module(m) => default_export(m),
                    _ => None,
                };
                collect_attrs(
                    std::slice::from_ref(decl),
                    "",
                    true,
                    exports.as_ref(),
                    &mut attrs,
                );
            }
        }
        let mut roles = Self {
            entries: Vec::new(),
            inline_ids: HashSet::new(),
            limits: HashMap::new(),
        };
        let order = member_order(units);
        let mut entries = Vec::new();
        for m in &program.methods {
            // Dafny cannot call a constructor from the code that it generates.
            let is_entry = m.kind != MethodKind::Constructor;
            let name = format!("Impl$${}", m.boogie_name);
            if roles.add(attrs.get(&m.span), m.id, &name, is_entry) {
                entries.push((order.get(&m.span), name));
            }
        }
        for f in &program.functions {
            let name = format!("Impl$${}_by_method", f.boogie_name);
            if roles.add(attrs.get(&f.span), f.id, &name, true) {
                entries.push((order.get(&f.span), name));
            }
        }
        entries.sort();
        roles.entries = entries.into_iter().map(|(_, name)| name).collect();
        roles
    }

    /// Returns if the member is an entry.
    fn add(
        &mut self,
        marked: Option<&Marked<'_>>,
        id: DefId,
        proc: &str,
        can_be_entry: bool,
    ) -> bool {
        let Some(&Marked { attrs, is_exported }) = marked else {
            return false;
        };
        if let Some(attr) = attrs.iter().find(|a| a.name == INLINE) {
            // Boogie removes a procedure after it is inlined, also if it is an entry.
            self.inline_ids.insert(id);
            self.limits
                .insert(proc.to_owned(), inline_limit(attr).unwrap_or(1));
            return false;
        }
        can_be_entry && is_exported && has_attr(attrs, ENTRY)
    }
}

struct Marked<'a> {
    attrs: &'a [Attribute],
    is_exported: bool,
}

/// The names that the default export of a module lists. `None` if it exports everything. Dafny
/// probes only entries that code outside of the module can call.
fn default_export(module: &ModuleDecl) -> Option<HashSet<String>> {
    let sets: Vec<&ExportDecl> = module
        .decls
        .iter()
        .filter_map(|d| match d {
            TopDecl::Export(e) => Some(e),
            _ => None,
        })
        .collect();
    let own_name = module.name.last().map(|n| n.name.as_str());
    let find_set = |name: &str| {
        let has_name = |e: &&&ExportDecl| e.name.as_ref().is_some_and(|n| n.name == name);
        sets.iter().find(has_name).copied()
    };
    let unnamed = sets.iter().find(|e| e.name.is_none()).copied();
    let default = unnamed.or_else(|| find_set(own_name?))?;
    let mut names = HashSet::new();
    let mut visited: HashSet<Span> = HashSet::new();
    let mut to_visit = vec![default];
    while let Some(export) = to_visit.pop() {
        if !visited.insert(export.span) {
            continue;
        }
        for item in export.provides.iter().chain(&export.reveals) {
            if item.all_members {
                return None;
            }
            let path: Vec<&str> = item.path.iter().map(|p| p.name.as_str()).collect();
            names.insert(path.join("."));
        }
        to_visit.extend(export.extends.iter().filter_map(|e| find_set(&e.name)));
    }
    Some(names)
}

fn collect_attrs<'a>(
    decls: &'a [TopDecl],
    prefix: &str,
    is_outermost: bool,
    exports: Option<&HashSet<String>>,
    out: &mut HashMap<Span, Marked<'a>>,
) {
    let path = |name: &str| format!("{prefix}{name}");
    for decl in decls {
        let is_exported = |name: &str| exports.is_none_or(|e| e.contains(&path(name)));
        let (name, members) = match decl {
            TopDecl::Method(m) => {
                let marked = Marked {
                    attrs: &m.attrs,
                    is_exported: is_exported(m.name.as_ref().map_or("", |n| &n.name)),
                };
                out.insert(m.span, marked);
                continue;
            }
            TopDecl::Function(f) => {
                let marked = Marked {
                    attrs: &f.attrs,
                    is_exported: is_exported(&f.name.name),
                };
                out.insert(f.span, marked);
                continue;
            }
            TopDecl::Module(d) => {
                // The first call gets the outermost module, whose name is not in its exports.
                let nested = if is_outermost {
                    String::new()
                } else {
                    let names: Vec<&str> = d.name.iter().map(|n| n.name.as_str()).collect();
                    format!("{}.", path(&names.join(".")))
                };
                collect_attrs(&d.decls, &nested, false, exports, out);
                continue;
            }
            TopDecl::Class(d) => (&d.name, &d.members),
            TopDecl::Trait(d) => (&d.name, &d.members),
            TopDecl::Datatype(d) => (&d.name, &d.members),
            TopDecl::Newtype(d) => (&d.name, &d.members),
            TopDecl::TypeDecl(d) => (&d.name, &d.members),
            _ => continue,
        };
        let prefix = format!("{}.", path(&name.name));
        collect_attrs(members, &prefix, false, exports, out);
    }
}

/// Print each captured state as Dafny does: file, line, zero-based column and note, without
/// white space.
fn name_states(cmds: &mut [BoogieCmd], sources: &SourceMap, tokens: &Tokens) {
    for cmd in cmds {
        match cmd {
            BoogieCmd::Capture(state) => {
                let token = if state.at_end {
                    tokens.last(state.span)
                } else {
                    tokens.first(state.span)
                };
                if let Some(file) = sources.get(token.file) {
                    let pos = file.line_col(token.start);
                    let path = file.display_path(false);
                    let name = format!(
                        "{path}({},{}){}",
                        pos.line, pos.col_zero_based, state.suffix
                    );
                    state.name = name.split_whitespace().collect();
                }
            }
            BoogieCmd::If {
                then_cmds,
                else_cmds,
                ..
            } => {
                name_states(then_cmds, sources, tokens);
                name_states(else_cmds, sources, tokens);
            }
            BoogieCmd::Block(body) | BoogieCmd::LoopScope { body, .. } => {
                name_states(body, sources, tokens);
            }
            BoogieCmd::Label(_, inner) => {
                name_states(std::slice::from_mut(&mut **inner), sources, tokens);
            }
            _ => {}
        }
    }
}

/// The entries with their probes, each with its index in the program.
fn probe_entries(boogie: &BoogieProgram, roles: &Roles) -> Vec<(usize, ProbedProc)> {
    let limit = |name: &str| roles.limits.get(name).copied();
    let bodies: InlineBodies<'_> = boogie
        .procs
        .iter()
        .filter_map(|p| Some((p.name.as_str(), (p, limit(&p.name)?))))
        .collect();
    let slot = |name: &String| boogie.procs.iter().position(|p| p.name == *name);
    let slots = roles.entries.iter().filter_map(slot);
    slots
        .map(|i| (i, add_probes(&boogie.procs[i], &bodies)))
        .collect()
}

/// Whether each block of each entry is reachable, in the order of `entries`.
fn solve(
    boogie: &BoogieProgram,
    entries: &[(String, Vec<Block>)],
    opts: &DafnyOptions,
) -> Vec<Vec<bool>> {
    let names: Vec<&str> = entries.iter().map(|(name, _)| name.as_str()).collect();
    let failing = if can_use_ast_path(opts) {
        let vcs = without_own_limits(generate_vcs_for_procs(
            boogie,
            &names,
            opts,
            Division::Parts,
        ));
        parallel_map_with(
            opts,
            vcs.len(),
            || (),
            |(), i| {
                let questions = questions(&entries[i].1, opts.loop_unroll.is_some());
                failing_probes(&vcs[i], &questions)
            },
        )
    } else {
        vec![None; names.len()]
    };
    let solved = names.iter().zip(failing).zip(entries);
    solved
        .map(|((name, failing), (_, blocks))| {
            let failing = failing.unwrap_or_else(|| {
                let vcs =
                    generate_vcs_for_procs(boogie, &[name], opts, Division::AssertionsOfParts);
                failing_probes_one_by_one(&without_own_limits(vcs).concat(), opts)
            });
            reachable_blocks(blocks, &failing)
        })
        .collect()
}

/// One declaration can have its own time limit for its proof, but not for a probe.
fn without_own_limits(mut vcs: Vec<Vec<VerificationCondition>>) -> Vec<Vec<VerificationCondition>> {
    for vc in vcs.iter_mut().flatten() {
        vc.time_limit = None;
    }
    vcs
}

/// The probes to ask about, as groups of ids. As in Dafny, the last block comes first, because an
/// execution that comes to it passes many others. If the program has copies of loop bodies, one
/// reachable copy of a block is enough.
fn questions(blocks: &[Block], has_loop_copies: bool) -> Vec<Vec<usize>> {
    let mut groups: Vec<Vec<usize>> = Vec::new();
    let mut group_of: HashMap<&str, usize> = HashMap::new();
    for block in blocks.iter().rev() {
        let (Some(probe), Some(first)) = (block.probe, block.states.first()) else {
            continue;
        };
        match group_of.get(first.as_str()) {
            Some(&group) if has_loop_copies => groups[group].push(probe),
            _ => {
                group_of.insert(first, groups.len());
                groups.push(vec![probe]);
            }
        }
    }
    groups
}

/// The ids of checks that can fail. `None` if the solver in this process cannot tell.
fn failing_probes(
    vcs: &[VerificationCondition],
    questions: &[Vec<usize>],
) -> Option<HashSet<usize>> {
    let mut failing = HashSet::new();
    for vc in vcs {
        let index_of: HashMap<usize, usize> = vc
            .assertions
            .iter()
            .enumerate()
            .map(|(i, a)| (a.id, i))
            .collect();
        let is_call_check = |a: &AssertMeta| a.id >= CALL_CHECK_IDS;
        let checks = vc.assertions.iter().enumerate();
        let call_checks = checks.filter_map(|(i, a)| is_call_check(a).then_some(i));
        let probes = questions.iter().map(|q| {
            let here = q.iter().filter_map(|id| index_of.get(id).copied());
            here.collect()
        });
        let asked: Vec<Vec<usize>> = std::iter::once(call_checks.collect())
            .chain(probes)
            .collect();
        let fails = failing_checks(vc, &asked, is_call_check)?;
        let ids = vc.assertions.iter().zip(fails);
        failing.extend(ids.filter_map(|(a, fails)| fails.then_some(a.id)));
    }
    Some(failing)
}

/// The same, with a condition for each check. The options for the solver apply to each condition.
/// Dafny takes a query without a result in time as proved, and an unknown result as a failure.
fn failing_probes_one_by_one(vcs: &[VerificationCondition], opts: &DafnyOptions) -> HashSet<usize> {
    let results = solve_vcs_detailed(vcs, opts).results;
    let failing = results
        .iter()
        .filter(|r| matches!(r.status, Z3Status::Sat | Z3Status::Unknown));
    failing
        .filter_map(|r| Some(vcs.get(r.vc_index)?.assertions.first()?.id))
        .collect()
}

fn reachable_blocks(blocks: &[Block], failing: &HashSet<usize>) -> Vec<bool> {
    // If the precondition of a call can fail, that failure is the counterexample of each probe.
    if failing.iter().any(|&id| id >= CALL_CHECK_IDS) {
        return vec![true; blocks.len()];
    }
    let mut reachable = vec![false; blocks.len()];
    for (i, block) in blocks.iter().enumerate() {
        // If the end of a block is reachable, so are the blocks before it.
        let mut at = block.probe.filter(|p| failing.contains(p)).map(|_| i);
        while let Some(block) = at.filter(|&b| !reachable[b]) {
            reachable[block] = true;
            at = blocks[block].dominator;
        }
    }
    reachable
}

/// Changes the results as Dafny does. It uses one Boogie program for all queries of a member, and
/// Boogie changes this program in the first one, which is for the last block.
fn apply_first_query(blocks: &[Block], is_reachable: &mut [bool], has_loop_copies: bool) {
    let Some(first) = blocks.iter().rposition(|b| !b.states.is_empty()) else {
        return;
    };
    let states = &blocks[first].states;
    let has_twin = |i: usize| blocks[i].states.first() == states.first() && is_reachable[i];
    let fails = (0..blocks.len()).any(has_twin);
    // Boogie copies the program to unroll loops. Later changes have no effect on the copy.
    if has_loop_copies {
        is_reachable.fill(fails);
        return;
    }
    // The first probe stays in the program, and fails in all later queries.
    if fails && blocks[first].keeps_probe {
        is_reachable.fill(true);
        return;
    }
    for (i, block) in blocks.iter().enumerate() {
        if block.is_loop_end && i != first {
            is_reachable[i] = false;
        }
    }
}

#[derive(Default)]
struct Report {
    printed: HashSet<String>,
    dead: HashSet<String>,
    reached: HashSet<String>,
}

impl Report {
    /// With `has_loop_copies`, `blocks` can have a block of the program more than once.
    fn add(
        &mut self,
        blocks: &[Block],
        is_reachable: &[bool],
        has_loop_copies: bool,
        stdout: &mut impl io::Write,
    ) {
        let above =
            |block: usize| std::iter::successors(blocks[block].dominator, |&d| blocks[d].dominator);
        // Dafny probes all blocks with the same first state together. The one that it comes to
        // first, which is the last in its program, gives the states for all of them.
        let mut probed: HashMap<&str, usize> = HashMap::new();
        let mut by_first_state: HashMap<&str, Vec<usize>> = HashMap::new();
        for (i, block) in blocks.iter().enumerate() {
            if let Some(first) = block.states.first() {
                by_first_state.entry(first).or_default().push(i);
            }
        }
        for twins in by_first_state.values_mut() {
            twins.sort_by_key(|&i| std::cmp::Reverse((blocks[i].order, i)));
        }
        for block in blocks.iter().rev() {
            let Some(first) = block.states.first() else {
                continue;
            };
            let twins = &by_first_state[first.as_str()];
            let is_first = !probed.contains_key(first.as_str());
            let shown = *probed.entry(first).or_insert(twins[0]);
            let shown = &blocks[shown].states;
            if shown.iter().all(|s| self.reached.contains(s)) {
                continue;
            }
            let Some(witness) = twins.iter().copied().find(|&i| is_reachable[i]) else {
                if is_first || !has_loop_copies {
                    for state in shown {
                        self.printed.insert(state.clone());
                        self.dead.insert(state.clone());
                        let _ = writeln!(stdout, "Code at {state} is potentially unreachable.");
                    }
                }
                continue;
            };
            let trace: Vec<usize> = std::iter::once(witness).chain(above(witness)).collect();
            let before = trace
                .iter()
                .rev()
                .flat_map(|&b| blocks[b].states.iter().rev());
            for state in shown.iter().chain(before) {
                self.reached.insert(state.clone());
                if self.printed.insert(state.clone()) {
                    let _ = writeln!(stdout, "Code at {state} is reachable.");
                }
            }
        }
    }
}
