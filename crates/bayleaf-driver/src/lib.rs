mod audit;
mod audit_nodes;
mod codegen;
mod complexity;
mod coverage;
mod dead_code;
mod dep_hash;
mod experimental;
mod format;
mod inc_cache;
mod inputs;
mod pipeline;
mod progress;
mod proof_dependencies;
mod prover_options;
mod report_order;
mod smt;
mod task_names;

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs;
use std::io::{self, Write as _};
use std::path::PathBuf;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;

use bayleaf_boogie::{
    AssertMeta, BoogieCmd, BoogieProc, BoogieProgram, format_boogie_program, translate_to_boogie,
};
use bayleaf_core::config::CliError;
use bayleaf_core::{
    Command, DafnyOptions, Diagnostic, ExitValue, LogAssertionDetail, LogCounterexample,
    LogMemberOutcome, LogMemberResult, LogSpan, Progress, SourceMap, Span,
    format_resolve_success_summary, format_verify_summary, format_verify_summary_full, hash_hex,
    parse_cli_args,
};
use bayleaf_smt::{
    PreparedSolveStats, ProverOutcome, VcSolveResult, Z3Status, active_z3_version,
    can_use_ast_path, clean_stale_cache_entries, solve_prepared_vcs_partial, solve_vcs_detailed,
};
pub use bayleaf_syntax::{DEEP_NESTING_STACK_BYTES, allow_deep_nesting};
use bayleaf_vc::{
    VerificationCondition, generate_isolated_vcs_for_proc, prepare_vcs_batched,
    prepare_vcs_for_ast_subset, proc_has_split_or_focus, proc_matches_filters,
};

use dep_hash::MemberDepHashes;
use inc_cache::{
    MemberCache, ProgramCache, ProgramCacheEntry, can_use_member_cache, can_use_program_cache,
};

use inputs::write_option_message;
use pipeline::{
    load_and_parse, resolve_loaded, write_diagnostic, write_file_creating_parents,
    write_log_formats,
};
use progress::{ProgressPlan, ProgressWriter};

pub const DAFNY_COMPAT_VERSION: &str = "4.11.1+60a6cc8";
const WARNINGS_FAILED_MSG: &[u8] =
    b"Compilation failed because warnings were found and --allow-warnings is false\n";

static EXIT_WHEN_VERIFY_DONE: AtomicBool = AtomicBool::new(false);

/// Let `verify` end the process as soon as it prints its summary.
///
/// This skips freeing the AST, the Boogie program, and the VCs, which the OS
/// reclaims anyway. Only the CLI binary turns this on; library callers and
/// tests keep normal teardown.
pub fn exit_when_verify_done() {
    EXIT_WHEN_VERIFY_DONE.store(true, Ordering::Relaxed);
}

const HELP_TEXT: &str = "\
Description:
  bayleaf — pure-Rust drop-in compatible Dafny toolchain (upstream Dafny nightly parity target)

Usage:
  dafny [command] [options] [[--] <additional arguments>...]

Options:
  --version        Show version information
  -?, -h, --help   Show help and usage information

Commands:
  resolve <file>             Only check for parse and type resolution errors.
  verify <file>              Verify the program.
  build <file>               Produce an executable binary or a library.
  run <file>                 Run the program.
  translate                  Translate Dafny sources to a target language.
  format <file>              Format the dafny file in-place.
  audit <file>               Report soundness issues.
  measure-complexity <file>  Measure verification proof complexity across seeds.
  server                     Start the Dafny language server.
  test <file>                Execute {:test} methods.
  doc <file>                 Generate documentation.
  generate-tests <file>      Generate unit tests from counterexamples.
  find-dead-code <file>      Find code that no execution of a {:testEntry} can reach.
  merge-coverage-reports     Merge multiple coverage report files.
  smt [file.smt2 | -]        Solve raw SMT-LIB2 queries using bundled Z3.
";

/// Run the CLI pipeline with explicit args (excluding argv[0]).
pub fn run<I, S>(args: I) -> ExitValue
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
{
    let mut stdout = io::stdout().lock();
    let opts = match parse_cli_args(args) {
        Ok(o) => o,
        Err(e) => {
            return report_cli_error(&e, &mut stdout);
        }
    };

    run_with_options(&opts, None, &mut stdout)
}

/// Prints the error as Dafny does, and returns the exit value.
pub fn report_cli_error(err: &CliError, stdout: &mut impl io::Write) -> ExitValue {
    if err.is_usage {
        let _ = stdout.write_all(HELP_TEXT.as_bytes());
        eprintln!("{}", err.message);
    } else {
        let _ = stdout.write_all(err.message.as_bytes());
    }
    err.exit
}

/// Prepared state returned on a Tier 1 program-cache miss so the worker thread skips repeating
/// input preparation, Z3 version discovery, key derivation, and manifest hashing.
pub struct ProgramCacheMiss {
    opts: DafnyOptions,
    cache_ctx: Option<(ProgramCache, String)>,
}

/// Result of checking the Tier 1 whole-program cache before spawning the deep-stack thread.
pub enum ProgramCacheCheck {
    /// Cache hit; output and logs have already been written to `stdout`.
    Hit(ExitValue),
    /// Cache miss (or caching unavailable); pass into [`run_after_program_cache_miss`].
    Miss(Box<ProgramCacheMiss>),
}

fn replay_program_cache_entry(
    entry: &ProgramCacheEntry,
    opts: &DafnyOptions,
    stdout: &mut impl io::Write,
    total_us: u128,
) -> ExitValue {
    let _ = stdout.write_all(&entry.diag_stdout);
    // The logs come between the summary and the message about warnings.
    let summary = &entry.summary_stdout;
    let (summary, has_message) = summary
        .strip_suffix(WARNINGS_FAILED_MSG)
        .map_or((summary.as_slice(), false), |s| (s, true));
    let _ = stdout.write_all(summary);
    if let Err(exit) = write_log_formats(opts, &entry.log_members, stdout) {
        return exit;
    }
    if has_message {
        let _ = stdout.write_all(WARNINGS_FAILED_MSG);
    }
    if profile_enabled() {
        eprintln!(
            "{{\"profile\":\"bayleaf\",\"cache_tier\":\"program\",\"total_us\":{total_us},\"inc_hits\":0,\"inc_misses\":0,\"vc_cache_hits\":0,\"vc_cache_misses\":0}}"
        );
    }
    exit_if_requested(entry.exit, opts, stdout)
}

/// Check the Tier 1 whole-program cache before spawning a deep-stack worker thread, returning
/// the prepared options and cache key on a miss so they are not recomputed.
pub fn check_program_cache(opts: &DafnyOptions, stdout: &mut impl io::Write) -> ProgramCacheCheck {
    let mut sink = io::sink();
    let Ok(prepared_opts) = inputs::prepare_inputs(opts, false, &mut sink) else {
        return ProgramCacheCheck::Miss(Box::new(ProgramCacheMiss {
            opts: opts.clone(),
            cache_ctx: None,
        }));
    };
    let use_prog_cache =
        opts.command == Command::Verify && can_use_program_cache(&prepared_opts, None);
    let cache_ctx = use_prog_cache.then(|| {
        let z3_ver = active_z3_version(&prepared_opts);
        let cache = ProgramCache::new();
        let key = ProgramCache::program_key(&prepared_opts, &z3_ver);
        (cache, key)
    });
    if let Some((ref cache, ref key)) = cache_ctx
        && let Some(entry) = cache.lookup(key)
    {
        return ProgramCacheCheck::Hit(replay_program_cache_entry(
            &entry,
            &prepared_opts,
            stdout,
            0,
        ));
    }
    ProgramCacheCheck::Miss(Box::new(ProgramCacheMiss {
        opts: prepared_opts,
        cache_ctx,
    }))
}

/// Run the pipeline after [`check_program_cache`] returned [`ProgramCacheCheck::Miss`], reusing
/// the already-prepared options and skipping a duplicate manifest hash / lookup.
pub fn run_after_program_cache_miss(
    miss: Box<ProgramCacheMiss>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    match miss.opts.command {
        Command::Version => {
            let _ = writeln!(stdout, "{DAFNY_COMPAT_VERSION}");
            ExitValue::Success
        }
        Command::Help => {
            let _ = stdout.write_all(HELP_TEXT.as_bytes());
            ExitValue::Success
        }
        Command::Resolve | Command::Verify => {
            let prechecked = match miss.cache_ctx {
                Some((cache, key)) => PrecheckedCache::Ready(cache, key),
                None => PrecheckedCache::Disabled,
            };
            run_resolve_or_verify(&miss.opts, None, stdout, prechecked)
        }
        _ => run_with_options(&miss.opts, None, stdout),
    }
}

/// Check the Tier 1 whole-program cache before spawning a deep-stack worker thread.
///
/// Returns `Some(exit)` on a cache hit after writing cached output and logs to `stdout`.
pub fn try_program_cache_hit(
    opts: &DafnyOptions,
    stdout: &mut impl io::Write,
) -> Option<ExitValue> {
    if opts.command != Command::Verify {
        return None;
    }
    match check_program_cache(opts, stdout) {
        ProgramCacheCheck::Hit(exit) => Some(exit),
        ProgramCacheCheck::Miss(_) => None,
    }
}

/// Run the pipeline using pre-parsed options and optional in-memory stdin buffer (useful for tests).
pub fn run_with_options(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let opts = &match inputs::prepare_inputs(opts, stdin_override.is_some(), stdout) {
        Ok(opts) => opts,
        Err(exit) => return exit,
    };
    match opts.command {
        Command::Version => {
            let _ = writeln!(stdout, "{DAFNY_COMPAT_VERSION}");
            ExitValue::Success
        }
        Command::Help => {
            let _ = stdout.write_all(HELP_TEXT.as_bytes());
            ExitValue::Success
        }
        Command::Resolve | Command::Verify => {
            run_resolve_or_verify(opts, stdin_override, stdout, PrecheckedCache::NotChecked)
        }
        Command::Translate | Command::Build | Command::Run | Command::Test => {
            codegen::run_codegen(opts, stdin_override, stdout)
        }
        Command::Format => format::run_format(opts, stdin_override, stdout),
        Command::Audit => audit::run_audit(opts, stdin_override, stdout),
        Command::MeasureComplexity => {
            complexity::run_measure_complexity(opts, stdin_override, stdout)
        }
        Command::Server => {
            let _ = stdout
                .write_all(b"CLI: Error: 'server' must be invoked via the bayleaf CLI binary.\n");
            ExitValue::PreprocessingError
        }
        Command::Doc => experimental::run_doc(opts, stdin_override, stdout),
        Command::GenerateTests => experimental::run_generate_tests(opts, stdin_override, stdout),
        Command::FindDeadCode => dead_code::run_find_dead_code(opts, stdin_override, stdout),
        Command::MergeCoverageReports => experimental::run_merge_coverage_reports(opts, stdout),
        Command::Smt => smt::run_smt(opts, stdin_override, stdout),
    }
}

fn profile_enabled() -> bool {
    static PROFILE_ENABLED: OnceLock<bool> = OnceLock::new();
    *PROFILE_ENABLED.get_or_init(|| {
        std::env::var("BAYLEAF_PROFILE").is_ok_and(|v| v == "1" || v.eq_ignore_ascii_case("true"))
    })
}

fn exit_if_requested(
    exit: ExitValue,
    opts: &DafnyOptions,
    stdout: &mut impl io::Write,
) -> ExitValue {
    if EXIT_WHEN_VERIFY_DONE.load(Ordering::Relaxed) {
        let _ = stdout.flush();
        // The user already has all output, so the daily cleanup does not delay it.
        clean_stale_cache_entries(opts);
        std::process::exit(exit as i32);
    }
    exit
}

enum PrecheckedCache {
    NotChecked,
    Disabled,
    Ready(ProgramCache, String),
}

#[allow(clippy::too_many_lines)]
fn run_resolve_or_verify(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
    prechecked_cache: PrecheckedCache,
) -> ExitValue {
    let prof = profile_enabled();
    let t_total = Instant::now();
    let (use_prog_cache, prog_cache_ctx) = match prechecked_cache {
        PrecheckedCache::Disabled => (false, None),
        PrecheckedCache::Ready(cache, key) => (true, Some((cache, key))),
        PrecheckedCache::NotChecked => {
            let use_prog_cache = can_use_program_cache(opts, stdin_override.as_deref());
            let ctx = use_prog_cache.then(|| {
                let z3_ver = active_z3_version(opts);
                let cache = ProgramCache::new();
                let key = ProgramCache::program_key(opts, &z3_ver);
                (cache, key)
            });
            if let Some((ref cache, ref key)) = ctx
                && let Some(entry) = cache.lookup(key)
            {
                return replay_program_cache_entry(
                    &entry,
                    opts,
                    stdout,
                    t_total.elapsed().as_micros(),
                );
            }
            (use_prog_cache, ctx)
        }
    };

    let elapsed_us = |since: Instant| {
        if prof { since.elapsed().as_micros() } else { 0 }
    };
    // A program-cache entry replays these diagnostics, so capture them when caching.
    let mut resolve_diag_buf: Vec<u8> = Vec::new();
    let front_end = {
        let mut sink: &mut dyn io::Write = if use_prog_cache {
            &mut resolve_diag_buf
        } else {
            &mut *stdout
        };
        load_and_parse(opts, stdin_override, &mut sink, "<input>").and_then(|program| {
            let load_parse_us = elapsed_us(t_total);
            let t_resolve = Instant::now();
            let resolved = resolve_loaded(&program, opts, &mut sink);
            if resolved.is_ok() {
                for warning in &opts.cli_warnings {
                    let _ = writeln!(sink, "{warning}");
                }
            }
            let resolved = match &opts.log_format_error {
                Some(message) => {
                    write_option_message(message, true, opts, &mut sink);
                    resolved.map_err(|_| ExitValue::VerificationError)?
                }
                None => resolved?,
            };
            Ok((program, resolved, load_parse_us, elapsed_us(t_resolve)))
        })
    };
    let _ = stdout.write_all(&resolve_diag_buf);
    let (program, resolved, load_parse_us, resolve_us) = match front_end {
        Ok(f) => f,
        Err(exit) => return exit,
    };

    let has_warnings =
        opts.has_project_warning || !opts.cli_warnings.is_empty() || !resolved.warnings.is_empty();

    if opts.command == Command::Resolve {
        if has_warnings && !opts.allow_warnings {
            let _ = stdout.write_all(WARNINGS_FAILED_MSG);
            return ExitValue::DafnyError;
        }
        let _ = stdout.write_all(format_resolve_success_summary().as_bytes());
        return ExitValue::Success;
    }

    if opts.no_verify {
        let _ = stdout.write_all(format_verify_summary(0, 0).as_bytes());
        if has_warnings && !opts.allow_warnings {
            let _ = stdout.write_all(WARNINGS_FAILED_MSG);
            return ExitValue::DafnyError;
        }
        return ExitValue::Success;
    }

    let t_rewrite = Instant::now();
    let rewritten = bayleaf_rewrite::rewrite_program_owned(resolved, opts);
    let rewrite_us = elapsed_us(t_rewrite);

    let progress = (opts.progress != Progress::None).then(|| {
        ProgressPlan::new(
            &rewritten.program,
            &program.loaded.units,
            &program.sources,
            opts,
        )
    });
    let mut verify_diag_buf: Vec<u8> = Vec::new();
    let mut has_dep_warnings = false;
    let (exit, summary, log_members) = verify_collecting_logs_with_deps(
        &rewritten,
        &program.sources,
        opts,
        &mut verify_diag_buf,
        prof.then_some((t_total, load_parse_us, resolve_us, rewrite_us)),
        progress.as_ref(),
        Some(&program.loaded.units),
        &mut has_dep_warnings,
    );
    let exit = if opts.log_format_error.is_some() {
        ExitValue::VerificationError
    } else {
        exit
    };
    let _ = stdout.write_all(&verify_diag_buf);
    let mut summary_stdout = summary.into_bytes();
    let _ = stdout.write_all(&summary_stdout);
    if let Err(log_exit) = write_log_formats(opts, &log_members, stdout) {
        return log_exit;
    }
    let final_exit =
        if exit == ExitValue::Success && (has_warnings || has_dep_warnings) && !opts.allow_warnings
        {
            let _ = stdout.write_all(WARNINGS_FAILED_MSG);
            summary_stdout.extend_from_slice(WARNINGS_FAILED_MSG);
            ExitValue::DafnyError
        } else {
            exit
        };
    if let Some((ref cache, ref key)) = prog_cache_ctx
        && log_members.iter().all(|m| {
            matches!(
                m.outcome,
                LogMemberOutcome::Correct | LogMemberOutcome::Errors
            )
        })
        && let Some(manifest) = build_program_manifest(&program.sources, opts)
    {
        let mut diag_stdout = resolve_diag_buf;
        diag_stdout.extend_from_slice(&verify_diag_buf);
        cache.store(
            key,
            &ProgramCacheEntry {
                manifest,
                primary_basename: program.primary_basename.clone(),
                exit: final_exit,
                diag_stdout,
                summary_stdout,
                log_members,
            },
        );
    }
    exit_if_requested(final_exit, opts, stdout)
}

fn build_program_manifest(
    sources: &SourceMap,
    opts: &DafnyOptions,
) -> Option<Vec<(PathBuf, String)>> {
    let mut paths: BTreeSet<PathBuf> = BTreeSet::new();
    for f in sources.files() {
        if f.is_stdin {
            return None;
        }
        // Bundled standard library `.doo` archives are in-memory virtual files versioned by
        // `CARGO_PKG_VERSION` + `opts.standard_libraries` in `ProgramCache::program_key`.
        if opts.standard_libraries
            && matches!(
                f.path.to_str(),
                Some("DafnyStandardLibraries.doo" | "DafnyStandardLibraries-notarget.doo")
            )
            && !f.path.exists()
        {
            continue;
        }
        paths.insert(f.path.clone());
    }
    paths.extend(
        opts.inputs
            .iter()
            .chain(&opts.libraries)
            .chain(&opts.prelude)
            .cloned(),
    );
    if paths.is_empty() {
        return None;
    }
    paths
        .into_iter()
        .map(|p| {
            let sha = hash_hex(&fs::read(&p).ok()?);
            Some((p, sha))
        })
        .collect()
}

pub(crate) fn verify_rewritten_program(
    rewritten: &bayleaf_rewrite::RewrittenProgram,
    sources: &SourceMap,
    opts: &DafnyOptions,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let (exit, summary, log_members) =
        verify_collecting_logs(rewritten, sources, opts, stdout, None, None);
    let _ = stdout.write_all(summary.as_bytes());
    if let Err(log_exit) = write_log_formats(opts, &log_members, stdout) {
        return log_exit;
    }
    exit
}

/// Verify, writing diagnostics to `diag_out`; returns the exit value, summary text, and log rows.
fn verify_collecting_logs(
    rewritten: &bayleaf_rewrite::RewrittenProgram,
    sources: &SourceMap,
    opts: &DafnyOptions,
    diag_out: &mut impl io::Write,
    prof_hdr: Option<(Instant, u128, u128, u128)>,
    progress: Option<&ProgressPlan>,
) -> (ExitValue, String, Vec<LogMemberResult>) {
    let mut ignored = false;
    verify_collecting_logs_with_deps(
        rewritten,
        sources,
        opts,
        diag_out,
        prof_hdr,
        progress,
        None,
        &mut ignored,
    )
}

#[allow(clippy::too_many_lines, clippy::too_many_arguments)]
fn verify_collecting_logs_with_deps(
    rewritten: &bayleaf_rewrite::RewrittenProgram,
    sources: &SourceMap,
    opts: &DafnyOptions,
    diag_out: &mut impl io::Write,
    prof_hdr: Option<(Instant, u128, u128, u128)>,
    progress: Option<&ProgressPlan>,
    units: Option<&[bayleaf_syntax::LoadedUnit]>,
    has_dep_warnings: &mut bool,
) -> (ExitValue, String, Vec<LogMemberResult>) {
    let t_boogie = Instant::now();
    let boogie = translate_to_boogie(rewritten, opts);
    let boogie_us = prof_hdr.map_or(0, |_| t_boogie.elapsed().as_micros());
    verify_boogie_collecting_logs_with_deps(
        rewritten,
        &boogie,
        boogie_us,
        sources,
        opts,
        diag_out,
        prof_hdr,
        progress,
        units,
        has_dep_warnings,
    )
}

#[allow(clippy::too_many_lines, clippy::too_many_arguments)]
pub(crate) fn verify_boogie_collecting_logs(
    rewritten: &bayleaf_rewrite::RewrittenProgram,
    boogie: &bayleaf_boogie::BoogieProgram,
    boogie_us: u128,
    sources: &SourceMap,
    opts: &DafnyOptions,
    diag_out: &mut impl io::Write,
    prof_hdr: Option<(Instant, u128, u128, u128)>,
    progress: Option<&ProgressPlan>,
) -> (ExitValue, String, Vec<LogMemberResult>) {
    let mut ignored = false;
    verify_boogie_collecting_logs_with_deps(
        rewritten,
        boogie,
        boogie_us,
        sources,
        opts,
        diag_out,
        prof_hdr,
        progress,
        None,
        &mut ignored,
    )
}

#[allow(clippy::too_many_lines, clippy::too_many_arguments)]
fn verify_boogie_collecting_logs_with_deps(
    rewritten: &bayleaf_rewrite::RewrittenProgram,
    boogie: &bayleaf_boogie::BoogieProgram,
    boogie_us: u128,
    sources: &SourceMap,
    opts: &DafnyOptions,
    diag_out: &mut impl io::Write,
    prof_hdr: Option<(Instant, u128, u128, u128)>,
    progress: Option<&ProgressPlan>,
    units: Option<&[bayleaf_syntax::LoadedUnit]>,
    has_dep_warnings: &mut bool,
) -> (ExitValue, String, Vec<LogMemberResult>) {
    if let Some(bprint_path) = &opts.bprint
        && let Err(err) = write_file_creating_parents(bprint_path, &format_boogie_program(boogie))
    {
        let _ = writeln!(
            diag_out,
            "Error writing bprint file '{}': {err}",
            bprint_path.display()
        );
        return (ExitValue::PreprocessingError, String::new(), Vec::new());
    }

    let member_cache = can_use_member_cache(opts)
        .then(|| MemberCache::new(&active_z3_version(opts), opts))
        .filter(MemberCache::is_enabled);
    let mut tier2_hits: HashMap<String, u64> = HashMap::new();
    let mut tier2_misses: HashMap<String, String> = HashMap::new();
    if let Some(ref mcache) = member_cache {
        let candidates: Vec<_> = boogie
            .procs
            .iter()
            .filter(|proc_decl| {
                proc_matches_filters(proc_decl, opts, sources)
                    && !proc_decl.isolate_assertions
                    && !proc_has_split_or_focus(&proc_decl.body)
            })
            .collect();
        let needed_names: HashSet<String> = candidates
            .iter()
            .map(|p| MemberDepHashes::strip_proc_prefix(&p.name).to_owned())
            .collect();
        let dep_hashes = MemberDepHashes::compute_for(&rewritten.program, opts, &needed_names);
        for proc_decl in candidates {
            if let Some(dep_hash) = dep_hashes.lookup_proc(&proc_decl.name) {
                let mkey = mcache.key_for(
                    &proc_decl.name,
                    proc_decl.kind,
                    dep_hash,
                    proc_decl.arithmetic_solver,
                );
                if let Some(rlimit) = mcache.lookup_correct(&mkey) {
                    tier2_hits.insert(proc_decl.name.clone(), rlimit);
                } else {
                    tier2_misses.insert(proc_decl.name.clone(), mkey);
                }
            }
        }
    }
    let skip_proc_names: HashSet<String> = tier2_hits.keys().cloned().collect();
    let inc_hits = tier2_hits.len();
    let inc_misses = tier2_misses.len();

    let t_vc = Instant::now();
    let use_ast_prep = can_use_ast_path(opts);
    let mut prepared = if use_ast_prep {
        prepare_vcs_for_ast_subset(boogie, opts, sources, &skip_proc_names)
    } else if skip_proc_names.is_empty() {
        prepare_vcs_batched(boogie, opts, sources)
    } else {
        bayleaf_vc::prepare_vcs_batched_subset(boogie, opts, sources, &skip_proc_names)
    };
    let vc_prepare_us = prof_hdr.map_or(0, |_| t_vc.elapsed().as_micros());
    if let Some(error) = &opts.solver_option_error
        && let Some(first) = prepared.vcs.first()
    {
        write_diagnostic(
            &Diagnostic::error(first.span, error),
            sources,
            opts,
            diag_out,
        );
        return (
            ExitValue::VerificationError,
            format_verify_summary(0, 0),
            Vec::new(),
        );
    }
    let num_vcs = prepared.vcs.len();
    let num_batches = prepared.batches.len();
    let shared_bytes = prepared.shared_preamble.len();
    let shared_decls_count = prepared.shared_indices().len();
    let (mut report, stats) =
        solve_prepared_vcs_partial(&mut prepared, opts, |decls, plan, pruned| {
            // Only the solver has a resource count.
            if opts.command == Command::MeasureComplexity {
                return ProverOutcome::None;
            }
            if plan.assertions.len() > 1 {
                let mask = bayleaf_prover::prove_assertions(decls, plan, pruned);
                if mask.len() == plan.assertions.len() && mask.iter().all(|&ok| ok) {
                    return ProverOutcome::AllProved;
                }
                if mask.iter().any(|&ok| ok) {
                    return ProverOutcome::Partial(mask);
                }
                return ProverOutcome::None;
            }
            if bayleaf_prover::try_prove_unsat(decls, plan, pruned).is_some() {
                ProverOutcome::AllProved
            } else {
                ProverOutcome::None
            }
        });
    let vcs = prepared.vcs.as_slice();
    if !report.parameter_errors.is_empty()
        && let Some(first) = vcs.first()
    {
        prover_options::report(&report.parameter_errors, vcs, boogie, diag_out);
        let message =
            "Prover died with no further output, perhaps it ran out of memory or was killed.";
        write_diagnostic(
            &Diagnostic::error(first.span, message),
            sources,
            opts,
            diag_out,
        );
        return (
            ExitValue::VerificationError,
            format_verify_summary(0, 0),
            Vec::new(),
        );
    }
    retry_timed_out_large_vcs_isolated(boogie, vcs, &mut report.results, opts);

    // Persist newly solved deterministic Correct procs into Tier 2.
    if let Some(ref mcache) = member_cache
        && !tier2_misses.is_empty()
    {
        let mut proc_vc_state: HashMap<&str, (bool, u64)> = HashMap::new();
        for (vc, res) in vcs.iter().zip(report.results.iter()) {
            let (all_unsat, total_rlim) = proc_vc_state
                .entry(base_proc_name(&vc.name))
                .or_insert((true, 0));
            *all_unsat &= res.status == Z3Status::Unsat && res.error_detail.is_none();
            *total_rlim = total_rlim.saturating_add(res.resource_count);
        }
        for (pname, (all_unsat, total_rlim)) in proc_vc_state {
            if all_unsat && let Some(mkey) = tier2_misses.get(pname) {
                mcache.store_correct(mkey, total_rlim);
            }
        }
    }

    if let Some((t_total, load_parse_us, resolve_us, rewrite_us)) = prof_hdr {
        let total_us = t_total.elapsed().as_micros();
        let cache_tier = if inc_hits > 0 && num_vcs == 0 {
            "member"
        } else if num_vcs > 0 && stats.cache_hits == num_vcs {
            "vc"
        } else {
            "solve"
        };
        let PreparedSolveStats {
            batch_unsat,
            ast_batch_ok,
            ast_batch_fallback,
            ast_vc_ok,
            ast_vc_fallback,
            cache_hits,
            cache_misses,
            prover_unsat,
            prover_us,
            fallback_vcs,
            batch_solve_us,
            fallback_solve_us,
        } = stats;
        eprintln!(
            "{{\"profile\":\"bayleaf\",\"cache_tier\":\"{cache_tier}\",\"load_parse_us\":{load_parse_us},\"resolve_us\":{resolve_us},\"rewrite_us\":{rewrite_us},\"boogie_us\":{boogie_us},\"vc_prepare_us\":{vc_prepare_us},\"batch_solve_us\":{batch_solve_us},\"fallback_solve_us\":{fallback_solve_us},\"total_us\":{total_us},\"procs\":{},\"vcs\":{num_vcs},\"batches\":{num_batches},\"batch_unsat\":{batch_unsat},\"fallback_vcs\":{fallback_vcs},\"shared_bytes\":{shared_bytes},\"shared_decls\":{shared_decls_count},\"ast_batch_ok\":{ast_batch_ok},\"ast_batch_fb\":{ast_batch_fallback},\"ast_vc_ok\":{ast_vc_ok},\"ast_vc_fb\":{ast_vc_fallback},\"inc_hits\":{inc_hits},\"inc_misses\":{inc_misses},\"vc_cache_hits\":{cache_hits},\"vc_cache_misses\":{cache_misses},\"prover_unsat\":{prover_unsat},\"prover_us\":{prover_us}}}",
            boogie.procs.len()
        );
    }

    let mut verified_count = 0_usize;
    let mut error_count = 0_usize;
    let mut timeout_count = 0_usize;
    let mut out_of_resource_count = 0_usize;
    let mut log_members = Vec::with_capacity(vcs.len() + tier2_hits.len());

    let to_log_span = |sp: Span| -> Option<LogSpan> {
        sources.get(sp.file).map(|f| {
            let lc = f.line_col(sources.reported(sp).start);
            LogSpan {
                file: f.display_path(opts.use_basename_for_filename),
                line: lc.line as usize,
                column: lc.col_one_based as usize,
            }
        })
    };

    let mut diag_out = ProgressWriter::new(diag_out, progress);
    let mut dirty_by_proc: HashMap<&str, Vec<usize>> = HashMap::new();
    for (vc_idx, vc) in vcs.iter().enumerate() {
        dirty_by_proc
            .entry(base_proc_name(&vc.name))
            .or_default()
            .push(vc_idx);
    }

    let compiling = matches!(
        opts.command,
        Command::Run | Command::Build | Command::Test | Command::Translate
    );
    for proc_decl in report_order::in_text_order(&boogie.procs, &rewritten.program, sources) {
        // Dafny's verify command omits refining iterators. Its compiler
        // verifies their new declarations. Both paths must run all VCs
        // here, retain the logs and report failures (see KNOWN_BUGS.md).
        let program = &rewritten.program;
        let is_refinement = program
            .refining_iterator_origins
            .contains_key(&proc_decl.span);
        let source_checks = usize::from(
            !program.generated_function_spans.contains(&proc_decl.span)
                && (compiling || !is_refinement),
        );
        let member_name = task_names::dafny_member_name(&rewritten.program, &proc_decl.name);
        diag_out.start_member(&member_name);
        if let Some(&cached_rlim) = tier2_hits.get(&proc_decl.name) {
            verified_count += source_checks;
            log_members.push(build_cached_log_member(
                proc_decl,
                member_name,
                cached_rlim,
                sources,
                &to_log_span,
            ));
            continue;
        }
        let Some(mut vc_idxs) = dirty_by_proc.remove(proc_decl.name.as_str()) else {
            // Boogie also counts a procedure that has a call or an assertion, but nothing to prove.
            // Dafny does not write each assertion of ours, so only the known case is here.
            if (proc_decl.has_call || proc_decl.has_known_check())
                && proc_matches_filters(proc_decl, opts, sources)
            {
                verified_count += source_checks;
                log_members.push(build_cached_log_member(
                    proc_decl,
                    member_name,
                    0,
                    sources,
                    &to_log_span,
                ));
            }
            continue;
        };
        // The compiler does not count a procedure whose only checks
        // concern an inherited signature. These still have real VC plans.
        let source_checks = if is_refinement
            && compiling
            && !proc_decl.has_call
            && vc_idxs
                .iter()
                .flat_map(|&i| &vcs[i].assertions)
                .all(|a| a.span.is_copy())
        {
            0
        } else {
            source_checks
        };
        // Each isolated assertion is a separate Dafny verification task.
        // Report those tasks in source order, even when an expression's
        // well-formedness checks ran before its enclosing assertion.
        if vc_idxs.iter().all(|&idx| vcs[idx].isolated) {
            vc_idxs.sort_by_key(|&idx| {
                let at = sources.reported(task_location(&vcs[idx]));
                let exit = vcs[idx]
                    .assertions
                    .first()
                    .and_then(|meta| report_order::exit_key(meta, sources));
                (at.file.source(), at.start, exit)
            });
        }
        // Branches of `if *` and blocks of a quantified loop can use
        // several queries for one verification task.
        let (mut is_counted, mut has_failed) = (false, false);
        let mut proc_errors = 0_usize;
        let mut task_diags = Vec::new();
        let mut examples = Vec::new();
        let mut tasks = vc_idxs.into_iter().peekable();
        while let Some(vc_idx) = tasks.next() {
            let vc = &vcs[vc_idx];
            if vc.isolated {
                // The error limit applies to each verification task.
                proc_errors = 0;
            }
            if !vc.assertions.first().is_some_and(|a| a.is_path_split) {
                (is_counted, has_failed) = (false, false);
            }
            let res = &report.results[vc_idx];
            let assertions_desc: Vec<String> = vc
                .assertions
                .iter()
                .map(|a| format_assert_desc(a, sources))
                .collect();

            let unresolved = res.status == Z3Status::Unknown && !res.failing_assertions.is_empty();
            let mut failing: Vec<usize> = if res.status != Z3Status::Sat && !unresolved {
                Vec::new()
            } else if res.failing_assertions.is_empty() {
                (0..vc.assertions.len().min(1)).collect()
            } else {
                res.failing_assertions.clone()
            };
            report_order::sort_failures(&mut failing, &vc.assertions, sources);
            report_order::one_return_path(
                &mut failing,
                &vc.assertions,
                sources,
                &rewritten.program,
            );

            let outcome = match res.status {
                Z3Status::Unsat => LogMemberOutcome::Correct,
                Z3Status::Unknown if !unresolved => {
                    error_count += 1;
                    let msg = res
                        .error_detail
                        .clone()
                        .unwrap_or_else(|| "Verification inconclusive".to_owned());
                    task_diags.push(Diagnostic::error(task_location(vc), msg));
                    LogMemberOutcome::Inconclusive
                }
                Z3Status::Sat | Z3Status::Unknown => {
                    if opts.error_limit == 0 || proc_errors < opts.error_limit {
                        let mut vc_errors = 0_usize;
                        let selected = bayleaf_smt::limited_failures(
                            &prepared,
                            opts,
                            res,
                            &failing,
                            opts.error_limit.saturating_sub(proc_errors),
                        );
                        let displayed = selected.as_deref().unwrap_or(&failing);
                        // The proof of an `assert` and the code after it can have the same check.
                        let mut reads_errors = HashSet::new();
                        for meta in displayed.iter().filter_map(|&idx| vc.assertions.get(idx)) {
                            if opts.error_limit > 0 && proc_errors + vc_errors >= opts.error_limit {
                                break;
                            }
                            if meta.is_reads_check()
                                && !reads_errors.insert((meta.span, &meta.message))
                            {
                                continue;
                            }
                            vc_errors += 1;
                            let mut diag = Diagnostic::error(meta.span, meta.diagnostic_message());
                            diag.implicit_exit =
                                compiling && meta.is_at_exit() && meta.span == proc_decl.body_start;
                            if let Some(rel) = meta.related {
                                let rel_msg = meta
                                    .related_message
                                    .as_deref()
                                    .unwrap_or("this proposition could not be proved");
                                diag = diag.with_related(rel, rel_msg);
                            } else if meta.kind == AssertMeta::INVARIANT {
                                let reason = meta
                                    .related_message
                                    .as_deref()
                                    .unwrap_or("loop invariant violation");
                                diag.message.push_str("\n Related message: ");
                                diag.message.push_str(reason);
                            }
                            for part in &meta.nested {
                                diag = diag.with_related(*part, NESTED_PART);
                            }
                            let modules = &rewritten.program.refining_modules;
                            let diag = diag.with_refining_module(modules);
                            task_diags.push(diag);
                        }
                        if vc_errors == 0 {
                            vc_errors = 1;
                            let diag = Diagnostic::error(vc.span, "verification failed");
                            task_diags.push(diag);
                        }
                        proc_errors += vc_errors;
                        error_count += vc_errors;
                        if opts.extract_counterexample
                            && let Some(ce) = &res.counterexample
                        {
                            examples.push(ce);
                        }
                    }
                    if unresolved {
                        LogMemberOutcome::Inconclusive
                    } else {
                        LogMemberOutcome::Errors
                    }
                }
                Z3Status::TimedOut => {
                    timeout_count += 1;
                    // VerifyCommand reports the elapsed whole seconds of this run.
                    let secs = res.duration_micros / 1_000_000;
                    let msg = timeout_message(&vc.member_name, secs, vc.assertions.len());
                    task_diags.push(Diagnostic::error(task_location(vc), msg));
                    LogMemberOutcome::TimedOut
                }
                Z3Status::OutOfResource => {
                    out_of_resource_count += 1;
                    let msg = format!("Verification out of resource ({})", vc.member_name);
                    task_diags.push(Diagnostic::error(task_location(vc), msg));
                    LogMemberOutcome::OutOfResource
                }
            };

            // Keep diagnostic order stable across solver partitions. Sort
            // only the selected errors of a single task, leaving related
            // locations and counterexamples attached to that task.
            if !tasks
                .peek()
                .is_some_and(|&idx| vcs[idx].assertions.first().is_some_and(|a| a.is_path_split))
            {
                task_diags.sort_by_key(|diag| {
                    let at = sources.reported(diag.span);
                    (at.file.source(), at.start)
                });
                for diag in &task_diags {
                    write_diagnostic(diag, sources, opts, &mut diag_out);
                }
                task_diags.clear();
                for example in &examples {
                    let _ = diag_out.write_all(example.as_bytes());
                }
                examples.clear();
            }

            has_failed |= !matches!(outcome, LogMemberOutcome::Correct);
            if has_failed && is_counted {
                verified_count -= source_checks;
            } else if !has_failed && !is_counted {
                verified_count += source_checks;
            }
            is_counted = !has_failed;

            let assertion_details: Vec<LogAssertionDetail> = vc
                .assertions
                .iter()
                .enumerate()
                .map(|(idx, a)| log_assertion_detail(a, failing.contains(&idx), &to_log_span))
                .collect();
            let member_span = to_log_span(vc.span);
            let member_ce = if res.status == Z3Status::Sat {
                res.counterexample.clone().map(LogCounterexample::from_raw)
            } else {
                None
            };

            log_members.push(LogMemberResult {
                random_seed: opts.random_seed.unwrap_or(0),
                name: member_name.clone(),
                kind: vc.kind.to_owned(),
                outcome,
                duration_micros: res.duration_micros,
                resource_count: res.resource_count,
                assertions: assertions_desc,
                span: member_span,
                assertion_details,
                counterexample: member_ce,
            });
        }
    }

    let mut dep_warned = false;
    if opts.needs_unsat_cores() || opts.show_hints {
        let mut cov_warn = Vec::new();
        dep_warned = proof_dependencies::report_proof_dependencies(
            &rewritten.program,
            boogie,
            vcs,
            &report.results,
            units,
            sources,
            opts,
            &mut |diag| write_diagnostic(diag, sources, opts, &mut diag_out),
            &mut cov_warn,
        );
        let _ = diag_out.write_all(&cov_warn);
    }
    *has_dep_warnings = dep_warned;

    diag_out.finish(opts.progress, &log_members, opts.isolate_assertions);

    let summary = format_verify_summary_full(
        verified_count,
        error_count,
        timeout_count,
        out_of_resource_count,
    );
    let exit = if error_count == 0 && timeout_count == 0 && out_of_resource_count == 0 {
        ExitValue::Success
    } else {
        ExitValue::VerificationError
    };
    (exit, summary, log_members)
}

/// What Dafny says at the part of a predicate body that does not hold.
const NESTED_PART: &str = "this proposition could not be proved";

fn task_location(vc: &VerificationCondition) -> Span {
    if let [assertion] = vc.assertions.as_slice()
        && vc.isolated
    {
        assertion.span
    } else {
        vc.span
    }
}

fn timeout_message(name: &str, secs: u64, assertion_count: usize) -> String {
    let hint = if assertion_count > 1 {
        format!(
            "; consider adding @IsolateAssertions to '{name}' to verify its assertions individually"
        )
    } else {
        String::new()
    };
    format!(
        "Verification of '{name}' timed out after {secs} seconds. (the limit can be increased using --verification-time-limit{hint})"
    )
}

fn format_assert_desc(a: &AssertMeta, sources: &SourceMap) -> String {
    sources.get(a.span.file).map_or_else(
        || a.diagnostic_message().to_owned(),
        |f| {
            let lc = f.line_col(sources.reported(a.span).start);
            format!(
                "{}({},{}): {}",
                f.basename(),
                lc.line,
                lc.col_one_based,
                a.diagnostic_message()
            )
        },
    )
}

fn collect_proc_asserts(cmds: &[BoogieCmd], out: &mut Vec<AssertMeta>) {
    for cmd in cmds {
        match cmd {
            BoogieCmd::Assert(meta, _) => out.push(meta.clone()),
            BoogieCmd::If {
                then_cmds,
                else_cmds,
                ..
            } => {
                collect_proc_asserts(then_cmds, out);
                collect_proc_asserts(else_cmds, out);
            }
            BoogieCmd::Block(inner)
            | BoogieCmd::LoopScope { body: inner, .. }
            | BoogieCmd::Goal { parts: inner, .. } => {
                collect_proc_asserts(inner, out);
            }
            BoogieCmd::Label(_, inner) => {
                collect_proc_asserts(std::slice::from_ref(inner.as_ref()), out);
            }
            BoogieCmd::Capture(_)
            | BoogieCmd::Inline(_)
            | BoogieCmd::Assume(_)
            | BoogieCmd::AssumeWhere(_)
            | BoogieCmd::TrackedAssume(..)
            | BoogieCmd::Reveal(_)
            | BoogieCmd::Assign(_)
            | BoogieCmd::Havoc(_)
            | BoogieCmd::Return
            | BoogieCmd::Break(_)
            | BoogieCmd::Continue(_)
            | BoogieCmd::ContinueTarget => {}
        }
    }
}

fn log_assertion_detail(
    a: &AssertMeta,
    failed: bool,
    to_log_span: &impl Fn(Span) -> Option<LogSpan>,
) -> LogAssertionDetail {
    let sp = to_log_span(a.span).unwrap_or_else(|| LogSpan {
        file: "<unknown>".to_owned(),
        line: 1,
        column: 1,
    });
    LogAssertionDetail {
        file: sp.file,
        line: sp.line,
        column: sp.column,
        message: a.diagnostic_message().to_owned(),
        failed,
        related: a.related.and_then(to_log_span),
        related_message: a.related_message.clone(),
    }
}

fn build_cached_log_member(
    proc_decl: &BoogieProc,
    name: String,
    cached_rlim: u64,
    sources: &SourceMap,
    to_log_span: &impl Fn(Span) -> Option<LogSpan>,
) -> LogMemberResult {
    let mut asserts = Vec::new();
    collect_proc_asserts(&proc_decl.body, &mut asserts);
    let assertions_desc: Vec<String> = asserts
        .iter()
        .map(|a| format_assert_desc(a, sources))
        .collect();
    let assertion_details: Vec<LogAssertionDetail> = asserts
        .iter()
        .map(|a| log_assertion_detail(a, false, to_log_span))
        .collect();
    LogMemberResult {
        random_seed: 0,
        name,
        kind: proc_decl.kind.to_owned(),
        outcome: LogMemberOutcome::Correct,
        duration_micros: 0,
        resource_count: cached_rlim,
        assertions: assertions_desc,
        span: to_log_span(proc_decl.span),
        assertion_details,
        counterexample: None,
    }
}

fn base_proc_name(vc_name: &str) -> &str {
    vc_name
        .rsplit_once("#split")
        .and_then(|(prefix, rest)| {
            (!rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit())).then_some(prefix)
        })
        .unwrap_or(vc_name)
}

fn retry_timed_out_large_vcs_isolated(
    boogie: &BoogieProgram,
    vcs: &[VerificationCondition],
    results: &mut [VcSolveResult],
    opts: &DafnyOptions,
) {
    if opts.isolate_assertions
        || results.iter().any(|r| r.status == Z3Status::Sat)
        || results
            .iter()
            .filter(|r| r.status == Z3Status::TimedOut)
            .count()
            > 2
    {
        return;
    }
    let mut iso_opts = opts.clone();
    iso_opts.verification_time_limit = Some(opts.verification_time_limit.unwrap_or(5).min(5));
    for (vc, res) in vcs.iter().zip(results.iter_mut()) {
        if res.status != Z3Status::TimedOut
            || vc.assertions.len() <= 16
            || res.error_detail.is_some()
        {
            continue;
        }
        let proc_name = base_proc_name(&vc.name);
        if boogie
            .procs
            .iter()
            .any(|p| p.name == proc_name && p.time_limit.is_some())
        {
            continue;
        }
        let assert_idx_by_id: HashMap<usize, usize> = vc
            .assertions
            .iter()
            .enumerate()
            .map(|(idx, meta)| (meta.id, idx))
            .collect();
        let iso_vcs: Vec<VerificationCondition> =
            generate_isolated_vcs_for_proc(boogie, proc_name, &iso_opts)
                .into_iter()
                .filter(|ivc| {
                    ivc.assertions
                        .iter()
                        .any(|a| assert_idx_by_id.contains_key(&a.id))
                })
                .collect();
        if iso_vcs.is_empty() {
            continue;
        }
        let iso_report = solve_vcs_detailed(&iso_vcs, &iso_opts);
        let iso_rlimit: u64 = iso_report.results.iter().map(|r| r.resource_count).sum();
        res.resource_count = res.resource_count.saturating_add(iso_rlimit);
        let iso_micros: u64 = iso_report.results.iter().map(|r| r.duration_micros).sum();
        res.duration_micros = res.duration_micros.saturating_add(iso_micros);

        if iso_report
            .results
            .iter()
            .all(|r| r.status == Z3Status::Unsat)
        {
            res.status = Z3Status::Unsat;
            res.failing_assertions.clear();
            res.counterexample = None;
            continue;
        }

        let mut sat_indices = Vec::new();
        let mut first_ce = None;
        let mut first_err: Option<(Z3Status, Option<String>)> = None;
        for (ivc, ires) in iso_vcs.iter().zip(iso_report.results.iter()) {
            if ires.status == Z3Status::Sat {
                for &aidx in &ires.failing_assertions {
                    if let Some(meta) = ivc.assertions.get(aidx)
                        && let Some(&orig_idx) = assert_idx_by_id.get(&meta.id)
                    {
                        sat_indices.push(orig_idx);
                    }
                }
                if first_ce.is_none() {
                    first_ce.clone_from(&ires.counterexample);
                }
            } else if ires.status != Z3Status::Unsat && first_err.is_none() {
                first_err = Some((ires.status, ires.error_detail.clone()));
            }
        }
        if !sat_indices.is_empty() {
            res.status = Z3Status::Sat;
            res.failing_assertions = sat_indices;
            res.counterexample = first_ce;
        } else if let Some((err_status, err_detail)) = first_err {
            res.status = err_status;
            res.error_detail = err_detail;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::timeout_message;

    #[test]
    fn timeout_suggests_isolation_only_for_multiple_assertions() {
        let base = "Verification of 'Example' timed out after 7 seconds. (the limit can be increased using --verification-time-limit";
        for count in [0, 1] {
            assert_eq!(timeout_message("Example", 7, count), format!("{base})"));
        }
        assert_eq!(
            timeout_message("Example", 7, 2),
            format!(
                "{base}; consider adding @IsolateAssertions to 'Example' to verify its assertions individually)"
            )
        );
    }
}
