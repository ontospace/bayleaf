mod audit;
mod codegen;
mod complexity;
mod dep_hash;
mod experimental;
mod format;
mod inc_cache;
mod pipeline;

pub use format::format_dafny_source;

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs;
use std::io::{self, Write};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, Ordering};

use bayleaf_boogie::{
    AssertMeta, BoogieCmd, BoogieProc, BoogieProgram, format_boogie_program, translate_to_boogie,
};
use bayleaf_core::{
    Command, DafnyOptions, Diagnostic, ExitValue, LogAssertionDetail, LogCounterexample,
    LogMemberOutcome, LogMemberResult, LogSpan, SourceMap, Span, format_resolve_success_summary,
    format_verify_summary, format_verify_summary_full, hash_hex, parse_cli_args,
};
use bayleaf_rewrite::rewrite_program;
use bayleaf_smt::{
    SolveReport, SolverVerdict, VcSolveResult, Z3Status, active_z3_version, can_use_ast_path,
    lookup_structural_vc_cache, solve_vc_batches_ast, solve_vcs_detailed, solve_vcs_detailed_ast,
    store_structural_vc_unsat,
};
use bayleaf_vc::{
    VerificationCondition, generate_isolated_vcs_for_proc, prepare_vcs_batched,
    prepare_vcs_for_ast_subset, proc_has_split_or_focus, proc_matches_filters,
};

use dep_hash::MemberDepHashes;
use inc_cache::{
    MemberCache, ProgramCache, ProgramCacheEntry, can_use_member_cache, can_use_program_cache,
};

use pipeline::{
    load_and_parse, resolve_loaded, validate_options, write_file_creating_parents,
    write_log_formats,
};

const DAFNY_COMPAT_VERSION: &str = "4.11.0";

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
  bayleaf — pure-Rust drop-in compatible Dafny toolchain (Dafny 4.11.0 parity target)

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
  find-dead-code <file>      Detect unreachable branches and assertions.
  merge-coverage-reports     Merge multiple coverage report files.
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
            let _ = stdout.write_all(e.message.as_bytes());
            return e.exit;
        }
    };

    run_with_options(&opts, None, &mut stdout)
}

/// Run the pipeline using pre-parsed options and optional in-memory stdin buffer (useful for tests).
pub fn run_with_options(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    match opts.command {
        Command::Version => {
            let _ = writeln!(stdout, "{DAFNY_COMPAT_VERSION}");
            ExitValue::Success
        }
        Command::Help => {
            let _ = stdout.write_all(HELP_TEXT.as_bytes());
            ExitValue::Success
        }
        Command::Resolve | Command::Verify => run_resolve_or_verify(opts, stdin_override, stdout),
        Command::Translate | Command::Build | Command::Run | Command::Test => {
            codegen::run_codegen(opts, stdin_override, stdout)
        }
        Command::Format => format::run_format(opts, stdin_override, stdout),
        Command::Audit => audit::run_audit(opts, stdin_override, stdout),
        Command::MeasureComplexity => {
            complexity::run_measure_complexity(opts, stdin_override, stdout)
        }
        Command::Server => {
            if let Err(exit) = validate_options(opts, stdout) {
                return exit;
            }
            bayleaf_lsp::run_stdio_server(opts)
        }
        Command::Doc => experimental::run_doc(opts, stdin_override, stdout),
        Command::GenerateTests => experimental::run_generate_tests(opts, stdin_override, stdout),
        Command::FindDeadCode => experimental::run_find_dead_code(opts, stdin_override, stdout),
        Command::MergeCoverageReports => experimental::run_merge_coverage_reports(opts, stdout),
    }
}

use std::sync::OnceLock;
use std::time::Instant;

static PROFILE_ENABLED: OnceLock<bool> = OnceLock::new();

fn profile_enabled() -> bool {
    *PROFILE_ENABLED.get_or_init(|| {
        std::env::var("BAYLEAF_PROFILE").is_ok_and(|v| v == "1" || v.eq_ignore_ascii_case("true"))
    })
}

#[allow(clippy::too_many_lines)]
fn run_resolve_or_verify(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let prof = profile_enabled();
    let t_total = Instant::now();
    let use_prog_cache = can_use_program_cache(opts, stdin_override.as_deref());
    let prog_cache_ctx = use_prog_cache.then(|| {
        let z3_ver = active_z3_version(opts);
        let cache = ProgramCache::new();
        let key = ProgramCache::program_key(opts, &z3_ver);
        (cache, key)
    });
    if let Some((ref cache, ref key)) = prog_cache_ctx
        && let Some(entry) = cache.lookup(key)
    {
        let _ = stdout.write_all(&entry.diag_stdout);
        if let Err(exit) =
            write_log_formats(opts, &entry.primary_basename, &entry.log_members, stdout)
        {
            return exit;
        }
        let _ = stdout.write_all(&entry.summary_stdout);
        if prof {
            let total_us = t_total.elapsed().as_micros();
            eprintln!(
                "{{\"profile\":\"bayleaf\",\"cache_tier\":\"program\",\"total_us\":{total_us},\"inc_hits\":0,\"inc_misses\":0,\"vc_cache_hits\":0,\"vc_cache_misses\":0}}"
            );
        }
        if EXIT_WHEN_VERIFY_DONE.load(Ordering::Relaxed) {
            let _ = stdout.flush();
            std::process::exit(entry.exit as i32);
        }
        return entry.exit;
    }

    let mut resolve_diag_buf: Vec<u8> = Vec::new();
    let program = if use_prog_cache {
        match load_and_parse(opts, stdin_override, &mut resolve_diag_buf, "<input>") {
            Ok(p) => p,
            Err(exit) => {
                let _ = stdout.write_all(&resolve_diag_buf);
                return exit;
            }
        }
    } else {
        match load_and_parse(opts, stdin_override, stdout, "<input>") {
            Ok(p) => p,
            Err(exit) => return exit,
        }
    };
    let load_parse_us = if prof {
        t_total.elapsed().as_micros()
    } else {
        0
    };

    let t_resolve = Instant::now();
    let resolved = if use_prog_cache {
        match resolve_loaded(&program, opts, &mut resolve_diag_buf) {
            Ok(r) => r,
            Err(exit) => {
                let _ = stdout.write_all(&resolve_diag_buf);
                return exit;
            }
        }
    } else {
        match resolve_loaded(&program, opts, stdout) {
            Ok(r) => r,
            Err(exit) => return exit,
        }
    };
    let resolve_us = if prof {
        t_resolve.elapsed().as_micros()
    } else {
        0
    };
    if use_prog_cache && !resolve_diag_buf.is_empty() {
        let _ = stdout.write_all(&resolve_diag_buf);
    }

    let has_warnings = !resolved.warnings.is_empty();

    if opts.command == Command::Resolve {
        if has_warnings && !opts.allow_warnings {
            let _ = stdout.write_all(
                b"Compilation failed because warnings were found and --allow-warnings is false\n",
            );
            return ExitValue::DafnyError;
        }
        let _ = stdout.write_all(format_resolve_success_summary().as_bytes());
        return ExitValue::Success;
    }

    if opts.no_verify {
        let _ = stdout.write_all(format_verify_summary(0, 0).as_bytes());
        if has_warnings && !opts.allow_warnings {
            let _ = stdout.write_all(
                b"Compilation failed because warnings were found and --allow-warnings is false\n",
            );
            return ExitValue::DafnyError;
        }
        return ExitValue::Success;
    }

    let t_rewrite = Instant::now();
    let rewritten = rewrite_program(&resolved, opts);
    let rewrite_us = if prof {
        t_rewrite.elapsed().as_micros()
    } else {
        0
    };

    let mut verify_diag_buf: Vec<u8> = Vec::new();
    let mut verify_summary_buf: Vec<u8> = Vec::new();
    let mut captured_logs: Option<Vec<LogMemberResult>> = use_prog_cache.then(Vec::new);
    let exit = if use_prog_cache {
        let e = verify_rewritten_program_profiled_captured(
            &rewritten,
            &program.sources,
            &program.primary_basename,
            opts,
            &mut verify_diag_buf,
            &mut verify_summary_buf,
            captured_logs.as_mut(),
            false,
            prof.then_some((t_total, load_parse_us, resolve_us, rewrite_us)),
        );
        let _ = stdout.write_all(&verify_diag_buf);
        if let Some(ref members) = captured_logs
            && let Err(log_exit) =
                write_log_formats(opts, &program.primary_basename, members, stdout)
        {
            return log_exit;
        }
        let _ = stdout.write_all(&verify_summary_buf);
        e
    } else {
        verify_rewritten_program_profiled(
            &rewritten,
            &program.sources,
            &program.primary_basename,
            opts,
            stdout,
            false,
            prof.then_some((t_total, load_parse_us, resolve_us, rewrite_us)),
        )
    };
    let final_exit = if exit == ExitValue::Success && has_warnings && !opts.allow_warnings {
        let msg = b"Compilation failed because warnings were found and --allow-warnings is false\n";
        let _ = stdout.write_all(msg);
        if use_prog_cache {
            verify_summary_buf.extend_from_slice(msg);
        }
        ExitValue::DafnyError
    } else {
        exit
    };
    if let Some((ref cache, ref key)) = prog_cache_ctx
        && let Some(log_members) = captured_logs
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
                summary_stdout: verify_summary_buf,
                log_members,
            },
        );
    }
    if EXIT_WHEN_VERIFY_DONE.load(Ordering::Relaxed) {
        let _ = stdout.flush();
        std::process::exit(final_exit as i32);
    }
    final_exit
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
        paths.insert(f.path.clone());
    }
    for p in &opts.inputs {
        paths.insert(p.clone());
    }
    for p in &opts.libraries {
        paths.insert(p.clone());
    }
    if let Some(p) = &opts.prelude {
        paths.insert(p.clone());
    }
    if paths.is_empty() {
        return None;
    }
    let mut manifest = Vec::with_capacity(paths.len());
    for p in paths {
        let bytes = fs::read(&p).ok()?;
        let sha = hash_hex(&bytes);
        manifest.push((p, sha));
    }
    Some(manifest)
}

pub(crate) fn verify_rewritten_program(
    rewritten: &bayleaf_rewrite::RewrittenProgram,
    sources: &SourceMap,
    primary_basename: &str,
    opts: &DafnyOptions,
    stdout: &mut impl io::Write,
    exit_when_done: bool,
) -> ExitValue {
    verify_rewritten_program_profiled(
        rewritten,
        sources,
        primary_basename,
        opts,
        stdout,
        exit_when_done,
        None,
    )
}

#[allow(clippy::too_many_lines, clippy::too_many_arguments)]
fn verify_rewritten_program_profiled(
    rewritten: &bayleaf_rewrite::RewrittenProgram,
    sources: &SourceMap,
    primary_basename: &str,
    opts: &DafnyOptions,
    stdout: &mut impl io::Write,
    exit_when_done: bool,
    prof_hdr: Option<(Instant, u128, u128, u128)>,
) -> ExitValue {
    let mut summary_buf: Vec<u8> = Vec::new();
    let mut log_members: Vec<LogMemberResult> = Vec::new();
    let exit = verify_rewritten_program_profiled_captured(
        rewritten,
        sources,
        primary_basename,
        opts,
        stdout,
        &mut summary_buf,
        Some(&mut log_members),
        false,
        prof_hdr,
    );
    if let Err(log_exit) = write_log_formats(opts, primary_basename, &log_members, stdout) {
        return log_exit;
    }
    let _ = stdout.write_all(&summary_buf);
    if exit_when_done {
        let _ = stdout.flush();
        std::process::exit(exit as i32);
    }
    exit
}

#[allow(clippy::too_many_lines, clippy::too_many_arguments)]
fn verify_rewritten_program_profiled_captured(
    rewritten: &bayleaf_rewrite::RewrittenProgram,
    sources: &SourceMap,
    primary_basename: &str,
    opts: &DafnyOptions,
    diag_out: &mut impl io::Write,
    summary_out: &mut impl io::Write,
    captured_logs: Option<&mut Vec<LogMemberResult>>,
    exit_when_done: bool,
    prof_hdr: Option<(Instant, u128, u128, u128)>,
) -> ExitValue {
    let _ = (primary_basename, exit_when_done);
    let t_boogie = Instant::now();
    let boogie = translate_to_boogie(rewritten, opts);
    let boogie_us = prof_hdr.map_or(0, |_| t_boogie.elapsed().as_micros());
    if let Some(bprint_path) = &opts.bprint
        && let Err(err) = write_file_creating_parents(bprint_path, &format_boogie_program(&boogie))
    {
        let _ = writeln!(
            diag_out,
            "Error writing bprint file '{}': {err}",
            bprint_path.display()
        );
        return ExitValue::PreprocessingError;
    }

    let z3_ver = can_use_member_cache(opts).then(|| active_z3_version(opts));
    let member_cache = z3_ver
        .as_deref()
        .map(|v| MemberCache::new(v, opts))
        .filter(MemberCache::is_enabled);
    let mut tier2_hits: HashMap<String, u64> = HashMap::new();
    let mut tier2_misses: HashMap<String, String> = HashMap::new();
    let mut skip_proc_names: HashSet<String> = HashSet::new();
    if let Some(ref mcache) = member_cache {
        let dep_hashes = MemberDepHashes::compute(&rewritten.program, opts);
        for proc_decl in &boogie.procs {
            if !proc_matches_filters(proc_decl, opts, sources)
                || proc_has_split_or_focus(&proc_decl.body)
            {
                continue;
            }
            if let Some(dep_hash) = dep_hashes.lookup_proc(&proc_decl.name) {
                let mkey = mcache.key_for(&proc_decl.name, proc_decl.kind, dep_hash);
                if let Some(rlimit) = mcache.lookup_correct(&mkey) {
                    tier2_hits.insert(proc_decl.name.clone(), rlimit);
                    skip_proc_names.insert(proc_decl.name.clone());
                } else {
                    tier2_misses.insert(proc_decl.name.clone(), mkey);
                }
            }
        }
    }
    let inc_hits = tier2_hits.len();
    let inc_misses = tier2_misses.len();

    let t_vc = Instant::now();
    let use_ast_prep = can_use_ast_path(opts);
    let mut prepared = if use_ast_prep {
        prepare_vcs_for_ast_subset(&boogie, opts, sources, &skip_proc_names)
    } else {
        let mut p = prepare_vcs_batched(&boogie, opts, sources);
        if !skip_proc_names.is_empty() {
            p.vcs
                .retain(|vc| !skip_proc_names.contains(base_proc_name(&vc.name)));
            p.batches.clear();
        }
        p
    };
    let vc_prepare_us = prof_hdr.map_or(0, |_| t_vc.elapsed().as_micros());
    let num_vcs = prepared.vcs.len();
    let num_batches = prepared.batches.len();
    let shared_bytes = prepared.shared_preamble.len();
    let shared_decls_count = prepared.shared_indices().len();
    let mut batch_unsat_count = 0_usize;
    let mut ast_batch_ok = 0_usize;
    let mut ast_batch_fb = 0_usize;
    let mut ast_vc_ok = 0_usize;
    let mut ast_vc_fb = 0_usize;
    let mut vc_cache_hits = 0_usize;
    let mut vc_cache_misses = 0_usize;
    let mut prover_unsat = 0_usize;
    let mut prover_us = 0_u128;
    let fallback_count: usize;
    let mut batch_solve_us = 0_u128;
    let mut fallback_solve_us = 0_u128;
    let mut report = if prepared.batches.is_empty() {
        let t_fb = Instant::now();
        let r = if use_ast_prep && !prepared.vcs.is_empty() {
            let mut results: Vec<Option<VcSolveResult>> = vec![None; prepared.vcs.len()];
            let mut prover_entries: Vec<(usize, u64)> = Vec::new();
            let mut remaining_idxs: Vec<usize> = Vec::new();
            for (vc_idx, slot) in results.iter_mut().enumerate() {
                let proved = if let Some((plan, pruned)) = prepared.plan_and_pruned(vc_idx) {
                    let t_p = Instant::now();
                    let ok = bayleaf_prover::try_prove_unsat(prepared.boogie_decls(), plan, pruned)
                        .is_some();
                    if prof_hdr.is_some() {
                        prover_us += t_p.elapsed().as_micros();
                    }
                    ok
                } else {
                    false
                };
                if proved {
                    prover_unsat += 1;
                    prover_entries.push((vc_idx, 0));
                    *slot = Some(VcSolveResult {
                        vc_index: vc_idx,
                        status: Z3Status::Unsat,
                        failing_assertions: Vec::new(),
                        duration_micros: 0,
                        resource_count: 0,
                        error_detail: None,
                        counterexample: None,
                    });
                } else {
                    remaining_idxs.push(vc_idx);
                }
            }
            if !prover_entries.is_empty() {
                store_structural_vc_unsat(&prepared, &prover_entries, opts);
            }
            if !remaining_idxs.is_empty() {
                let ast_out = solve_vcs_detailed_ast(&prepared, &remaining_idxs, opts);
                ast_vc_ok = ast_out.ast_ok;
                ast_vc_fb = ast_out.ast_fallback;
                vc_cache_hits = ast_out.cache_hits;
                vc_cache_misses = ast_out.cache_misses;
                let mut smt_idxs: Vec<usize> = Vec::new();
                for (orig_idx, opt) in remaining_idxs.into_iter().zip(ast_out.results) {
                    if let Some(res) = opt {
                        results[orig_idx] = Some(res);
                    } else {
                        prepared.materialize_vc_smt2(orig_idx, opts);
                        smt_idxs.push(orig_idx);
                    }
                }
                if !smt_idxs.is_empty() {
                    let fallback_vcs: Vec<VerificationCondition> = smt_idxs
                        .iter()
                        .map(|&idx| prepared.vcs[idx].clone())
                        .collect();
                    let fb_report = solve_vcs_detailed(&fallback_vcs, opts);
                    for (orig_idx, mut res) in smt_idxs.into_iter().zip(fb_report.results) {
                        res.vc_index = orig_idx;
                        results[orig_idx] = Some(res);
                    }
                }
            }
            finalize_solve_report(results)
        } else {
            solve_vcs_detailed(&prepared.vcs, opts)
        };
        fallback_solve_us = prof_hdr.map_or(0, |_| t_fb.elapsed().as_micros());
        fallback_count = num_vcs;
        r
    } else {
        // Check Tier 3 structural VC cache before prover/batching so cached VCs skip everything.
        let all_idxs: Vec<usize> = (0..prepared.vcs.len()).collect();
        let cached_hits = if use_ast_prep {
            lookup_structural_vc_cache(&prepared, &all_idxs, opts)
        } else {
            vec![None; prepared.vcs.len()]
        };
        let mut results: Vec<Option<VcSolveResult>> = vec![None; prepared.vcs.len()];
        let mut is_cached = vec![false; prepared.vcs.len()];
        let mut prover_entries: Vec<(usize, u64)> = Vec::new();
        for (vc_idx, hit) in cached_hits.into_iter().enumerate() {
            if let Some(res) = hit {
                is_cached[vc_idx] = true;
                vc_cache_hits += 1;
                results[vc_idx] = Some(res);
            } else if use_ast_prep && let Some((plan, pruned)) = prepared.plan_and_pruned(vc_idx) {
                let t_p = Instant::now();
                let proved = bayleaf_prover::try_prove_unsat(prepared.boogie_decls(), plan, pruned)
                    .is_some();
                if prof_hdr.is_some() {
                    prover_us += t_p.elapsed().as_micros();
                }
                if proved {
                    is_cached[vc_idx] = true;
                    prover_unsat += 1;
                    prover_entries.push((vc_idx, 0));
                    results[vc_idx] = Some(VcSolveResult {
                        vc_index: vc_idx,
                        status: Z3Status::Unsat,
                        failing_assertions: Vec::new(),
                        duration_micros: 0,
                        resource_count: 0,
                        error_detail: None,
                        counterexample: None,
                    });
                }
            }
        }
        if !prover_entries.is_empty() {
            store_structural_vc_unsat(&prepared, &prover_entries, opts);
        }

        // Partition out solo batches and batches containing cached hits.
        let mut multi_batches = Vec::new();
        let mut solo_indices: Vec<usize> = Vec::new();
        for batch in std::mem::take(&mut prepared.batches) {
            let uncached: Vec<usize> = batch
                .vc_indices
                .iter()
                .copied()
                .filter(|&vi| !is_cached[vi])
                .collect();
            if uncached.is_empty() {
                continue;
            }
            if uncached.len() == 1 || uncached.len() != batch.vc_indices.len() {
                solo_indices.extend(uncached);
            } else {
                multi_batches.push(batch);
            }
        }
        prepared.batches = multi_batches;
        let t_b = Instant::now();
        let mut fallback_indices: Vec<usize> = solo_indices;
        if !prepared.batches.is_empty() {
            let ast_batch = solve_vc_batches_ast(&prepared, opts);
            batch_solve_us = prof_hdr.map_or(0, |_| t_b.elapsed().as_micros());
            ast_batch_ok = ast_batch.ast_ok;
            ast_batch_fb = ast_batch.ast_fallback;
            let batches = std::mem::take(&mut prepared.batches);
            let mut batch_unsat_entries: Vec<(usize, u64)> = Vec::new();
            for (batch, bres) in batches.iter().zip(ast_batch.results) {
                if bres.status == Z3Status::Unsat {
                    batch_unsat_count += 1;
                    let n = u64::try_from(batch.vc_indices.len().max(1)).unwrap_or(1);
                    let per_rlim = bres.resource_count / n;
                    for &vc_idx in &batch.vc_indices {
                        vc_cache_misses += 1;
                        batch_unsat_entries.push((vc_idx, per_rlim));
                        results[vc_idx] = Some(VcSolveResult {
                            vc_index: vc_idx,
                            status: Z3Status::Unsat,
                            failing_assertions: Vec::new(),
                            duration_micros: bres.duration_micros / n,
                            resource_count: per_rlim,
                            error_detail: None,
                            counterexample: None,
                        });
                    }
                } else {
                    fallback_indices.extend_from_slice(&batch.vc_indices);
                }
            }
            if !batch_unsat_entries.is_empty() {
                store_structural_vc_unsat(&prepared, &batch_unsat_entries, opts);
            }
        }
        fallback_count = fallback_indices.len();
        if !fallback_indices.is_empty() {
            let t_fallback = Instant::now();
            let ast_fb = solve_vcs_detailed_ast(&prepared, &fallback_indices, opts);
            ast_vc_ok = ast_fb.ast_ok;
            ast_vc_fb = ast_fb.ast_fallback;
            vc_cache_hits += ast_fb.cache_hits;
            vc_cache_misses += ast_fb.cache_misses;
            let mut smt_fallback_indices: Vec<usize> = Vec::new();
            for (orig_idx, solved_opt) in fallback_indices.into_iter().zip(ast_fb.results) {
                if let Some(res) = solved_opt {
                    results[orig_idx] = Some(res);
                } else {
                    prepared.materialize_vc_smt2(orig_idx, opts);
                    smt_fallback_indices.push(orig_idx);
                }
            }
            if !smt_fallback_indices.is_empty() {
                let fallback_vcs: Vec<VerificationCondition> = smt_fallback_indices
                    .iter()
                    .map(|&idx| prepared.vcs[idx].clone())
                    .collect();
                let fb_report = solve_vcs_detailed(&fallback_vcs, opts);
                for (orig_idx, mut res) in smt_fallback_indices.into_iter().zip(fb_report.results) {
                    res.vc_index = orig_idx;
                    results[orig_idx] = Some(res);
                }
            }
            fallback_solve_us = prof_hdr.map_or(0, |_| t_fallback.elapsed().as_micros());
        }
        finalize_solve_report(results)
    };
    let vcs = prepared.vcs;
    retry_timed_out_large_vcs_isolated(&boogie, &vcs, &mut report.results, opts);

    // Persist newly solved deterministic Correct procs into Tier 2.
    if let Some(ref mcache) = member_cache
        && !tier2_misses.is_empty()
    {
        let mut proc_vc_state: HashMap<&str, (usize, bool, u64)> = HashMap::new();
        for (vc, res) in vcs.iter().zip(report.results.iter()) {
            let pname = base_proc_name(&vc.name);
            let entry = proc_vc_state.entry(pname).or_insert((0, true, 0));
            entry.0 += 1;
            if res.status != Z3Status::Unsat || res.error_detail.is_some() {
                entry.1 = false;
            }
            entry.2 = entry.2.saturating_add(res.resource_count);
        }
        for (pname, (count, all_unsat, total_rlim)) in proc_vc_state {
            if count > 0
                && all_unsat
                && let Some(mkey) = tier2_misses.get(pname)
            {
                mcache.store_correct(mkey, total_rlim);
            }
        }
    }

    if let Some((t_total, load_parse_us, resolve_us, rewrite_us)) = prof_hdr {
        let total_us = t_total.elapsed().as_micros();
        let cache_tier = if inc_hits > 0 && num_vcs == 0 {
            "member"
        } else if num_vcs > 0 && vc_cache_hits == num_vcs {
            "vc"
        } else {
            "solve"
        };
        eprintln!(
            "{{\"profile\":\"bayleaf\",\"cache_tier\":\"{cache_tier}\",\"load_parse_us\":{load_parse_us},\"resolve_us\":{resolve_us},\"rewrite_us\":{rewrite_us},\"boogie_us\":{boogie_us},\"vc_prepare_us\":{vc_prepare_us},\"batch_solve_us\":{batch_solve_us},\"fallback_solve_us\":{fallback_solve_us},\"total_us\":{total_us},\"procs\":{},\"vcs\":{num_vcs},\"batches\":{num_batches},\"batch_unsat\":{batch_unsat_count},\"fallback_vcs\":{fallback_count},\"shared_bytes\":{shared_bytes},\"shared_decls\":{shared_decls_count},\"ast_batch_ok\":{ast_batch_ok},\"ast_batch_fb\":{ast_batch_fb},\"ast_vc_ok\":{ast_vc_ok},\"ast_vc_fb\":{ast_vc_fb},\"inc_hits\":{inc_hits},\"inc_misses\":{inc_misses},\"vc_cache_hits\":{vc_cache_hits},\"vc_cache_misses\":{vc_cache_misses},\"prover_unsat\":{prover_unsat},\"prover_us\":{prover_us}}}",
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
            let lc = f.line_col(sp.start);
            LogSpan {
                file: f.display_path(opts.use_basename_for_filename),
                line: lc.line as usize,
                column: lc.col_one_based as usize,
            }
        })
    };

    let mut dirty_by_proc: HashMap<&str, Vec<usize>> = HashMap::new();
    for (vc_idx, vc) in vcs.iter().enumerate() {
        dirty_by_proc
            .entry(base_proc_name(&vc.name))
            .or_default()
            .push(vc_idx);
    }

    for proc_decl in &boogie.procs {
        if let Some(&cached_rlim) = tier2_hits.get(&proc_decl.name) {
            verified_count += 1;
            log_members.push(build_cached_log_member(
                proc_decl,
                cached_rlim,
                sources,
                opts,
                &to_log_span,
            ));
            continue;
        }
        let Some(vc_idxs) = dirty_by_proc.remove(proc_decl.name.as_str()) else {
            continue;
        };
        for vc_idx in vc_idxs {
            let vc = &vcs[vc_idx];
            let res = &report.results[vc_idx];
            let assertions_desc: Vec<String> = vc
                .assertions
                .iter()
                .map(|a| format_assert_desc(a, sources))
                .collect();

            let outcome = match res.status {
                Z3Status::Unsat => {
                    verified_count += 1;
                    LogMemberOutcome::Correct
                }
                Z3Status::Sat => {
                    let mut vc_errors = 0_usize;
                    let indices: Vec<usize> = if res.failing_assertions.is_empty() {
                        (0..vc.assertions.len().min(1)).collect()
                    } else {
                        res.failing_assertions.clone()
                    };
                    for idx in indices {
                        if let Some(meta) = vc.assertions.get(idx) {
                            vc_errors += 1;
                            let mut diag = Diagnostic::error(meta.span, meta.message.clone());
                            if let Some(rel) = meta.related {
                                let rel_msg = meta
                                    .related_message
                                    .as_deref()
                                    .unwrap_or("this proposition could not be proved");
                                diag = diag.with_related(rel, rel_msg);
                            }
                            let rendered = diag.render(
                                sources,
                                opts.use_basename_for_filename,
                                opts.show_snippets,
                            );
                            let _ = diag_out.write_all(rendered.as_bytes());
                        }
                    }
                    if vc_errors == 0 {
                        vc_errors = 1;
                        let diag = Diagnostic::error(vc.span, "verification failed");
                        let _ = diag_out.write_all(
                            diag.render(
                                sources,
                                opts.use_basename_for_filename,
                                opts.show_snippets,
                            )
                            .as_bytes(),
                        );
                    }
                    error_count += vc_errors;
                    if opts.extract_counterexample
                        && let Some(ce) = &res.counterexample
                    {
                        let _ = diag_out.write_all(ce.as_bytes());
                    }
                    LogMemberOutcome::Errors
                }
                Z3Status::TimedOut => {
                    timeout_count += 1;
                    let secs = vc.time_limit.or(opts.verification_time_limit).unwrap_or(30);
                    let msg = format!(
                        "Verification of '{}' timed out after {secs} seconds. (the limit can be increased using --verification-time-limit)",
                        vc.member_name
                    );
                    let diag = Diagnostic::error(vc.span, msg);
                    let _ = diag_out.write_all(
                        diag.render(sources, opts.use_basename_for_filename, opts.show_snippets)
                            .as_bytes(),
                    );
                    LogMemberOutcome::TimedOut
                }
                Z3Status::OutOfResource => {
                    out_of_resource_count += 1;
                    let msg = format!("Verification out of resource ({})", vc.member_name);
                    let diag = Diagnostic::error(vc.span, msg);
                    let _ = diag_out.write_all(
                        diag.render(sources, opts.use_basename_for_filename, opts.show_snippets)
                            .as_bytes(),
                    );
                    LogMemberOutcome::OutOfResource
                }
                Z3Status::Unknown => {
                    error_count += 1;
                    let msg = res
                        .error_detail
                        .clone()
                        .unwrap_or_else(|| "Verification inconclusive".to_owned());
                    let diag = Diagnostic::error(vc.span, msg);
                    let _ = diag_out.write_all(
                        diag.render(sources, opts.use_basename_for_filename, opts.show_snippets)
                            .as_bytes(),
                    );
                    LogMemberOutcome::Inconclusive
                }
            };

            let failed_indices: HashSet<usize> = if res.status == Z3Status::Sat {
                if res.failing_assertions.is_empty() {
                    (0..vc.assertions.len().min(1)).collect()
                } else {
                    res.failing_assertions.iter().copied().collect()
                }
            } else {
                HashSet::new()
            };
            let assertion_details: Vec<LogAssertionDetail> = vc
                .assertions
                .iter()
                .enumerate()
                .map(|(idx, a)| {
                    let sp = to_log_span(a.span).unwrap_or_else(|| LogSpan {
                        file: "<unknown>".to_owned(),
                        line: 1,
                        column: 1,
                    });
                    LogAssertionDetail {
                        file: sp.file,
                        line: sp.line,
                        column: sp.column,
                        message: a.message.clone(),
                        failed: failed_indices.contains(&idx),
                        related: a.related.and_then(&to_log_span),
                        related_message: a.related_message.clone(),
                    }
                })
                .collect();
            let member_span = to_log_span(vc.span);
            let member_ce = if res.status == Z3Status::Sat {
                res.counterexample.clone().map(LogCounterexample::from_raw)
            } else {
                None
            };

            log_members.push(LogMemberResult {
                name: vc.member_name.clone(),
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

    if let Some(out_logs) = captured_logs {
        out_logs.extend(log_members);
    }

    let _ = summary_out.write_all(
        format_verify_summary_full(
            verified_count,
            error_count,
            timeout_count,
            out_of_resource_count,
        )
        .as_bytes(),
    );
    if error_count == 0 && timeout_count == 0 && out_of_resource_count == 0 {
        ExitValue::Success
    } else {
        ExitValue::VerificationError
    }
}

fn finalize_solve_report(results: Vec<Option<VcSolveResult>>) -> SolveReport {
    let mut overall = SolverVerdict::Unsat;
    let finalized: Vec<VcSolveResult> = results
        .into_iter()
        .enumerate()
        .map(|(idx, opt)| {
            let item = opt.unwrap_or_else(|| VcSolveResult {
                vc_index: idx,
                status: Z3Status::Unknown,
                failing_assertions: Vec::new(),
                duration_micros: 0,
                resource_count: 0,
                error_detail: Some("missing VC result".to_owned()),
                counterexample: None,
            });
            match item.status {
                Z3Status::Unsat => {}
                Z3Status::Sat => overall = SolverVerdict::Sat,
                Z3Status::TimedOut | Z3Status::OutOfResource | Z3Status::Unknown => {
                    if overall == SolverVerdict::Unsat {
                        overall = SolverVerdict::Unknown;
                    }
                }
            }
            item
        })
        .collect();
    SolveReport {
        verdict: overall,
        results: finalized,
    }
}

fn format_assert_desc(a: &AssertMeta, sources: &SourceMap) -> String {
    sources.get(a.span.file).map_or_else(
        || a.message.clone(),
        |f| {
            let lc = f.line_col(a.span.start);
            format!(
                "{}({},{}): {}",
                f.basename(),
                lc.line,
                lc.col_one_based,
                a.message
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
            BoogieCmd::Block(inner) | BoogieCmd::LoopScope { body: inner, .. } => {
                collect_proc_asserts(inner, out);
            }
            BoogieCmd::Label(_, inner) => {
                collect_proc_asserts(std::slice::from_ref(inner.as_ref()), out);
            }
            BoogieCmd::Assume(_)
            | BoogieCmd::Assign(_)
            | BoogieCmd::Havoc(_)
            | BoogieCmd::Return
            | BoogieCmd::Break(_)
            | BoogieCmd::Continue(_)
            | BoogieCmd::ContinueTarget => {}
        }
    }
}

fn build_cached_log_member(
    proc_decl: &BoogieProc,
    cached_rlim: u64,
    sources: &SourceMap,
    opts: &DafnyOptions,
    to_log_span: &impl Fn(Span) -> Option<LogSpan>,
) -> LogMemberResult {
    let _ = opts;
    let mut asserts = Vec::new();
    collect_proc_asserts(&proc_decl.body, &mut asserts);
    let assertions_desc: Vec<String> = asserts
        .iter()
        .map(|a| format_assert_desc(a, sources))
        .collect();
    let assertion_details: Vec<LogAssertionDetail> = asserts
        .iter()
        .map(|a| {
            let sp = to_log_span(a.span).unwrap_or_else(|| LogSpan {
                file: "<unknown>".to_owned(),
                line: 1,
                column: 1,
            });
            LogAssertionDetail {
                file: sp.file,
                line: sp.line,
                column: sp.column,
                message: a.message.clone(),
                failed: false,
                related: a.related.and_then(to_log_span),
                related_message: a.related_message.clone(),
            }
        })
        .collect();
    LogMemberResult {
        name: proc_decl.member_name.clone(),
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
        let wanted_ids: HashSet<usize> = assert_idx_by_id.keys().copied().collect();
        let iso_vcs: Vec<VerificationCondition> =
            generate_isolated_vcs_for_proc(boogie, proc_name, &iso_opts)
                .into_iter()
                .filter(|ivc| ivc.assertions.iter().any(|a| wanted_ids.contains(&a.id)))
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
