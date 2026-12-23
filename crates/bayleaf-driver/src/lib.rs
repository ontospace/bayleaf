mod audit;
mod codegen;
mod complexity;
mod experimental;
mod format;
mod pipeline;

pub use format::format_dafny_source;

use std::collections::{HashMap, HashSet};
use std::io::{self, Write};
use std::sync::atomic::{AtomicBool, Ordering};

use bayleaf_boogie::{BoogieProgram, format_boogie_program, translate_to_boogie};
use bayleaf_core::{
    Command, DafnyOptions, Diagnostic, ExitValue, LogAssertionDetail, LogCounterexample,
    LogMemberOutcome, LogMemberResult, LogSpan, SourceMap, Span, format_resolve_success_summary,
    format_verify_summary, format_verify_summary_full, parse_cli_args,
};
use bayleaf_rewrite::rewrite_program;
use bayleaf_smt::{
    SolveReport, SolverVerdict, VcSolveResult, Z3Status, can_use_ast_path, solve_vc_batches_ast,
    solve_vcs_detailed, solve_vcs_detailed_ast,
};
use bayleaf_vc::{
    VerificationCondition, generate_isolated_vcs_for_proc, prepare_vcs_batched,
    prepare_vcs_batched_for_ast,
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

fn run_resolve_or_verify(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let prof = profile_enabled();
    let t_total = Instant::now();
    let program = match load_and_parse(opts, stdin_override, stdout, "<input>") {
        Ok(p) => p,
        Err(exit) => return exit,
    };
    let load_parse_us = if prof {
        t_total.elapsed().as_micros()
    } else {
        0
    };

    let t_resolve = Instant::now();
    let resolved = match resolve_loaded(&program, opts, stdout) {
        Ok(r) => r,
        Err(exit) => return exit,
    };
    let resolve_us = if prof {
        t_resolve.elapsed().as_micros()
    } else {
        0
    };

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

    let exit = verify_rewritten_program_profiled(
        &rewritten,
        &program.sources,
        &program.primary_basename,
        opts,
        stdout,
        false,
        prof.then_some((t_total, load_parse_us, resolve_us, rewrite_us)),
    );
    let final_exit = if exit == ExitValue::Success && has_warnings && !opts.allow_warnings {
        let _ = stdout.write_all(
            b"Compilation failed because warnings were found and --allow-warnings is false\n",
        );
        ExitValue::DafnyError
    } else {
        exit
    };
    if EXIT_WHEN_VERIFY_DONE.load(Ordering::Relaxed) {
        let _ = stdout.flush();
        std::process::exit(final_exit as i32);
    }
    final_exit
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
    let t_boogie = Instant::now();
    let boogie = translate_to_boogie(rewritten, opts);
    let boogie_us = prof_hdr.map_or(0, |_| t_boogie.elapsed().as_micros());
    if let Some(bprint_path) = &opts.bprint
        && let Err(err) = write_file_creating_parents(bprint_path, &format_boogie_program(&boogie))
    {
        let _ = writeln!(
            stdout,
            "Error writing bprint file '{}': {err}",
            bprint_path.display()
        );
        return ExitValue::PreprocessingError;
    }

    let t_vc = Instant::now();
    let use_ast_prep = can_use_ast_path(opts) && opts.no_cache;
    let mut prepared = if use_ast_prep {
        prepare_vcs_batched_for_ast(&boogie, opts, sources)
    } else {
        prepare_vcs_batched(&boogie, opts, sources)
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
    let fallback_count: usize;
    let mut batch_solve_us = 0_u128;
    let mut fallback_solve_us = 0_u128;
    let mut report = if prepared.batches.is_empty() {
        let t_fb = Instant::now();
        let r = if use_ast_prep && !prepared.vcs.is_empty() {
            let all_idxs: Vec<usize> = (0..prepared.vcs.len()).collect();
            let ast_out = solve_vcs_detailed_ast(&prepared, &all_idxs, opts);
            ast_vc_ok = ast_out.ast_ok;
            ast_vc_fb = ast_out.ast_fallback;
            let mut results: Vec<Option<VcSolveResult>> = ast_out.results;
            let mut smt_idxs: Vec<usize> = Vec::new();
            for (idx, opt) in results.iter().enumerate() {
                if opt.is_none() {
                    prepared.materialize_vc_smt2(idx, opts);
                    smt_idxs.push(idx);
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
        } else {
            solve_vcs_detailed(&prepared.vcs, opts)
        };
        fallback_solve_us = prof_hdr.map_or(0, |_| t_fb.elapsed().as_micros());
        fallback_count = num_vcs;
        r
    } else {
        // Partition out solo batches so they go straight to single-pass eval_vc_ast
        // instead of burning a throwaway 400ms batch check first.
        let mut multi_batches = Vec::new();
        let mut solo_indices: Vec<usize> = Vec::new();
        for batch in std::mem::take(&mut prepared.batches) {
            if batch.vc_indices.len() == 1 {
                solo_indices.push(batch.vc_indices[0]);
            } else {
                multi_batches.push(batch);
            }
        }
        prepared.batches = multi_batches;
        let t_b = Instant::now();
        let mut results: Vec<Option<VcSolveResult>> = vec![None; prepared.vcs.len()];
        let mut fallback_indices: Vec<usize> = solo_indices;
        if !prepared.batches.is_empty() {
            let ast_batch = solve_vc_batches_ast(&prepared, opts);
            batch_solve_us = prof_hdr.map_or(0, |_| t_b.elapsed().as_micros());
            ast_batch_ok = ast_batch.ast_ok;
            ast_batch_fb = ast_batch.ast_fallback;
            let batches = std::mem::take(&mut prepared.batches);
            for (batch, bres) in batches.iter().zip(ast_batch.results) {
                if bres.status == Z3Status::Unsat {
                    batch_unsat_count += 1;
                    let n = u64::try_from(batch.vc_indices.len().max(1)).unwrap_or(1);
                    for &vc_idx in &batch.vc_indices {
                        results[vc_idx] = Some(VcSolveResult {
                            vc_index: vc_idx,
                            status: Z3Status::Unsat,
                            failing_assertions: Vec::new(),
                            duration_micros: bres.duration_micros / n,
                            resource_count: bres.resource_count / n,
                            error_detail: None,
                            counterexample: None,
                        });
                    }
                } else {
                    fallback_indices.extend_from_slice(&batch.vc_indices);
                }
            }
        }
        fallback_count = fallback_indices.len();
        if !fallback_indices.is_empty() {
            let t_fallback = Instant::now();
            let ast_fb = solve_vcs_detailed_ast(&prepared, &fallback_indices, opts);
            ast_vc_ok = ast_fb.ast_ok;
            ast_vc_fb = ast_fb.ast_fallback;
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
    };
    let vcs = prepared.vcs;
    retry_timed_out_large_vcs_isolated(&boogie, &vcs, &mut report.results, opts);
    if let Some((t_total, load_parse_us, resolve_us, rewrite_us)) = prof_hdr {
        let total_us = t_total.elapsed().as_micros();
        eprintln!(
            "{{\"profile\":\"bayleaf\",\"load_parse_us\":{load_parse_us},\"resolve_us\":{resolve_us},\"rewrite_us\":{rewrite_us},\"boogie_us\":{boogie_us},\"vc_prepare_us\":{vc_prepare_us},\"batch_solve_us\":{batch_solve_us},\"fallback_solve_us\":{fallback_solve_us},\"total_us\":{total_us},\"procs\":{},\"vcs\":{num_vcs},\"batches\":{num_batches},\"batch_unsat\":{batch_unsat_count},\"fallback_vcs\":{fallback_count},\"shared_bytes\":{shared_bytes},\"shared_decls\":{shared_decls_count},\"ast_batch_ok\":{ast_batch_ok},\"ast_batch_fb\":{ast_batch_fb},\"ast_vc_ok\":{ast_vc_ok},\"ast_vc_fb\":{ast_vc_fb}}}",
            boogie.procs.len()
        );
    }

    let mut verified_count = 0_usize;
    let mut error_count = 0_usize;
    let mut timeout_count = 0_usize;
    let mut out_of_resource_count = 0_usize;
    let mut log_members = Vec::with_capacity(vcs.len());

    for (vc, res) in vcs.iter().zip(report.results.iter()) {
        let assertions_desc: Vec<String> = vc
            .assertions
            .iter()
            .map(|a| {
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
            })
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
                        let _ = stdout.write_all(rendered.as_bytes());
                    }
                }
                if vc_errors == 0 {
                    vc_errors = 1;
                    let diag = Diagnostic::error(vc.span, "verification failed");
                    let _ = stdout.write_all(
                        diag.render(sources, opts.use_basename_for_filename, opts.show_snippets)
                            .as_bytes(),
                    );
                }
                error_count += vc_errors;
                if opts.extract_counterexample
                    && let Some(ce) = &res.counterexample
                {
                    let _ = stdout.write_all(ce.as_bytes());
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
                let _ = stdout.write_all(
                    diag.render(sources, opts.use_basename_for_filename, opts.show_snippets)
                        .as_bytes(),
                );
                LogMemberOutcome::TimedOut
            }
            Z3Status::OutOfResource => {
                out_of_resource_count += 1;
                let msg = format!("Verification out of resource ({})", vc.member_name);
                let diag = Diagnostic::error(vc.span, msg);
                let _ = stdout.write_all(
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
                let _ = stdout.write_all(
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
                    related: a.related.and_then(to_log_span),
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

    if let Err(exit) = write_log_formats(opts, primary_basename, &log_members, stdout) {
        return exit;
    }

    let _ = stdout.write_all(
        format_verify_summary_full(
            verified_count,
            error_count,
            timeout_count,
            out_of_resource_count,
        )
        .as_bytes(),
    );
    let exit = if error_count == 0 && timeout_count == 0 && out_of_resource_count == 0 {
        ExitValue::Success
    } else {
        ExitValue::VerificationError
    };
    if exit_when_done {
        let _ = stdout.flush();
        std::process::exit(exit as i32);
    }
    exit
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
