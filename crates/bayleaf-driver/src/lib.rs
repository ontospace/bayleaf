mod audit;
mod codegen;
mod complexity;
mod experimental;
mod format;
mod pipeline;

pub use format::format_dafny_source;

use std::io::{self, Write};

use bayleaf_boogie::{format_boogie_program, translate_to_boogie};
use bayleaf_core::{
    Command, DafnyOptions, Diagnostic, ExitValue, LogMemberOutcome, LogMemberResult, SourceMap,
    format_resolve_success_summary, format_verify_summary, parse_cli_args,
};
use bayleaf_rewrite::rewrite_program;
use bayleaf_smt::{Z3Status, solve_vcs_detailed};
use bayleaf_vc::generate_vcs;

use pipeline::{
    load_and_parse, resolve_loaded, validate_options, write_file_creating_parents,
    write_log_formats,
};

const DAFNY_COMPAT_VERSION: &str = "4.11.0";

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

fn run_resolve_or_verify(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let program = match load_and_parse(opts, stdin_override, stdout, "<input>") {
        Ok(p) => p,
        Err(exit) => return exit,
    };

    let resolved = match resolve_loaded(&program, opts, stdout) {
        Ok(r) => r,
        Err(exit) => return exit,
    };

    if opts.command == Command::Resolve {
        let _ = stdout.write_all(format_resolve_success_summary().as_bytes());
        return ExitValue::Success;
    }

    if opts.no_verify {
        let _ = stdout.write_all(format_verify_summary(0, 0).as_bytes());
        return ExitValue::Success;
    }

    let rewritten = rewrite_program(&resolved, opts);

    verify_rewritten_program(
        &rewritten,
        &program.sources,
        &program.primary_basename,
        opts,
        stdout,
    )
}

#[allow(clippy::too_many_lines)]
pub(crate) fn verify_rewritten_program(
    rewritten: &bayleaf_rewrite::RewrittenProgram,
    sources: &SourceMap,
    primary_basename: &str,
    opts: &DafnyOptions,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let boogie = translate_to_boogie(rewritten, opts);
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

    let vcs = generate_vcs(&boogie, opts, sources);
    let report = solve_vcs_detailed(&vcs, opts);

    let mut verified_count = 0_usize;
    let mut error_count = 0_usize;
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
                            diag = diag.with_related(rel, "related location");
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
                error_count += 1;
                let diag = Diagnostic::error(vc.span, "Verification timed out");
                let _ = stdout.write_all(
                    diag.render(sources, opts.use_basename_for_filename, opts.show_snippets)
                        .as_bytes(),
                );
                LogMemberOutcome::TimedOut
            }
            Z3Status::OutOfResource => {
                error_count += 1;
                let diag = Diagnostic::error(vc.span, "Verification out of resource");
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

        log_members.push(LogMemberResult {
            name: vc.member_name.clone(),
            kind: vc.kind.to_owned(),
            outcome,
            duration_micros: res.duration_micros,
            resource_count: res.resource_count,
            assertions: assertions_desc,
        });
    }

    if let Err(exit) = write_log_formats(opts, primary_basename, &log_members, stdout) {
        return exit;
    }

    let _ = stdout.write_all(format_verify_summary(verified_count, error_count).as_bytes());
    if error_count == 0 {
        ExitValue::Success
    } else {
        ExitValue::VerificationError
    }
}
