use std::io::{self, Read as _};
use std::path::PathBuf;

use bayleaf_boogie::translate_to_boogie;
use bayleaf_core::{
    DafnyOptions, ExitValue, LogFormatKind, LogMemberOutcome, LogMemberResult, SourceFile,
    SourceMap, format_resolve_error_summary, write_csv_log, write_text_log, write_trx_log,
};
use bayleaf_resolve::resolve_units;
use bayleaf_rewrite::rewrite_program;
use bayleaf_smt::{Z3Status, solve_vcs_detailed};
use bayleaf_syntax::load_program_with_includes;
use bayleaf_vc::generate_vcs;

#[derive(Debug, Clone)]
struct VcAggregate {
    name: String,
    kind: &'static str,
    assertions: Vec<String>,
    pass_count: usize,
    fail_count: usize,
    min_micros: u64,
    max_micros: u64,
    total_micros: u64,
    min_rlimit: u64,
    max_rlimit: u64,
    total_rlimit: u64,
    worst_outcome: LogMemberOutcome,
}

impl VcAggregate {
    fn new(name: String, kind: &'static str, assertions: Vec<String>) -> Self {
        Self {
            name,
            kind,
            assertions,
            pass_count: 0,
            fail_count: 0,
            min_micros: u64::MAX,
            max_micros: 0,
            total_micros: 0,
            min_rlimit: u64::MAX,
            max_rlimit: 0,
            total_rlimit: 0,
            worst_outcome: LogMemberOutcome::Correct,
        }
    }

    fn record(&mut self, status: Z3Status, micros: u64, rlimit: u64) {
        self.min_micros = self.min_micros.min(micros);
        self.max_micros = self.max_micros.max(micros);
        self.total_micros = self.total_micros.saturating_add(micros);
        self.min_rlimit = self.min_rlimit.min(rlimit);
        self.max_rlimit = self.max_rlimit.max(rlimit);
        self.total_rlimit = self.total_rlimit.saturating_add(rlimit);

        let outcome = match status {
            Z3Status::Unsat => {
                self.pass_count += 1;
                LogMemberOutcome::Correct
            }
            Z3Status::Sat => {
                self.fail_count += 1;
                LogMemberOutcome::Errors
            }
            Z3Status::TimedOut => {
                self.fail_count += 1;
                LogMemberOutcome::TimedOut
            }
            Z3Status::OutOfResource => {
                self.fail_count += 1;
                LogMemberOutcome::OutOfResource
            }
            Z3Status::Unknown => {
                self.fail_count += 1;
                LogMemberOutcome::Inconclusive
            }
        };
        if outcome != LogMemberOutcome::Correct {
            self.worst_outcome = outcome;
        }
    }
}

/// Run `bayleaf measure-complexity` across multiple solver seeds/iterations.
#[allow(clippy::too_many_lines)]
pub fn run_measure_complexity(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    if let Err(cli_err) = opts.validate() {
        let _ = stdout.write_all(cli_err.message.as_bytes());
        return cli_err.exit;
    }

    if opts.inputs.is_empty() && !opts.stdin && stdin_override.is_none() {
        let _ = writeln!(stdout, "CLI: Error: No input files were specified.");
        return ExitValue::PreprocessingError;
    }

    let stdin_text = if let Some(s) = stdin_override {
        Some(s)
    } else if opts.stdin {
        let mut buf = String::new();
        if let Err(err) = io::stdin().read_to_string(&mut buf) {
            let _ = writeln!(stdout, "Error reading stdin: {err}");
            return ExitValue::PreprocessingError;
        }
        Some(buf)
    } else {
        None
    };

    let mut sources = SourceMap::new();
    let loaded = load_program_with_includes(&mut sources, &opts.inputs, stdin_text, opts);
    let primary_basename = sources
        .files()
        .first()
        .map_or_else(|| "<input>".to_owned(), SourceFile::basename);

    if !loaded.diagnostics.is_empty() {
        for diag in &loaded.diagnostics {
            let rendered =
                diag.render(&sources, opts.use_basename_for_filename, opts.show_snippets);
            let _ = stdout.write_all(rendered.as_bytes());
        }
        return loaded.exit_override.unwrap_or(ExitValue::DafnyError);
    }

    let resolved = match resolve_units(&loaded.units, opts) {
        Ok(r) => r,
        Err(diags) => {
            for diag in &diags {
                let rendered =
                    diag.render(&sources, opts.use_basename_for_filename, opts.show_snippets);
                let _ = stdout.write_all(rendered.as_bytes());
            }
            let _ = stdout
                .write_all(format_resolve_error_summary(diags.len(), &primary_basename).as_bytes());
            return ExitValue::DafnyError;
        }
    };

    let rewritten = match rewrite_program(&resolved, opts) {
        Ok(r) => r,
        Err(diags) => {
            for diag in &diags {
                let rendered =
                    diag.render(&sources, opts.use_basename_for_filename, opts.show_snippets);
                let _ = stdout.write_all(rendered.as_bytes());
            }
            return ExitValue::DafnyError;
        }
    };

    let boogie = translate_to_boogie(&rewritten, opts);
    let iterations = opts.iterations.max(1);
    let base_seed = opts.random_seed.unwrap_or(0);
    let mut stats: Vec<VcAggregate> = Vec::new();

    for iter_idx in 0..iterations {
        let mut iter_opts = opts.clone();
        iter_opts.no_cache = true;
        iter_opts.random_seed = Some(base_seed.wrapping_add(iter_idx as u64));

        let vcs = generate_vcs(&boogie, &iter_opts, &sources);
        if stats.is_empty() {
            for vc in &vcs {
                let assertions = vc.assertions.iter().map(|a| a.message.clone()).collect();
                stats.push(VcAggregate::new(
                    vc.member_name.clone(),
                    vc.kind,
                    assertions,
                ));
            }
        }
        let report = solve_vcs_detailed(&vcs, &iter_opts);
        for (vc_idx, res) in report.results.iter().enumerate() {
            if let Some(entry) = stats.get_mut(vc_idx) {
                entry.record(res.status, res.duration_micros, res.resource_count);
            }
        }
    }

    report_and_finish(&stats, iterations, &primary_basename, opts, stdout)
}

fn report_and_finish(
    stats: &[VcAggregate],
    iterations: usize,
    primary_basename: &str,
    opts: &DafnyOptions,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let iter_u64 = u64::try_from(iterations).unwrap_or(1).max(1);
    let _ = writeln!(stdout, "Complexity report ({iterations} iterations):");

    let mut failed = false;
    let mut log_members = Vec::with_capacity(stats.len());

    for entry in stats {
        let min_ms = entry.min_micros / 1000;
        let max_ms = entry.max_micros / 1000;
        let mean_ms = (entry.total_micros / iter_u64) / 1000;
        let mean_rl = entry.total_rlimit / iter_u64;
        let _ = writeln!(
            stdout,
            "  {} ({}): passed {}/{iterations}, time min={min_ms}ms mean={mean_ms}ms max={max_ms}ms, rlimit min={} mean={mean_rl} max={}",
            entry.name, entry.kind, entry.pass_count, entry.min_rlimit, entry.max_rlimit,
        );
        if entry.fail_count > 0 {
            failed = true;
        }
        if let Some(limit) = opts.max_resource_count
            && entry.max_rlimit > limit
        {
            failed = true;
            let _ = writeln!(
                stdout,
                "Error: {} exceeded --max-resource-count ({} > {limit})",
                entry.name, entry.max_rlimit
            );
        }

        log_members.push(LogMemberResult {
            name: entry.name.clone(),
            kind: entry.kind.to_owned(),
            outcome: entry.worst_outcome,
            duration_micros: entry.max_micros,
            resource_count: entry.max_rlimit,
            assertions: entry.assertions.clone(),
        });
    }

    for spec in &opts.log_format {
        let default_ext = match spec.kind {
            LogFormatKind::Text => "txt",
            LogFormatKind::Csv => "csv",
            LogFormatKind::Trx => "trx",
        };
        let path = spec
            .log_file_name
            .clone()
            .unwrap_or_else(|| PathBuf::from(format!("{primary_basename}.{default_ext}")));
        let _ = match spec.kind {
            LogFormatKind::Text => write_text_log(&path, &log_members),
            LogFormatKind::Csv => write_csv_log(&path, &log_members),
            LogFormatKind::Trx => write_trx_log(&path, &log_members),
        };
    }

    if failed {
        ExitValue::VerificationError
    } else {
        ExitValue::Success
    }
}
