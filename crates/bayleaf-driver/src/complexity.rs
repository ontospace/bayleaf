use std::io;

use bayleaf_boogie::translate_to_boogie;
use bayleaf_core::{DafnyOptions, ExitValue, LogMemberOutcome, LogMemberResult};
use bayleaf_rewrite::rewrite_program;
use bayleaf_smt::{Z3Status, solve_vcs_detailed};
use bayleaf_vc::{VerificationCondition, generate_vcs};

use crate::pipeline::{load_and_parse, resolve_loaded, write_log_formats};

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

    const fn sample_count(&self) -> usize {
        self.pass_count + self.fail_count
    }
}

/// Run `bayleaf measure-complexity` across multiple solver seeds/iterations.
pub fn run_measure_complexity(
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

    let rewritten = rewrite_program(&resolved, opts);
    let boogie = translate_to_boogie(&rewritten, opts);

    let mut base_vc_opts = opts.clone();
    base_vc_opts.no_cache = true;
    base_vc_opts.random_seed = None;
    let base_vcs = generate_vcs(&boogie, &base_vc_opts, &program.sources);

    let mut stats: Vec<VcAggregate> = base_vcs
        .iter()
        .map(|vc| {
            let assertions = vc.assertions.iter().map(|a| a.message.clone()).collect();
            VcAggregate::new(vc.member_name.clone(), vc.kind, assertions)
        })
        .collect();

    let iterations = opts.iterations.max(1);
    let base_seed = opts.random_seed.unwrap_or(0);

    for iter_idx in 0..iterations {
        let seed = base_seed.wrapping_add(iter_idx as u64);
        let mut iter_opts = opts.clone();
        iter_opts.no_cache = true;
        iter_opts.random_seed = Some(seed);

        let iter_vcs: Vec<VerificationCondition> =
            base_vcs.iter().map(|vc| with_seed(vc, seed)).collect();
        let report = solve_vcs_detailed(&iter_vcs, &iter_opts);
        for (vc_idx, res) in report.results.iter().enumerate() {
            if let Some(entry) = stats.get_mut(vc_idx) {
                entry.record(res.status, res.duration_micros, res.resource_count);
            }
        }
    }

    report_and_finish(&stats, iterations, &program.primary_basename, opts, stdout)
}

fn with_seed(vc: &VerificationCondition, seed: u64) -> VerificationCondition {
    const PRINT_SUCCESS_FALSE: &str = "(set-option :print-success false)\n";
    let seed_line = format!("(set-option :smt.random_seed {seed})\n");
    let smt2 = if vc.smt2.starts_with(PRINT_SUCCESS_FALSE) {
        vc.smt2.replacen(
            PRINT_SUCCESS_FALSE,
            &format!("{PRINT_SUCCESS_FALSE}{seed_line}"),
            1,
        )
    } else {
        format!("{seed_line}{}", vc.smt2)
    };
    VerificationCondition { smt2, ..vc.clone() }
}

fn report_and_finish(
    stats: &[VcAggregate],
    iterations: usize,
    primary_basename: &str,
    opts: &DafnyOptions,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let _ = writeln!(stdout, "Complexity report ({iterations} iterations):");

    let mut failed = false;
    let mut log_members = Vec::with_capacity(stats.len());

    for entry in stats {
        let samples = entry.sample_count();
        let denom = u64::try_from(samples).unwrap_or(1).max(1);
        let (min_ms, min_rl) = if samples == 0 {
            (0, 0)
        } else {
            (entry.min_micros / 1000, entry.min_rlimit)
        };
        let max_ms = entry.max_micros / 1000;
        let mean_ms = (entry.total_micros / denom) / 1000;
        let mean_rl = entry.total_rlimit / denom;
        let _ = writeln!(
            stdout,
            "  {} ({}): passed {}/{iterations}, time min={min_ms}ms mean={mean_ms}ms max={max_ms}ms, rlimit min={min_rl} mean={mean_rl} max={}",
            entry.name, entry.kind, entry.pass_count, entry.max_rlimit,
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
            span: None,
            assertion_details: Vec::new(),
            counterexample: None,
        });
    }

    if let Err(exit) = write_log_formats(opts, primary_basename, &log_members, stdout) {
        return exit;
    }

    if failed {
        ExitValue::VerificationError
    } else {
        ExitValue::Success
    }
}
