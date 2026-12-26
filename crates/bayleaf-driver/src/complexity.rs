//! `measure-complexity`: verifies the program with a number of random seeds.

use std::io;

use bayleaf_core::{DafnyOptions, ExitValue, LogMemberResult, LogSpan, SourceMap};
use bayleaf_rewrite::rewrite_program;

use crate::inputs::write_option_message;
use crate::pipeline::{load_and_parse, resolve_loaded, write_log_formats};
use crate::task_names::name_offset;
use crate::{WARNINGS_FAILED_MSG, verify_collecting_logs};

/// Run `bayleaf measure-complexity` across multiple solver seeds.
pub fn run_measure_complexity(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let program = match load_and_parse(opts, stdin_override, stdout, "<input>") {
        Ok(p) => p,
        Err(exit) => return exit,
    };
    let resolved = resolve_loaded(&program, opts, stdout);
    if let Some(message) = &opts.log_format_error {
        write_option_message(message, true, opts, stdout);
    }
    let resolved = match resolved {
        Ok(r) => r,
        Err(_) if opts.log_format_error.is_some() => return ExitValue::VerificationError,
        Err(exit) => return exit,
    };
    let rewritten = rewrite_program(&resolved, opts);

    let mut opts = opts.clone();
    opts.no_cache = true;
    let mut seed = opts.random_seed.unwrap_or(0);
    let mut seeds = SeededRandom::new(seed);
    let mut members: Vec<LogMemberResult> = Vec::new();
    let mut exit = if opts.log_format_error.is_some() {
        ExitValue::VerificationError
    } else {
        ExitValue::Success
    };
    for mutation in 1..=opts.iterations {
        let _ = writeln!(
            stdout,
            "Starting verification of mutation {mutation}/{} with seed {seed}",
            opts.iterations
        );
        opts.random_seed = (seed != 0).then_some(seed);
        let (result, _, logs) =
            verify_collecting_logs(&rewritten, &program.sources, &opts, stdout, None);
        // Dafny has no task for a member without assertions.
        members.extend(logs.into_iter().filter(|m| !m.assertions.is_empty()));
        if exit == ExitValue::Success {
            exit = result;
        }
        seed = seeds.next();
    }

    report_resources(&members, &program.sources, &opts, stdout);
    if let Err(log_exit) = write_log_formats(&opts, &members, stdout) {
        return log_exit;
    }
    if let Some(limit) = opts.max_resource_count {
        for m in members.iter().filter(|m| m.resource_count > limit) {
            let _ = writeln!(
                stdout,
                "Error: {} exceeded --max-resource-count ({} > {limit})",
                m.name, m.resource_count
            );
            exit = ExitValue::VerificationError;
        }
    }
    let has_warnings =
        opts.has_project_warning || !opts.cli_warnings.is_empty() || !resolved.warnings.is_empty();
    if exit == ExitValue::Success && has_warnings && !opts.allow_warnings {
        let _ = stdout.write_all(WARNINGS_FAILED_MSG);
        return ExitValue::DafnyError;
    }
    exit
}

fn report_resources(
    members: &[LogMemberResult],
    sources: &SourceMap,
    opts: &DafnyOptions,
    stdout: &mut impl io::Write,
) {
    let total: u64 = members.iter().map(|m| m.resource_count).sum();
    let _ = writeln!(stdout, "The total consumed resources are {total}");
    let amount = opts.worst_amount;
    let _ = writeln!(
        stdout,
        "The most demanding {amount} verification tasks consumed these resources:"
    );
    let mut worst: Vec<(&LogMemberResult, bool)> = members
        .chunk_by(LogMemberResult::is_same_scope)
        .flat_map(|scope| {
            scope
                .iter()
                .map(|m| (m, scope.len() > 1 || opts.isolate_assertions))
        })
        .collect();
    worst.sort_by_key(|(m, _)| std::cmp::Reverse(m.resource_count));
    for (m, is_batch) in worst.into_iter().take(amount) {
        // The position of a batch with one assertion is that of the assertion.
        let (file, line, column) = match (m.assertion_details.as_slice(), &m.span) {
            ([a], _) if is_batch => (a.file.as_str(), a.line, a.column),
            (_, Some(span)) => {
                let (line, column) = name_position(m, span, sources, opts);
                (span.file.as_str(), line, column)
            }
            _ => continue,
        };
        // Here Dafny counts columns from 0, as in its messages.
        let column = column.saturating_sub(1);
        let _ = writeln!(stdout, "{file}({line},{column}): {}", m.resource_count);
    }
}

/// The line and the column of the name of a member. `span` is its declaration.
fn name_position(
    m: &LogMemberResult,
    span: &LogSpan,
    sources: &SourceMap,
    opts: &DafnyOptions,
) -> (usize, usize) {
    let use_basename = opts.use_basename_for_filename;
    let file = (sources.files().iter()).find(|f| f.display_path(use_basename) == span.file);
    file.map_or((span.line, span.column), |file| {
        let mut starts = (0..).take(file.text.len());
        let start = starts.find(|at| {
            let position = file.line_col(*at);
            (position.line as usize, position.col_one_based as usize) == (span.line, span.column)
        });
        let position = file.line_col(name_offset(file, start.unwrap_or(0), &m.name));
        (position.line as usize, position.col_one_based as usize)
    })
}

/// `System.Random` of .NET with a seed, which gives the seeds after the first one.
struct SeededRandom {
    values: [i32; 56],
    next: usize,
    next_partner: usize,
}

impl SeededRandom {
    fn new(seed: u64) -> Self {
        #[allow(clippy::cast_possible_truncation, clippy::cast_possible_wrap)]
        let seed = seed as u32 as i32;
        let positive = |value: i32| {
            if value < 0 {
                value.wrapping_add(i32::MAX)
            } else {
                value
            }
        };
        let mut values = [0_i32; 56];
        let mut last = 161_803_398_i32.wrapping_sub(seed.checked_abs().unwrap_or(i32::MAX));
        values[55] = last;
        let mut value = 1_i32;
        for i in 1..55 {
            let at = 21 * i % 55;
            values[at] = value;
            value = positive(last.wrapping_sub(value));
            last = values[at];
        }
        for _ in 0..4 {
            for i in 1..56 {
                let partner = 1 + (i + 30) % 55;
                values[i] = positive(values[i].wrapping_sub(values[partner]));
            }
        }
        Self {
            values,
            next: 0,
            next_partner: 21,
        }
    }

    fn next(&mut self) -> u64 {
        self.next = self.next % 55 + 1;
        self.next_partner = self.next_partner % 55 + 1;
        let mut value = self.values[self.next].wrapping_sub(self.values[self.next_partner]);
        if value == i32::MAX {
            value -= 1;
        }
        if value < 0 {
            value = value.wrapping_add(i32::MAX);
        }
        self.values[self.next] = value;
        u64::try_from(value).unwrap_or(0)
    }
}

#[cfg(test)]
mod tests {
    use super::SeededRandom;

    /// BUG-D-014: `dafny measure-complexity --mutations` shows these seeds.
    #[test]
    fn bug_d_014_seeds_are_those_of_dafny() {
        assert_eq!(SeededRandom::new(0).next(), 1_559_595_546);
    }
}
