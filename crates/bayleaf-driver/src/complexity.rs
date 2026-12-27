//! `measure-complexity`: verifies the program with a number of random seeds.

use std::io::{self, Write};

use bayleaf_core::{DafnyOptions, ExitValue, LogMemberResult, LogSpan, SourceMap};
use bayleaf_rewrite::rewrite_program_owned;

use crate::inputs::write_option_message;
use crate::pipeline::{load_and_parse, resolve_loaded, write_log_formats};
use crate::task_names::name_offset;
use crate::{WARNINGS_FAILED_MSG, verify_boogie_collecting_logs};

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
    let has_resolved_warnings = !resolved.warnings.is_empty();
    let rewritten = rewrite_program_owned(resolved, opts);
    let mut opts = opts.clone();
    opts.no_cache = true;
    // Lower to Boogie once outside the random-seed iteration loop.
    let boogie = bayleaf_boogie::translate_to_boogie(&rewritten, &opts);
    let mut seed = opts.random_seed.unwrap_or(0);
    let mut seeds = SeededRandom::new(seed);
    let mut schedule = Vec::with_capacity(opts.iterations);
    for mutation in 1..=opts.iterations {
        schedule.push((mutation, seed));
        seed = seeds.next();
    }
    let total_cores = parse_total_cores(opts.cores.as_deref());
    let mut members: Vec<LogMemberResult> = Vec::new();
    let mut exit = if opts.log_format_error.is_some() {
        ExitValue::VerificationError
    } else {
        ExitValue::Success
    };
    if schedule.len() <= 1 || total_cores <= 1 {
        for (mutation, seed) in schedule {
            let _ = writeln!(
                stdout,
                "Starting verification of mutation {mutation}/{} with seed {seed}",
                opts.iterations
            );
            opts.random_seed = (seed != 0).then_some(seed);
            let (result, _, logs) = verify_boogie_collecting_logs(
                &rewritten,
                &boogie,
                0,
                &program.sources,
                &opts,
                stdout,
                None,
                None,
            );
            // Dafny has no task for a member without assertions.
            members.extend(logs.into_iter().filter(|m| !m.assertions.is_empty()));
            if exit == ExitValue::Success {
                exit = result;
            }
        }
    } else {
        // Emit `--bprint` once before spawning workers so concurrent runs do not race on the file.
        if let Some(bprint_path) = &opts.bprint {
            let text = bayleaf_boogie::format_boogie_program(&boogie);
            if let Err(err) = crate::write_file_creating_parents(bprint_path, &text) {
                let _ = writeln!(stdout, "Error writing {}: {err}", bprint_path.display());
                return ExitValue::PreprocessingError;
            }
            opts.bprint = None;
        }
        let iter_exit = run_iterations_parallel(
            &rewritten,
            &boogie,
            &program.sources,
            &opts,
            &schedule,
            total_cores,
            stdout,
            &mut members,
        );
        if exit == ExitValue::Success {
            exit = iter_exit;
        }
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
        opts.has_project_warning || !opts.cli_warnings.is_empty() || has_resolved_warnings;
    if exit == ExitValue::Success && has_warnings && !opts.allow_warnings {
        let _ = stdout.write_all(WARNINGS_FAILED_MSG);
        return ExitValue::DafnyError;
    }
    exit
}

fn parse_total_cores(spec: Option<&str>) -> usize {
    let default_cpus = std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get);
    spec.map_or(default_cpus, |raw| {
        if let Some(pct_s) = raw.strip_suffix('%')
            && let Ok(pct) = pct_s.parse::<usize>()
        {
            return (default_cpus.saturating_mul(pct) / 100).max(1);
        }
        raw.parse::<usize>().unwrap_or(default_cpus).max(1)
    })
}

type IterOutcome = (ExitValue, Vec<u8>, Vec<LogMemberResult>);

#[allow(clippy::too_many_arguments)]
fn run_iterations_parallel(
    rewritten: &bayleaf_rewrite::RewrittenProgram,
    boogie: &bayleaf_boogie::BoogieProgram,
    sources: &SourceMap,
    opts: &DafnyOptions,
    schedule: &[(usize, u64)],
    total_cores: usize,
    stdout: &mut impl io::Write,
    members: &mut Vec<LogMemberResult>,
) -> ExitValue {
    let iter_workers = schedule.len().min(total_cores);
    let per_iter_cores = (total_cores / iter_workers).max(1).to_string();
    let slots: Vec<std::sync::OnceLock<IterOutcome>> = (0..schedule.len())
        .map(|_| std::sync::OnceLock::new())
        .collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let slots_ref = &slots;
    let next_ref = &next;
    let per_iter_ref = &per_iter_cores;
    std::thread::scope(|scope| {
        for _ in 0..iter_workers {
            scope.spawn(move || {
                loop {
                    let idx = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(&(mutation, seed)) = schedule.get(idx) else {
                        break;
                    };
                    let mut iter_opts = opts.clone();
                    iter_opts.random_seed = (seed != 0).then_some(seed);
                    iter_opts.cores = Some(per_iter_ref.clone());
                    let mut buf = Vec::new();
                    let _ = writeln!(
                        buf,
                        "Starting verification of mutation {mutation}/{} with seed {seed}",
                        opts.iterations
                    );
                    let (result, _, logs) = verify_boogie_collecting_logs(
                        rewritten, boogie, 0, sources, &iter_opts, &mut buf, None, None,
                    );
                    let filtered = logs
                        .into_iter()
                        .filter(|m| !m.assertions.is_empty())
                        .collect();
                    let _ = slots_ref[idx].set((result, buf, filtered));
                }
            });
        }
    });
    let mut exit = ExitValue::Success;
    for slot in slots {
        if let Some((result, buf, filtered)) = slot.into_inner() {
            let _ = stdout.write_all(&buf);
            members.extend(filtered);
            if exit == ExitValue::Success {
                exit = result;
            }
        }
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
        let start = file
            .line_starts()
            .get(span.line.saturating_sub(1))
            .map_or(0, |&line_byte| {
                let mut byte = line_byte as usize;
                let mut utf16 = 0_usize;
                let target_col = span.column.saturating_sub(1);
                if let Some(rest) = file.text.get(byte..) {
                    for ch in rest.chars() {
                        if utf16 >= target_col || ch == '\n' {
                            break;
                        }
                        utf16 += ch.len_utf16();
                        byte += ch.len_utf8();
                    }
                }
                byte
            });
        let position = file.line_col(name_offset(
            file,
            u32::try_from(start).unwrap_or(u32::MAX),
            &m.name,
        ));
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

    #[test]
    fn parallel_measure_complexity_preserves_mutation_order() {
        let opts = bayleaf_core::DafnyOptions {
            iterations: 3,
            allow_warnings: true,
            cores: Some("2".to_owned()),
            ..Default::default()
        };
        let src = "method Id(x: int) returns (y: int) ensures y == x { y := x; }\n".to_owned();
        let mut out = Vec::new();
        let exit = super::run_measure_complexity(&opts, Some(src), &mut out);
        assert_eq!(exit, bayleaf_core::ExitValue::Success);
        let text = String::from_utf8_lossy(&out);
        let positions = [
            text.find("Starting verification of mutation 1/3"),
            text.find("Starting verification of mutation 2/3"),
            text.find("Starting verification of mutation 3/3"),
        ];
        assert!(
            matches!(positions, [Some(p1), Some(p2), Some(p3)] if p1 < p2 && p2 < p3),
            "out of order output:\n{text}"
        );
    }
}
