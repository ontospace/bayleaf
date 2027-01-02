//! Validate global option names through the SMT-LIB parser.
//!
//! Z3's per-solver parameter table also accepts aliases such as
//! `arith.solver`. An SMT-LIB `set-option` is in the global namespace and
//! requires the full `smt.arith.solver` name. Parse custom settings through
//! Z3 before using the per-solver API or looking up a cached answer.

use std::fmt::Write as _;

use bayleaf_core::{DafnyOptions, config::is_prover_setting};

#[derive(Debug, Clone)]
pub struct ParameterError {
    /// Zero-based position among the user-supplied SMT options.
    pub index: usize,
    pub count: usize,
    pub command: String,
    /// Everything following Z3's line number, including its column.
    pub detail: String,
}

fn settings(opts: &DafnyOptions) -> impl Iterator<Item = &str> {
    let boogie = opts.boogie_options.iter().filter_map(|option| {
        option
            .strip_prefix("/proverOpt:O:")
            .or_else(|| option.strip_prefix("-proverOpt:O:"))
    });
    boogie.chain(opts.solver_options.iter().filter_map(|option| {
        let raw = option.trim().trim_matches(['"', '\'']);
        if is_prover_setting(raw) {
            return None;
        }
        Some(raw.strip_prefix("O:").unwrap_or(raw))
    }))
}

pub(crate) fn validate(opts: &DafnyOptions) -> Vec<ParameterError> {
    if settings(opts).all(|s| matches!(s, "smt.arith.solver=6" | "smt.arith.solver=2")) {
        return Vec::new();
    }
    // Only one key and one value are accepted here. A caller cannot submit
    // another SMT command to the parser through a parameter.
    let mut script = String::from("(set-option :print-success false)\n");
    let mut commands = Vec::new();
    for item in settings(opts) {
        let (key, value) = item.split_once('=').unwrap_or((item, "true"));
        if item.chars().any(|c| {
            c.is_whitespace()
                || c.is_control()
                || matches!(c, '(' | ')' | ';' | '"' | '|' | '\\' | '\'' | '%')
        }) {
            return vec![ParameterError {
                index: commands.len(),
                count: settings(opts).count(),
                command: String::new(),
                detail: format!("column 1: invalid SMT option '{item}'"),
            }];
        }
        let command = format!("(set-option :{key} {value})");
        let _ = writeln!(script, "{command}");
        commands.push(command);
    }
    let error = crate::inproc::with_dafny_z3_context(|| {
        z3::Solver::new()
            .load_smtlib2(script.as_bytes())
            .err()
            .map(|e| e.to_string())
    });
    let Some(raw) = error else { return Vec::new() };
    let mut errors = Vec::new();
    for message in raw.split("(error \"line ").skip(1) {
        let Some((line, rest)) = message.split_once(' ') else {
            continue;
        };
        let Some(index) = line.parse::<usize>().ok().and_then(|l| l.checked_sub(2)) else {
            continue;
        };
        let Some(command) = commands.get(index) else {
            continue;
        };
        let detail = rest.split_once("\")").map_or(rest, |(d, _)| d);
        errors.push(ParameterError {
            index,
            count: commands.len(),
            command: command.clone(),
            detail: detail.to_owned(),
        });
    }
    if errors.is_empty() {
        // An unfamiliar parser diagnostic is still a failed setup.
        errors.push(ParameterError {
            index: 0,
            count: commands.len(),
            command: String::new(),
            detail: raw,
        });
    }
    errors
}
