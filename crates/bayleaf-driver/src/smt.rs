use std::fs;
use std::io::{self, IsTerminal as _, Read as _};

use bayleaf_core::{DafnyOptions, ExitValue};
use bayleaf_smt::{RawSmtOptions, eval_raw_smt2, inproc_z3_version};

const SMT_HELP_TEXT: &str = "\
Description:
  Solve raw SMT-LIB2 queries using Bayleaf's bundled Z3.

Usage:
  bayleaf smt [options] [file.smt2 | - | -in | --stdin]

Options:
  --timeout <ms>   Override solver timeout in milliseconds
  --rlimit <n>     Override solver resource limit
  --seed <n>       Override solver random seed
  --stdin, -in, -  Read SMT-LIB2 query from stdin
  --version        Print bundled Z3 version string
  -h, --help       Show this help message
";

pub fn run_smt(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    if opts.smt_help {
        let _ = stdout.write_all(SMT_HELP_TEXT.as_bytes());
        return ExitValue::Success;
    }
    if opts.smt_version {
        let ver = inproc_z3_version();
        if ver.starts_with("Z3") {
            let _ = writeln!(stdout, "{ver}");
        } else {
            let _ = writeln!(stdout, "Z3 version {ver}");
        }
        return ExitValue::Success;
    }

    let input = if let Some(buf) = stdin_override {
        buf
    } else if opts.stdin || (opts.inputs.is_empty() && !io::stdin().is_terminal()) {
        let mut buf = String::new();
        if let Err(err) = io::stdin().read_to_string(&mut buf) {
            eprintln!("(error \"failed to read stdin: {err}\")");
            return ExitValue::PreprocessingError;
        }
        buf
    } else if let Some(path) = opts.inputs.first() {
        match fs::read_to_string(path) {
            Ok(content) => content,
            Err(err) => {
                eprintln!("(error \"failed to read {}: {err}\")", path.display());
                return ExitValue::PreprocessingError;
            }
        }
    } else {
        let _ = stdout.write_all(SMT_HELP_TEXT.as_bytes());
        eprintln!("(error \"missing input file or --stdin\")");
        return ExitValue::PreprocessingError;
    };

    let raw_opts = RawSmtOptions {
        timeout_ms: opts.smt_timeout_ms,
        rlimit: opts.resource_limit,
        seed: opts.random_seed,
    };

    match eval_raw_smt2(&input, &raw_opts) {
        Ok(output) => {
            let _ = stdout.write_all(output.stdout.as_bytes());
            ExitValue::Success
        }
        Err(err) => {
            eprintln!("{err}");
            ExitValue::DafnyError
        }
    }
}
