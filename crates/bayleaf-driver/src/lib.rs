use std::io::{self, Read as _, Write as _};

use bayleaf_boogie::translate_to_boogie;
use bayleaf_core::{
    Command, DafnyOptions, ExitValue, SourceMap, format_parse_error_summary,
    format_resolve_success_summary, parse_cli_args,
};
use bayleaf_resolve::resolve_units;
use bayleaf_rewrite::rewrite_program;
use bayleaf_smt::{SolverVerdict, solve_vcs};
use bayleaf_syntax::load_program_with_includes;
use bayleaf_vc::generate_vcs;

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
  resolve <file>   Only check for parse and type resolution errors.
  verify <file>    Verify the program.
  build <file>     Produce an executable binary or a library.
  run <file>       Run the program.
  translate        Translate Dafny sources to a target language.
  format <file>    Format the dafny file in-place.
  audit <file>     Report soundness issues.
  server           Start the Dafny language server.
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

    match opts.command {
        Command::Version => {
            let _ = writeln!(stdout, "{DAFNY_COMPAT_VERSION}");
            ExitValue::Success
        }
        Command::Help => {
            let _ = stdout.write_all(HELP_TEXT.as_bytes());
            ExitValue::Success
        }
        Command::Resolve | Command::Verify => run_resolve_or_verify(&opts, &mut stdout),
        other => {
            let _ = writeln!(
                stdout,
                "bayleaf: command '{other:?}' is not yet implemented in Phase 1."
            );
            ExitValue::DafnyError
        }
    }
}

fn run_resolve_or_verify(opts: &DafnyOptions, stdout: &mut impl io::Write) -> ExitValue {
    if opts.command == Command::Verify {
        for w in &opts.cli_warnings {
            let _ = writeln!(stdout, "{w}");
        }
    }

    if opts.standard_libraries && !opts.unicode_char {
        let _ = writeln!(
            stdout,
            "Error: --standard-libraries is not compatible with --unicode-char:false"
        );
        return ExitValue::DafnyError;
    }

    if opts.inputs.is_empty() && !opts.stdin {
        let _ = writeln!(stdout, "CLI: Error: No input files were specified.");
        return ExitValue::PreprocessingError;
    }

    let stdin_text = if opts.stdin {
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

    if !loaded.diagnostics.is_empty() {
        for diag in &loaded.diagnostics {
            let rendered =
                diag.render(&sources, opts.use_basename_for_filename, opts.show_snippets);
            let _ = stdout.write_all(rendered.as_bytes());
        }
        let primary_basename = sources
            .files()
            .first()
            .map_or_else(|| "<input>".to_owned(), bayleaf_core::SourceFile::basename);
        let _ = stdout.write_all(
            format_parse_error_summary(loaded.diagnostics.len(), &primary_basename).as_bytes(),
        );
        return ExitValue::DafnyError;
    }

    if opts.command == Command::Resolve {
        let _ = stdout.write_all(format_resolve_success_summary().as_bytes());
        return ExitValue::Success;
    }

    // Command::Verify: run stubbed downstream pipeline and fail closed until Phase 2 lands.
    let resolved = match resolve_units(loaded.units, opts) {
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
    let vcs = generate_vcs(&boogie);
    let verdict = solve_vcs(&vcs, opts);
    if verdict == SolverVerdict::Unimplemented {
        let _ = writeln!(
            stdout,
            "bayleaf: verification lowering (`verify`) is not yet implemented (Phase 2); `resolve` succeeded."
        );
    }
    ExitValue::DafnyError
}
