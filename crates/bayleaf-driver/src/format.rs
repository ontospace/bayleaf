use std::fs;
use std::io::{self, Read as _};
use std::path::Path;

use bayleaf_core::{DafnyOptions, ExitValue, SourceMap};
use bayleaf_syntax::{format_dafny_source, lex, parse};

use crate::pipeline::validate_options;

/// Run the `bayleaf format` command.
pub fn run_format(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    if let Err(exit) = validate_options(opts, stdout) {
        return exit;
    }

    if opts.inputs.is_empty() && !opts.stdin && stdin_override.is_none() {
        let _ = writeln!(stdout, "CLI: Error: No input files were specified.");
        return ExitValue::PreprocessingError;
    }

    if let Some(src) = read_stdin_if_requested(opts, stdin_override, stdout) {
        return match src {
            Ok(text) => format_stdin_text(&text, opts, stdout),
            Err(exit) => exit,
        };
    }

    let mut needs_formatting = false;
    for path in &opts.inputs {
        let Ok(raw) = fs::read_to_string(path) else {
            let _ = writeln!(stdout, "Error reading file '{}'", path.display());
            return ExitValue::PreprocessingError;
        };

        if !validate_parses(path, false, &raw, opts, stdout) {
            return ExitValue::DafnyError;
        }

        let formatted = format_dafny_source(&raw);
        if opts.format_print {
            let _ = stdout.write_all(formatted.as_bytes());
        } else if opts.format_check {
            if formatted != raw {
                needs_formatting = true;
                let _ = writeln!(stdout, "{} needs formatting", path.display());
            }
        } else if formatted != raw
            && let Err(err) = fs::write(path, &formatted)
        {
            let _ = writeln!(
                stdout,
                "Error writing formatted file '{}': {err}",
                path.display()
            );
            return ExitValue::PreprocessingError;
        }
    }

    if opts.format_check && needs_formatting {
        ExitValue::FormatError
    } else {
        ExitValue::Success
    }
}

fn read_stdin_if_requested(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> Option<Result<String, ExitValue>> {
    if let Some(s) = stdin_override {
        return Some(Ok(s));
    }
    if opts.stdin {
        let mut buf = String::new();
        if let Err(err) = io::stdin().read_to_string(&mut buf) {
            let _ = writeln!(stdout, "Error reading stdin: {err}");
            return Some(Err(ExitValue::PreprocessingError));
        }
        return Some(Ok(buf));
    }
    None
}

fn format_stdin_text(src: &str, opts: &DafnyOptions, stdout: &mut impl io::Write) -> ExitValue {
    if !validate_parses(Path::new("<stdin>"), true, src, opts, stdout) {
        return ExitValue::DafnyError;
    }
    let formatted = format_dafny_source(src);
    if opts.format_check {
        if formatted == src {
            ExitValue::Success
        } else {
            let _ = writeln!(stdout, "<stdin> needs formatting");
            ExitValue::FormatError
        }
    } else {
        let _ = stdout.write_all(formatted.as_bytes());
        ExitValue::Success
    }
}

fn validate_parses(
    path: &Path,
    is_stdin: bool,
    src: &str,
    opts: &DafnyOptions,
    stdout: &mut impl io::Write,
) -> bool {
    let mut sources = SourceMap::new();
    let file_id = sources.add_file(path, is_stdin, src.to_owned());
    let (tokens, mut diags) = lex(file_id, src, opts.unicode_char);
    let (_, parse_diags) = parse(&tokens, opts);
    diags.extend(parse_diags);
    if diags.is_empty() {
        return true;
    }
    for diag in &diags {
        let rendered = diag.render(&sources, opts.use_basename_for_filename, opts.show_snippets);
        let _ = stdout.write_all(rendered.as_bytes());
    }
    false
}
