use std::fs;
use std::io;
use std::path::Path;

use bayleaf_core::{DafnyOptions, ExitValue, SourceMap};
use bayleaf_syntax::{format_dafny_source, has_errors, lex, parse, read_source_text};

use crate::pipeline::{read_stdin_if_requested, validate_options, write_diagnostic};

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

    match read_stdin_if_requested(opts, stdin_override, stdout) {
        Ok(Some(text)) => return format_stdin_text(&text, opts, stdout),
        Ok(None) => {}
        Err(exit) => return exit,
    }

    let mut needs_formatting = false;
    for path in &opts.inputs {
        let Ok(text) = read_source_text(path) else {
            let _ = writeln!(stdout, "Error reading file '{}'", path.display());
            return ExitValue::PreprocessingError;
        };

        // Dafny writes a changed file without its byte order mark.
        let raw = text.strip_prefix('\u{FEFF}').unwrap_or(&text);
        if !validate_parses(path, false, raw, opts, stdout) {
            return ExitValue::DafnyError;
        }

        let formatted = format_dafny_source(raw);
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
    for diag in &diags {
        write_diagnostic(diag, &sources, opts, stdout);
    }
    !has_errors(&diags)
}
