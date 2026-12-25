use std::fs;
use std::io::{self, Read as _};
use std::path::{Path, PathBuf};

use bayleaf_core::{
    DafnyOptions, Diagnostic, ExitValue, LogFormatKind, LogMemberResult, Severity, SourceFile,
    SourceMap, Span, format_json_log, format_parse_error_summary, format_resolve_error_summary,
    write_csv_log, write_json_log, write_text_log, write_trx_log,
};
use bayleaf_resolve::types::Ty;
use bayleaf_resolve::{ResolvedProgram, resolve_units};
use bayleaf_syntax::{LoadResult, decode_source_text, load_program_with_includes};

pub struct LoadedProgram {
    pub sources: SourceMap,
    pub loaded: LoadResult,
    pub primary_basename: String,
}

pub fn validate_options(opts: &DafnyOptions, stdout: &mut impl io::Write) -> Result<(), ExitValue> {
    if let Err(cli_err) = opts.validate() {
        let _ = stdout.write_all(cli_err.message.as_bytes());
        return Err(cli_err.exit);
    }
    Ok(())
}

/// The in-memory stdin override if given, else real stdin when `--stdin` was passed.
pub fn read_stdin_if_requested(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> Result<Option<String>, ExitValue> {
    if stdin_override.is_some() || !opts.stdin {
        return Ok(stdin_override);
    }
    let mut buf = Vec::new();
    if let Err(err) = io::stdin().read_to_end(&mut buf) {
        let _ = writeln!(stdout, "Error reading stdin: {err}");
        return Err(ExitValue::PreprocessingError);
    }
    Ok(Some(decode_source_text(buf)))
}

pub fn write_diagnostic(
    diag: &Diagnostic,
    sources: &SourceMap,
    opts: &DafnyOptions,
    stdout: &mut impl io::Write,
) {
    let rendered = diag.render(sources, opts.use_basename_for_filename, opts.show_snippets);
    let _ = stdout.write_all(rendered.as_bytes());
}

pub fn load_and_parse(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
    default_basename: &str,
) -> Result<LoadedProgram, ExitValue> {
    validate_options(opts, stdout)?;

    if opts.inputs.is_empty() && !opts.stdin && stdin_override.is_none() {
        let _ = writeln!(stdout, "CLI: Error: No input files were specified.");
        return Err(ExitValue::PreprocessingError);
    }

    let stdin_text = read_stdin_if_requested(opts, stdin_override, stdout)?;

    let mut sources = SourceMap::new();
    let loaded = load_program_with_includes(&mut sources, &opts.inputs, stdin_text, opts);
    let primary_basename = sources
        .files()
        .first()
        .map_or_else(|| default_basename.to_owned(), SourceFile::basename);

    if !loaded.diagnostics.is_empty() {
        for diag in &loaded.diagnostics {
            write_diagnostic(diag, &sources, opts, stdout);
        }
        if let Some(exit) = loaded.exit_override {
            return Err(exit);
        }
        let errors = loaded
            .diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .count();
        let name = summary_name(opts, &primary_basename);
        let _ = stdout.write_all(format_parse_error_summary(errors, &name).as_bytes());
        return Err(ExitValue::DafnyError);
    }

    Ok(LoadedProgram {
        sources,
        loaded,
        primary_basename,
    })
}

/// The name of the program in a summary with errors: that of the project file, if there is one.
fn summary_name(opts: &DafnyOptions, primary_basename: &str) -> String {
    opts.project_file
        .as_deref()
        .and_then(Path::file_name)
        .map_or_else(
            || primary_basename.to_owned(),
            |name| name.to_string_lossy().into_owned(),
        )
}

/// Resolve `program`. The result's warnings start with those of the parser.
pub fn resolve_loaded(
    program: &LoadedProgram,
    opts: &DafnyOptions,
    stdout: &mut impl io::Write,
) -> Result<ResolvedProgram, ExitValue> {
    for diag in &program.loaded.warnings {
        write_diagnostic(diag, &program.sources, opts, stdout);
    }
    match resolve_units(&program.loaded.units, opts) {
        Ok(mut r) => {
            for diag in &r.warnings {
                write_diagnostic(diag, &program.sources, opts, stdout);
            }
            r.warnings
                .splice(0..0, program.loaded.warnings.iter().cloned());
            Ok(r)
        }
        Err(diags) => {
            for diag in &diags {
                write_diagnostic(diag, &program.sources, opts, stdout);
            }
            // The warnings before the errors do not count.
            let errors = diags
                .iter()
                .filter(|d| d.severity == Severity::Error)
                .count();
            let name = summary_name(opts, &program.primary_basename);
            let _ = stdout.write_all(format_resolve_error_summary(errors, &name).as_bytes());
            Err(ExitValue::DafnyError)
        }
    }
}

pub fn write_log_formats(
    opts: &DafnyOptions,
    primary_basename: &str,
    members: &[LogMemberResult],
    stdout: &mut impl io::Write,
) -> Result<(), ExitValue> {
    for spec in &opts.log_format {
        let default_ext = match spec.kind {
            LogFormatKind::Text => "txt",
            LogFormatKind::Csv => "csv",
            LogFormatKind::Trx => "trx",
            LogFormatKind::Json => "json",
        };
        if spec.kind == LogFormatKind::Json && spec.log_file_name.as_deref() == Some(Path::new("-"))
        {
            if let Err(err) = stdout.write_all(format_json_log(members).as_bytes()) {
                let _ = writeln!(stdout, "Error writing JSON log to stdout: {err}");
                return Err(ExitValue::PreprocessingError);
            }
            continue;
        }
        let path = spec
            .log_file_name
            .clone()
            .unwrap_or_else(|| PathBuf::from(format!("{primary_basename}.{default_ext}")));
        let res = match spec.kind {
            LogFormatKind::Text => write_text_log(&path, members),
            LogFormatKind::Csv => write_csv_log(&path, members),
            LogFormatKind::Trx => write_trx_log(&path, members),
            LogFormatKind::Json => write_json_log(&path, members),
        };
        if let Err(err) = res {
            let _ = writeln!(stdout, "Error writing log file '{}': {err}", path.display());
            return Err(ExitValue::PreprocessingError);
        }
    }
    Ok(())
}

pub fn write_file_creating_parents(path: &Path, content: &str) -> io::Result<()> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    fs::write(path, content)
}

pub fn format_location(span: Span, sources: &SourceMap, use_basename: bool) -> String {
    sources.get(span.file).map_or_else(
        || "<unknown>".to_owned(),
        |f| {
            let lc = f.line_col(span.start);
            let path = f.display_path(use_basename);
            format!("{path}({},{})", lc.line, lc.col_zero_based)
        },
    )
}

pub fn format_dafny_ty(ty: &Ty) -> String {
    ty.to_string()
}

pub fn escape_html(s: &str) -> String {
    s.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
        .replace('\'', "&#39;")
}
