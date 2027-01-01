use std::fs;
use std::io::{self, Read as _};
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use bayleaf_core::{
    DafnyOptions, Diagnostic, ExitValue, LogFormatKind, LogFormatSpec, LogMemberResult, Severity,
    SourceFile, SourceMap, Span, TestRunInfo, format_csv_log, format_json_log,
    format_parse_error_summary, format_resolve_error_summary, format_text_log, format_trx_log,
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
    let (use_basename, show_snippets) = (opts.use_basename_for_filename, opts.show_snippets);
    let rendered = if opts.verbose {
        diag.render_verbose(sources, use_basename, show_snippets)
    } else {
        diag.render(sources, use_basename, show_snippets)
    };
    let _ = stdout.write_all(rendered.as_bytes());
}

pub fn load_and_parse(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
    default_basename: &str,
) -> Result<LoadedProgram, ExitValue> {
    validate_options(opts, stdout)?;

    let streamed = opts.stdin && stdin_override.is_none();
    let stdin_text = read_stdin_if_requested(opts, stdin_override, stdout)?;

    let mut sources = SourceMap::new();
    if streamed {
        sources.mark_stdin_consumed();
    }
    let loaded = load_program_with_includes(&mut sources, &opts.inputs, stdin_text, opts);
    let primary_basename = opts
        .inputs
        .first()
        .and_then(|p| p.file_name())
        .map(|n| n.to_string_lossy().into_owned())
        .or_else(|| {
            // The newer Dafny commands name a project without file inputs
            // after the current directory. Individual locations say <stdin>.
            if streamed && crate::inputs::uses_new_pipeline(opts.command) {
                let dir = std::env::current_dir().ok()?;
                Some(dir.file_name()?.to_string_lossy().into_owned())
            } else {
                None
            }
        })
        .or_else(|| sources.files().first().map(SourceFile::basename))
        .unwrap_or_else(|| default_basename.to_owned());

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
    if opts.general_newtypes && !opts.type_system_refresh {
        let name = summary_name(opts, &program.primary_basename);
        let _ = writeln!(
            stdout,
            "(0,-1): Error: use of --general-newtypes requires --type-system-refresh"
        );
        let _ = writeln!(stdout, "1 resolution/type errors detected in {name}");
        return Err(ExitValue::DafnyError);
    }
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

/// Writes the logs of `--log-format`, and the names of the files with results.
///
/// The `text` and `json` logs without a file name go to the output of the program.
pub fn write_log_formats(
    opts: &DafnyOptions,
    members: &[LogMemberResult],
    stdout: &mut impl io::Write,
) -> Result<(), ExitValue> {
    // Dafny makes no log if one of the values is wrong.
    if opts.log_format_error.is_some() {
        return Ok(());
    }
    // Dafny has no task for a member without assertions.
    let tasks: Vec<LogMemberResult> = (members.iter())
        .filter(|m| !m.assertions.is_empty())
        .cloned()
        .collect();
    // Dafny shows its other logs after the names of the files.
    let (streams, files): (Vec<_>, Vec<_>) = (opts.log_format.iter())
        .partition(|spec| matches!(spec.kind, LogFormatKind::Text | LogFormatKind::Json));
    if !files.is_empty() {
        write_result_files(opts, &files, &mut tasks.clone(), stdout)?;
    }
    for spec in streams {
        let log = if spec.kind == LogFormatKind::Json {
            format_json_log(members)
        } else {
            format_text_log(&tasks)
        };
        match &spec.log_file_name {
            Some(path) if path != Path::new("-") => write_log(path, &log, stdout)?,
            _ => {
                let _ = stdout.write_all(log.as_bytes());
            }
        }
    }
    Ok(())
}

/// Writes the `csv` and `trx` logs.
fn write_result_files(
    opts: &DafnyOptions,
    files: &[&LogFormatSpec],
    tasks: &mut [LogMemberResult],
    stdout: &mut impl io::Write,
) -> Result<(), ExitValue> {
    // These logs always have the whole path of the source.
    for span in tasks.iter_mut().filter_map(|m| m.span.as_mut()) {
        let is_source = |input: &&PathBuf| {
            opts.use_basename_for_filename
                && input.file_name().is_some_and(|name| *name == *span.file)
        };
        let path = opts.inputs.iter().find(is_source);
        let path = path.map_or_else(|| Path::new(&span.file), PathBuf::as_path);
        if let Ok(path) = std::path::absolute(path) {
            span.file = path.to_string_lossy().into_owned();
        }
    }
    let run = test_run_info();
    let folder = Path::new("TestResults");
    for spec in files {
        let is_trx = spec.kind == LogFormatKind::Trx;
        let path = match &spec.log_file_name {
            Some(path) if is_trx => folder.join(path),
            Some(path) => path.clone(),
            None => unused_log_path(folder, is_trx, &run),
        };
        let shown = std::path::absolute(&path).unwrap_or_else(|_| path.clone());
        let log = if is_trx {
            if path.exists() {
                let shown = shown.display();
                let _ = writeln!(stdout, "WARNING: Overwriting results file: {shown}");
            }
            format_trx_log(tasks, &run)
        } else {
            format_csv_log(tasks)
        };
        write_log(&path, &log, stdout)?;
        let _ = writeln!(stdout, "Results File: {}", shown.display());
    }
    Ok(())
}

fn write_log(path: &Path, log: &str, stdout: &mut impl io::Write) -> Result<(), ExitValue> {
    write_file_creating_parents(path, log).map_err(|err| {
        let _ = writeln!(stdout, "Error writing log file '{}': {err}", path.display());
        ExitValue::PreprocessingError
    })
}

/// The file for a log without a file name.
fn unused_log_path(folder: &Path, is_trx: bool, run: &TestRunInfo) -> PathBuf {
    let stamp = run.file_stamp();
    let mut names = (0..).map(|number| {
        folder.join(match (is_trx, number) {
            (false, _) => format!("{stamp}-{number}.csv"),
            (true, 0) => format!("_{}_{stamp}.trx", run.computer),
            (true, _) => format!("_{}_{stamp}[{number}].trx", run.computer),
        })
    });
    names.find(|path| !path.exists()).unwrap_or_default()
}

/// The standard library does not give the time zone and the name of the computer.
fn test_run_info() -> TestRunInfo {
    let run = |program: &str, args: &[&str]| {
        let output = std::process::Command::new(program)
            .args(args)
            .output()
            .ok()?;
        String::from_utf8(output.stdout).ok()
    };
    let offset = run("date", &["+%z"])
        .and_then(|offset| offset.trim().parse::<i64>().ok())
        .unwrap_or(0);
    let computer = std::env::var("COMPUTERNAME")
        .ok()
        .or_else(|| run("hostname", &[]));
    let computer = computer.unwrap_or_default();
    TestRunInfo {
        now: SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default(),
        offset_minutes: offset / 100 * 60 + offset % 100,
        computer: computer.trim().split('.').next().unwrap_or("").to_owned(),
    }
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
            let lc = f.line_col(sources.reported(span).start);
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
