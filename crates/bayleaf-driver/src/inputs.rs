//! The project file and the checks of the input files, before a command starts.

use std::io;
use std::path::{Component, Path, PathBuf};

use bayleaf_core::options::option_kind;
use bayleaf_core::{
    Command, DafnyOptions, Diagnostic, ExitValue, SourceFile, SourceMap, Span, is_dafny_option,
};
use bayleaf_syntax::{
    expand_project_includes, load_project_config, read_source_text, source_files_in,
};

use crate::pipeline::write_diagnostic;

/// The name of the project files that Dafny finds on its own.
const PROJECT_FILE_NAME: &str = "dfyconfig.toml";

/// Reads the project file and checks the inputs. In the result, the source files of the project
/// replace the project file, and the options have the values of the project.
pub fn prepare_inputs(
    opts: &DafnyOptions,
    has_stdin: bool,
    stdout: &mut impl io::Write,
) -> Result<DafnyOptions, ExitValue> {
    let mut opts = opts.clone();
    if matches!(
        opts.command,
        Command::Version
            | Command::Help
            | Command::Server
            | Command::MergeCoverageReports
            | Command::Smt
    ) {
        return Ok(opts);
    }
    let mut failed = match find_project_file(&opts)? {
        Some(path) => !apply_project(&mut opts, &path, stdout)?,
        None => false,
    };
    let mut inputs = std::mem::take(&mut opts.inputs);
    inputs.retain(|input| !has_extension(input, "toml"));
    let is_batch = !uses_new_pipeline(opts.command);
    if failed && is_batch {
        return Err(ExitValue::PreprocessingError);
    }
    for input in &inputs {
        if let Some(message) = input_error(input, &opts) {
            let _ = writeln!(stdout, "{message}");
            if is_batch {
                return Err(ExitValue::PreprocessingError);
            }
            failed = true;
        }
    }
    opts.libraries = library_files(&opts.libraries);
    // Dafny reads the files of these commands one after another, and stops at the first one with
    // a message that fails the command.
    let stops_at_warning =
        is_batch && !opts.allow_warnings && !matches!(opts.command, Command::Audit | Command::Doc);
    for library in (opts.libraries.clone().iter()).filter(|path| has_extension(path, "dfy")) {
        let shown = print_path(library, &opts);
        if !library.exists() {
            let message = format!("file {shown} not found");
            write_option_message(&message, true, &opts, stdout);
            failed = true;
        } else if opts.command != Command::Resolve {
            let message = format!(
                "The file '{shown}' was passed to --library. Verification for that file might have used options incompatible with the current ones, or might have been skipped entirely. Use a .doo file to enable Dafny to check that compatible options were used"
            );
            write_option_message(&message, false, &opts, stdout);
            opts.has_project_warning = true;
            failed |= stops_at_warning;
        }
        if failed && is_batch {
            break;
        }
    }
    if failed {
        return Err(ExitValue::PreprocessingError);
    }
    if let Some(path) = &opts.project_file
        && let Ok(config) = load_project_config(path)
    {
        let mut seen: std::collections::HashSet<PathBuf> =
            inputs.iter().map(|p| canonical_or_self(p)).collect();
        for file in expand_project_includes(folder_of(path), &config) {
            if seen.insert(canonical_or_self(&file)) {
                inputs.push(PathBuf::from(relative_path(&file)));
            }
        }
    }
    opts.inputs = inputs;
    if opts.inputs.is_empty() && !opts.stdin && !has_stdin {
        report_no_inputs(&opts, stdout);
        return Err(ExitValue::PreprocessingError);
    }
    Ok(opts)
}

fn report_no_inputs(opts: &DafnyOptions, stdout: &mut impl io::Write) {
    if !uses_new_pipeline(opts.command) {
        let args: Vec<String> = std::env::args().skip(1).collect();
        eprintln!(
            "*** Error: No input files were specified in command-line. Command-line arguments: {}",
            args.join(" ")
        );
        return;
    }
    write_option_message(
        "no Dafny source files were specified as input",
        true,
        opts,
        stdout,
    );
}

/// The files of `--library`. A value can have several paths with commas between them, and a folder
/// stands for its source files. Like Dafny, this ignores a file with another extension.
fn library_files(values: &[PathBuf]) -> Vec<PathBuf> {
    let mut files: Vec<PathBuf> = Vec::new();
    let mut seen: std::collections::HashSet<PathBuf> = std::collections::HashSet::new();
    for value in values {
        for path in value.to_string_lossy().split(',') {
            let path = PathBuf::from(path.trim());
            let found = if path.is_dir() {
                source_files_in(&path)
            } else {
                vec![path]
            };
            for file in found {
                if !(has_extension(&file, "dfy") || has_extension(&file, "doo")) {
                    continue;
                }
                if seen.insert(canonical_or_self(&file)) {
                    files.push(file);
                }
            }
        }
    }
    files
}

/// Writes a message about an option. Its place is the start of the project file, if there is one.
pub fn write_option_message(
    message: &str,
    is_error: bool,
    opts: &DafnyOptions,
    stdout: &mut impl io::Write,
) {
    let project = (opts.project_file.as_ref())
        .filter(|_| uses_new_pipeline(opts.command))
        .and_then(|path| Some((path, read_source_text(path).ok()?)));
    let Some((path, text)) = project else {
        let kind = if is_error { "Error" } else { "Warning" };
        let _ = writeln!(stdout, "CLI: {kind}: {message}");
        return;
    };
    let mut sources = SourceMap::new();
    let start = Span::new(sources.add_file(path, false, text), 0, 0);
    let diagnostic = if is_error {
        Diagnostic::error(start, message)
    } else {
        Diagnostic::warning(start, message)
    };
    write_diagnostic(&diagnostic, &sources, opts, stdout);
}

fn has_extension(path: &Path, extension: &str) -> bool {
    path.extension()
        .is_some_and(|ext| ext.eq_ignore_ascii_case(extension))
}

fn folder_of(path: &Path) -> &Path {
    path.parent()
        .filter(|folder| !folder.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."))
}

fn canonical_or_self(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

/// Does Dafny report all errors of the inputs of the command? The other commands use its older
/// code, which stops at the first error and has other messages.
const fn uses_new_pipeline(command: Command) -> bool {
    matches!(
        command,
        Command::Resolve | Command::Verify | Command::MeasureComplexity
    )
}

/// The project file on the command line, or with `--find-project` the first one in the folder of
/// the first input or in a parent of that folder.
fn find_project_file(opts: &DafnyOptions) -> Result<Option<PathBuf>, ExitValue> {
    let mut projects = opts.inputs.iter().filter(|p| has_extension(p, "toml"));
    if let Some(first) = projects.next() {
        if !first.exists() {
            eprintln!("Error: file {} not found", print_path(first, opts));
            return Err(ExitValue::PreprocessingError);
        }
        if let Some(second) = projects.next() {
            eprintln!(
                "Only one project file can be used at a time. Both {} and {} were specified",
                print_path(first, opts),
                print_path(second, opts)
            );
            return Err(ExitValue::PreprocessingError);
        }
        return Ok(Some(first.clone()));
    }
    let Some(first) = opts.inputs.first().filter(|_| opts.find_project) else {
        return Ok(None);
    };
    let found = full_path(first)
        .ancestors()
        .skip(1)
        .map(|folder| folder.join(PROJECT_FILE_NAME))
        .find(|candidate| candidate.is_file());
    Ok(found)
}

/// Gives `opts` the options of the project file. Returns `false` if there is an error.
fn apply_project(
    opts: &mut DafnyOptions,
    path: &Path,
    stdout: &mut impl io::Write,
) -> Result<bool, ExitValue> {
    let Ok(text) = read_source_text(path) else {
        eprintln!("Error: file {} not found", print_path(path, opts));
        return Err(ExitValue::PreprocessingError);
    };
    let mut sources = SourceMap::new();
    let file = sources.add_file(path, false, text);
    let start = Span::new(file, 0, 0);
    let name = sources.files().first().map_or_default(SourceFile::basename);
    let has_other_name = name != PROJECT_FILE_NAME;
    let name_warning = has_other_name.then(|| {
        let message = format!(
            "only Dafny project files named {PROJECT_FILE_NAME} are recognised by the Dafny IDE."
        );
        Diagnostic::warning(start, message)
    });
    let mut diagnostics = Vec::new();
    let mut is_ok = true;
    match load_project_config(path) {
        Ok(config) => {
            diagnostics.extend(name_warning);
            for (name, _) in &config.options {
                if !is_dafny_option(name) {
                    let _ = writeln!(
                        stdout,
                        "Warning: option '{name}' that was specified in the project file, is not a valid Dafny option."
                    );
                }
            }
            // Dafny reads the options in the order of the command.
            for (name, value) in in_command_order(opts.command, &config.options) {
                if let Err(message) = opts.apply_project_value(name, value, folder_of(path)) {
                    diagnostics.push(Diagnostic::error(start, message));
                    is_ok = false;
                }
            }
        }
        Err(err) => {
            let other = (err.path != path).then(|| read_source_text(&err.path).ok());
            let file = match other.flatten() {
                Some(text) => sources.add_file(&err.path, false, text),
                None => file,
            };
            let at = (err.error.at)
                .and_then(|at| u32::try_from(at).ok())
                .unwrap_or(0);
            let place = Span::new(file, at, at);
            diagnostics.push(Diagnostic::error(place, err.error.message));
            diagnostics.extend(name_warning);
            is_ok = false;
        }
    }
    if has_other_name {
        opts.has_project_warning = true;
        is_ok &= opts.allow_warnings || uses_new_pipeline(opts.command);
    }
    // A command without the option prints no source line.
    let show_snippets = opts.show_snippets;
    opts.show_snippets &= option_kind(opts.command, "show-snippets").is_some();
    for diagnostic in &diagnostics {
        write_diagnostic(diagnostic, &sources, opts, stdout);
    }
    opts.show_snippets = show_snippets;
    opts.project_file = Some(path.to_path_buf());
    Ok(is_ok)
}

fn in_command_order<T>(command: Command, options: &[(String, T)]) -> Vec<(&str, &T)> {
    let place = |name: &str| {
        bayleaf_core::options::command_options(command).position(|(option, _)| option == name)
    };
    let mut ordered: Vec<(usize, &str, &T)> = options
        .iter()
        .filter_map(|(name, value)| Some((place(name)?, name.as_str(), value)))
        .collect();
    ordered.sort_by_key(|(place, ..)| *place);
    ordered
        .into_iter()
        .map(|(_, name, value)| (name, value))
        .collect()
}

/// The message for an input that is no source file.
fn input_error(input: &Path, opts: &DafnyOptions) -> Option<String> {
    if input.as_os_str() == "<stdin>" {
        return None;
    }
    let extension = input
        .extension()
        .map(|ext| format!(".{}", ext.to_string_lossy().to_lowercase()));
    if let Some(".dfy" | ".dfyi" | ".dbin" | ".doo") = extension.as_deref() {
        let shown = print_path(input, opts);
        return (!input.exists()).then(|| format!("CLI: Error: file {shown} not found"));
    }
    if uses_new_pipeline(opts.command) {
        let shown = relative_path(input);
        return Some(format!(
            "CLI: Error: command-line argument '{shown}' is neither a recognized option nor a Dafny input file (.dfy, .doo, or .toml)."
        ));
    }
    if opts.command == Command::Format && input.is_dir() {
        return None;
    }
    let base = input.file_name().map(|name| name.to_string_lossy());
    let shown = match base {
        Some(base) if opts.use_basename_for_filename || base.starts_with('-') => base.into_owned(),
        _ => relative_path(input),
    };
    let auxiliary = auxiliary_extensions(opts);
    let Some(extension) = extension else {
        let all = [&[".dfy"], auxiliary].concat().join(", ");
        return Some(format!(
            "*** Error: Command-line argument '{shown}' is neither a recognized option nor a filename with a supported extension ({all})."
        ));
    };
    if auxiliary.contains(&extension.as_str()) {
        return (!input.exists()).then(|| format!("*** Error: file {shown} not found"));
    }
    Some(format!(
        "*** Error: '{shown}': Filename extension '{extension}' is not supported. Input files must be Dafny programs (.dfy) or supported auxiliary files ({})",
        auxiliary.join(", ")
    ))
}

/// The files of the target language that a command accepts next to Dafny files.
fn auxiliary_extensions(opts: &DafnyOptions) -> &'static [&'static str] {
    if opts.command == Command::Audit {
        return &[];
    }
    match opts.translate_target.as_deref() {
        Some("js") => &[".js"],
        Some("go") => &[".go"],
        Some("java") => &[".java"],
        Some("py") => &[".py"],
        Some("rs") => &[".rs"],
        Some("cpp") => &[".h"],
        Some("dfy") => &[".dfy"],
        Some("lib") => &[],
        _ => &[".cs", ".dll"],
    }
}

/// The full path without `.` and `..`, or the file name with `--use-basename-for-filename`.
pub fn print_path(path: &Path, opts: &DafnyOptions) -> String {
    let full = full_path(path);
    let shown = if opts.use_basename_for_filename {
        full.file_name().map(PathBuf::from).unwrap_or(full)
    } else {
        full
    };
    shown.to_string_lossy().into_owned()
}

fn current_folder() -> PathBuf {
    std::env::current_dir().unwrap_or_else(|_| PathBuf::from("/"))
}

fn full_path(path: &Path) -> PathBuf {
    let mut full = PathBuf::new();
    for part in current_folder().join(path).components() {
        match part {
            Component::CurDir => {}
            Component::ParentDir => {
                full.pop();
            }
            other => full.push(other),
        }
    }
    full
}

/// The path from the current folder.
fn relative_path(path: &Path) -> String {
    let from = current_folder();
    let to = full_path(path);
    let shared = from
        .components()
        .zip(to.components())
        .take_while(|(a, b)| a == b)
        .count();
    let mut relative = PathBuf::new();
    for _ in from.components().skip(shared) {
        relative.push("..");
    }
    relative.extend(to.components().skip(shared));
    if relative.as_os_str().is_empty() {
        relative.push(".");
    }
    relative.to_string_lossy().into_owned()
}
