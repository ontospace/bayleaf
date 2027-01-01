use std::fmt::Write as _;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use bayleaf_core::{DafnyOptions, ExitValue, Severity, SourceMap};
use bayleaf_syntax::{TokenKind, format_dafny_source, lex, parse_file, read_source_text};

use crate::inputs::print_path;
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
    let (folders, mut files): (Vec<PathBuf>, Vec<PathBuf>) =
        opts.inputs.iter().cloned().partition(|path| path.is_dir());
    let program_name = match &files[..] {
        [] if opts.stdin => "<stdin>".to_owned(),
        [file] => file_name(file),
        _ => "the_program".to_owned(),
    };
    for folder in &folders {
        collect_folder(folder, &mut files);
    }
    let stdin_text = match read_stdin_if_requested(opts, stdin_override, stdout) {
        Ok(text) => text,
        Err(exit) => return exit,
    };

    let mut run = FormatRun {
        opts,
        program_name,
        exit: ExitValue::Success,
        failed: Vec::new(),
        empty: Vec::new(),
        changed: 0,
    };
    let count = files.len() + usize::from(stdin_text.is_some());
    if let Some(text) = stdin_text {
        if opts.format_check || opts.format_print {
            run.format_text(Path::new("<stdin>"), true, &text, stdout);
        } else {
            eprintln!(
                "Please use the '--check' and/or '--print' option as stdin cannot be formatted in place."
            );
            run.exit = ExitValue::PreprocessingError;
        }
    }
    for path in &files {
        let Ok(text) = read_source_text(path) else {
            let _ = writeln!(stdout, "Error reading file '{}'", path.display());
            return ExitValue::PreprocessingError;
        };
        run.format_text(path, false, &text, stdout);
    }

    if opts.format_check {
        let summary = if run.changed > 0 {
            format!("Error: {}", run.summary(count))
        } else {
            "All files are correctly formatted".to_owned()
        };
        let _ = writeln!(stdout, "{summary}");
    } else if !run.failed.is_empty() || opts.verbose {
        let _ = writeln!(stdout, "{}", run.summary(count));
    }
    run.exit
}

/// Adds the Dafny files of a folder, and then those of the folders in it.
fn collect_folder(folder: &Path, files: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(folder) else {
        return;
    };
    let (mut folders, mut own): (Vec<PathBuf>, Vec<PathBuf>) = entries
        .flatten()
        .map(|entry| entry.path())
        .partition(|path| path.is_dir());
    own.retain(|path| path.extension().is_some_and(|ext| ext == "dfy"));
    own.sort();
    folders.sort();
    files.append(&mut own);
    for folder in &folders {
        collect_folder(folder, files);
    }
}

fn file_name(path: &Path) -> String {
    path.file_name()
        .map_or_default(|name| name.to_string_lossy().into_owned())
}

struct FormatRun<'a> {
    opts: &'a DafnyOptions,
    /// The name of the program in the summary of the parse errors.
    program_name: String,
    exit: ExitValue,
    /// The names of the files with parse errors.
    failed: Vec<String>,
    /// The paths of the files without a declaration.
    empty: Vec<String>,
    /// The number of files that need a change.
    changed: usize,
}

impl FormatRun<'_> {
    fn format_text(
        &mut self,
        path: &Path,
        is_stdin: bool,
        text: &str,
        stdout: &mut impl io::Write,
    ) {
        let opts = self.opts;
        // Dafny writes a changed file without its byte order mark.
        let text = text.strip_prefix('\u{FEFF}').unwrap_or(text);
        let mut sources = SourceMap::new();
        let file_id = sources.add_file(path, is_stdin, text.to_owned());
        let (tokens, mut diags) = lex(file_id, text, opts.unicode_char);
        diags.extend(parse_file(&mut sources, file_id, &tokens, opts).1);
        for diag in &diags {
            write_diagnostic(diag, &sources, opts, stdout);
        }
        let errors = (diags.iter())
            .filter(|diag| diag.severity == Severity::Error)
            .count();
        if errors > 0 {
            eprintln!("{errors} parse errors detected in {}", self.program_name);
            self.exit = ExitValue::DafnyError;
            self.failed.push(file_name(path));
            return;
        }

        let shown = if is_stdin {
            "<stdin>".to_owned()
        } else {
            print_path(path, opts)
        };
        let mut result = text.to_owned();
        if tokens.iter().all(|token| token.kind == TokenKind::Eof) {
            if opts.verbose {
                eprintln!("{} was empty.", file_name(path));
            }
            self.empty.push(shown);
        } else {
            result = format_dafny_source(text);
            if result != text {
                self.changed += 1;
                if opts.format_check {
                    if self.exit != ExitValue::DafnyError {
                        self.exit = ExitValue::FormatError;
                    }
                    if !opts.format_print || opts.verbose {
                        let _ = writeln!(stdout, "The file {shown} needs to be formatted");
                    }
                } else if !opts.format_print
                    && let Err(err) = fs::write(path, &result)
                {
                    let _ = writeln!(stdout, "Error writing formatted file '{shown}': {err}");
                    self.exit = ExitValue::PreprocessingError;
                }
            }
        }
        if opts.format_print {
            let _ = stdout.write_all(result.as_bytes());
        }
    }

    /// The report for `count` files.
    fn summary(&self, count: usize) -> String {
        let files = |count: usize| match count {
            1 => "1 file".to_owned(),
            _ => format!("{count} files"),
        };
        let was = |count: usize| if count == 1 { "was" } else { "were" };
        let mut text = match self.changed {
            0 => String::new(),
            1 => "1 file needs formatting.".to_owned(),
            changed => format!("{changed} files need formatting."),
        };
        if !self.failed.is_empty() {
            let _ = write!(
                text,
                "\n{} failed to parse:\n  {}",
                files(self.failed.len()),
                self.failed.join("\n  ")
            );
        }
        if !self.empty.is_empty() {
            let _ = write!(
                text,
                "\n{} {} empty:\n  {}",
                files(self.empty.len()),
                was(self.empty.len()),
                self.empty.join("\n  ")
            );
        }
        let unchanged = count
            .saturating_sub(self.failed.len())
            .saturating_sub(self.empty.len())
            .saturating_sub(self.changed);
        if unchanged > 0 && !(self.failed.is_empty() && self.empty.is_empty()) {
            let _ = write!(
                text,
                "\n{} {} already formatted.",
                files(unchanged),
                was(unchanged)
            );
        }
        text
    }
}
