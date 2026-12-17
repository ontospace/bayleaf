use std::fs;
use std::io::{self, Read as _};
use std::path::{Path, PathBuf};
use std::process::Command as ProcessCommand;
use std::sync::atomic::{AtomicUsize, Ordering};

use bayleaf_codegen::{CodegenOptions, GeneratedCode, Target, compile_program};
use bayleaf_core::{
    Command, DafnyOptions, ExitValue, SourceFile, SourceMap, format_parse_error_summary,
    format_resolve_error_summary,
};
use bayleaf_resolve::resolve_units;
use bayleaf_rewrite::rewrite_program;
use bayleaf_syntax::load_program_with_includes;

use crate::verify_rewritten_program;

static TMP_SEQ: AtomicUsize = AtomicUsize::new(1);

/// Execute `translate`, `build`, `run`, or `test`.
#[allow(clippy::too_many_lines)]
pub fn run_codegen(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    if let Err(cli_err) = opts.validate() {
        let _ = stdout.write_all(cli_err.message.as_bytes());
        return cli_err.exit;
    }

    if opts.inputs.is_empty() && !opts.stdin && stdin_override.is_none() {
        let _ = writeln!(stdout, "CLI: Error: No input files were specified.");
        return ExitValue::PreprocessingError;
    }

    let target = match resolve_target(opts) {
        Ok(t) => t,
        Err(msg) => {
            let _ = stdout.write_all(msg.as_bytes());
            return ExitValue::DafnyError;
        }
    };

    let stdin_text = if let Some(s) = stdin_override {
        Some(s)
    } else if opts.stdin {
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
    let primary_basename = sources
        .files()
        .first()
        .map_or_else(|| "out.dfy".to_owned(), SourceFile::basename);

    if !loaded.diagnostics.is_empty() {
        for diag in &loaded.diagnostics {
            let rendered =
                diag.render(&sources, opts.use_basename_for_filename, opts.show_snippets);
            let _ = stdout.write_all(rendered.as_bytes());
        }
        if let Some(exit) = loaded.exit_override {
            return exit;
        }
        let _ = stdout.write_all(
            format_parse_error_summary(loaded.diagnostics.len(), &primary_basename).as_bytes(),
        );
        return ExitValue::DafnyError;
    }

    let resolved = match resolve_units(&loaded.units, opts) {
        Ok(r) => r,
        Err(diags) => {
            for diag in &diags {
                let rendered =
                    diag.render(&sources, opts.use_basename_for_filename, opts.show_snippets);
                let _ = stdout.write_all(rendered.as_bytes());
            }
            let _ = stdout
                .write_all(format_resolve_error_summary(diags.len(), &primary_basename).as_bytes());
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

    if !opts.no_verify {
        let verify_exit =
            verify_rewritten_program(&rewritten, &sources, &primary_basename, opts, stdout);
        if verify_exit != ExitValue::Success {
            return verify_exit;
        }
    }

    let stem = compute_stem(opts, &primary_basename);
    let cg_opts = CodegenOptions {
        target,
        stem,
        test_mode: opts.command == Command::Test,
        test_filters: opts.filter_symbol.clone(),
    };
    let generated = match compile_program(&resolved, &cg_opts) {
        Ok(g) => g,
        Err(msg) => {
            let _ = writeln!(stdout, "Error during code generation: {msg}");
            return ExitValue::DafnyError;
        }
    };

    match opts.command {
        Command::Translate => write_translated_files(opts, &generated, stdout),
        Command::Build => build_artifact(opts, target, &generated, stdout),
        Command::Run | Command::Test => execute_generated(target, &generated, stdout),
        _ => ExitValue::DafnyError,
    }
}

fn resolve_target(opts: &DafnyOptions) -> Result<Target, String> {
    match (&opts.command, &opts.translate_target) {
        (Command::Translate, None) => Err(
            "Error: `translate` requires a target (e.g. `translate rs` or `--target:js`).\n"
                .to_owned(),
        ),
        (_, None) => Ok(Target::Rs),
        (_, Some(raw)) => Target::parse(raw)
            .ok_or_else(|| format!("Error: Unsupported compilation target '{raw}'.\n")),
    }
}

fn compute_stem(opts: &DafnyOptions, primary_basename: &str) -> String {
    let raw = opts.inputs.first().and_then(|p| p.file_stem()).map_or_else(
        || {
            Path::new(primary_basename)
                .file_stem()
                .map_or_else(|| "out".to_owned(), |s| s.to_string_lossy().into_owned())
        },
        |s| s.to_string_lossy().into_owned(),
    );
    if raw.is_empty() || raw == "<stdin>" {
        "out".to_owned()
    } else {
        raw
    }
}

fn write_translated_files(
    opts: &DafnyOptions,
    generated: &GeneratedCode,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let base_dir = opts
        .inputs
        .first()
        .and_then(|p| p.parent())
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));

    for (idx, (rel_path, content)) in generated.files.iter().enumerate() {
        let dest = if idx == 0
            && let Some(out) = &opts.output_path
        {
            out.clone()
        } else {
            base_dir.join(rel_path)
        };
        if let Err(err) = write_text(&dest, content) {
            let _ = writeln!(stdout, "Error writing '{}': {err}", dest.display());
            return ExitValue::PreprocessingError;
        }
    }
    ExitValue::Success
}

fn build_artifact(
    opts: &DafnyOptions,
    target: Target,
    generated: &GeneratedCode,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let work_dir = make_temp_dir("build");
    if let Err(err) = write_generated_in_dir(&work_dir, generated) {
        let _ = writeln!(stdout, "Error writing generated source: {err}");
        let _ = fs::remove_dir_all(&work_dir);
        return ExitValue::PreprocessingError;
    }

    let entry_src = work_dir.join(&generated.entry_file);
    let default_out_dir = opts
        .inputs
        .first()
        .and_then(|p| p.parent())
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let stem = generated
        .entry_file
        .file_stem()
        .map_or_else(|| "out".to_owned(), |s| s.to_string_lossy().into_owned());
    let dest = opts.output_path.clone().unwrap_or_else(|| match target {
        Target::Rs | Target::Go => default_out_dir.join(&stem),
        Target::Js | Target::Py | Target::Java | Target::Cs => {
            default_out_dir.join(&generated.entry_file)
        }
    });

    let res = match target {
        Target::Rs => compile_rust(&entry_src, &dest),
        Target::Go => compile_go(&entry_src, &dest),
        Target::Java => compile_java(&entry_src, &dest),
        Target::Js | Target::Py | Target::Cs => write_text(&dest, &generated.files[0].1)
            .map_err(|e| format!("Failed writing output '{}': {e}", dest.display())),
    };

    let _ = fs::remove_dir_all(&work_dir);
    match res {
        Ok(()) => ExitValue::Success,
        Err(msg) => {
            let _ = writeln!(stdout, "{msg}");
            ExitValue::DafnyError
        }
    }
}

fn execute_generated(
    target: Target,
    generated: &GeneratedCode,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let work_dir = make_temp_dir("run");
    if let Err(err) = write_generated_in_dir(&work_dir, generated) {
        let _ = writeln!(stdout, "Error writing generated source: {err}");
        let _ = fs::remove_dir_all(&work_dir);
        return ExitValue::PreprocessingError;
    }

    let entry_src = work_dir.join(&generated.entry_file);
    let out = match target {
        Target::Rs => {
            let bin = work_dir.join("program_bin");
            match compile_rust(&entry_src, &bin) {
                Ok(()) => run_child(ProcessCommand::new(&bin), stdout),
                Err(msg) => {
                    let _ = writeln!(stdout, "{msg}");
                    ExitValue::DafnyError
                }
            }
        }
        Target::Js => {
            let mut cmd = ProcessCommand::new("node");
            cmd.arg(&entry_src);
            run_child(cmd, stdout)
        }
        Target::Py => {
            let mut cmd = ProcessCommand::new("python3");
            cmd.arg(&entry_src);
            run_child(cmd, stdout)
        }
        Target::Java => {
            let classes_dir = work_dir.join("classes");
            if let Err(err) = fs::create_dir_all(&classes_dir) {
                let _ = writeln!(stdout, "Error preparing classes dir: {err}");
                let _ = fs::remove_dir_all(&work_dir);
                return ExitValue::PreprocessingError;
            }
            let compile_out = ProcessCommand::new("javac")
                .arg("-d")
                .arg(&classes_dir)
                .arg(&entry_src)
                .output();
            match compile_out {
                Ok(co) if co.status.success() => {
                    let class_name = generated
                        .entry_file
                        .file_stem()
                        .map_or_else(|| "Out".to_owned(), |s| s.to_string_lossy().into_owned());
                    let mut cmd = ProcessCommand::new("java");
                    cmd.arg("-cp").arg(&classes_dir).arg(class_name);
                    run_child(cmd, stdout)
                }
                Ok(co) => {
                    let _ = stdout.write_all(&co.stderr);
                    ExitValue::DafnyError
                }
                Err(err) => {
                    let _ = writeln!(stdout, "Failed to run javac: {err}");
                    ExitValue::DafnyError
                }
            }
        }
        Target::Go => {
            let mut cmd = ProcessCommand::new("go");
            cmd.arg("run").arg(&entry_src);
            run_child(cmd, stdout)
        }
        Target::Cs => {
            let _ = writeln!(
                stdout,
                "C# direct execution requires dotnet SDK; use `translate cs` or `build cs`."
            );
            ExitValue::DafnyError
        }
    };

    let _ = fs::remove_dir_all(&work_dir);
    out
}

fn compile_rust(src: &Path, dest: &Path) -> Result<(), String> {
    if let Some(parent) = dest.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent).map_err(|e| format!("Failed creating output dir: {e}"))?;
    }
    let abs_src = fs::canonicalize(src).unwrap_or_else(|_| src.to_path_buf());
    let abs_dest = if dest.is_absolute() {
        dest.to_path_buf()
    } else {
        std::env::current_dir()
            .unwrap_or_else(|_| PathBuf::from("."))
            .join(dest)
    };
    let out = ProcessCommand::new("rustc")
        .current_dir(std::env::temp_dir())
        .arg("--edition")
        .arg("2021")
        .arg("-O")
        .arg(abs_src)
        .arg("-o")
        .arg(abs_dest)
        .output()
        .map_err(|e| format!("Failed invoking rustc: {e}"))?;
    if out.status.success() {
        Ok(())
    } else {
        Err(format!(
            "Rust compilation failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        ))
    }
}

fn compile_go(src: &Path, dest: &Path) -> Result<(), String> {
    if let Some(parent) = dest.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent).map_err(|e| format!("Failed creating output dir: {e}"))?;
    }
    let out = ProcessCommand::new("go")
        .arg("build")
        .arg("-o")
        .arg(dest)
        .arg(src)
        .output()
        .map_err(|e| format!("Failed invoking go build: {e}"))?;
    if out.status.success() {
        Ok(())
    } else {
        Err(format!(
            "Go compilation failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        ))
    }
}

fn compile_java(src: &Path, dest: &Path) -> Result<(), String> {
    let out_dir = dest
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(out_dir).map_err(|e| format!("Failed creating output dir: {e}"))?;
    let out = ProcessCommand::new("javac")
        .arg("-d")
        .arg(out_dir)
        .arg(src)
        .output()
        .map_err(|e| format!("Failed invoking javac: {e}"))?;
    if out.status.success() {
        Ok(())
    } else {
        Err(format!(
            "Java compilation failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        ))
    }
}

fn run_child(mut cmd: ProcessCommand, stdout: &mut impl io::Write) -> ExitValue {
    match cmd.output() {
        Ok(out) => {
            let _ = stdout.write_all(&out.stdout);
            if !out.stderr.is_empty() {
                let _ = stdout.write_all(&out.stderr);
            }
            if out.status.success() {
                ExitValue::Success
            } else {
                ExitValue::DafnyError
            }
        }
        Err(err) => {
            let _ = writeln!(stdout, "Failed executing program: {err}");
            ExitValue::DafnyError
        }
    }
}

fn write_generated_in_dir(dir: &Path, generated: &GeneratedCode) -> io::Result<()> {
    for (rel, content) in &generated.files {
        write_text(&dir.join(rel), content)?;
    }
    Ok(())
}

fn make_temp_dir(kind: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("bayleaf_{kind}_{}_{seq}", std::process::id()));
    let _ = fs::create_dir_all(&dir);
    dir
}

fn write_text(path: &Path, content: &str) -> io::Result<()> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    fs::write(path, content)
}
