use std::borrow::Cow;
use std::fs;
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};
use std::process::Command as ProcessCommand;
use std::sync::atomic::{AtomicUsize, Ordering};

use bayleaf_codegen::dast::SourceNames;
use bayleaf_codegen::outline::{Outline, Unit};
use bayleaf_codegen::{CodegenOptions, GeneratedCode, Target, compile_with_sources};
use bayleaf_core::{Command, DafnyOptions, ExitValue, format_resolve_success_summary};
use bayleaf_rewrite::rewrite_program;

use crate::pipeline::{load_and_parse, resolve_loaded, write_file_creating_parents};
use crate::verify_rewritten_program;

const TRANSLATION_ABORTED_MSG: &[u8] =
    b"Translation was aborted because warnings were found and --allow-warnings was not specified\n";

static TMP_SEQ: AtomicUsize = AtomicUsize::new(1);

/// Execute `translate`, `build`, `run`, or `test`.
pub fn run_codegen(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    for note in &opts.cli_notes {
        let _ = writeln!(stdout, "{note}");
    }
    let target = match resolve_target(opts) {
        Ok(t) => t,
        Err((msg, exit)) => {
            let _ = stdout.write_all(msg.as_bytes());
            return exit;
        }
    };

    let program = match load_and_parse(opts, stdin_override, stdout, "out.dfy") {
        Ok(p) => p,
        Err(exit) => return exit,
    };

    let resolved = match resolve_loaded(&program, opts, stdout) {
        Ok(r) => r,
        Err(exit) => return exit,
    };

    if opts.no_verify {
        let _ = stdout.write_all(format_resolve_success_summary().as_bytes());
    } else {
        let rewritten = rewrite_program(&resolved, opts);
        let verify_exit = verify_rewritten_program(&rewritten, &program.sources, opts, stdout);
        if verify_exit != ExitValue::Success {
            return verify_exit;
        }
    }
    if !resolved.warnings.is_empty() && !opts.allow_warnings {
        let _ = stdout.write_all(TRANSLATION_ABORTED_MSG);
        return ExitValue::CompileError;
    }

    let stem = match opts.command {
        Command::Translate => output_base(opts).1,
        _ => compute_stem(opts, &program.primary_basename),
    };
    let programs: Vec<_> = (program.loaded.units.iter())
        .map(|u| resolved.with_inherited(&u.program))
        .collect();
    let units: Vec<Unit<'_>> = (program.loaded.units.iter().zip(&programs))
        .map(|(u, program)| Unit {
            program,
            is_included: !u.is_root,
            is_library: u.is_library,
        })
        .collect();
    let cg_opts = CodegenOptions {
        target,
        stem,
        test_mode: opts.command == Command::Test,
        test_filters: opts.methods_to_test.iter().cloned().collect(),
        optimize_erasable_datatype_wrappers: opts.optimize_erasable_datatype_wrappers,
        unicode_char: opts.unicode_char,
        enforce_determinism: opts.enforce_determinism,
        emit_uncompilable_code: opts.emit_uncompilable_code,
        general_traits: opts.general_traits,
        outline: Outline::new(&units),
    };
    let sources = SourceNames {
        map: &program.sources,
        use_basename: opts.use_basename_for_filename,
        show_snippets: opts.show_snippets,
        verbose: opts.verbose,
    };
    let generated = match compile_with_sources(&resolved, &cg_opts, Some(sources)) {
        Ok(g) => g,
        // The target does not support a construct of the program.
        Err(msg) if msg.contains("): Error: ") => {
            let _ = writeln!(stdout, "{msg}");
            return ExitValue::CompileError;
        }
        Err(msg) => {
            let _ = writeln!(stdout, "Error during code generation: {msg}");
            return ExitValue::CompileError;
        }
    };

    match opts.command {
        Command::Translate => write_translated_files(opts, target, &generated, stdout),
        Command::Build => {
            if writes_target_files(opts, target) {
                let exit = write_translated_files(opts, target, &generated, stdout);
                // Python and JavaScript run the translated files.
                if exit != ExitValue::Success || matches!(target, Target::Py | Target::Js) {
                    return exit;
                }
            }
            build_artifact(opts, target, &generated, stdout)
        }
        Command::Run | Command::Test => {
            if writes_target_files(opts, target) {
                let exit = write_translated_files(opts, target, &generated, stdout);
                if exit != ExitValue::Success {
                    return exit;
                }
            }
            let mut stdout = ProgramOutput::new(stdout, opts.verbose);
            execute_generated(target, &generated, &opts.program_args, &mut stdout)
        }
        _ => ExitValue::DafnyError,
    }
}

fn resolve_target(opts: &DafnyOptions) -> Result<Target, (String, ExitValue)> {
    let unsupported = |raw: &str| {
        let msg = format!("Error: Unsupported compilation target '{raw}'.\n");
        (msg, ExitValue::DafnyError)
    };
    match (&opts.command, opts.translate_target.as_deref()) {
        (Command::Translate, None) => Err((
            "Error: `translate` requires a target (e.g. `translate rs` or `--target:js`).\n"
                .to_owned(),
            ExitValue::DafnyError,
        )),
        (Command::Translate, Some(raw)) => Target::parse(raw).ok_or_else(|| unsupported(raw)),
        (_, None) => Ok(Target::Cs),
        (_, Some(raw @ ("cpp" | "lib" | "dfy"))) => Err(unsupported(raw)),
        (_, Some(raw)) => Target::parse(raw)
            .filter(|t| t.extension() == raw)
            .ok_or_else(|| {
                let msg = format!(
                    "*** Error: No compiler found for target \"{raw}\"; expecting one of 'cs' (C#), 'js' (JavaScript), 'go' (Go), 'java' (Java), 'py' (Python), 'cpp' (C++), 'lib' (Dafny Library (.doo)), 'rs' (Rust), 'dfy' (ResolvedDesugaredExecutableDafny)\n"
                );
                (msg, ExitValue::PreprocessingError)
            }),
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

/// If `run` or `build` leaves the translated files next to the program. Dafny always does it for
/// some targets; here an option must ask for it, or ask for the list of the files.
fn writes_target_files(opts: &DafnyOptions, target: Target) -> bool {
    let is_kept = match target {
        Target::Py | Target::Go | Target::Rs => true,
        Target::Js => opts.command == Command::Build,
        Target::Cs | Target::Java => false,
    };
    opts.spill_translation || (opts.verbose && is_kept)
}

/// Writes the files to the places where Dafny puts them. The name from `--output` loses its extension.
fn write_translated_files(
    opts: &DafnyOptions,
    target: Target,
    generated: &GeneratedCode,
    stdout: &mut impl io::Write,
) -> ExitValue {
    if generated.files.is_empty() {
        let _ = writeln!(
            stdout,
            "Error during code generation: no output files emitted."
        );
        return ExitValue::CompileError;
    }

    let (output_folder, stem) = output_base(opts);
    let folder = match target {
        Target::Cs | Target::Js => output_folder.clone(),
        Target::Py => output_folder.join(format!("{stem}-py")),
        Target::Java => output_folder.join(format!("{stem}-java")),
        Target::Go => output_folder.join(format!("{stem}-go")).join("src"),
        Target::Rs => output_folder.join(format!("{stem}-rust")).join("src"),
    };
    let class_name: String = (stem.chars())
        .map(|c| if c.is_alphanumeric() { c } else { '_' })
        .collect();
    let class_name = if class_name.is_empty() {
        "_"
    } else {
        &class_name
    };
    let java_name = format!("{class_name}.java");
    for (rel_path, content) in &generated.files {
        let is_entry = *rel_path == generated.entry_file;
        let mut content = Cow::Borrowed(content.as_str());
        let dest = match target {
            Target::Py if is_entry => folder.join("__main__.py"),
            Target::Java if is_entry => {
                // The class has another name if the program uses the name of the file. Java then
                // accepts the class only if it is not public.
                if *rel_path != Path::new(&java_name) {
                    content = Cow::Owned(content.replacen("public class ", "class ", 1));
                }
                folder.join(&java_name)
            }
            _ => folder.join(rel_path),
        };
        if let Err(err) = write_file_creating_parents(&dest, &content) {
            let _ = writeln!(stdout, "Error writing '{}': {err}", dest.display());
            return ExitValue::CompileError;
        }
        if opts.verbose {
            let what = if is_entry {
                "Wrote textual form of target program to"
            } else {
                "Additional output written to"
            };
            let shown = dest.strip_prefix(&output_folder).unwrap_or(&dest);
            let _ = writeln!(stdout, "{what} {}", shown.display());
        }
    }
    ExitValue::Success
}

fn non_empty_parent(path: &Path) -> Option<&Path> {
    path.parent().filter(|p| !p.as_os_str().is_empty())
}

/// The folder and the base name of the output of `translate`.
fn output_base(opts: &DafnyOptions) -> (PathBuf, String) {
    let path = opts.output_path.as_deref().or_else(|| {
        let first = opts.inputs.first();
        first.map(PathBuf::as_path)
    });
    // Without a name after the last `/`, the name of the output is empty.
    if let Some(folder) = path.filter(|path| path.to_string_lossy().ends_with('/')) {
        return (folder.to_path_buf(), String::new());
    }
    let folder = path
        .and_then(non_empty_parent)
        .unwrap_or_else(|| Path::new("."));
    let stem = path.and_then(Path::file_stem).map_or_else(
        || "stdin".to_owned(),
        |stem| stem.to_string_lossy().into_owned(),
    );
    (folder.to_path_buf(), stem)
}

/// Directory of the first input file, or `.`.
fn input_dir(opts: &DafnyOptions) -> &Path {
    opts.inputs
        .first()
        .and_then(|p| non_empty_parent(p))
        .unwrap_or_else(|| Path::new("."))
}

/// Write the generated sources into a fresh temporary directory that is removed on drop.
fn write_temp_sources(
    kind: &str,
    generated: &GeneratedCode,
    stdout: &mut impl io::Write,
) -> Result<TempWorkDir, ExitValue> {
    let work_dir = make_temp_dir(kind).map_err(|err| {
        let _ = writeln!(stdout, "Error creating temporary {kind} directory: {err}");
        ExitValue::PreprocessingError
    })?;
    if let Err(err) = write_generated_in_dir(&work_dir, generated) {
        let _ = writeln!(stdout, "Error writing generated source: {err}");
        return Err(ExitValue::CompileError);
    }
    Ok(work_dir)
}

fn build_artifact(
    opts: &DafnyOptions,
    target: Target,
    generated: &GeneratedCode,
    stdout: &mut impl io::Write,
) -> ExitValue {
    let work_dir = match write_temp_sources("build", generated, stdout) {
        Ok(dir) => dir,
        Err(exit) => return exit,
    };

    let entry_src = work_dir.join(&generated.entry_file);
    let default_out_dir = input_dir(opts);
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
        Target::Go => compile_go(&work_dir, &dest),
        Target::Java => compile_java(&entry_src, &dest),
        Target::Cs => compile_csharp(&work_dir, &entry_src, &dest),
        Target::Js | Target::Py => write_script_outputs(opts, generated, default_out_dir, &dest),
    };

    drop(work_dir);
    match res {
        Ok(()) => ExitValue::Success,
        Err(msg) => {
            let _ = writeln!(stdout, "{msg}");
            ExitValue::CompileError
        }
    }
}

fn write_script_outputs(
    opts: &DafnyOptions,
    generated: &GeneratedCode,
    default_out_dir: &Path,
    dest: &Path,
) -> Result<(), String> {
    if generated.files.is_empty() {
        return Err("Code generation produced no output files.".to_owned());
    }
    let write = |path: &Path, content: &str| {
        write_file_creating_parents(path, content)
            .map_err(|e| format!("Failed writing output '{}': {e}", path.display()))
    };
    if opts.output_path.is_some() {
        let entry = generated
            .files
            .iter()
            .find(|(rel, _)| rel == &generated.entry_file)
            .or_else(|| generated.files.first())
            .ok_or_else(|| "Code generation produced no entry file.".to_owned())?;
        write(dest, &entry.1)?;
        let extra_dir = non_empty_parent(dest).unwrap_or(default_out_dir);
        for (rel, content) in &generated.files {
            if rel != &entry.0 {
                write(&extra_dir.join(rel), content)?;
            }
        }
    } else {
        for (rel, content) in &generated.files {
            write(&default_out_dir.join(rel), content)?;
        }
    }
    Ok(())
}

fn execute_generated(
    target: Target,
    generated: &GeneratedCode,
    args: &[String],
    stdout: &mut ProgramOutput<'_, impl io::Write>,
) -> ExitValue {
    let work_dir = match write_temp_sources("run", generated, stdout) {
        Ok(dir) => dir,
        Err(exit) => return exit,
    };

    let entry_src = work_dir.join(&generated.entry_file);
    let out = match target {
        Target::Rs => {
            let bin = work_dir.join("program_bin");
            match compile_rust(&entry_src, &bin) {
                Ok(()) => run_child(ProcessCommand::new(&bin).args(args), stdout),
                Err(msg) => {
                    let _ = writeln!(stdout, "{msg}");
                    ExitValue::CompileError
                }
            }
        }
        Target::Js => run_child(
            ProcessCommand::new("node").arg(&entry_src).args(args),
            stdout,
        ),
        Target::Py => run_child(
            ProcessCommand::new("python3").arg(&entry_src).args(args),
            stdout,
        ),
        Target::Java => execute_java(&work_dir, &entry_src, generated, args, stdout),
        Target::Go => execute_go(&work_dir, args, stdout),
        Target::Cs => execute_csharp(&work_dir, &entry_src, args, stdout),
    };

    drop(work_dir);
    out
}

fn execute_java(
    work_dir: &Path,
    entry_src: &Path,
    generated: &GeneratedCode,
    args: &[String],
    stdout: &mut ProgramOutput<'_, impl io::Write>,
) -> ExitValue {
    let classes_dir = work_dir.join("classes");
    if let Err(err) = fs::create_dir_all(&classes_dir) {
        let _ = writeln!(stdout, "Error preparing classes dir: {err}");
        return ExitValue::PreprocessingError;
    }
    // Without a source path, `javac` also reads `Arrays.java` or `Set.java` in the user's folder.
    let compile_out = ProcessCommand::new("javac")
        .arg("-sourcepath")
        .arg(&classes_dir)
        .arg("-d")
        .arg(&classes_dir)
        .arg(entry_src)
        .output();
    match compile_out {
        Ok(co) if co.status.success() => {
            let class_name = generated
                .entry_file
                .file_stem()
                .map_or_else(|| "Out".to_owned(), |s| s.to_string_lossy().into_owned());
            run_child(
                ProcessCommand::new("java")
                    .arg("-cp")
                    .arg(&classes_dir)
                    .arg(class_name)
                    .args(args),
                stdout,
            )
        }
        Ok(co) => {
            let _ = stdout.write_all(&co.stderr);
            ExitValue::CompileError
        }
        Err(err) => {
            let _ = writeln!(stdout, "Failed to run javac: {err}");
            ExitValue::CompileError
        }
    }
}

fn create_dir(dir: &Path) -> Result<(), String> {
    fs::create_dir_all(dir).map_err(|e| format!("Failed creating output dir: {e}"))
}

fn absolute_in_cwd(path: &Path) -> PathBuf {
    if path.is_absolute() {
        path.to_path_buf()
    } else {
        std::env::current_dir()
            .unwrap_or_else(|_| PathBuf::from("."))
            .join(path)
    }
}

fn run_compiler(cmd: &mut ProcessCommand, tool: &str, language: &str) -> Result<(), String> {
    let out = cmd
        .output()
        .map_err(|e| format!("Failed invoking {tool}: {e}"))?;
    if out.status.success() {
        Ok(())
    } else {
        Err(format!(
            "{language} compilation failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        ))
    }
}

fn compile_rust(src: &Path, dest: &Path) -> Result<(), String> {
    if let Some(parent) = non_empty_parent(dest) {
        create_dir(parent)?;
    }
    let abs_src = fs::canonicalize(src).unwrap_or_else(|_| src.to_path_buf());
    run_compiler(
        ProcessCommand::new("rustc")
            .current_dir(std::env::temp_dir())
            .arg("--edition")
            .arg("2021")
            .arg("-O")
            // Without this, the file name must be a valid crate name.
            .args(["--crate-name", "dafny_program"])
            .arg(abs_src)
            .arg("-o")
            .arg(absolute_in_cwd(dest)),
        "rustc",
        "Rust",
    )
}

fn ensure_go_mod(work_dir: &Path) -> Result<(), String> {
    let go_mod = work_dir.join("go.mod");
    if !go_mod.exists() {
        fs::write(&go_mod, "module bayleaf_out\n\ngo 1.21\n")
            .map_err(|e| format!("Failed creating go.mod: {e}"))?;
    }
    Ok(())
}

fn execute_go(
    work_dir: &Path,
    args: &[String],
    stdout: &mut ProgramOutput<'_, impl io::Write>,
) -> ExitValue {
    if let Err(msg) = ensure_go_mod(work_dir) {
        let _ = writeln!(stdout, "{msg}");
        return ExitValue::CompileError;
    }
    run_child(
        ProcessCommand::new("go")
            .current_dir(work_dir)
            .arg("run")
            .arg(".")
            .args(args),
        stdout,
    )
}

fn find_dotnet() -> Option<PathBuf> {
    let from_root = std::env::var_os("DOTNET_ROOT").map(|root| PathBuf::from(root).join("dotnet"));
    let path_var = std::env::var_os("PATH");
    let from_path = path_var
        .iter()
        .flat_map(std::env::split_paths)
        .map(|dir| dir.join("dotnet"));
    let well_known = [
        "/opt/homebrew/opt/dotnet/bin/dotnet",
        "/opt/homebrew/opt/dotnet@8/bin/dotnet",
        "/opt/homebrew/bin/dotnet",
        "/usr/local/share/dotnet/dotnet",
    ]
    .map(PathBuf::from);
    from_root
        .into_iter()
        .chain(from_path)
        .chain(well_known)
        .find(|candidate| candidate.is_file())
}

fn execute_csharp(
    work_dir: &Path,
    entry_src: &Path,
    args: &[String],
    stdout: &mut ProgramOutput<'_, impl io::Write>,
) -> ExitValue {
    let bin_dir = work_dir.join("bin");
    let dll_path = bin_dir.join("bayleaf_build.dll");
    if let Err(msg) = compile_csharp(work_dir, entry_src, &dll_path) {
        let _ = writeln!(stdout, "{msg}");
        return ExitValue::CompileError;
    }
    let Some(dotnet) = find_dotnet() else {
        let _ = writeln!(
            stdout,
            "C# direct execution requires the .NET SDK (`dotnet`); use `translate cs` or `build cs`."
        );
        return ExitValue::CompileError;
    };
    run_child(
        ProcessCommand::new(dotnet)
            .env("DOTNET_CLI_TELEMETRY_OPTOUT", "1")
            .env("DOTNET_NOLOGO", "1")
            .arg(&dll_path)
            .args(args),
        stdout,
    )
}

fn compile_go(work_dir: &Path, dest: &Path) -> Result<(), String> {
    if let Some(parent) = non_empty_parent(dest) {
        create_dir(parent)?;
    }
    ensure_go_mod(work_dir)?;
    run_compiler(
        ProcessCommand::new("go")
            .current_dir(work_dir)
            .arg("build")
            .arg("-o")
            .arg(absolute_in_cwd(dest))
            .arg("."),
        "go build",
        "Go",
    )
}

fn compile_java(src: &Path, dest: &Path) -> Result<(), String> {
    let out_dir = non_empty_parent(dest).unwrap_or_else(|| Path::new("."));
    create_dir(out_dir)?;
    run_compiler(
        ProcessCommand::new("javac")
            .arg("-sourcepath")
            .arg(non_empty_parent(src).unwrap_or_else(|| Path::new(".")))
            .arg("-d")
            .arg(out_dir)
            .arg(src),
        "javac",
        "Java",
    )
}

fn compile_csharp(work_dir: &Path, src: &Path, dest: &Path) -> Result<(), String> {
    let out_dir = non_empty_parent(dest).unwrap_or_else(|| Path::new("."));
    create_dir(out_dir)?;

    let csproj = work_dir.join("bayleaf_build.csproj");
    let csproj_body = "<Project Sdk=\"Microsoft.NET.Sdk\">\n\
        <PropertyGroup>\n\
          <OutputType>Exe</OutputType>\n\
          <TargetFramework>net8.0</TargetFramework>\n\
          <RollForward>Major</RollForward>\n\
          <EnableDefaultCompileItems>false</EnableDefaultCompileItems>\n\
        </PropertyGroup>\n\
        <ItemGroup>\n\
          <Compile Include=\"*.cs\" />\n\
        </ItemGroup>\n\
      </Project>\n";
    fs::write(&csproj, csproj_body).map_err(|e| format!("Failed creating C# project: {e}"))?;

    if let Some(dotnet) = find_dotnet() {
        return match ProcessCommand::new(dotnet)
            .env("DOTNET_CLI_TELEMETRY_OPTOUT", "1")
            .env("DOTNET_NOLOGO", "1")
            .arg("build")
            .arg(&csproj)
            .arg("-c")
            .arg("Release")
            .arg("--nologo")
            .arg("-o")
            .arg(out_dir)
            .output()
        {
            Ok(out) if out.status.success() => Ok(()),
            Ok(out) => Err(format!(
                "C# compilation failed:\n{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            )),
            Err(err) => Err(format!("Failed invoking dotnet: {err}")),
        };
    }

    match ProcessCommand::new("csc")
        .arg(format!("-out:{}", dest.display()))
        .arg(src)
        .output()
    {
        Ok(out) if out.status.success() => Ok(()),
        Ok(out) => Err(format!(
            "C# compilation failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        )),
        Err(_) => Err(
            "C# compilation (`build cs`) requires the .NET SDK (`dotnet`) or `csc` compiler on PATH; use `translate cs` to emit `.cs` source without compiling."
                .to_owned(),
        ),
    }
}

/// Run the compiled program. Dafny has one exit code for a program that fails.
/// The output of `run` and `test`, with the line that `--verbose` prints before the program starts.
struct ProgramOutput<'a, W: io::Write> {
    out: &'a mut W,
    is_verbose: bool,
}

impl<'a, W: io::Write> ProgramOutput<'a, W> {
    const fn new(out: &'a mut W, is_verbose: bool) -> Self {
        Self { out, is_verbose }
    }
}

impl<W: io::Write> io::Write for ProgramOutput<'_, W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.out.write(bytes)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.out.flush()
    }
}

fn run_child(
    cmd: &mut ProcessCommand,
    stdout: &mut ProgramOutput<'_, impl io::Write>,
) -> ExitValue {
    if stdout.is_verbose {
        let _ = stdout.write_all(b"Running...\n\n");
    }
    match cmd.output() {
        Ok(out) => {
            let _ = stdout.write_all(&out.stdout);
            let _ = io::Write::write_all(&mut io::stderr(), &out.stderr);
            if out.status.success() {
                ExitValue::Success
            } else {
                ExitValue::CompileError
            }
        }
        Err(err) => {
            let _ = writeln!(stdout, "Failed executing program: {err}");
            ExitValue::CompileError
        }
    }
}

fn write_generated_in_dir(dir: &Path, generated: &GeneratedCode) -> io::Result<()> {
    for (rel, content) in &generated.files {
        write_file_creating_parents(&dir.join(rel), content)?;
    }
    Ok(())
}

struct TempWorkDir(PathBuf);

impl std::ops::Deref for TempWorkDir {
    type Target = Path;

    fn deref(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempWorkDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn make_temp_dir(kind: &str) -> io::Result<TempWorkDir> {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("bayleaf_{kind}_{}_{seq}", std::process::id()));
    fs::create_dir_all(&dir)?;
    Ok(TempWorkDir(dir))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn temp_work_dir_is_removed_on_drop() {
        let dir = make_temp_dir("drop_test").expect("create temp dir");
        let path = dir.to_path_buf();
        assert!(path.is_dir());
        drop(dir);
        assert!(!path.exists());
    }
}
