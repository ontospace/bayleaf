use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Component, Path, PathBuf};

use bayleaf_core::{DafnyOptions, Diagnostic, ExitValue, FileId, Severity, SourceMap, Span};

use crate::doo::{
    check_doo_compatibility, expand_project_includes, file_display_name, load_doo_bytes,
    load_doo_path, load_project_config,
};
use crate::lexer::lex;
use crate::model::ast::Program;
use crate::parser::{lint_precedence, parse_file};

#[derive(Debug)]
pub struct LoadedUnit {
    pub file_id: FileId,
    pub path: PathBuf,
    pub is_root: bool,
    pub is_library: bool,
    pub program: Program,
    /// The byte offset of the start of each line. Some messages name a line.
    pub line_starts: Vec<u32>,
}

/// The start of each line in a file, for [`LoadedUnit::line_starts`].
#[must_use]
pub fn line_starts(sources: &SourceMap, file: FileId) -> Vec<u32> {
    (sources.get(file)).map_or_else(Vec::new, |f| f.line_starts().to_vec())
}

#[derive(Debug)]
pub struct LoadResult {
    pub units: Vec<LoadedUnit>,
    /// Not empty only if there is an error. Then it also has the parser's warnings, in
    /// report order.
    pub diagnostics: Vec<Diagnostic>,
    /// The parser's warnings, if there is no error.
    pub warnings: Vec<Diagnostic>,
    pub exit_override: Option<ExitValue>,
}

/// Is there an error among `diagnostics`? Warnings alone do not stop a command.
#[must_use]
pub fn has_errors(diagnostics: &[Diagnostic]) -> bool {
    diagnostics.iter().any(|d| d.severity == Severity::Error)
}

struct Loader<'a> {
    sources: &'a mut SourceMap,
    opts: DafnyOptions,
    visited: HashSet<PathBuf>,
    visited_libs: HashSet<PathBuf>,
    queue: Vec<PathBuf>,
    /// The included files that are not read yet. Dafny reads the last one first.
    includes: Vec<(PathBuf, Span)>,
    units: Vec<LoadedUnit>,
    diagnostics: Vec<Diagnostic>,
    exit_override: Option<ExitValue>,
}

impl<'a> Loader<'a> {
    fn new(sources: &'a mut SourceMap, opts: &DafnyOptions) -> Self {
        Self {
            sources,
            opts: opts.clone(),
            visited: HashSet::new(),
            visited_libs: HashSet::new(),
            queue: Vec::new(),
            includes: Vec::new(),
            units: Vec::new(),
            diagnostics: Vec::new(),
            exit_override: None,
        }
    }

    fn finish(self) -> LoadResult {
        let (diagnostics, warnings) = if has_errors(&self.diagnostics) {
            (self.diagnostics, Vec::new())
        } else {
            (Vec::new(), self.diagnostics)
        };
        LoadResult {
            units: self.units,
            diagnostics,
            warnings,
            exit_override: self.exit_override,
        }
    }

    /// Register `text` as a source file, then lex and parse it.
    fn parse_source_with(
        &mut self,
        path: &Path,
        is_stdin: bool,
        text: String,
        skip_module_lint: bool,
    ) -> (FileId, Program) {
        let id = self.sources.add_file(path, is_stdin, text);
        let text_ref = self.sources.get(id).map_or("", |f| f.text.as_str());
        let (tokens, lex_diags) = lex(id, text_ref, self.opts.unicode_char);
        self.diagnostics.extend(lex_diags);
        let (mut program, parse_diags) = parse_file(self.sources, id, &tokens, &self.opts);
        if !(skip_module_lint && has_extension(path, "doo")) {
            crate::parser::precedence::lint_precedence_with(
                &mut program,
                &tokens,
                self.sources,
                id,
                skip_module_lint,
            );
        }
        self.diagnostics.extend(parse_diags);
        (id, program)
    }

    fn push_library(&mut self, path: &Path, source: &str) {
        let (file_id, program) = self.parse_source_with(path, false, source.to_owned(), true);
        if has_extension(path, "dfy") {
            let folder = path.parent().unwrap_or_else(|| Path::new("."));
            self.queue_includes(&program, folder);
        }
        self.units.push(LoadedUnit {
            file_id,
            path: path.to_path_buf(),
            is_root: false,
            is_library: true,
            program,
            line_starts: line_starts(self.sources, file_id),
        });
    }

    /// Queue the files `program` includes, resolved against `base_dir`.
    fn queue_includes(&mut self, program: &Program, base_dir: &Path) {
        for inc in &program.includes {
            let next = full_path(&base_dir.join(&inc.path));
            self.includes.push((next, inc.span));
        }
    }

    /// Reports the files of `self.includes` that do not exist, from `first` on.
    fn check_includes(&mut self, first: usize) {
        let new = self.includes.split_off(first);
        for (path, span) in new {
            if path.exists() {
                self.includes.push((path, span));
            } else {
                let msg = format!("Included file '{}' not found", path.display());
                self.diagnostics.push(Diagnostic::error(span, msg));
            }
        }
    }

    fn load_doo_unit(&mut self, path: &Path, enforce_compat: bool) {
        let norm = file_identity(path);
        if !self.visited_libs.insert(norm) {
            return;
        }
        if has_extension(path, "dfy") {
            let path = full_path(path);
            if self.visited.insert(file_identity(&path))
                && let Ok(text) = read_source_text(&path)
            {
                self.push_library(&path, &text);
            }
            return;
        }
        match load_doo_path(path) {
            Ok(doo) => {
                if enforce_compat
                    && let Err(msg) =
                        check_doo_compatibility(&file_display_name(path), &doo.manifest, &self.opts)
                {
                    self.diagnostics.push(Diagnostic::error(Span::dummy(), msg));
                    return;
                }
                self.push_library(path, &doo.program_source);
            }
            Err(err) => {
                if err.is_io_or_format {
                    self.exit_override = Some(ExitValue::PreprocessingError);
                }
                self.diagnostics
                    .push(Diagnostic::error(Span::dummy(), err.message));
            }
        }
    }

    fn load_bundled_stdlib(&mut self) {
        self.load_bundled_doo_asset("DafnyStandardLibraries.doo", crate::doo::BUNDLED_STDLIB_DOO);
        if !matches!(
            self.opts.translate_target.as_deref(),
            Some("rs" | "cpp" | "dfy")
        ) {
            self.load_bundled_doo_asset(
                "DafnyStandardLibraries-notarget.doo",
                crate::doo::BUNDLED_STDLIB_NOTARGET_DOO,
            );
        }
    }

    fn load_bundled_doo_asset(&mut self, name: &str, bytes: &[u8]) {
        let cached: &Result<crate::doo::DooFile, String> = if name == "DafnyStandardLibraries.doo" {
            static STDLIB: std::sync::OnceLock<Result<crate::doo::DooFile, String>> =
                std::sync::OnceLock::new();
            STDLIB.get_or_init(|| load_doo_bytes(name, bytes).map_err(|e| e.message))
        } else if name == "DafnyStandardLibraries-notarget.doo" {
            static STDLIB_NT: std::sync::OnceLock<Result<crate::doo::DooFile, String>> =
                std::sync::OnceLock::new();
            STDLIB_NT.get_or_init(|| load_doo_bytes(name, bytes).map_err(|e| e.message))
        } else {
            match load_doo_bytes(name, bytes) {
                Ok(doo) => {
                    self.push_library(Path::new(name), &doo.program_source);
                    return;
                }
                Err(err) => {
                    self.diagnostics
                        .push(Diagnostic::error(Span::dummy(), err.message));
                    return;
                }
            }
        };
        match cached {
            Ok(doo) => self.push_library(Path::new(name), &doo.program_source),
            Err(msg) => {
                self.diagnostics
                    .push(Diagnostic::error(Span::dummy(), msg.clone()));
            }
        }
    }
}

/// Load a set of root `.dfy`/`.doo` paths (or `<stdin>`), `--library` `.doo`s, `--standard-libraries`,
/// and transitively parse all `include` files.
#[must_use]
pub fn load_program_with_includes(
    sources: &mut SourceMap,
    inputs: &[PathBuf],
    stdin_text: Option<String>,
    opts: &DafnyOptions,
) -> LoadResult {
    let mut loader = Loader::new(sources, opts);
    let mut doo_inputs = Vec::new();

    for input in inputs {
        if has_extension(input, "doo") {
            doo_inputs.push(input);
        } else if has_extension(input, "toml") {
            match load_project_config(input) {
                Ok(cfg) => {
                    let project_dir = (input.parent())
                        .filter(|dir| !dir.as_os_str().is_empty())
                        .unwrap_or_else(|| Path::new("."));
                    for (name, value) in &cfg.options {
                        // The driver reports a value that an option does not accept.
                        let _ = loader.opts.apply_project_value(name, value, project_dir);
                    }
                    for file in expand_project_includes(project_dir, &cfg) {
                        loader.queue.push(full_path(&file));
                    }
                }
                Err(err) => {
                    loader.exit_override = Some(ExitValue::PreprocessingError);
                    loader
                        .diagnostics
                        .push(Diagnostic::error(Span::dummy(), err.error.message));
                }
            }
        } else {
            loader.queue.push(full_path(input));
        }
    }

    // Stdin includes queue after root CLI inputs so an included file cannot shadow a root input.
    if let Some(text) = stdin_text {
        let path = PathBuf::from("<stdin>");
        let (file_id, program) = loader.parse_source_with(&path, true, text, false);
        let base_dir = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
        loader.queue_includes(&program, &base_dir);
        loader.units.push(LoadedUnit {
            file_id,
            path,
            is_root: true,
            is_library: false,
            program,
            line_starts: line_starts(loader.sources, file_id),
        });
    }

    for doo_path in doo_inputs {
        loader.load_doo_unit(doo_path, false);
    }

    for lib in &opts.libraries {
        loader.load_doo_unit(lib, true);
    }

    if loader.opts.standard_libraries {
        loader.load_bundled_stdlib();
    }

    let mut roots = std::mem::take(&mut loader.queue).into_iter();
    let mut roots_are_read = false;
    loop {
        let (path, is_root, include_span) = if let Some(path) = roots.next() {
            (path, true, None)
        } else {
            if !roots_are_read {
                roots_are_read = true;
                loader.check_includes(0);
            }
            match loader.includes.pop() {
                Some((path, span)) => (path, false, Some(span)),
                None => break,
            }
        };
        if !loader.visited.insert(file_identity(&path)) {
            continue;
        }
        let Ok(text) = read_source_text(&path) else {
            let span = include_span.unwrap_or_else(Span::dummy);
            let msg = if is_root {
                format!("File '{}' not found", path.display())
            } else {
                format!("Included file '{}' not found", path.display())
            };
            loader.diagnostics.push(Diagnostic::error(span, msg));
            if is_root {
                loader.exit_override = Some(ExitValue::PreprocessingError);
            }
            continue;
        };
        let (file_id, program) = loader.parse_source_with(&path, false, text, false);
        let parent_dir = path.parent().unwrap_or_else(|| Path::new("."));
        let first = loader.includes.len();
        loader.queue_includes(&program, parent_dir);
        if !is_root {
            loader.check_includes(first);
        }
        loader.units.push(LoadedUnit {
            file_id,
            path,
            is_root,
            is_library: false,
            program,
            line_starts: line_starts(loader.sources, file_id),
        });
    }

    loader.finish()
}

/// Read a source file like Dafny: a byte order mark selects UTF-16, and each malformed sequence
/// becomes U+FFFD.
///
/// # Errors
/// Returns an error if the file cannot be read.
pub fn read_source_text(path: &Path) -> std::io::Result<String> {
    fs::read(path).map(decode_source_text)
}

/// The text of the bytes of a source file. See [`read_source_text`].
#[must_use]
pub fn decode_source_text(bytes: Vec<u8>) -> String {
    let decode_utf16 = |units: &[u8], to_unit: fn([u8; 2]) -> u16| {
        let (pairs, _) = units.as_chunks::<2>();
        let units: Vec<u16> = pairs.iter().map(|pair| to_unit(*pair)).collect();
        String::from_utf16_lossy(&units)
    };
    match bytes.as_slice() {
        [0xFF, 0xFE, units @ ..] => decode_utf16(units, u16::from_le_bytes),
        [0xFE, 0xFF, units @ ..] => decode_utf16(units, u16::from_be_bytes),
        _ => String::from_utf8(bytes)
            .unwrap_or_else(|err| String::from_utf8_lossy(err.as_bytes()).into_owned()),
    }
}

fn has_extension(path: &Path, ext: &str) -> bool {
    path.extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| e.eq_ignore_ascii_case(ext))
}

/// Resolve dot segments as Dafny does, without replacing symlinks in diagnostics.
#[must_use]
pub fn full_path(path: &Path) -> PathBuf {
    let mut full = PathBuf::new();
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("/"));
    for part in cwd.join(path).components() {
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

/// Use the physical file only for cycle detection and duplicate inputs.
fn file_identity(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

fn normalize_virtual_path(raw: &str) -> String {
    let normalized = raw.replace('\\', "/");
    let mut parts: Vec<&str> = Vec::new();
    for seg in normalized.split('/') {
        match seg {
            "" | "." => {}
            ".." => {
                parts.pop();
            }
            other => parts.push(other),
        }
    }
    parts.join("/")
}

fn join_virtual_path(base_file: &str, relative: &str) -> String {
    if relative.starts_with('/') || relative.starts_with('\\') {
        return normalize_virtual_path(relative);
    }
    let normalized_base = normalize_virtual_path(base_file);
    match normalized_base.rsplit_once('/') {
        Some((parent, _)) => normalize_virtual_path(&format!("{parent}/{relative}")),
        None => normalize_virtual_path(relative),
    }
}

/// Load a multi-file Dafny project strictly from memory (no filesystem or env access).
///
/// Resolves `include` directives transitively against `files`, and loads the bundled
/// pinned upstream Dafny nightly standard library when `opts.standard_libraries` is enabled.
#[must_use]
pub fn load_program_in_memory(
    sources: &mut SourceMap,
    files: &[(String, String)],
    entry_path: &str,
    opts: &DafnyOptions,
) -> LoadResult {
    let mut file_map: BTreeMap<String, String> = BTreeMap::new();
    for (path, content) in files {
        file_map.insert(normalize_virtual_path(path), content.clone());
    }

    let mut loader = Loader::new(sources, opts);
    let mut virtual_stack: Vec<(String, bool, Option<Span>)> =
        vec![(normalize_virtual_path(entry_path), true, None)];
    let mut visited_virtual: HashSet<String> = HashSet::new();

    if loader.opts.standard_libraries {
        loader.load_bundled_stdlib();
    }

    // Dafny reads the last include first.
    while let Some((vpath, is_root, include_span)) = virtual_stack.pop() {
        if !visited_virtual.insert(vpath.clone()) {
            continue;
        }
        let Some(text) = file_map.get(&vpath).cloned() else {
            let span = include_span.unwrap_or_else(Span::dummy);
            let msg = if is_root {
                format!("File '{vpath}' not found")
            } else {
                format!("Included file '{vpath}' not found")
            };
            loader.diagnostics.push(Diagnostic::error(span, msg));
            if is_root {
                loader.exit_override = Some(ExitValue::PreprocessingError);
            }
            continue;
        };
        let id = loader.sources.add_file(&vpath, false, text.clone());
        let (tokens, lex_diags) = lex(id, &text, loader.opts.unicode_char);
        loader.diagnostics.extend(lex_diags);
        let (mut program, parse_diags) = parse_file(loader.sources, id, &tokens, &loader.opts);
        lint_precedence(&mut program, &tokens, loader.sources, id);
        loader.diagnostics.extend(parse_diags);
        for inc in &program.includes {
            let next = join_virtual_path(&vpath, &inc.path);
            virtual_stack.push((next, false, Some(inc.span)));
        }
        loader.units.push(LoadedUnit {
            file_id: id,
            path: PathBuf::from(&vpath),
            is_root,
            is_library: false,
            program,
            line_starts: line_starts(loader.sources, id),
        });
    }

    loader.finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn loads_in_memory_includes_and_handles_cycles() {
        let mut sm = SourceMap::new();
        let files = vec![
            (
                "./main.dfy".to_owned(),
                "include \"sub/math.dfy\"\nmethod Main() { var x := Double(2); }".to_owned(),
            ),
            (
                "sub/math.dfy".to_owned(),
                "include \"../main.dfy\"\nfunction Double(x: int): int { x + x }".to_owned(),
            ),
        ];
        let res = load_program_in_memory(&mut sm, &files, "main.dfy", &DafnyOptions::default());
        assert!(res.diagnostics.is_empty(), "diags={:?}", res.diagnostics);
        assert_eq!(res.units.len(), 2);
        assert!(res.units[0].is_root);
        assert!(!res.units[1].is_root);
    }

    #[test]
    fn reports_missing_in_memory_include() {
        let mut sm = SourceMap::new();
        let files = vec![(
            "main.dfy".to_owned(),
            "include \"missing.dfy\"\n".to_owned(),
        )];
        let res = load_program_in_memory(&mut sm, &files, "main.dfy", &DafnyOptions::default());
        assert_eq!(res.diagnostics.len(), 1);
        assert!(res.diagnostics[0].message.contains("missing.dfy"));
    }

    #[test]
    fn loads_bundled_stdlib_in_memory() {
        let mut sm = SourceMap::new();
        let files = vec![("main.dfy".to_owned(), "method M() {}\n".to_owned())];
        let opts = DafnyOptions {
            standard_libraries: true,
            ..DafnyOptions::default()
        };
        let res = load_program_in_memory(&mut sm, &files, "main.dfy", &opts);
        assert!(res.diagnostics.is_empty(), "diags={:?}", res.diagnostics);
        assert!(res.units.iter().any(|u| u.is_library));
        assert!(res.units.iter().any(|u| u.is_root));
    }
}
