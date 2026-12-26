use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use bayleaf_core::{
    DafnyOptions, Diagnostic, ExitValue, FileId, FunctionSyntax, GeneralTraits, QuantifierSyntax,
    Severity, SourceMap, Span, normalize_flag_name,
};

use crate::doo::{
    check_doo_compatibility, expand_project_includes, file_display_name, load_doo_bytes,
    load_doo_path, load_project_config,
};
use crate::lexer::lex;
use crate::model::ast::Program;
use crate::parser::parse;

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
    queue: Vec<(PathBuf, bool, Option<Span>)>,
    units: Vec<LoadedUnit>,
    diagnostics: Vec<Diagnostic>,
    exit_override: Option<ExitValue>,
}

/// Gives `opts` the options of a project file, except those from the command line.
pub fn apply_project_options(opts: &mut DafnyOptions, project: &BTreeMap<String, String>) {
    for (k, v) in project {
        if opts.given.contains(normalize_flag_name(k)) {
            continue;
        }
        let flag = match k.as_str() {
            "unicode-char" | "unicodeChar" => &mut opts.unicode_char,
            "type-system-refresh" | "typeSystemRefresh" => &mut opts.type_system_refresh,
            "general-newtypes" | "generalNewtypes" => &mut opts.general_newtypes,
            "reads-clauses-on-methods" | "readsClausesOnMethods" => {
                &mut opts.reads_clauses_on_methods
            }
            "enforce-determinism" | "enforceDeterminism" => &mut opts.enforce_determinism,
            "track-print-effects" | "trackPrintEffects" => &mut opts.track_print_effects,
            "relax-definite-assignment" | "relaxDefiniteAssignment" => {
                &mut opts.relax_definite_assignment
            }
            "allow-warnings" | "allowWarnings" => &mut opts.allow_warnings,
            "function-syntax" | "functionSyntax" => {
                match v.as_str() {
                    "3" => opts.function_syntax = FunctionSyntax::V3,
                    "4" => opts.function_syntax = FunctionSyntax::V4,
                    _ => {}
                }
                continue;
            }
            "quantifier-syntax" | "quantifierSyntax" => {
                match v.as_str() {
                    "3" => opts.quantifier_syntax = QuantifierSyntax::Version3,
                    "4" => opts.quantifier_syntax = QuantifierSyntax::Version4,
                    _ => {}
                }
                continue;
            }
            "general-traits" | "generalTraits" => {
                match v.as_str() {
                    "legacy" => opts.general_traits = GeneralTraits::Legacy,
                    "datatype" => opts.general_traits = GeneralTraits::Datatype,
                    "full" => opts.general_traits = GeneralTraits::Full,
                    _ => {}
                }
                continue;
            }
            _ => continue,
        };
        if let Some(b) = parse_toml_bool(v) {
            *flag = b;
        }
    }
}

impl<'a> Loader<'a> {
    fn new(sources: &'a mut SourceMap, opts: &DafnyOptions) -> Self {
        Self {
            sources,
            opts: opts.clone(),
            visited: HashSet::new(),
            visited_libs: HashSet::new(),
            queue: Vec::new(),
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
    fn parse_source(&mut self, path: &Path, is_stdin: bool, text: &str) -> (FileId, Program) {
        let id = self.sources.add_file(path, is_stdin, text.to_owned());
        let (tokens, lex_diags) = lex(id, text, self.opts.unicode_char);
        self.diagnostics.extend(lex_diags);
        let (program, parse_diags) = parse(&tokens, &self.opts);
        self.diagnostics.extend(parse_diags);
        (id, program)
    }

    fn push_library(&mut self, path: &Path, source: &str) {
        let (file_id, program) = self.parse_source(path, false, source);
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
            let next = normalize_path(&base_dir.join(&inc.path));
            self.queue.push((next, false, Some(inc.span)));
        }
    }

    fn load_doo_unit(&mut self, path: &Path, enforce_compat: bool) {
        let norm = normalize_path(path);
        if !self.visited_libs.insert(norm) {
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
        match load_doo_bytes(name, bytes) {
            Ok(doo) => self.push_library(Path::new(name), &doo.program_source),
            Err(err) => {
                self.diagnostics
                    .push(Diagnostic::error(Span::dummy(), err.message));
            }
        }
    }
}

fn parse_toml_bool(v: &str) -> Option<bool> {
    if v.eq_ignore_ascii_case("true") {
        Some(true)
    } else if v.eq_ignore_ascii_case("false") {
        Some(false)
    } else {
        None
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
                    apply_project_options(&mut loader.opts, &cfg.options);
                    let project_dir = (input.parent())
                        .filter(|dir| !dir.as_os_str().is_empty())
                        .unwrap_or_else(|| Path::new("."));
                    for file in expand_project_includes(project_dir, &cfg) {
                        loader.queue.push((normalize_path(&file), true, None));
                    }
                }
                Err(err) => {
                    loader.exit_override = Some(ExitValue::PreprocessingError);
                    loader
                        .diagnostics
                        .push(Diagnostic::error(Span::dummy(), err.message));
                }
            }
        } else {
            loader.queue.push((normalize_path(input), true, None));
        }
    }

    // Stdin includes queue after root CLI inputs so an included file cannot shadow a root input.
    if let Some(text) = stdin_text {
        let path = PathBuf::from("<stdin>");
        let (file_id, program) = loader.parse_source(&path, true, &text);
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

    let mut q_idx = 0_usize;
    while let Some((path, is_root, include_span)) = loader.queue.get(q_idx).cloned() {
        q_idx += 1;
        if !loader.visited.insert(path.clone()) {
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
        let (file_id, program) = loader.parse_source(&path, false, &text);
        let parent_dir = path.parent().unwrap_or_else(|| Path::new("."));
        loader.queue_includes(&program, parent_dir);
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

fn normalize_path(path: &Path) -> PathBuf {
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
/// Dafny 4.11.0 standard library when `opts.standard_libraries` is enabled.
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
    let mut virtual_queue: Vec<(String, bool, Option<Span>)> =
        vec![(normalize_virtual_path(entry_path), true, None)];
    let mut visited_virtual: HashSet<String> = HashSet::new();

    if loader.opts.standard_libraries {
        loader.load_bundled_stdlib();
    }

    let mut q_idx = 0_usize;
    while let Some((vpath, is_root, include_span)) = virtual_queue.get(q_idx).cloned() {
        q_idx += 1;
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
        let (program, parse_diags) = parse(&tokens, &loader.opts);
        loader.diagnostics.extend(parse_diags);
        for inc in &program.includes {
            let next = join_virtual_path(&vpath, &inc.path);
            virtual_queue.push((next, false, Some(inc.span)));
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
