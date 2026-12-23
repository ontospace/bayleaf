use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use bayleaf_core::{
    DafnyOptions, Diagnostic, ExitValue, FileId, FunctionSyntax, GeneralTraits, QuantifierSyntax,
    SourceMap, Span,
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
}

#[derive(Debug)]
pub struct LoadResult {
    pub units: Vec<LoadedUnit>,
    pub diagnostics: Vec<Diagnostic>,
    pub exit_override: Option<ExitValue>,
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

    fn apply_project_options(&mut self, cfg_options: &BTreeMap<String, String>) {
        for (k, v) in cfg_options {
            let opts = &mut self.opts;
            let flag = match k.as_str() {
                "unicode-char" | "unicodeChar" => &mut opts.unicode_char,
                "type-system-refresh" | "typeSystemRefresh" => &mut opts.type_system_refresh,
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
                    && let Err(msg) = check_doo_compatibility(
                        &file_display_name(path),
                        &doo.manifest,
                        &self.opts,
                    )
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
                    loader.apply_project_options(&cfg.options);
                    let project_dir = input.parent().unwrap_or_else(|| Path::new("."));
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
        let Ok(text) = fs::read_to_string(&path) else {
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
        });
    }

    LoadResult {
        units: loader.units,
        diagnostics: loader.diagnostics,
        exit_override: loader.exit_override,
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
