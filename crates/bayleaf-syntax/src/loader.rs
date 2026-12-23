use std::collections::{BTreeMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use bayleaf_core::{
    DafnyOptions, Diagnostic, ExitValue, FileId, FunctionSyntax, GeneralTraits, QuantifierSyntax,
    SourceMap, Span,
};

use crate::doo::{
    check_doo_compatibility, expand_project_includes, load_doo_bytes, load_doo_path,
    load_project_config,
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
            match k.as_str() {
                "unicode-char" | "unicodeChar" => {
                    if let Some(b) = parse_toml_bool(v) {
                        self.opts.unicode_char = b;
                    }
                }
                "function-syntax" | "functionSyntax" => match v.as_str() {
                    "3" => self.opts.function_syntax = FunctionSyntax::V3,
                    "4" => self.opts.function_syntax = FunctionSyntax::V4,
                    _ => {}
                },
                "quantifier-syntax" | "quantifierSyntax" => match v.as_str() {
                    "3" => self.opts.quantifier_syntax = QuantifierSyntax::Version3,
                    "4" => self.opts.quantifier_syntax = QuantifierSyntax::Version4,
                    _ => {}
                },
                "general-traits" | "generalTraits" => match v.as_str() {
                    "legacy" => self.opts.general_traits = GeneralTraits::Legacy,
                    "datatype" => self.opts.general_traits = GeneralTraits::Datatype,
                    "full" => self.opts.general_traits = GeneralTraits::Full,
                    _ => {}
                },
                "type-system-refresh" | "typeSystemRefresh" => {
                    if let Some(b) = parse_toml_bool(v) {
                        self.opts.type_system_refresh = b;
                    }
                }
                "reads-clauses-on-methods" | "readsClausesOnMethods" => {
                    if let Some(b) = parse_toml_bool(v) {
                        self.opts.reads_clauses_on_methods = b;
                    }
                }
                "enforce-determinism" | "enforceDeterminism" => {
                    if let Some(b) = parse_toml_bool(v) {
                        self.opts.enforce_determinism = b;
                    }
                }
                "track-print-effects" | "trackPrintEffects" => {
                    if let Some(b) = parse_toml_bool(v) {
                        self.opts.track_print_effects = b;
                    }
                }
                "relax-definite-assignment" | "relaxDefiniteAssignment" => {
                    if let Some(b) = parse_toml_bool(v) {
                        self.opts.relax_definite_assignment = b;
                    }
                }
                "allow-warnings" | "allowWarnings" => {
                    if let Some(b) = parse_toml_bool(v) {
                        self.opts.allow_warnings = b;
                    }
                }
                _ => {}
            }
        }
    }

    fn load_doo_unit(&mut self, path: &Path, enforce_compat: bool) {
        let norm = normalize_path(path);
        if !self.visited_libs.insert(norm) {
            return;
        }
        let name = path.file_name().map_or_else(
            || path.display().to_string(),
            |n| n.to_string_lossy().into_owned(),
        );
        match load_doo_path(path) {
            Ok(doo) => {
                if enforce_compat
                    && let Err(msg) = check_doo_compatibility(&name, &doo.manifest, &self.opts)
                {
                    self.diagnostics.push(Diagnostic::error(Span::dummy(), msg));
                    return;
                }
                let id = self
                    .sources
                    .add_file(path, false, doo.program_source.clone());
                let (tokens, lex_diags) = lex(id, &doo.program_source, self.opts.unicode_char);
                self.diagnostics.extend(lex_diags);
                let (program, parse_diags) = parse(&tokens, &self.opts);
                self.diagnostics.extend(parse_diags);
                self.units.push(LoadedUnit {
                    file_id: id,
                    path: path.to_path_buf(),
                    is_root: false,
                    is_library: true,
                    program,
                });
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
            Ok(doo) => {
                let id = self
                    .sources
                    .add_file(name, false, doo.program_source.clone());
                let (tokens, lex_diags) = lex(id, &doo.program_source, self.opts.unicode_char);
                self.diagnostics.extend(lex_diags);
                let (program, parse_diags) = parse(&tokens, &self.opts);
                self.diagnostics.extend(parse_diags);
                self.units.push(LoadedUnit {
                    file_id: id,
                    path: PathBuf::from(name),
                    is_root: false,
                    is_library: true,
                    program,
                });
            }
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
    let mut stdin_includes: Vec<(PathBuf, bool, Option<Span>)> = Vec::new();
    let mut doo_inputs = Vec::new();

    for input in inputs {
        if is_doo_path(input) {
            doo_inputs.push(input.clone());
        } else if is_toml_path(input) {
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

    if let Some(text) = stdin_text {
        let id = loader.sources.add_file("<stdin>", true, text.clone());
        let (tokens, lex_diags) = lex(id, &text, loader.opts.unicode_char);
        loader.diagnostics.extend(lex_diags);
        let (program, parse_diags) = parse(&tokens, &loader.opts);
        loader.diagnostics.extend(parse_diags);
        let base_dir = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
        for inc in &program.includes {
            let next = normalize_path(&base_dir.join(&inc.path));
            stdin_includes.push((next, false, Some(inc.span)));
        }
        loader.units.push(LoadedUnit {
            file_id: id,
            path: PathBuf::from("<stdin>"),
            is_root: true,
            is_library: false,
            program,
        });
    }

    // Queue stdin includes after root CLI inputs so an included file cannot shadow a root input.
    loader.queue.extend(stdin_includes);

    for doo_path in doo_inputs {
        loader.load_doo_unit(&doo_path, false);
    }

    for lib in opts.libraries.clone() {
        loader.load_doo_unit(&lib, true);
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
        let id = loader.sources.add_file(&path, false, text.clone());
        let (tokens, lex_diags) = lex(id, &text, loader.opts.unicode_char);
        loader.diagnostics.extend(lex_diags);
        let (program, parse_diags) = parse(&tokens, &loader.opts);
        loader.diagnostics.extend(parse_diags);
        let parent_dir = path.parent().unwrap_or_else(|| Path::new("."));
        for inc in &program.includes {
            let next = normalize_path(&parent_dir.join(&inc.path));
            loader.queue.push((next, false, Some(inc.span)));
        }
        loader.units.push(LoadedUnit {
            file_id: id,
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

fn is_doo_path(path: &Path) -> bool {
    path.extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| e.eq_ignore_ascii_case("doo"))
}

fn is_toml_path(path: &Path) -> bool {
    path.extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| e.eq_ignore_ascii_case("toml"))
}

fn normalize_path(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}
