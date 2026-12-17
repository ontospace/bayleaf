use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};

use bayleaf_core::{DafnyOptions, Diagnostic, ExitValue, FileId, SourceMap, Span};

use crate::ast::Program;
use crate::doo::{
    check_doo_compatibility, expand_project_includes, load_doo_bytes, load_doo_path,
    load_project_config,
};
use crate::lexer::lex;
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

/// Load a set of root `.dfy`/`.doo` paths (or `<stdin>`), `--library` `.doo`s, `--standard-libraries`,
/// and transitively parse all `include` files.
#[must_use]
#[allow(clippy::too_many_lines)]
pub fn load_program_with_includes(
    sources: &mut SourceMap,
    inputs: &[PathBuf],
    stdin_text: Option<String>,
    opts: &DafnyOptions,
) -> LoadResult {
    let mut visited: HashSet<PathBuf> = HashSet::new();
    let mut visited_libs: HashSet<PathBuf> = HashSet::new();
    let mut queue: Vec<(PathBuf, bool, Option<Span>)> = Vec::new();
    let mut units = Vec::new();
    let mut diagnostics = Vec::new();
    let mut exit_override = None;

    if let Some(text) = stdin_text {
        let id = sources.add_file("<stdin>", true, text.clone());
        let (tokens, lex_diags) = lex(id, &text, opts.unicode_char);
        diagnostics.extend(lex_diags);
        let (program, parse_diags) = parse(id, &tokens, opts);
        diagnostics.extend(parse_diags);
        let base_dir = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
        for inc in &program.includes {
            let next = normalize_path(&base_dir.join(&inc.path));
            queue.push((next, false, Some(inc.span)));
        }
        units.push(LoadedUnit {
            file_id: id,
            path: PathBuf::from("<stdin>"),
            is_root: true,
            is_library: false,
            program,
        });
    }

    for input in inputs {
        if is_doo_path(input) {
            load_doo_unit(
                input,
                sources,
                opts,
                &mut visited_libs,
                &mut units,
                &mut diagnostics,
                &mut exit_override,
                false,
            );
        } else if is_toml_path(input) {
            match load_project_config(input) {
                Ok(cfg) => {
                    let project_dir = input.parent().unwrap_or_else(|| Path::new("."));
                    for file in expand_project_includes(project_dir, &cfg) {
                        queue.push((normalize_path(&file), true, None));
                    }
                }
                Err(err) => {
                    exit_override = Some(ExitValue::PreprocessingError);
                    diagnostics.push(Diagnostic::error(Span::dummy(), err.message));
                }
            }
        } else {
            let norm = normalize_path(input);
            queue.push((norm, true, None));
        }
    }

    for lib in &opts.libraries {
        load_doo_unit(
            lib,
            sources,
            opts,
            &mut visited_libs,
            &mut units,
            &mut diagnostics,
            &mut exit_override,
            true,
        );
    }

    if opts.standard_libraries {
        load_bundled_stdlib(sources, opts, &mut units, &mut diagnostics);
    }

    let mut q_idx = 0_usize;
    while let Some((path, is_root, include_span)) = queue.get(q_idx).cloned() {
        q_idx += 1;
        if !visited.insert(path.clone()) {
            continue;
        }
        let Ok(text) = fs::read_to_string(&path) else {
            let span = include_span.unwrap_or_else(Span::dummy);
            let msg = if is_root {
                format!("File '{}' not found", path.display())
            } else {
                format!("Included file '{}' not found", path.display())
            };
            diagnostics.push(Diagnostic::error(span, msg));
            if is_root {
                exit_override = Some(ExitValue::PreprocessingError);
            }
            continue;
        };
        let id = sources.add_file(&path, false, text.clone());
        let (tokens, lex_diags) = lex(id, &text, opts.unicode_char);
        diagnostics.extend(lex_diags);
        let (program, parse_diags) = parse(id, &tokens, opts);
        diagnostics.extend(parse_diags);
        let parent_dir = path.parent().unwrap_or_else(|| Path::new("."));
        for inc in &program.includes {
            let next = normalize_path(&parent_dir.join(&inc.path));
            queue.push((next, false, Some(inc.span)));
        }
        units.push(LoadedUnit {
            file_id: id,
            path,
            is_root,
            is_library: false,
            program,
        });
    }

    LoadResult {
        units,
        diagnostics,
        exit_override,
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

#[allow(clippy::too_many_arguments)]
fn load_doo_unit(
    path: &Path,
    sources: &mut SourceMap,
    opts: &DafnyOptions,
    visited_libs: &mut HashSet<PathBuf>,
    units: &mut Vec<LoadedUnit>,
    diagnostics: &mut Vec<Diagnostic>,
    exit_override: &mut Option<ExitValue>,
    enforce_compat: bool,
) {
    let norm = normalize_path(path);
    if !visited_libs.insert(norm) {
        return;
    }
    let name = path.file_name().map_or_else(
        || path.display().to_string(),
        |n| n.to_string_lossy().into_owned(),
    );
    match load_doo_path(path) {
        Ok(doo) => {
            if enforce_compat && let Err(msg) = check_doo_compatibility(&name, &doo.manifest, opts)
            {
                diagnostics.push(Diagnostic::error(Span::dummy(), msg));
                return;
            }
            let id = sources.add_file(path, false, doo.program_source.clone());
            let (tokens, lex_diags) = lex(id, &doo.program_source, opts.unicode_char);
            diagnostics.extend(lex_diags);
            let (program, parse_diags) = parse(id, &tokens, opts);
            diagnostics.extend(parse_diags);
            units.push(LoadedUnit {
                file_id: id,
                path: path.to_path_buf(),
                is_root: false,
                is_library: true,
                program,
            });
        }
        Err(err) => {
            if err.is_io_or_format {
                *exit_override = Some(ExitValue::PreprocessingError);
            }
            diagnostics.push(Diagnostic::error(Span::dummy(), err.message));
        }
    }
}

fn load_bundled_stdlib(
    sources: &mut SourceMap,
    opts: &DafnyOptions,
    units: &mut Vec<LoadedUnit>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    load_bundled_doo_asset(
        "DafnyStandardLibraries.doo",
        crate::doo::BUNDLED_STDLIB_DOO,
        sources,
        opts,
        units,
        diagnostics,
    );
    if !matches!(opts.translate_target.as_deref(), Some("rs" | "cpp" | "dfy")) {
        load_bundled_doo_asset(
            "DafnyStandardLibraries-notarget.doo",
            crate::doo::BUNDLED_STDLIB_NOTARGET_DOO,
            sources,
            opts,
            units,
            diagnostics,
        );
    }
}

fn load_bundled_doo_asset(
    name: &str,
    bytes: &[u8],
    sources: &mut SourceMap,
    opts: &DafnyOptions,
    units: &mut Vec<LoadedUnit>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    match load_doo_bytes(name, bytes) {
        Ok(doo) => {
            let id = sources.add_file(name, false, doo.program_source.clone());
            let (tokens, lex_diags) = lex(id, &doo.program_source, opts.unicode_char);
            diagnostics.extend(lex_diags);
            let (program, parse_diags) = parse(id, &tokens, opts);
            diagnostics.extend(parse_diags);
            units.push(LoadedUnit {
                file_id: id,
                path: PathBuf::from(name),
                is_root: false,
                is_library: true,
                program,
            });
        }
        Err(err) => {
            diagnostics.push(Diagnostic::error(Span::dummy(), err.message));
        }
    }
}

fn normalize_path(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}
