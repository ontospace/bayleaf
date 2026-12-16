use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};

use bayleaf_core::{DafnyOptions, Diagnostic, FileId, SourceMap, Span};

use crate::ast::Program;
use crate::lexer::lex;
use crate::parser::parse;

#[derive(Debug)]
pub struct LoadedUnit {
    pub file_id: FileId,
    pub path: PathBuf,
    pub program: Program,
}

#[derive(Debug)]
pub struct LoadResult {
    pub units: Vec<LoadedUnit>,
    pub diagnostics: Vec<Diagnostic>,
}

/// Load a set of root `.dfy` paths (or `<stdin>`) and transitively parse all `include` files.
#[must_use]
pub fn load_program_with_includes(
    sources: &mut SourceMap,
    inputs: &[PathBuf],
    stdin_text: Option<String>,
    opts: &DafnyOptions,
) -> LoadResult {
    let mut visited: HashSet<PathBuf> = HashSet::new();
    let mut queue: Vec<(PathBuf, bool, Option<Span>)> = Vec::new();
    let mut units = Vec::new();
    let mut diagnostics = Vec::new();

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
            program,
        });
    }

    for input in inputs {
        let norm = normalize_path(input);
        queue.push((norm, true, None));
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
            program,
        });
    }

    LoadResult { units, diagnostics }
}

fn normalize_path(path: &Path) -> PathBuf {
    fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}
