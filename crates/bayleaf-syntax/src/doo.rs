use std::collections::BTreeMap;
use std::fmt;
use std::fs;
use std::path::{Component, Path, PathBuf};

use bayleaf_core::{DafnyOptions, FunctionSyntax, ProjectValue, QuantifierSyntax};

/// Bundled upstream Dafny manifest version (`major.minor.patch.0`).
pub const BUNDLED_DAFNY_VERSION: &str = "4.11.1.0";

/// Embedded pinned upstream Dafny nightly standard libraries archive (`MIT` license).
pub const BUNDLED_STDLIB_DOO: &[u8] = include_bytes!("../assets/DafnyStandardLibraries.doo");

/// Embedded pinned upstream Dafny nightly target-neutral standard libraries archive (`Std.FileIO`, `Std.Concurrent`, `Std.ActionsExterns`).
pub const BUNDLED_STDLIB_NOTARGET_DOO: &[u8] =
    include_bytes!("../assets/DafnyStandardLibraries-notarget.doo");

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DooError {
    pub is_io_or_format: bool,
    pub message: String,
    /// The offset in the text of a project file.
    pub at: Option<usize>,
}

impl DooError {
    fn new(message: impl Into<String>) -> Self {
        Self {
            is_io_or_format: true,
            message: message.into(),
            at: None,
        }
    }

    fn at(offset: usize, message: impl Into<String>) -> Self {
        Self {
            at: Some(offset),
            ..Self::new(message)
        }
    }
}

impl fmt::Display for DooError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.message)
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DooManifest {
    pub doo_file_version: String,
    pub dafny_version: String,
    pub solver_identifier: Option<String>,
    pub solver_version: Option<String>,
    pub options: BTreeMap<String, String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DooFile {
    pub manifest: DooManifest,
    pub program_source: String,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProjectConfigFile {
    /// Another project file. Its values apply where this file has none.
    pub base: Option<String>,
    /// Does the file have the key `includes`? Without it, all source files are part of the project.
    pub has_includes: bool,
    pub includes: Vec<String>,
    pub excludes: Vec<String>,
    /// The options in the order of the file.
    pub options: Vec<(String, ProjectValue)>,
}

/// A key and its value in a TOML file.
struct TomlEntry<'a> {
    in_options: bool,
    key: &'a str,
    value: &'a str,
    /// The offset of the key.
    key_at: usize,
    /// The offset of the value.
    value_at: usize,
}

fn parse_toml_kv_sections(
    text: &str,
    mut on_entry: impl FnMut(&TomlEntry<'_>) -> Result<(), DooError>,
    on_unknown_section: impl Fn(&str, usize) -> Result<(), DooError>,
) -> Result<(), DooError> {
    let mut in_options = false;
    // Unterminated multi-line array: (key, value so far, open bracket depth, offsets).
    let mut pending: Option<(String, String, usize, (usize, usize))> = None;
    let mut next_line_at = 0_usize;

    for raw_line in text.split_inclusive('\n') {
        let line_at = next_line_at;
        next_line_at += raw_line.len();
        let line = strip_toml_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if let Some((key, mut val, depth, offsets)) = pending.take() {
            val.push(' ');
            val.push_str(line);
            let depth = depth
                .saturating_add(count_brackets_outside_quotes(line, '['))
                .saturating_sub(count_brackets_outside_quotes(line, ']'));
            if depth == 0 {
                on_entry(&TomlEntry {
                    in_options,
                    key: &key,
                    value: &val,
                    key_at: offsets.0,
                    value_at: offsets.1,
                })?;
            } else {
                pending = Some((key, val, depth, offsets));
            }
            continue;
        }
        if let Some(section) = line.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
            let section = section.trim();
            in_options = section == "options";
            if !in_options {
                let bracket_at = raw_line.find('[').unwrap_or(0);
                on_unknown_section(section, line_at + bracket_at + 1)?;
            }
            continue;
        }
        let Some((k_raw, v_raw)) = line.split_once('=') else {
            continue;
        };
        let key = k_raw.trim();
        let val = v_raw.trim();
        let blanks = |s: &str| s.len() - s.trim_start().len();
        let key_at = line_at + blanks(raw_line);
        let value_at = key_at + k_raw.len() + 1 + blanks(v_raw);
        if val.starts_with('[') {
            let opens = count_brackets_outside_quotes(val, '[');
            let closes = count_brackets_outside_quotes(val, ']');
            if opens > closes {
                let offsets = (key_at, value_at);
                pending = Some((key.to_owned(), val.to_owned(), opens - closes, offsets));
                continue;
            }
        }
        on_entry(&TomlEntry {
            in_options,
            key,
            value: val,
            key_at,
            value_at,
        })?;
    }
    if let Some((key, ..)) = pending {
        return Err(DooError::new(format!(
            "Unterminated array value for '{key}' in TOML"
        )));
    }
    Ok(())
}

/// Characters of `line` that lie outside TOML string quotes, with their byte offsets.
fn unquoted_chars(line: &str) -> impl Iterator<Item = (usize, char)> + '_ {
    let mut quote = None;
    let mut escaped = false;
    line.char_indices().filter(move |&(_, ch)| {
        if escaped {
            escaped = false;
            return false;
        }
        match quote {
            Some('"') if ch == '\\' => escaped = true,
            Some(open) if ch == open => quote = None,
            Some(_) => {}
            None if matches!(ch, '"' | '\'') => quote = Some(ch),
            None => return true,
        }
        false
    })
}

fn count_brackets_outside_quotes(line: &str, target: char) -> usize {
    unquoted_chars(line).filter(|&(_, ch)| ch == target).count()
}

impl DooManifest {
    /// Parse a `.doo` `manifest.toml` payload.
    ///
    /// # Errors
    /// Returns [`DooError`] if required manifest fields are missing or malformed.
    pub fn parse(name: &str, text: &str) -> Result<Self, DooError> {
        let mut out = Self::default();
        parse_toml_kv_sections(
            text,
            |entry| {
                let val = unquote_toml_scalar(entry.value);
                if entry.in_options {
                    out.options.insert(entry.key.to_owned(), val);
                } else {
                    match entry.key {
                        "doo_file_version" => out.doo_file_version = val,
                        "dafny_version" => out.dafny_version = val,
                        "solver_identifier" => out.solver_identifier = Some(val),
                        "solver_version" => out.solver_version = Some(val),
                        _ => {}
                    }
                }
                Ok(())
            },
            |_, _| Ok(()),
        )?;

        if out.doo_file_version.is_empty() || out.dafny_version.is_empty() {
            return Err(zip_err(name, "manifest.toml is missing required metadata"));
        }
        Ok(out)
    }
}

/// Load a `.doo` file from disk.
///
/// # Errors
/// Returns [`DooError`] when the file cannot be read, is not a valid ZIP archive,
/// or lacks `manifest.toml` / `program`.
pub fn load_doo_path(path: &Path) -> Result<DooFile, DooError> {
    let bytes = fs::read(path).map_err(|err| {
        DooError::new(format!(
            "File '{}' could not be read: {err}",
            path.display()
        ))
    })?;
    load_doo_bytes(&file_display_name(path), &bytes)
}

/// Final path component, or the whole path when there is none.
pub(crate) fn file_display_name(path: &Path) -> String {
    path.file_name().map_or_else(
        || path.display().to_string(),
        |n| n.to_string_lossy().into_owned(),
    )
}

/// Decode a `.doo` ZIP archive from raw bytes.
///
/// # Errors
/// Returns [`DooError`] if ZIP framing, DEFLATE decompression, CRC-32, or UTF-8 decoding fails.
pub fn load_doo_bytes(name: &str, bytes: &[u8]) -> Result<DooFile, DooError> {
    let entries = read_zip_entries(name, bytes)?;
    let manifest_bytes = entries
        .get("manifest.toml")
        .ok_or_else(|| zip_err(name, "missing manifest.toml"))?;
    let program_bytes = entries
        .get("program")
        .ok_or_else(|| zip_err(name, "missing program"))?;
    let manifest_str = std::str::from_utf8(manifest_bytes)
        .map_err(|_| zip_err(name, "manifest.toml is not valid UTF-8"))?;
    let program_source = std::str::from_utf8(program_bytes)
        .map_err(|_| zip_err(name, "program is not valid UTF-8"))?
        .to_owned();
    let manifest = DooManifest::parse(name, manifest_str)?;
    Ok(DooFile {
        manifest,
        program_source,
    })
}

/// Check that the active CLI options are compatible with a `.doo` manifest.
///
/// # Errors
/// Returns an option-incompatibility message matching upstream Dafny nightly rules.
pub fn check_doo_compatibility(
    name: &str,
    manifest: &DooManifest,
    opts: &DafnyOptions,
) -> Result<(), String> {
    for (key, lib_val) in &manifest.options {
        let current = match key.as_str() {
            "unicode-char" if lib_val.parse::<bool>().is_ok() => {
                if opts.unicode_char {
                    "true"
                } else {
                    "false"
                }
            }
            "function-syntax" => match opts.function_syntax {
                FunctionSyntax::V3 => "3",
                FunctionSyntax::V4 => "4",
                FunctionSyntax::Migration3To4 => "migration3to4",
                FunctionSyntax::ExperimentalDefaultGhost => "experimentalDefaultGhost",
                FunctionSyntax::ExperimentalDefaultCompiled => "experimentalDefaultCompiled",
                FunctionSyntax::ExperimentalPredicateAlwaysGhost => {
                    "experimentalPredicateAlwaysGhost"
                }
            },
            "quantifier-syntax" => match opts.quantifier_syntax {
                QuantifierSyntax::Version3 => "3",
                QuantifierSyntax::Version4 => "4",
            },
            "allow-warnings" if lib_val == "true" && !opts.allow_warnings => {
                return Err(format!(
                    "{name}: the library was built with --allow-warnings=true, which is incompatible with --allow-warnings=false"
                ));
            }
            "reads-clauses-on-methods" if lib_val == "true" && !opts.reads_clauses_on_methods => {
                return Err(format!(
                    "{name}: the library was built with --reads-clauses-on-methods=true, which requires --reads-clauses-on-methods"
                ));
            }
            _ => continue,
        };
        if lib_val != current {
            return Err(format!(
                "{name}: the library was built with --{key}={lib_val}, which is incompatible with --{key}={current}"
            ));
        }
    }
    Ok(())
}

/// Parse a `dfyconfig.toml` project configuration file.
///
/// # Errors
/// Returns [`ProjectError`] if the file or its base cannot be read, or contains an unknown top-level key or section,
/// an unterminated array, a non-array `includes`/`excludes` value, or a word that is no value.
/// Unknown `[options]` keys are not rejected; the driver warns about them.
pub fn load_project_config(path: &Path) -> Result<ProjectConfigFile, ProjectError> {
    load_project(path, &mut Vec::new())
}

/// An error in a project file.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProjectError {
    pub path: PathBuf,
    pub error: DooError,
}

/// `opened` has the files whose base this file is.
fn load_project(path: &Path, opened: &mut Vec<PathBuf>) -> Result<ProjectConfigFile, ProjectError> {
    let fail = |error| ProjectError {
        path: path.to_path_buf(),
        error,
    };
    let text = fs::read_to_string(path).map_err(|_| {
        fail(DooError::new(format!(
            "Could not find file '{}'.",
            path.display()
        )))
    })?;
    let mut project = parse_project_config(&text).map_err(fail)?;
    let folder = path.parent().unwrap_or_else(|| Path::new(""));
    for pattern in project.includes.iter_mut().chain(&mut project.excludes) {
        *pattern = join_path(folder, pattern);
    }
    let Some(base) = project.base.clone() else {
        return Ok(project);
    };
    let base = PathBuf::from(join_path(folder, &base));
    opened.push(path.to_path_buf());
    if opened.contains(&base) {
        return Err(fail(DooError::new(format!(
            "The project file '{}' is its own base.",
            base.display()
        ))));
    }
    if !base.is_file() {
        return Err(fail(DooError::new(format!(
            "Could not find file '{}'.",
            base.display()
        ))));
    }
    let base = load_project(&base, opened)?;
    for include in base.includes {
        if !project.excludes.contains(&include) {
            project.includes.push(include);
        }
    }
    for exclude in base.excludes {
        if !project.includes.contains(&exclude) {
            project.excludes.push(exclude);
        }
    }
    for (name, value) in base.options {
        if !project.options.iter().any(|(own, _)| *own == name) {
            project.options.push((name, value));
        }
    }
    Ok(project)
}

/// The full path of `path`, which starts at `folder`.
fn join_path(folder: &Path, path: &str) -> String {
    let current = std::env::current_dir().unwrap_or_default();
    let mut full = PathBuf::new();
    for part in current
        .join(folder)
        .join(path.replace('\\', "/"))
        .components()
    {
        match part {
            Component::CurDir => {}
            Component::ParentDir => {
                full.pop();
            }
            other => full.push(other),
        }
    }
    if path.ends_with(['/', '\\']) {
        // A folder stands for all its files.
        full.push("**");
    }
    full.to_string_lossy().into_owned()
}

/// Parse the text of a `dfyconfig.toml` project configuration file.
///
/// # Errors
/// Returns the message of Dafny and its offset if the text is not a project file.
pub fn parse_project_config(text: &str) -> Result<ProjectConfigFile, DooError> {
    let mut cfg = ProjectConfigFile::default();
    let mut known: BTreeMap<String, usize> = BTreeMap::new();
    parse_toml_kv_sections(
        text,
        |entry| {
            let key = entry.key;
            let section = if entry.in_options { "options." } else { "" };
            let full_key = format!("{section}{}", unquote_toml_scalar(key));
            if let Some(&first) = known.get(&full_key) {
                let message = redefinition_message(text, &full_key, first);
                return Err(DooError::at(entry.key_at, message));
            }
            known.insert(full_key, entry.key_at);
            if entry.in_options {
                let value = project_value(entry.value).ok_or_else(|| {
                    let token = entry.value;
                    DooError::at(
                        entry.value_at,
                        format!("Unexpected token `{token}` for a value"),
                    )
                })?;
                cfg.options.push((unquote_toml_scalar(key), value));
                return Ok(());
            }
            if key == "base" {
                cfg.base = Some(unquote_toml_scalar(entry.value));
                return Ok(());
            }
            let list = match key {
                "includes" => {
                    cfg.has_includes = true;
                    &mut cfg.includes
                }
                "excludes" => &mut cfg.excludes,
                _ => {
                    return Err(DooError::at(
                        entry.key_at,
                        format!("Dafny project files do not have the property {key}"),
                    ));
                }
            };
            *list = parse_toml_string_array(entry.value).ok_or_else(|| {
                DooError::at(
                    entry.key_at,
                    format!("Unexpected error while trying to set property {key} was not found on object type Microsoft.Dafny.DafnyProjectFile. Reason: Cannot dynamically create an instance of type 'System.String[]'. Reason: Type is not supported."),
                )
            })?;
            Ok(())
        },
        |section, at| {
            Err(DooError::at(
                at,
                format!(
                    "Unable to set the property {section} on object type Microsoft.Dafny.DafnyProjectFile."
                ),
            ))
        },
    )?;
    Ok(cfg)
}

/// The message for a key that the file gives again. `first` is the offset of the first one.
fn redefinition_message(text: &str, key: &str, first: usize) -> String {
    let before = text.get(..first).unwrap_or_default();
    let line = before.matches('\n').count() + 1;
    let column = before
        .rsplit('\n')
        .next()
        .map_or(0, |line| line.chars().count())
        + 1;
    let entry = text.get(first..).and_then(|rest| rest.lines().next());
    let entry = strip_toml_comment(entry.unwrap_or_default()).trim();
    format!(
        "The key `{key}` is already defined at ({line},{column}) with `{entry}` and cannot be redefined"
    )
}

/// The value of an option. Returns `None` if the text is not a TOML value.
fn project_value(raw: &str) -> Option<ProjectValue> {
    if raw.starts_with('[') {
        let elements = toml_array_elements(raw)?;
        let texts: Option<Vec<String>> = elements.into_iter().map(net_scalar_text).collect();
        return texts.map(ProjectValue::Array);
    }
    if raw.starts_with('{') && raw.ends_with('}') {
        // No option accepts a table. Dafny prints only its .NET type.
        return Some(ProjectValue::Scalar("Tomlyn.Model.TomlTable".to_owned()));
    }
    net_scalar_text(raw).map(ProjectValue::Scalar)
}

/// The text of a TOML scalar as .NET prints its value.
fn net_scalar_text(raw: &str) -> Option<String> {
    match raw {
        "true" => return Some("True".to_owned()),
        "false" => return Some("False".to_owned()),
        _ => {}
    }
    if raw.starts_with(['"', '\'']) {
        return Some(unquote_toml_scalar(raw));
    }
    if !raw.starts_with(|ch: char| ch.is_ascii_digit() || ch == '+' || ch == '-') {
        return None;
    }
    let digits = raw.replace('_', "");
    if let Ok(number) = digits.parse::<i64>() {
        return Some(number.to_string());
    }
    // A date is also a value, and .NET prints it in its own way. No option accepts one.
    Some(
        digits
            .parse::<f64>()
            .map_or(digits, |number| number.to_string()),
    )
}

/// The `.dfy` files of a project that [`load_project_config`] gave, sorted.
#[must_use]
pub fn expand_project_includes(project_dir: &Path, project: &ProjectConfigFile) -> Vec<PathBuf> {
    let everything = [join_path(project_dir, "**/*.dfy")];
    let includes = if project.has_includes || !project.includes.is_empty() {
        &project.includes[..]
    } else {
        &everything[..]
    };
    let compiled_includes: Vec<Vec<String>> =
        includes.iter().map(|p| compile_glob_segments(p)).collect();
    let compiled_excludes: Vec<Vec<String>> = project
        .excludes
        .iter()
        .map(|p| compile_glob_segments(p))
        .collect();
    let matches_compiled = |patterns: &[Vec<String>], file: &Path| {
        let file = file.to_string_lossy();
        let rel_segs: Vec<&str> = file.split('/').filter(|s| !s.is_empty()).collect();
        patterns.iter().any(|pat| {
            let pat_refs: Vec<&str> = pat.iter().map(String::as_str).collect();
            glob_match_segments(&pat_refs, &rel_segs)
        })
    };
    let mut files = Vec::new();
    let mut seen_roots = std::collections::HashSet::new();
    for include in includes {
        if !include.contains('*') {
            let direct = PathBuf::from(include);
            if direct.is_file()
                && direct
                    .extension()
                    .is_some_and(|e| e.eq_ignore_ascii_case("dfy"))
            {
                files.push(direct);
                continue;
            }
        }
        // The search starts at the last folder without a wildcard.
        let folder: PathBuf = Path::new(include)
            .parent()
            .into_iter()
            .flat_map(Path::components)
            .take_while(|part| !part.as_os_str().to_string_lossy().contains('*'))
            .collect();
        if !seen_roots.insert(folder.clone()) {
            continue;
        }
        collect_dfy_recursive_pruned(&folder, &compiled_excludes, &mut files);
    }
    files.sort();
    files.dedup();
    files.retain(|file| {
        let is_excluded = file
            .ancestors()
            .any(|part| matches_compiled(&compiled_excludes, part));
        matches_compiled(&compiled_includes, file) && !is_excluded
    });
    files
}

fn compile_glob_segments(pattern: &str) -> Vec<String> {
    let clean = pattern.trim_start_matches("./").replace('\\', "/");
    clean
        .split('/')
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
        .collect()
}

fn collect_dfy_recursive_pruned(dir: &Path, excludes: &[Vec<String>], out: &mut Vec<PathBuf>) {
    if !excludes.is_empty() {
        let dir_s = dir.to_string_lossy();
        let segs: Vec<&str> = dir_s.split('/').filter(|s| !s.is_empty()).collect();
        if excludes.iter().any(|pat| {
            let pat_refs: Vec<&str> = pat.iter().map(String::as_str).collect();
            glob_match_segments(&pat_refs, &segs)
        }) {
            return;
        }
    }
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let p = entry.path();
        if p.is_dir() {
            collect_dfy_recursive_pruned(&p, excludes, out);
        } else if p.extension().is_some_and(|e| e.eq_ignore_ascii_case("dfy")) {
            out.push(p);
        }
    }
}

/// The source files in `folder` and in the folders below it, sorted.
#[must_use]
pub fn source_files_in(folder: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    collect_dfy_recursive(folder, &mut files);
    files.sort();
    files
}

fn collect_dfy_recursive(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let p = entry.path();
        if p.is_dir() {
            collect_dfy_recursive(&p, out);
        } else if p.extension().is_some_and(|e| e.eq_ignore_ascii_case("dfy")) {
            out.push(p);
        }
    }
}

#[cfg(test)]
fn simple_glob_match(pattern: &str, rel: &str) -> bool {
    let pat_segs = compile_glob_segments(pattern);
    let pat_refs: Vec<&str> = pat_segs.iter().map(String::as_str).collect();
    let rel_segs: Vec<&str> = rel.split('/').filter(|s| !s.is_empty()).collect();
    glob_match_segments(&pat_refs, &rel_segs)
}

fn glob_match_segments(pat: &[&str], path: &[&str]) -> bool {
    match (pat, path) {
        ([], []) => true,
        (["**", globs @ ..], _) => {
            glob_match_segments(globs, path)
                || matches!(path, [_, tail @ ..] if glob_match_segments(pat, tail))
        }
        ([glob, globs @ ..], [segment, tail @ ..]) => {
            glob_match_segment_chars(glob, segment) && glob_match_segments(globs, tail)
        }
        _ => false,
    }
}

/// Is `text` a name that `pat` gives? Only `*` is special, and the case is not important.
fn glob_match_segment_chars(pat: &str, text: &str) -> bool {
    let pat = if pat == "*.*" { "*" } else { pat };
    let p: Vec<char> = pat.chars().flat_map(char::to_lowercase).collect();
    let t: Vec<char> = text.chars().flat_map(char::to_lowercase).collect();
    let (mut pi, mut ti) = (0_usize, 0_usize);
    let (mut pat_backtrack, mut txt_backtrack) = (None, 0_usize);
    while ti < t.len() {
        if pi < p.len() && p[pi] == t[ti] {
            pi += 1;
            ti += 1;
        } else if pi < p.len() && p[pi] == '*' {
            pat_backtrack = Some(pi);
            txt_backtrack = ti;
            pi += 1;
        } else if let Some(sp) = pat_backtrack {
            pi = sp + 1;
            txt_backtrack += 1;
            ti = txt_backtrack;
        } else {
            return false;
        }
    }
    while pi < p.len() && p[pi] == '*' {
        pi += 1;
    }
    pi == p.len()
}

fn parse_toml_string_array(raw: &str) -> Option<Vec<String>> {
    let elements = toml_array_elements(raw)?;
    Some(elements.into_iter().map(unquote_toml_scalar).collect())
}

/// The elements of an array. A comma in a string does not separate elements.
fn toml_array_elements(raw: &str) -> Option<Vec<&str>> {
    let inner = raw.strip_prefix('[')?.strip_suffix(']')?;
    let mut elements = Vec::new();
    let mut start = 0;
    for (at, _) in unquoted_chars(inner).filter(|&(_, ch)| ch == ',') {
        elements.push(inner.get(start..at)?.trim());
        start = at + 1;
    }
    elements.push(inner.get(start..)?.trim());
    elements.retain(|element| !element.is_empty());
    Some(elements)
}

fn strip_toml_comment(line: &str) -> &str {
    unquoted_chars(line)
        .find(|&(_, ch)| ch == '#')
        .and_then(|(idx, _)| line.get(..idx))
        .unwrap_or(line)
}

fn unquote_toml_scalar(raw: &str) -> String {
    ['"', '\'']
        .into_iter()
        .find_map(|quote| raw.strip_prefix(quote)?.strip_suffix(quote))
        .unwrap_or(raw)
        .to_owned()
}

// ---------------------------------------------------------------------------
// Minimal pure-Rust ZIP + RFC 1951 DEFLATE reader (#![forbid(unsafe_code)])
// ---------------------------------------------------------------------------

fn read_u16_le(bytes: &[u8], off: usize) -> Option<u16> {
    Some(u16::from_le_bytes(*bytes.get(off..)?.first_chunk()?))
}

fn read_u32_le(bytes: &[u8], off: usize) -> Option<u32> {
    Some(u32::from_le_bytes(*bytes.get(off..)?.first_chunk()?))
}

fn zip_err(name: &str, detail: &str) -> DooError {
    DooError::new(format!("Invalid .doo archive '{name}': {detail}"))
}

fn read_zip_entries(name: &str, bytes: &[u8]) -> Result<BTreeMap<String, Vec<u8>>, DooError> {
    if bytes.len() < 22 {
        return Err(zip_err(name, "file too short to be a ZIP archive"));
    }
    let min_search = bytes.len().saturating_sub(65_557);
    let eocd = (min_search..=bytes.len() - 22)
        .rev()
        .find(|&pos| read_u32_le(bytes, pos) == Some(0x0605_4b50))
        .ok_or_else(|| zip_err(name, "missing ZIP end-of-central-directory"))?;
    let corrupt = || zip_err(name, "corrupt EOCD record");
    let cd_count = read_u16_le(bytes, eocd + 10).ok_or_else(corrupt)?;
    let cd_size = read_u32_le(bytes, eocd + 12).ok_or_else(corrupt)? as usize;
    let cd_offset = read_u32_le(bytes, eocd + 16).ok_or_else(corrupt)? as usize;

    if cd_offset.saturating_add(cd_size) > bytes.len() {
        return Err(zip_err(name, "central directory exceeds archive length"));
    }

    let mut entries = BTreeMap::new();
    let mut cur = cd_offset;
    for _ in 0..cd_count {
        let (entry_name, decoded, next_cur) = read_zip_entry(name, bytes, cur)?;
        cur = next_cur;
        entries.insert(entry_name, decoded);
    }

    Ok(entries)
}

fn read_zip_entry(
    name: &str,
    bytes: &[u8],
    cur: usize,
) -> Result<(String, Vec<u8>, usize), DooError> {
    if read_u32_le(bytes, cur) != Some(0x0201_4b50) {
        return Err(zip_err(name, "corrupt central directory header"));
    }
    let truncated = || zip_err(name, "truncated CD header");
    let cd_u16 = |off: usize| read_u16_le(bytes, cur + off).ok_or_else(truncated);
    let cd_u32 = |off: usize| read_u32_le(bytes, cur + off).ok_or_else(truncated);
    let method = cd_u16(10)?;
    let expected_crc = cd_u32(16)?;
    let comp_size = cd_u32(20)? as usize;
    let uncomp_size = cd_u32(24)? as usize;
    let name_len = usize::from(cd_u16(28)?);
    let extra_len = usize::from(cd_u16(30)?);
    let comment_len = usize::from(cd_u16(32)?);
    let local_off = cd_u32(42)? as usize;

    let name_end = cur
        .checked_add(46)
        .and_then(|n| n.checked_add(name_len))
        .ok_or_else(|| zip_err(name, "central directory entry offset overflow"))?;
    let name_bytes = bytes
        .get(cur + 46..name_end)
        .ok_or_else(|| zip_err(name, "truncated entry name"))?;
    let entry_name = String::from_utf8_lossy(name_bytes).into_owned();
    let next_cur = name_end
        .checked_add(extra_len)
        .and_then(|n| n.checked_add(comment_len))
        .ok_or_else(|| zip_err(name, "central directory entry size overflow"))?;

    if read_u32_le(bytes, local_off) != Some(0x0403_4b50) {
        return Err(zip_err(name, "corrupt local file header"));
    }
    let local_len = |off: usize| {
        read_u16_le(bytes, local_off + off)
            .map(usize::from)
            .ok_or_else(|| zip_err(name, "truncated local header"))
    };
    let l_name_len = local_len(26)?;
    let l_extra_len = local_len(28)?;
    let data_start = local_off
        .checked_add(30)
        .and_then(|n| n.checked_add(l_name_len))
        .and_then(|n| n.checked_add(l_extra_len))
        .ok_or_else(|| zip_err(name, "local header offset overflow"))?;
    let data_end = data_start
        .checked_add(comp_size)
        .ok_or_else(|| zip_err(name, "compressed entry size overflow"))?;
    let comp_slice = bytes
        .get(data_start..data_end)
        .ok_or_else(|| zip_err(name, "compressed entry exceeds archive length"))?;

    let decoded = match method {
        0 => comp_slice.to_vec(),
        8 => inflate(name, comp_slice, uncomp_size)?,
        other => {
            return Err(zip_err(
                name,
                &format!("unsupported ZIP compression method {other}"),
            ));
        }
    };
    if crc32(&decoded) != expected_crc {
        return Err(zip_err(name, &format!("CRC-32 mismatch in '{entry_name}'")));
    }
    Ok((entry_name, decoded, next_cur))
}

const fn build_crc32_table() -> [u32; 256] {
    let mut table = [0_u32; 256];
    let mut i = 0_u32;
    while i < 256 {
        let mut crc = i;
        let mut bit = 0;
        while bit < 8 {
            let mask = (crc & 1).wrapping_neg();
            crc = (crc >> 1) ^ (0xedb8_8320 & mask);
            bit += 1;
        }
        table[i as usize] = crc;
        i += 1;
    }
    table
}

static CRC32_TABLE: [u32; 256] = build_crc32_table();

fn crc32(data: &[u8]) -> u32 {
    let mut crc = 0xffff_ffff_u32;
    for &byte in data {
        let idx = ((crc ^ u32::from(byte)) & 0xff) as usize;
        crc = (crc >> 8) ^ CRC32_TABLE[idx];
    }
    !crc
}

struct BitReader<'a> {
    data: &'a [u8],
    byte_pos: usize,
    bit_buf: u32,
    bit_count: u8,
}

impl<'a> BitReader<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self {
            data,
            byte_pos: 0,
            bit_buf: 0,
            bit_count: 0,
        }
    }

    fn ensure(&mut self, needed: u8) -> bool {
        while self.bit_count < needed {
            let Some(&b) = self.data.get(self.byte_pos) else {
                return false;
            };
            self.byte_pos += 1;
            self.bit_buf |= u32::from(b) << self.bit_count;
            self.bit_count += 8;
        }
        true
    }

    fn read_bits(&mut self, count: u8) -> Option<u32> {
        if !self.ensure(count) {
            return None;
        }
        let mask = (1_u32 << count) - 1;
        let val = self.bit_buf & mask;
        self.bit_buf >>= count;
        self.bit_count -= count;
        Some(val)
    }

    fn align_to_byte(&mut self) {
        let drop = self.bit_count & 7;
        self.bit_buf >>= drop;
        self.bit_count -= drop;
    }

    fn read_byte(&mut self) -> Option<u8> {
        u8::try_from(self.read_bits(8)?).ok()
    }

    fn read_aligned_u16(&mut self) -> Option<u16> {
        self.align_to_byte();
        Some(u16::from_le_bytes([self.read_byte()?, self.read_byte()?]))
    }
}

const MAX_CODE_BITS: usize = 15;

struct HuffmanTable {
    counts: [u16; MAX_CODE_BITS + 1],
    symbols: Vec<u16>,
}

impl HuffmanTable {
    fn build(name: &str, lengths: &[u8]) -> Result<Self, DooError> {
        let mut counts = [0_u16; MAX_CODE_BITS + 1];
        for &len in lengths {
            let l = usize::from(len);
            if l > MAX_CODE_BITS {
                return Err(zip_err(name, "DEFLATE Huffman code exceeds 15 bits"));
            }
            if let Some(slot) = counts.get_mut(l) {
                *slot += 1;
            }
        }
        counts[0] = 0;

        let mut offsets = [0_u16; MAX_CODE_BITS + 1];
        let mut total = 0_u16;
        for bits in 1..=MAX_CODE_BITS {
            offsets[bits] = total;
            total = total.saturating_add(counts[bits]);
        }

        let mut symbols = vec![0_u16; usize::from(total)];
        for (sym, &len) in lengths.iter().enumerate() {
            let l = usize::from(len);
            if l != 0 {
                let idx = usize::from(offsets[l]);
                offsets[l] += 1;
                if let Some(dst) = symbols.get_mut(idx) {
                    *dst = u16::try_from(sym).unwrap_or(0);
                }
            }
        }

        Ok(Self { counts, symbols })
    }

    fn decode(&self, reader: &mut BitReader<'_>) -> Option<u16> {
        let mut code = 0_i32;
        let mut first = 0_i32;
        let mut index = 0_i32;

        for len in 1..=MAX_CODE_BITS {
            let bit = i32::try_from(reader.read_bits(1)?).ok()?;
            code |= bit;
            let count = i32::from(self.counts[len]);
            if code - count < first {
                let sym_idx = usize::try_from(index + (code - first)).ok()?;
                return self.symbols.get(sym_idx).copied();
            }
            index += count;
            first += count;
            first <<= 1;
            code <<= 1;
        }
        None
    }
}

fn fixed_tables(name: &str) -> Result<(HuffmanTable, HuffmanTable), DooError> {
    let lit_lengths = [[8_u8; 144].as_slice(), &[9; 112], &[7; 24], &[8; 8]].concat();
    let lit = HuffmanTable::build(name, &lit_lengths)?;
    let dist = HuffmanTable::build(name, &[5; 32])?;
    Ok((lit, dist))
}

fn dynamic_tables(
    name: &str,
    reader: &mut BitReader<'_>,
) -> Result<(HuffmanTable, HuffmanTable), DooError> {
    const CL_ORDER: [usize; 19] = [
        16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
    ];
    let mut header_field = |bits: u8, base: usize| {
        reader
            .read_bits(bits)
            .map(|value| value as usize + base)
            .ok_or_else(|| zip_err(name, "truncated DEFLATE dynamic header"))
    };
    let hlit = header_field(5, 257)?;
    let hdist = header_field(5, 1)?;
    let hclen = header_field(4, 4)?;

    let mut cl_lengths = [0_u8; 19];
    for i in 0..hclen.min(19) {
        let bits = reader
            .read_bits(3)
            .ok_or_else(|| zip_err(name, "truncated code-length alphabet"))?;
        cl_lengths[CL_ORDER[i]] = u8::try_from(bits).unwrap_or(0);
    }
    let cl_table = HuffmanTable::build(name, &cl_lengths)?;

    let total_lens = hlit + hdist;
    let mut lengths = Vec::with_capacity(total_lens);
    while lengths.len() < total_lens {
        let sym = cl_table
            .decode(reader)
            .ok_or_else(|| zip_err(name, "corrupt DEFLATE code-length stream"))?;
        let (value, extra_bits, base, truncated) = match sym {
            0..=15 => {
                lengths.push(u8::try_from(sym).unwrap_or(0));
                continue;
            }
            16 => {
                let prev = *lengths
                    .last()
                    .ok_or_else(|| zip_err(name, "invalid RLE 16 at start"))?;
                (prev, 2, 3, "truncated RLE 16 count")
            }
            17 => (0, 3, 3, "truncated RLE 17 count"),
            18 => (0, 7, 11, "truncated RLE 18 count"),
            _ => {
                return Err(zip_err(
                    name,
                    "invalid code-length symbol in DEFLATE stream",
                ));
            }
        };
        let extra = reader
            .read_bits(extra_bits)
            .ok_or_else(|| zip_err(name, truncated))?;
        lengths.extend(std::iter::repeat_n(value, extra as usize + base));
    }

    let lit_slice = lengths
        .get(..hlit)
        .ok_or_else(|| zip_err(name, "invalid DEFLATE HLIT length"))?;
    let dist_slice = lengths
        .get(hlit..hlit + hdist)
        .ok_or_else(|| zip_err(name, "invalid DEFLATE HDIST length"))?;
    Ok((
        HuffmanTable::build(name, lit_slice)?,
        HuffmanTable::build(name, dist_slice)?,
    ))
}

const MAX_INFLATE_BYTES: usize = 64 * 1024 * 1024;

fn check_inflate_limit(name: &str, current: usize, added: usize) -> Result<(), DooError> {
    if current.saturating_add(added) > MAX_INFLATE_BYTES {
        return Err(zip_err(
            name,
            "decompressed DEFLATE entry exceeds size limit",
        ));
    }
    Ok(())
}

fn inflate(name: &str, data: &[u8], expected_size: usize) -> Result<Vec<u8>, DooError> {
    let mut out = Vec::with_capacity(expected_size.min(1024 * 1024));
    let mut reader = BitReader::new(data);

    loop {
        let bfinal = reader
            .read_bits(1)
            .ok_or_else(|| zip_err(name, "unexpected EOF in DEFLATE block header"))?;
        let btype = reader
            .read_bits(2)
            .ok_or_else(|| zip_err(name, "unexpected EOF in DEFLATE block type"))?;

        match btype {
            0 => {
                let len = reader
                    .read_aligned_u16()
                    .ok_or_else(|| zip_err(name, "truncated uncompressed DEFLATE block"))?;
                let nlen = reader
                    .read_aligned_u16()
                    .ok_or_else(|| zip_err(name, "truncated uncompressed DEFLATE block"))?;
                if len != !nlen {
                    return Err(zip_err(name, "invalid stored block complement length"));
                }
                check_inflate_limit(name, out.len(), usize::from(len))?;
                for _ in 0..len {
                    let b = reader
                        .read_byte()
                        .ok_or_else(|| zip_err(name, "truncated stored DEFLATE payload"))?;
                    out.push(b);
                }
            }
            1 | 2 => inflate_huffman_block(name, &mut reader, btype == 2, &mut out)?,
            _ => return Err(zip_err(name, "reserved DEFLATE block type 3")),
        }

        if bfinal == 1 {
            break;
        }
    }

    Ok(out)
}

fn inflate_huffman_block(
    name: &str,
    reader: &mut BitReader<'_>,
    dynamic: bool,
    out: &mut Vec<u8>,
) -> Result<(), DooError> {
    const LEN_BASE: [u16; 29] = [
        3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115,
        131, 163, 195, 227, 258,
    ];
    const LEN_EXTRA: [u8; 29] = [
        0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
    ];
    const DIST_BASE: [u16; 30] = [
        1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
        2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
    ];
    const DIST_EXTRA: [u8; 30] = [
        0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12,
        13, 13,
    ];

    let (lit_table, dist_table) = if dynamic {
        dynamic_tables(name, reader)?
    } else {
        fixed_tables(name)?
    };
    loop {
        let sym = lit_table
            .decode(reader)
            .ok_or_else(|| zip_err(name, "corrupt DEFLATE symbol"))?;
        match sym.cmp(&256) {
            std::cmp::Ordering::Less => {
                check_inflate_limit(name, out.len(), 1)?;
                out.push(u8::try_from(sym).unwrap_or(0));
            }
            std::cmp::Ordering::Equal => break,
            std::cmp::Ordering::Greater => {
                let idx = usize::from(sym - 257);
                let base_len = *LEN_BASE
                    .get(idx)
                    .ok_or_else(|| zip_err(name, "invalid DEFLATE length code"))?;
                let extra_len = reader
                    .read_bits(LEN_EXTRA[idx])
                    .ok_or_else(|| zip_err(name, "truncated DEFLATE length bits"))?;
                let copy_len = usize::from(base_len) + usize::try_from(extra_len).unwrap_or(0);

                let d_sym = dist_table
                    .decode(reader)
                    .ok_or_else(|| zip_err(name, "corrupt DEFLATE distance symbol"))?;
                let d_idx = usize::from(d_sym);
                let base_dist = *DIST_BASE
                    .get(d_idx)
                    .ok_or_else(|| zip_err(name, "invalid DEFLATE distance code"))?;
                let extra_dist = reader
                    .read_bits(DIST_EXTRA[d_idx])
                    .ok_or_else(|| zip_err(name, "truncated DEFLATE distance bits"))?;
                let dist = usize::from(base_dist) + usize::try_from(extra_dist).unwrap_or(0);
                if dist == 0 || dist > out.len() {
                    return Err(zip_err(name, "DEFLATE back-reference out of range"));
                }
                check_inflate_limit(name, out.len(), copy_len)?;
                if dist >= copy_len {
                    let start = out.len() - dist;
                    out.extend_from_within(start..start + copy_len);
                } else {
                    for _ in 0..copy_len {
                        let b = out[out.len() - dist];
                        out.push(b);
                    }
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lexer::lex;
    use crate::parser::parse;

    #[test]
    fn bundled_stdlib_doo_decompresses_and_parses() {
        let doo = load_doo_bytes("DafnyStandardLibraries.doo", BUNDLED_STDLIB_DOO)
            .expect("bundled stdlib must load");
        assert_eq!(doo.manifest.dafny_version, BUNDLED_DAFNY_VERSION);
        assert_eq!(
            doo.manifest.options.get("unicode-char").map(String::as_str),
            Some("true")
        );
        assert!(doo.program_source.contains("module Std.Collections.Seq"));

        let mut sources = bayleaf_core::SourceMap::new();
        let fid = sources.add_file(
            "DafnyStandardLibraries.doo",
            false,
            doo.program_source.clone(),
        );
        let opts = DafnyOptions::default();
        let (tokens, lex_diags) = lex(fid, &doo.program_source, opts.unicode_char);
        assert!(lex_diags.is_empty(), "lex errors: {lex_diags:?}");
        let (_prog, parse_diags) = parse(&tokens, &opts);
        assert!(parse_diags.is_empty(), "parse errors: {parse_diags:?}");
    }

    #[test]
    fn rejects_corrupt_doo_bytes() {
        let err = load_doo_bytes("BadDoo.doo", b"not a zip").expect_err("must reject");
        assert!(err.is_io_or_format);
    }

    #[test]
    fn rejects_incompatible_doo_options() {
        let doo = load_doo_bytes("DafnyStandardLibraries.doo", BUNDLED_STDLIB_DOO)
            .expect("bundled stdlib must load");
        let opts = DafnyOptions {
            function_syntax: FunctionSyntax::V3,
            ..DafnyOptions::default()
        };
        let err = check_doo_compatibility("lib.doo", &doo.manifest, &opts)
            .expect_err("must detect function-syntax mismatch");
        assert!(err.contains("function-syntax"));
    }

    #[test]
    fn glob_matches_recursive_and_multiline_toml_arrays() {
        struct TempDir(PathBuf);
        impl Drop for TempDir {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }
        assert!(simple_glob_match("**/*.dfy", "a.dfy"));
        assert!(simple_glob_match("**/*.dfy", "src/sub/a.dfy"));
        assert!(simple_glob_match("src/**/*.dfy", "src/a.dfy"));
        assert!(simple_glob_match("src/**/*.dfy", "src/sub/a.dfy"));
        assert!(!simple_glob_match("src/**/*.dfy", "other/a.dfy"));
        assert!(simple_glob_match("*.dfy", "a.dfy"));

        let guard =
            TempDir(std::env::temp_dir().join(format!("bayleaf_toml_test_{}", std::process::id())));
        let dir = &guard.0;
        let _ = fs::create_dir_all(dir);
        let toml_path = dir.join("dfyconfig.toml");
        fs::write(
            &toml_path,
            "includes = [\n  \"src/**/*.dfy\", # comment\n  'lib/*.dfy'\n]\n[options]\nshow-snippets = false\n",
        )
        .expect("write dfyconfig.toml");
        let cfg = load_project_config(&toml_path).expect("load multiline toml");
        // As in Dafny, the patterns are relative to the folder of the project file.
        let in_dir = |pattern: &str| dir.join(pattern).to_string_lossy().into_owned();
        assert_eq!(cfg.includes, [in_dir("src/**/*.dfy"), in_dir("lib/*.dfy")]);
        assert_eq!(
            cfg.options,
            vec![(
                "show-snippets".to_owned(),
                ProjectValue::Scalar("False".to_owned())
            )]
        );
    }
}
