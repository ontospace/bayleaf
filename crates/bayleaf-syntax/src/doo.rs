use std::collections::BTreeMap;
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

use bayleaf_core::{DafnyOptions, FunctionSyntax, QuantifierSyntax};

/// Bundled upstream Dafny manifest version (`major.minor.patch.0`).
pub const BUNDLED_DAFNY_VERSION: &str = "4.11.0.0";

/// Embedded Dafny `4.11.0` standard libraries archive (`MIT` license).
pub const BUNDLED_STDLIB_DOO: &[u8] = include_bytes!("../assets/DafnyStandardLibraries.doo");

/// Embedded Dafny `4.11.0` target-neutral standard libraries archive (`Std.FileIO`, `Std.Concurrent`, `Std.ActionsExterns`).
pub const BUNDLED_STDLIB_NOTARGET_DOO: &[u8] =
    include_bytes!("../assets/DafnyStandardLibraries-notarget.doo");

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DooError {
    pub is_io_or_format: bool,
    pub message: String,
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
    pub includes: Vec<String>,
    pub excludes: Vec<String>,
    pub options: BTreeMap<String, String>,
}

fn parse_toml_kv_sections(
    text: &str,
    mut on_kv: impl FnMut(bool, &str, &str) -> Result<(), DooError>,
    on_unknown_section: impl Fn(&str) -> Result<(), DooError>,
) -> Result<(), DooError> {
    let mut in_options = false;
    let mut pending_key: Option<String> = None;
    let mut pending_val = String::new();
    let mut bracket_depth: usize = 0;

    for raw_line in text.lines() {
        let line = strip_toml_comment(raw_line).trim();
        if line.is_empty() {
            continue;
        }
        if let Some(key) = pending_key.as_deref() {
            if !pending_val.is_empty() {
                pending_val.push(' ');
            }
            pending_val.push_str(line);
            bracket_depth = bracket_depth
                .saturating_add(count_brackets_outside_quotes(line, '['))
                .saturating_sub(count_brackets_outside_quotes(line, ']'));
            if bracket_depth == 0 {
                let complete = std::mem::take(&mut pending_val);
                let owned_key = key.to_owned();
                pending_key = None;
                on_kv(in_options, &owned_key, &complete)?;
            }
            continue;
        }
        if line.starts_with('[') && line.ends_with(']') {
            let sec = line
                .get(1..line.len().saturating_sub(1))
                .unwrap_or("")
                .trim();
            if sec == "options" {
                in_options = true;
            } else {
                on_unknown_section(sec)?;
                in_options = false;
            }
            continue;
        }
        let Some((k_raw, v_raw)) = line.split_once('=') else {
            continue;
        };
        let key = k_raw.trim();
        let val = v_raw.trim();
        if val.starts_with('[') {
            let opens = count_brackets_outside_quotes(val, '[');
            let closes = count_brackets_outside_quotes(val, ']');
            if opens > closes {
                pending_key = Some(key.to_owned());
                val.clone_into(&mut pending_val);
                bracket_depth = opens - closes;
                continue;
            }
        }
        on_kv(in_options, key, val)?;
    }
    if let Some(key) = pending_key {
        return Err(DooError {
            is_io_or_format: true,
            message: format!("Unterminated array value for '{key}' in TOML"),
        });
    }
    Ok(())
}

fn count_brackets_outside_quotes(line: &str, target: char) -> usize {
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    let mut count = 0;
    for ch in line.chars() {
        if escaped {
            escaped = false;
            continue;
        }
        if ch == '\\' && in_double {
            escaped = true;
            continue;
        }
        if ch == '"' && !in_single {
            in_double = !in_double;
        } else if ch == '\'' && !in_double {
            in_single = !in_single;
        } else if ch == target && !in_double && !in_single {
            count += 1;
        }
    }
    count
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
            |in_options, key, val_raw| {
                let val = unquote_toml_scalar(val_raw);
                if in_options {
                    out.options.insert(key.to_owned(), val);
                } else {
                    match key {
                        "doo_file_version" => out.doo_file_version = val,
                        "dafny_version" => out.dafny_version = val,
                        "solver_identifier" => out.solver_identifier = Some(val),
                        "solver_version" => out.solver_version = Some(val),
                        _ => {}
                    }
                }
                Ok(())
            },
            |_| Ok(()),
        )?;

        if out.doo_file_version.is_empty() || out.dafny_version.is_empty() {
            return Err(DooError {
                is_io_or_format: true,
                message: format!(
                    "Invalid .doo archive '{name}': manifest.toml is missing required metadata"
                ),
            });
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
    let bytes = fs::read(path).map_err(|err| DooError {
        is_io_or_format: true,
        message: format!("File '{}' could not be read: {err}", path.display()),
    })?;
    let name = path.file_name().map_or_else(
        || path.display().to_string(),
        |n| n.to_string_lossy().into_owned(),
    );
    load_doo_bytes(&name, &bytes)
}

/// Decode a `.doo` ZIP archive from raw bytes.
///
/// # Errors
/// Returns [`DooError`] if ZIP framing, DEFLATE decompression, CRC-32, or UTF-8 decoding fails.
pub fn load_doo_bytes(name: &str, bytes: &[u8]) -> Result<DooFile, DooError> {
    let entries = read_zip_entries(name, bytes)?;
    let manifest_bytes = entries.get("manifest.toml").ok_or_else(|| DooError {
        is_io_or_format: true,
        message: format!("Invalid .doo archive '{name}': missing manifest.toml"),
    })?;
    let program_bytes = entries.get("program").ok_or_else(|| DooError {
        is_io_or_format: true,
        message: format!("Invalid .doo archive '{name}': missing program"),
    })?;
    let manifest_str = std::str::from_utf8(manifest_bytes).map_err(|_| DooError {
        is_io_or_format: true,
        message: format!("Invalid .doo archive '{name}': manifest.toml is not valid UTF-8"),
    })?;
    let program_source = std::str::from_utf8(program_bytes)
        .map_err(|_| DooError {
            is_io_or_format: true,
            message: format!("Invalid .doo archive '{name}': program is not valid UTF-8"),
        })?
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
/// Returns an option-incompatibility message matching Dafny 4.11.0 rules.
pub fn check_doo_compatibility(
    name: &str,
    manifest: &DooManifest,
    opts: &DafnyOptions,
) -> Result<(), String> {
    for (key, lib_val) in &manifest.options {
        match key.as_str() {
            "unicode-char" => {
                if let Some(b) = parse_bool_str(lib_val)
                    && b != opts.unicode_char
                {
                    return Err(format!(
                        "{name}: the library was built with --unicode-char={lib_val}, which is incompatible with --unicode-char={}",
                        opts.unicode_char
                    ));
                }
            }
            "function-syntax" => {
                let current = match opts.function_syntax {
                    FunctionSyntax::V3 => "3",
                    FunctionSyntax::V4 => "4",
                    FunctionSyntax::Migration3To4 => "migration3to4",
                    FunctionSyntax::ExperimentalDefaultGhost => "experimentalDefaultGhost",
                    FunctionSyntax::ExperimentalDefaultCompiled => "experimentalDefaultCompiled",
                    FunctionSyntax::ExperimentalPredicateAlwaysGhost => {
                        "experimentalPredicateAlwaysGhost"
                    }
                };
                if lib_val != current {
                    return Err(format!(
                        "{name}: the library was built with --function-syntax={lib_val}, which is incompatible with --function-syntax={current}"
                    ));
                }
            }
            "quantifier-syntax" => {
                let current = match opts.quantifier_syntax {
                    QuantifierSyntax::Version3 => "3",
                    QuantifierSyntax::Version4 => "4",
                };
                if lib_val != current {
                    return Err(format!(
                        "{name}: the library was built with --quantifier-syntax={lib_val}, which is incompatible with --quantifier-syntax={current}"
                    ));
                }
            }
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
            _ => {}
        }
    }
    Ok(())
}

/// Parse a `dfyconfig.toml` project configuration file.
///
/// # Errors
/// Returns [`DooError`] if the file cannot be read, or contains an unknown top-level key or section,
/// an unterminated array, or a non-array `includes`/`excludes` value. Unknown `[options]` keys are
/// not rejected.
pub fn load_project_config(path: &Path) -> Result<ProjectConfigFile, DooError> {
    let text = fs::read_to_string(path).map_err(|err| DooError {
        is_io_or_format: true,
        message: format!("Project file '{}' not found: {err}", path.display()),
    })?;
    let mut cfg = ProjectConfigFile::default();
    parse_toml_kv_sections(
        &text,
        |in_options, key, val| {
            if in_options {
                cfg.options.insert(key.to_owned(), unquote_toml_scalar(val));
            } else {
                match key {
                    "includes" => cfg.includes = parse_toml_string_array(val)?,
                    "excludes" => cfg.excludes = parse_toml_string_array(val)?,
                    other => {
                        return Err(DooError {
                            is_io_or_format: true,
                            message: format!(
                                "Unknown property '{other}' in project file '{}'",
                                path.display()
                            ),
                        });
                    }
                }
            }
            Ok(())
        },
        |sec| {
            Err(DooError {
                is_io_or_format: true,
                message: format!(
                    "Unknown section '[{sec}]' in project file '{}'",
                    path.display()
                ),
            })
        },
    )?;
    Ok(cfg)
}

/// Expand `includes`/`excludes` relative to a `dfyconfig.toml` directory into sorted `.dfy` files.
#[must_use]
pub fn expand_project_includes(project_dir: &Path, cfg: &ProjectConfigFile) -> Vec<PathBuf> {
    let mut all_dfy = Vec::new();
    collect_dfy_recursive(project_dir, &mut all_dfy);
    all_dfy.sort();

    all_dfy
        .into_iter()
        .filter(|p| {
            let rel = p
                .strip_prefix(project_dir)
                .unwrap_or(p)
                .to_string_lossy()
                .replace('\\', "/");
            let included = if cfg.includes.is_empty() {
                true
            } else {
                cfg.includes.iter().any(|pat| simple_glob_match(pat, &rel))
            };
            let excluded = cfg.excludes.iter().any(|pat| simple_glob_match(pat, &rel));
            included && !excluded
        })
        .collect()
}

fn collect_dfy_recursive(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let p = entry.path();
        if p.is_dir() {
            collect_dfy_recursive(&p, out);
        } else if p.extension().and_then(|e| e.to_str()) == Some("dfy") {
            out.push(p);
        }
    }
}

fn simple_glob_match(pattern: &str, rel: &str) -> bool {
    let clean = pattern.trim_start_matches("./").replace('\\', "/");
    let pat_segs: Vec<&str> = clean.split('/').filter(|s| !s.is_empty()).collect();
    let rel_segs: Vec<&str> = rel.split('/').filter(|s| !s.is_empty()).collect();
    glob_match_segments(&pat_segs, &rel_segs)
}

fn glob_match_segments(pat: &[&str], path: &[&str]) -> bool {
    match (pat.first(), path.first()) {
        (None, None) => true,
        (Some(&"**"), _) => {
            glob_match_segments(pat.get(1..).unwrap_or(&[]), path)
                || (!path.is_empty() && glob_match_segments(pat, path.get(1..).unwrap_or(&[])))
        }
        (Some(p), Some(s)) => {
            glob_match_segment_chars(p, s)
                && glob_match_segments(pat.get(1..).unwrap_or(&[]), path.get(1..).unwrap_or(&[]))
        }
        (Some(_), None) | (None, Some(_)) => false,
    }
}

fn glob_match_segment_chars(pat: &str, text: &str) -> bool {
    let p: Vec<char> = pat.chars().collect();
    let t: Vec<char> = text.chars().collect();
    let (mut pi, mut ti) = (0_usize, 0_usize);
    let (mut pat_backtrack, mut txt_backtrack) = (None, 0_usize);
    while ti < t.len() {
        if pi < p.len() && (p[pi] == '?' || p[pi] == t[ti]) {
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

fn parse_toml_string_array(raw: &str) -> Result<Vec<String>, DooError> {
    let inner = raw
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or_else(|| DooError {
            is_io_or_format: true,
            message: format!("Expected array value in project file, got '{raw}'"),
        })?;
    let mut out = Vec::new();
    for item in inner.split(',') {
        let trimmed = item.trim();
        if !trimmed.is_empty() {
            out.push(unquote_toml_scalar(trimmed));
        }
    }
    Ok(out)
}

fn parse_bool_str(val: &str) -> Option<bool> {
    if val == "true" {
        Some(true)
    } else if val == "false" {
        Some(false)
    } else {
        None
    }
}

fn strip_toml_comment(line: &str) -> &str {
    let mut in_double = false;
    let mut in_single = false;
    let mut escaped = false;
    for (idx, ch) in line.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        if ch == '\\' && in_double {
            escaped = true;
            continue;
        }
        if ch == '"' && !in_single {
            in_double = !in_double;
        } else if ch == '\'' && !in_double {
            in_single = !in_single;
        } else if ch == '#' && !in_double && !in_single {
            return line.get(..idx).unwrap_or(line);
        }
    }
    line
}

fn unquote_toml_scalar(raw: &str) -> String {
    let double_quoted = raw.len() >= 2 && raw.starts_with('"') && raw.ends_with('"');
    let single_quoted = raw.len() >= 2 && raw.starts_with('\'') && raw.ends_with('\'');
    if double_quoted || single_quoted {
        raw.get(1..raw.len() - 1).unwrap_or("").to_owned()
    } else {
        raw.to_owned()
    }
}

// ---------------------------------------------------------------------------
// Minimal pure-Rust ZIP + RFC 1951 DEFLATE reader (#![forbid(unsafe_code)])
// ---------------------------------------------------------------------------

fn read_u16_le(bytes: &[u8], off: usize) -> Option<u16> {
    let b0 = *bytes.get(off)?;
    let b1 = *bytes.get(off + 1)?;
    Some(u16::from_le_bytes([b0, b1]))
}

fn read_u32_le(bytes: &[u8], off: usize) -> Option<u32> {
    let b0 = *bytes.get(off)?;
    let b1 = *bytes.get(off + 1)?;
    let b2 = *bytes.get(off + 2)?;
    let b3 = *bytes.get(off + 3)?;
    Some(u32::from_le_bytes([b0, b1, b2, b3]))
}

fn zip_err(name: &str, detail: &str) -> DooError {
    DooError {
        is_io_or_format: true,
        message: format!("Invalid .doo archive '{name}': {detail}"),
    }
}

fn read_zip_entries(name: &str, bytes: &[u8]) -> Result<BTreeMap<String, Vec<u8>>, DooError> {
    if bytes.len() < 22 {
        return Err(zip_err(name, "file too short to be a ZIP archive"));
    }
    let min_search = bytes.len().saturating_sub(65_557);
    let mut eocd_off = None;
    let mut pos = bytes.len() - 22;
    loop {
        if read_u32_le(bytes, pos) == Some(0x0605_4b50) {
            eocd_off = Some(pos);
            break;
        }
        if pos <= min_search {
            break;
        }
        pos -= 1;
    }
    let eocd = eocd_off.ok_or_else(|| zip_err(name, "missing ZIP end-of-central-directory"))?;
    let cd_count = usize::from(
        read_u16_le(bytes, eocd + 10).ok_or_else(|| zip_err(name, "corrupt EOCD record"))?,
    );
    let cd_size =
        read_u32_le(bytes, eocd + 12).ok_or_else(|| zip_err(name, "corrupt EOCD record"))? as usize;
    let cd_offset =
        read_u32_le(bytes, eocd + 16).ok_or_else(|| zip_err(name, "corrupt EOCD record"))? as usize;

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
    let method =
        read_u16_le(bytes, cur + 10).ok_or_else(|| zip_err(name, "truncated CD header"))?;
    let expected_crc =
        read_u32_le(bytes, cur + 16).ok_or_else(|| zip_err(name, "truncated CD header"))?;
    let comp_size =
        read_u32_le(bytes, cur + 20).ok_or_else(|| zip_err(name, "truncated CD header"))? as usize;
    let uncomp_size =
        read_u32_le(bytes, cur + 24).ok_or_else(|| zip_err(name, "truncated CD header"))? as usize;
    let name_len = usize::from(
        read_u16_le(bytes, cur + 28).ok_or_else(|| zip_err(name, "truncated CD header"))?,
    );
    let extra_len = usize::from(
        read_u16_le(bytes, cur + 30).ok_or_else(|| zip_err(name, "truncated CD header"))?,
    );
    let comment_len = usize::from(
        read_u16_le(bytes, cur + 32).ok_or_else(|| zip_err(name, "truncated CD header"))?,
    );
    let local_off =
        read_u32_le(bytes, cur + 42).ok_or_else(|| zip_err(name, "truncated CD header"))? as usize;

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
    let l_name_len = usize::from(
        read_u16_le(bytes, local_off + 26)
            .ok_or_else(|| zip_err(name, "truncated local header"))?,
    );
    let l_extra_len = usize::from(
        read_u16_le(bytes, local_off + 28)
            .ok_or_else(|| zip_err(name, "truncated local header"))?,
    );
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

fn crc32(data: &[u8]) -> u32 {
    let mut crc = 0xffff_ffff_u32;
    for &byte in data {
        crc ^= u32::from(byte);
        for _ in 0..8 {
            let mask = (crc & 1).wrapping_neg();
            crc = (crc >> 1) ^ (0xedb8_8320 & mask);
        }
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
        if count == 0 {
            return Some(0);
        }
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

    fn read_aligned_u16(&mut self) -> Option<u16> {
        self.align_to_byte();
        let lo = u16::try_from(self.read_bits(8)?).ok()?;
        let hi = u16::try_from(self.read_bits(8)?).ok()?;
        Some(lo | (hi << 8))
    }

    fn read_aligned_byte(&mut self) -> Option<u8> {
        let val = self.read_bits(8)?;
        u8::try_from(val).ok()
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
    let mut lit_lengths = Vec::with_capacity(288);
    lit_lengths.extend(std::iter::repeat_n(8_u8, 144));
    lit_lengths.extend(std::iter::repeat_n(9_u8, 112));
    lit_lengths.extend(std::iter::repeat_n(7_u8, 24));
    lit_lengths.extend(std::iter::repeat_n(8_u8, 8));
    let lit = HuffmanTable::build(name, &lit_lengths)?;
    let dist_lengths = vec![5_u8; 32];
    let dist = HuffmanTable::build(name, &dist_lengths)?;
    Ok((lit, dist))
}

fn dynamic_tables(
    name: &str,
    reader: &mut BitReader<'_>,
) -> Result<(HuffmanTable, HuffmanTable), DooError> {
    const CL_ORDER: [usize; 19] = [
        16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
    ];
    let hlit = usize::try_from(
        reader
            .read_bits(5)
            .ok_or_else(|| zip_err(name, "truncated DEFLATE dynamic header"))?
            + 257,
    )
    .unwrap_or(286);
    let hdist = usize::try_from(
        reader
            .read_bits(5)
            .ok_or_else(|| zip_err(name, "truncated DEFLATE dynamic header"))?
            + 1,
    )
    .unwrap_or(30);
    let hclen = usize::try_from(
        reader
            .read_bits(4)
            .ok_or_else(|| zip_err(name, "truncated DEFLATE dynamic header"))?
            + 4,
    )
    .unwrap_or(4);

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
        match sym {
            0..=15 => lengths.push(u8::try_from(sym).unwrap_or(0)),
            16 => {
                let prev = *lengths
                    .last()
                    .ok_or_else(|| zip_err(name, "invalid RLE 16 at start"))?;
                let extra = reader
                    .read_bits(2)
                    .ok_or_else(|| zip_err(name, "truncated RLE 16 count"))?;
                let rep = usize::try_from(extra + 3).unwrap_or(3);
                lengths.extend(std::iter::repeat_n(prev, rep));
            }
            17 => {
                let extra = reader
                    .read_bits(3)
                    .ok_or_else(|| zip_err(name, "truncated RLE 17 count"))?;
                let rep = usize::try_from(extra + 3).unwrap_or(3);
                lengths.extend(std::iter::repeat_n(0_u8, rep));
            }
            18 => {
                let extra = reader
                    .read_bits(7)
                    .ok_or_else(|| zip_err(name, "truncated RLE 18 count"))?;
                let rep = usize::try_from(extra + 11).unwrap_or(11);
                lengths.extend(std::iter::repeat_n(0_u8, rep));
            }
            _ => {
                return Err(zip_err(
                    name,
                    "invalid code-length symbol in DEFLATE stream",
                ));
            }
        }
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
                if out.len().saturating_add(usize::from(len)) > MAX_INFLATE_BYTES {
                    return Err(zip_err(
                        name,
                        "decompressed DEFLATE entry exceeds size limit",
                    ));
                }
                for _ in 0..len {
                    let b = reader
                        .read_aligned_byte()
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
                if out.len() >= MAX_INFLATE_BYTES {
                    return Err(zip_err(
                        name,
                        "decompressed DEFLATE entry exceeds size limit",
                    ));
                }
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
                if out.len().saturating_add(copy_len) > MAX_INFLATE_BYTES {
                    return Err(zip_err(
                        name,
                        "decompressed DEFLATE entry exceeds size limit",
                    ));
                }
                for _ in 0..copy_len {
                    let b = out[out.len() - dist];
                    out.push(b);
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
        assert!(simple_glob_match("**/*.dfy", "a.dfy"));
        assert!(simple_glob_match("**/*.dfy", "src/sub/a.dfy"));
        assert!(simple_glob_match("src/**/*.dfy", "src/a.dfy"));
        assert!(simple_glob_match("src/**/*.dfy", "src/sub/a.dfy"));
        assert!(!simple_glob_match("src/**/*.dfy", "other/a.dfy"));
        assert!(simple_glob_match("*.dfy", "a.dfy"));

        let dir = std::env::temp_dir().join(format!("bayleaf_toml_test_{}", std::process::id()));
        let _ = fs::create_dir_all(&dir);
        let toml_path = dir.join("dfyconfig.toml");
        fs::write(
            &toml_path,
            "includes = [\n  \"src/**/*.dfy\", # comment\n  'lib/*.dfy'\n]\n[options]\nshow-snippets = false\n",
        )
        .expect("write dfyconfig.toml");
        let cfg = load_project_config(&toml_path).expect("load multiline toml");
        assert_eq!(cfg.includes, vec!["src/**/*.dfy", "lib/*.dfy"]);
        assert_eq!(
            cfg.options.get("show-snippets").map(String::as_str),
            Some("false")
        );
        let _ = fs::remove_dir_all(&dir);
    }
}
