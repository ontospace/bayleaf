use std::path::{Path, PathBuf};

/// Interned identifier for a loaded source file.
///
/// The high bits give the copy that a location belongs to. A refining module has its own copy of
/// each declaration that it inherits, so one place in the text can stand for several declarations.
/// The copy 0 is the text itself.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Ord, PartialOrd)]
pub struct FileId(pub u32);

impl FileId {
    const SOURCE_BITS: u32 = 14;

    /// The number of files that a program can have.
    pub const MAX_SOURCES: u32 = 1 << Self::SOURCE_BITS;

    /// The number of the last copy that a program can have.
    pub const MAX_COPY: u32 = u32::MAX >> Self::SOURCE_BITS;

    /// The file that has the text.
    #[must_use]
    pub const fn source(self) -> Self {
        Self(self.0 % Self::MAX_SOURCES)
    }

    /// The number of the copy, or 0 for the text itself.
    #[must_use]
    pub const fn copy(self) -> u32 {
        self.0 >> Self::SOURCE_BITS
    }
}

/// Half-open UTF-8 byte range `[start, end)` within a single [`FileId`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Span {
    pub file: FileId,
    pub start: u32,
    pub end: u32,
}

impl Span {
    #[must_use]
    pub const fn new(file: FileId, start: u32, end: u32) -> Self {
        Self { file, start, end }
    }

    /// The same text as a part of the copy `copy`, which is at most [`FileId::MAX_COPY`].
    #[must_use]
    pub const fn in_copy(self, copy: u32) -> Self {
        let file = FileId(self.file.source().0 | (copy << FileId::SOURCE_BITS));
        Self { file, ..self }
    }

    /// Whether a refining module took this from the module that it refines.
    #[must_use]
    pub const fn is_copy(self) -> bool {
        self.file.copy() != 0
    }

    #[must_use]
    pub const fn dummy() -> Self {
        Self {
            file: FileId(0),
            start: 0,
            end: 0,
        }
    }

    #[must_use]
    pub fn merge(self, other: Self) -> Self {
        if self.file == other.file {
            Self {
                file: self.file,
                start: self.start.min(other.start),
                end: self.end.max(other.end),
            }
        } else {
            self
        }
    }
}

/// 1-based line with both 0-based (Dafny diagnostics) and 1-based (`--log-format`/`--bprint`)
/// UTF-16 code-unit columns.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LineCol {
    pub line: u32,
    pub col_zero_based: u32,
    pub col_one_based: u32,
}

/// Loaded source file with precomputed line-start byte offsets.
#[derive(Debug, Clone)]
pub struct SourceFile {
    pub id: FileId,
    pub path: PathBuf,
    pub is_stdin: bool,
    pub text: String,
    line_starts: Vec<u32>,
}

impl SourceFile {
    #[must_use]
    pub fn new(id: FileId, path: PathBuf, is_stdin: bool, text: String) -> Self {
        // A byte order mark is not a part of the first line.
        let mut line_starts = vec![if text.starts_with('\u{FEFF}') { 3 } else { 0 }];
        for (idx, byte) in text.bytes().enumerate() {
            if byte == b'\n'
                && let Ok(next) = u32::try_from(idx + 1)
            {
                line_starts.push(next);
            }
        }
        Self {
            id,
            path,
            is_stdin,
            text,
            line_starts,
        }
    }

    /// The byte offset of the start of each line.
    #[must_use]
    pub fn line_starts(&self) -> &[u32] {
        &self.line_starts
    }

    #[must_use]
    pub fn display_path(&self, use_basename: bool) -> String {
        if self.is_stdin {
            return "<stdin>".to_owned();
        }
        if use_basename {
            return self.basename();
        }
        self.path.to_string_lossy().into_owned()
    }

    #[must_use]
    pub fn basename(&self) -> String {
        if self.is_stdin {
            return "<stdin>".to_owned();
        }
        self.path.file_name().map_or_else(
            || self.path.to_string_lossy().into_owned(),
            |name| name.to_string_lossy().into_owned(),
        )
    }

    /// Compute 1-based line and UTF-16 code-unit columns for a UTF-8 byte offset.
    #[must_use]
    pub fn line_col(&self, offset: u32) -> LineCol {
        let clamped = self
            .text
            .floor_char_boundary(usize::try_from(offset).unwrap_or(self.text.len()));
        let line_idx = match self
            .line_starts
            .binary_search(&u32::try_from(clamped).unwrap_or(u32::MAX))
        {
            Ok(exact) => exact,
            Err(insert) => insert.saturating_sub(1),
        };
        let line_start = usize::try_from(self.line_starts.get(line_idx).copied().unwrap_or(0))
            .unwrap_or(0)
            .min(clamped);
        let prefix = self.text.get(line_start..clamped).unwrap_or("");
        let utf16_col = u32::try_from(prefix.encode_utf16().count()).unwrap_or(u32::MAX);
        let line = u32::try_from(line_idx + 1).unwrap_or(u32::MAX);
        LineCol {
            line,
            col_zero_based: utf16_col,
            col_one_based: utf16_col.saturating_add(1),
        }
    }

    /// Return the source line text (without trailing `\r` or `\n`) for a 1-based line number.
    #[must_use]
    pub fn line_text(&self, one_based_line: u32) -> &str {
        let idx = usize::try_from(one_based_line.saturating_sub(1)).unwrap_or(0);
        let Some(&start_u32) = self.line_starts.get(idx) else {
            return "";
        };
        let start = usize::try_from(start_u32).unwrap_or(0).min(self.text.len());
        let raw_end = self
            .line_starts
            .get(idx + 1)
            .map_or(self.text.len(), |&next| {
                usize::try_from(next).unwrap_or(self.text.len())
            });
        let raw = self.text.get(start..raw_end).unwrap_or("");
        raw.trim_end_matches(['\r', '\n'])
    }
}

/// Registry of all loaded source files for a compilation session.
#[derive(Debug, Default, Clone)]
pub struct SourceMap {
    files: Vec<SourceFile>,
}

impl SourceMap {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_file(&mut self, path: impl AsRef<Path>, is_stdin: bool, text: String) -> FileId {
        let id = FileId(u32::try_from(self.files.len()).unwrap_or(u32::MAX));
        self.files.push(SourceFile::new(
            id,
            path.as_ref().to_path_buf(),
            is_stdin,
            text,
        ));
        id
    }

    #[must_use]
    pub fn get(&self, id: FileId) -> Option<&SourceFile> {
        usize::try_from(id.source().0)
            .ok()
            .and_then(|idx| self.files.get(idx))
    }

    #[must_use]
    pub fn files(&self) -> &[SourceFile] {
        &self.files
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn utf16_emoji_column_matches_dafny() {
        // Matches Dafny 4.11.0 `<stdin>(1,39)` on `method M() { var s := "😀"; var x: int := "a"; }`.
        let src = r#"method M() { var s := "😀"; var x: int := "a"; }"#;
        let mut map = SourceMap::new();
        let id = map.add_file("<stdin>", true, src.to_owned());
        let file = map.get(id).expect("file must exist");
        let second_assign = u32::try_from(src.rfind(":=").expect("second :=")).expect("offset");
        let lc = file.line_col(second_assign);
        assert_eq!(lc.line, 1);
        assert_eq!(lc.col_zero_based, 39);
        assert_eq!(lc.col_one_based, 40);
    }
}
