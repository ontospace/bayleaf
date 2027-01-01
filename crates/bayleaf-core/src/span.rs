use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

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

/// The token that stands for a piece of text in a message, for each piece where this is not the
/// start of the text: the operator of `a + b`, the parenthesis of `f(x)`, the name in `a.b`.
///
/// The parser of a file fills this. The entries are indexed at the first message, so that a program
/// without messages does not pay for it.
#[derive(Default, Clone)]
pub struct ReportedTokens {
    /// The piece of text, and then its token.
    entries: Vec<[u32; 4]>,
    index: OnceLock<HashMap<(u32, u32), (u32, u32)>>,
}

impl std::fmt::Debug for ReportedTokens {
    /// The index is left out: it repeats the entries, in an order that changes.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(&self.entries).finish()
    }
}

impl PartialEq for ReportedTokens {
    fn eq(&self, other: &Self) -> bool {
        self.entries == other.entries
    }
}

impl Eq for ReportedTokens {}

impl ReportedTokens {
    /// Reports `text` at `token`. The last token for a piece of text counts.
    pub fn record(&mut self, text: Span, token: Span) {
        if token.start != text.start {
            self.record_range(text, token);
        }
    }

    /// Report exactly the token range, including when it starts at the same
    /// offset as the enclosing construct (for example, the assert keyword).
    pub fn record_range(&mut self, text: Span, token: Span) {
        self.index.take();
        self.entries
            .push([text.start, text.end, token.start, token.end]);
    }

    /// Reports `text` at its start, also if it has another token.
    pub fn record_start(&mut self, text: Span) {
        self.index.take();
        self.entries
            .push([text.start, text.end, text.start, text.end]);
    }

    /// Reports `text` at the token for `part`, the piece of text that the parser just read.
    pub fn record_like(&mut self, text: Span, part: Span) {
        // The entries of `part` and of the pieces in it are the last ones.
        let token = (self.entries.iter().rev())
            .take_while(|[start, ..]| *start >= part.start)
            .find(|[start, end, ..]| (*start, *end) == (part.start, part.end))
            .map_or(part, |&[_, _, start, end]| Span::new(part.file, start, end));
        self.record(text, token);
    }

    /// The token for `text`, or `text` itself if a message about it is at its start.
    #[must_use]
    pub fn get(&self, text: Span) -> Span {
        if self.entries.is_empty() {
            return text;
        }
        let index = self.index.get_or_init(|| {
            (self.entries.iter())
                .map(|&[start, end, token, token_end]| ((start, end), (token, token_end)))
                .collect()
        });
        index
            .get(&(text.start, text.end))
            .map_or(text, |&(start, end)| Span::new(text.file, start, end))
    }
}

/// Loaded source file with precomputed line-start byte offsets.
#[derive(Debug, Clone)]
pub struct SourceFile {
    pub id: FileId,
    pub path: PathBuf,
    pub is_stdin: bool,
    pub text: String,
    line_starts: Vec<u32>,
    pub reported_tokens: ReportedTokens,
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
            reported_tokens: ReportedTokens::default(),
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
        // Dafny's GetRelativeFilename shortens paths under the working directory.
        let path = if self.path.is_absolute()
            && let Ok(cwd) = std::env::current_dir()
        {
            self.path.strip_prefix(cwd).unwrap_or(&self.path)
        } else {
            &self.path
        };
        path.to_string_lossy().replace('\\', "/")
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
    pub(crate) stdin_consumed: bool,
}

impl SourceMap {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// As in Dafny, the parser consumes the standard input stream. A caller
    /// that supplies an in-memory source can still read it for diagnostics.
    pub fn mark_stdin_consumed(&mut self) {
        self.stdin_consumed = true;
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

    /// Keeps the tokens that the parser found in the file `id`.
    pub fn set_reported_tokens(&mut self, id: FileId, tokens: ReportedTokens) {
        let file = usize::try_from(id.source().0)
            .ok()
            .and_then(|idx| self.files.get_mut(idx));
        if let Some(file) = file {
            file.reported_tokens = tokens;
        }
    }

    /// Where a message about the text at `span` is, as Dafny decides it.
    #[must_use]
    pub fn reported(&self, span: Span) -> Span {
        self.get(span.file)
            .map_or(span, |file| file.reported_tokens.get(span))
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
    fn a_message_is_at_the_token_that_the_parser_recorded() {
        let mut map = SourceMap::new();
        let id = map.add_file("a.dfy", true, "f(a + b) * c".to_owned());
        let at = |start, end| Span::new(id, start, end);
        let mut tokens = ReportedTokens::default();
        tokens.record(at(2, 7), at(4, 5));
        // The token of a longer text is that of its part, also after a message was made.
        assert_eq!(tokens.get(at(2, 7)), at(4, 5));
        tokens.record_like(at(1, 8), at(2, 7));
        tokens.record(at(0, 12), at(9, 10));
        assert_eq!(tokens.get(at(1, 8)), at(4, 5));
        tokens.record_start(at(0, 12));
        assert_eq!(tokens.get(at(0, 12)), at(0, 12));
        tokens.record(at(0, 12), at(9, 10));
        // A part without a token of its own stands for itself.
        tokens.record_like(at(8, 12), at(11, 12));
        assert_eq!(tokens.get(at(8, 12)), at(11, 12));

        map.set_reported_tokens(id, tokens);
        assert_eq!(map.reported(at(0, 12)), at(9, 10));
        assert_eq!(map.reported(at(11, 12)), at(11, 12));
    }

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
