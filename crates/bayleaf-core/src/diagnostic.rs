use std::fmt::Write as _;

use crate::error_ids::{error_detail, error_id};
use crate::span::{SourceMap, Span};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
    Info,
}

impl Severity {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Error => "Error",
            Self::Warning => "Warning",
            Self::Info => "Info",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RelatedLocation {
    pub span: Span,
    pub message: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub severity: Severity,
    pub span: Span,
    pub message: String,
    pub related: Vec<RelatedLocation>,
    /// The compiler reported a synthesized fall-through token. Its
    /// location is known, but it has no Dafny token for the snippet.
    pub implicit_exit: bool,
    /// Dafny's identifier, if the message does not say which one it is.
    pub id: Option<&'static str>,
}

impl Diagnostic {
    const fn new(severity: Severity, span: Span, message: String) -> Self {
        Self {
            severity,
            span,
            message,
            related: Vec::new(),
            implicit_exit: false,
            id: None,
        }
    }

    #[must_use]
    pub const fn with_id(mut self, id: &'static str) -> Self {
        self.id = Some(id);
        self
    }

    #[must_use]
    pub fn error(span: Span, message: impl Into<String>) -> Self {
        Self::new(Severity::Error, span, message.into())
    }

    #[must_use]
    pub fn warning(span: Span, message: impl Into<String>) -> Self {
        Self::new(Severity::Warning, span, message.into())
    }

    #[must_use]
    pub fn info(span: Span, message: impl Into<String>) -> Self {
        Self::new(Severity::Info, span, message.into())
    }

    #[must_use]
    pub fn with_related(mut self, span: Span, message: impl Into<String>) -> Self {
        self.related.push(RelatedLocation {
            span,
            message: message.into(),
        });
        self
    }

    /// Adds the refining module that has the inherited text. `modules` has the module of each copy.
    #[must_use]
    pub fn with_refining_module(self, modules: &[Span]) -> Self {
        let spans = std::iter::once(self.span).chain(self.related.iter().map(|r| r.span));
        let module = (spans.map(|span| span.file.copy()))
            .find(|&copy| copy != 0)
            .and_then(|copy| {
                modules
                    .get(usize::try_from(copy).ok()?.checked_sub(1)?)
                    .copied()
            });
        match module {
            Some(module) => self.with_related(module, "refining module"),
            None => self,
        }
    }

    /// Format a diagnostic using upstream Dafny nightly's exact diagnostic + snippet layout.
    #[must_use]
    pub fn render(&self, sources: &SourceMap, use_basename: bool, show_snippets: bool) -> String {
        let mut out = String::new();
        render_location(
            &mut out,
            sources,
            self.span,
            self.severity.as_str(),
            &self.message,
            use_basename,
            show_snippets && !self.implicit_exit,
        );
        if show_snippets && self.implicit_exit {
            out.push_str("No Dafny location information, so snippet can't be generated.\n");
        }
        for rel in &self.related {
            render_location(
                &mut out,
                sources,
                rel.span,
                "Related location",
                &rel.message,
                use_basename,
                show_snippets,
            );
        }
        out
    }

    /// As [`Self::render`], with the identifier and the explanation that Dafny's `--verbose` adds.
    #[must_use]
    pub fn render_verbose(
        &self,
        sources: &SourceMap,
        use_basename: bool,
        show_snippets: bool,
    ) -> String {
        const MARK: &str = "\u{0}\n";
        let id = (self.id).or_else(|| error_id(&self.message, sources, self.span));
        let Some(id) = id else {
            return self.render(sources, use_basename, show_snippets);
        };
        let mut marked = self.clone();
        marked.message.push('\u{0}');
        let explanation = format!(" (ID: {id})\n{}", error_detail(id));
        marked
            .render(sources, use_basename, show_snippets)
            .replacen(MARK, &explanation, 1)
    }
}

fn render_location(
    out: &mut String,
    sources: &SourceMap,
    span: Span,
    label: &str,
    message: &str,
    use_basename: bool,
    show_snippets: bool,
) {
    let Some(file) = sources.get(span.file) else {
        let _ = writeln!(out, "{label}: {message}");
        return;
    };
    let span = sources.reported(span);
    let start_lc = file.line_col(span.start);
    let end_lc = file.line_col(span.end.max(span.start));
    let path = file.display_path(use_basename);
    let _ = writeln!(
        out,
        "{path}({},{ }): {label}: {message}",
        start_lc.line, start_lc.col_zero_based
    );
    // Each related location can refer to a different source. A file
    // included from standard input still has its own source lines.
    if !show_snippets || (file.is_stdin && sources.stdin_consumed) {
        return;
    }
    let line_str = file.line_text(start_lc.line);
    // A trailing newline places EOF immediately after the last source line.
    if line_str.is_empty() && span.start as usize >= file.text.len() {
        return;
    }
    let line_num_str = start_lc.line.to_string();
    let gutter_pad = " ".repeat(line_num_str.len());
    let caret_offset = usize::try_from(start_lc.col_zero_based).unwrap_or(0);
    let caret_len = if start_lc.line == end_lc.line {
        usize::try_from(
            end_lc
                .col_zero_based
                .saturating_sub(start_lc.col_zero_based),
        )
        .unwrap_or(1)
        .max(1)
    } else {
        line_str
            .encode_utf16()
            .count()
            .saturating_sub(caret_offset)
            .max(1)
    };
    let _ = writeln!(out, "{gutter_pad} |");
    let _ = writeln!(out, "{line_num_str} | {line_str}");
    let _ = writeln!(
        out,
        "{gutter_pad} | {}{}",
        " ".repeat(caret_offset),
        "^".repeat(caret_len)
    );
    out.push('\n');
}

#[must_use]
pub fn format_parse_error_summary(count: usize, basename: &str) -> String {
    format!("{count} parse errors detected in {basename}\n")
}

#[must_use]
pub fn format_resolve_error_summary(count: usize, basename: &str) -> String {
    format!("{count} resolution/type errors detected in {basename}\n")
}

#[must_use]
pub fn format_resolve_success_summary() -> &'static str {
    "\nDafny program verifier did not attempt verification\n"
}

#[must_use]
pub fn format_verify_summary(verified: usize, errors: usize) -> String {
    format_verify_summary_full(verified, errors, 0, 0)
}

#[must_use]
pub fn format_verify_summary_full(
    verified: usize,
    errors: usize,
    timeouts: usize,
    out_of_resource: usize,
) -> String {
    let err_word = if errors == 1 { "error" } else { "errors" };
    let mut out =
        format!("\nDafny program verifier finished with {verified} verified, {errors} {err_word}");
    if timeouts > 0 {
        let plural = if timeouts == 1 { "" } else { "s" };
        let _ = write!(out, ", {timeouts} time out{plural}");
    }
    if out_of_resource > 0 {
        let _ = write!(out, ", {out_of_resource} out of resource");
    }
    out.push('\n');
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn renders_exact_dafny_snippet() {
        let mut sm = SourceMap::new();
        let src = "method M( { }\n";
        let id = sm.add_file("tmp.dfy", false, src.to_owned());
        let diag = Diagnostic::error(Span::new(id, 10, 11), "closeparen expected");
        let rendered = diag.render(&sm, false, true);
        assert_eq!(
            rendered,
            "tmp.dfy(1,10): Error: closeparen expected\n  |\n1 | method M( { }\n  |           ^\n\n"
        );
    }

    #[test]
    fn end_after_final_newline_has_no_phantom_source_line() {
        let mut sm = SourceMap::new();
        let id = sm.add_file("end.dfy", false, "{\n".to_owned());
        let diag = Diagnostic::error(Span::new(id, 2, 2), "rbrace expected");
        assert_eq!(
            diag.render(&sm, false, true),
            "end.dfy(2,0): Error: rbrace expected\n"
        );
    }

    #[test]
    fn formats_summaries() {
        assert_eq!(
            format_parse_error_summary(1, "foo.dfy"),
            "1 parse errors detected in foo.dfy\n"
        );
        assert_eq!(
            format_verify_summary(19, 0),
            "\nDafny program verifier finished with 19 verified, 0 errors\n"
        );
        assert_eq!(
            format_verify_summary(0, 1),
            "\nDafny program verifier finished with 0 verified, 1 error\n"
        );
        assert_eq!(
            format_verify_summary_full(1, 0, 1, 0),
            "\nDafny program verifier finished with 1 verified, 0 errors, 1 time out\n"
        );
        assert_eq!(
            format_verify_summary_full(3, 2, 2, 0),
            "\nDafny program verifier finished with 3 verified, 2 errors, 2 time outs\n"
        );
        assert_eq!(
            format_verify_summary_full(16, 0, 0, 2),
            "\nDafny program verifier finished with 16 verified, 0 errors, 2 out of resource\n"
        );
        assert_eq!(
            format_verify_summary_full(99, 3, 1, 1),
            "\nDafny program verifier finished with 99 verified, 3 errors, 1 time out, 1 out of resource\n"
        );
    }
}
