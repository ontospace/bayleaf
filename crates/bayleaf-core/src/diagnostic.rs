use std::fmt::Write as _;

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
}

impl Diagnostic {
    #[must_use]
    pub fn error(span: Span, message: impl Into<String>) -> Self {
        Self {
            severity: Severity::Error,
            span,
            message: message.into(),
            related: Vec::new(),
        }
    }

    #[must_use]
    pub fn warning(span: Span, message: impl Into<String>) -> Self {
        Self {
            severity: Severity::Warning,
            span,
            message: message.into(),
            related: Vec::new(),
        }
    }

    #[must_use]
    pub fn info(span: Span, message: impl Into<String>) -> Self {
        Self {
            severity: Severity::Info,
            span,
            message: message.into(),
            related: Vec::new(),
        }
    }

    #[must_use]
    pub fn with_related(mut self, span: Span, message: impl Into<String>) -> Self {
        self.related.push(RelatedLocation {
            span,
            message: message.into(),
        });
        self
    }

    /// Format a diagnostic using Dafny 4.11.0's exact diagnostic + snippet layout.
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
            show_snippets,
        );
        for rel in &self.related {
            out.push('\n');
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
    let start_lc = file.line_col(span.start);
    let end_lc = file.line_col(span.end.max(span.start));
    let path = file.display_path(use_basename);
    let _ = writeln!(
        out,
        "{path}({},{ }): {label}: {message}",
        start_lc.line, start_lc.col_zero_based
    );
    if !show_snippets {
        return;
    }
    let line_str = file.line_text(start_lc.line);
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
        1
    };
    let _ = writeln!(out, "{gutter_pad} |");
    let _ = writeln!(out, "{line_num_str} | {line_str}");
    let _ = writeln!(
        out,
        "{gutter_pad} | {}{}",
        " ".repeat(caret_offset),
        "^".repeat(caret_len)
    );
}

#[must_use]
pub fn format_parse_error_summary(count: usize, basename: &str) -> String {
    format!("\n{count} parse errors detected in {basename}\n")
}

#[must_use]
pub fn format_resolve_error_summary(count: usize, basename: &str) -> String {
    format!("\n{count} resolution/type errors detected in {basename}\n")
}

#[must_use]
pub fn format_resolve_success_summary() -> &'static str {
    "\nDafny program verifier did not attempt verification\n"
}

#[must_use]
pub fn format_verify_summary(verified: usize, errors: usize) -> String {
    let err_word = if errors == 1 { "error" } else { "errors" };
    format!("\nDafny program verifier finished with {verified} verified, {errors} {err_word}\n")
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
            "tmp.dfy(1,10): Error: closeparen expected\n  |\n1 | method M( { }\n  |           ^\n"
        );
    }

    #[test]
    fn formats_summaries() {
        assert_eq!(
            format_parse_error_summary(1, "foo.dfy"),
            "\n1 parse errors detected in foo.dfy\n"
        );
        assert_eq!(
            format_verify_summary(19, 0),
            "\nDafny program verifier finished with 19 verified, 0 errors\n"
        );
        assert_eq!(
            format_verify_summary(0, 1),
            "\nDafny program verifier finished with 0 verified, 1 error\n"
        );
    }
}
