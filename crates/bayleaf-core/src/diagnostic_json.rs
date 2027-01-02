//! Diagnostics with source ranges as JSON, for the JavaScript bindings.

use std::fmt::Write as _;

use crate::{Diagnostic, Severity, SourceMap, Span, json_string};

/// A range as JSON, with 1-based lines and UTF-16 columns, or `null` without a file.
#[must_use]
pub fn span_to_range_json(sources: &SourceMap, span: Span) -> String {
    sources.get(span.file).map_or_else(
        || "null".to_owned(),
        |f| {
            let span = sources.reported(span);
            let start = f.line_col(span.start);
            let end = f.line_col(span.end.max(span.start));
            format!(
                "{{\"file\":{},\"line\":{},\"column\":{},\"end_line\":{},\"end_column\":{}}}",
                json_string(&f.display_path(false)),
                start.line,
                start.col_one_based,
                end.line,
                end.col_one_based
            )
        },
    )
}

/// Diagnostics as a JSON array, with ranges and related locations.
#[must_use]
pub fn diagnostics_to_rich_json(sources: &SourceMap, diags: &[Diagnostic]) -> String {
    let mut out = String::from("[");
    for (i, d) in diags.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        let sp = span_to_range_json(sources, d.span);
        let sev = match d.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
            Severity::Info => "info",
        };
        let _ = write!(
            out,
            "{{\"severity\":\"{sev}\",\"message\":{},\"span\":{sp},\"related\":[",
            json_string(&d.message)
        );
        for (ri, rel) in d.related.iter().enumerate() {
            if ri > 0 {
                out.push(',');
            }
            let rsp = span_to_range_json(sources, rel.span);
            let _ = write!(
                out,
                "{{\"span\":{rsp},\"message\":{}}}",
                json_string(&rel.message)
            );
        }
        out.push_str("]}");
    }
    out.push(']');
    out
}
