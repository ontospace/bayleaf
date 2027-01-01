//! The identifiers of Dafny's parse and resolution errors, and the explanations that `--verbose`
//! adds to them. The two tables come from the source of Dafny 4.11.0.

use crate::{SourceMap, Span};

/// Each line has an identifier, a tab, and a message in which `§` stands for any text.
const MESSAGES: &str = include_str!("error_ids/messages.tsv");
/// Each explanation follows a line `=== identifier`.
const DETAILS: &str = include_str!("error_ids/details.txt");
const HEADER: &str = "=== ";
const NO_LINE_END: &str = " (no line end)";

/// If `text` is `pattern` with text for each `§`.
fn matches(pattern: &str, text: &str) -> bool {
    let mut parts = pattern.split('§');
    let Some(mut rest) = parts.next().and_then(|first| text.strip_prefix(first)) else {
        return false;
    };
    let mut parts = parts.peekable();
    if parts.peek().is_none() {
        return rest.is_empty();
    }
    while let Some(part) = parts.next() {
        if parts.peek().is_none() {
            return rest.ends_with(part);
        }
        let Some((_, after)) = rest.split_once(part) else {
            return false;
        };
        rest = after;
    }
    true
}

/// The messages that Dafny's parser generator makes from the names in the grammar.
fn is_syntax_error(message: &str) -> bool {
    let is_name = |s: &str| !s.is_empty() && s.chars().all(|c| c.is_alphanumeric() || c == '_');
    let is_token = |s: &str| is_name(s) || (s.starts_with('"') && s.ends_with('"'));
    message.strip_suffix(" expected").is_some_and(is_token)
        || message.strip_prefix("invalid ").is_some_and(is_name)
        || (message.strip_prefix("this symbol not expected in ")).is_some_and(is_name)
}

/// If the token at `span` belongs to a `while` loop that has a guard.
fn is_in_guarded_while(sources: &SourceMap, span: Span) -> bool {
    let text = (sources.get(span.file))
        .and_then(|file| file.text.get(..usize::try_from(span.start).ok()?))
        .unwrap_or("");
    match (text.rsplit_once("while"), text.rsplit_once("for")) {
        (Some((_, after)), other) => {
            let is_last = other.is_none_or(|(_, after_for)| after.len() < after_for.len());
            let without_guard = ["modifies", "invariant", "decreases", "{", "case"];
            is_last && !(without_guard.iter()).any(|word| after.trim_start().starts_with(word))
        }
        (None, _) => false,
    }
}

/// The identifier that Dafny gives to an error or a warning with this message.
#[must_use]
pub fn error_id(message: &str, sources: &SourceMap, span: Span) -> Option<&'static str> {
    if is_syntax_error(message) {
        return Some("p_generic_syntax_error");
    }
    let fixed_len = |pattern: &str| pattern.chars().filter(|&c| c != '§').count();
    let id = MESSAGES
        .lines()
        .filter_map(|line| line.split_once('\t'))
        .filter(|(_, pattern)| matches(pattern, message))
        .max_by_key(|(_, pattern)| fixed_len(pattern))
        .map(|(id, _)| id)?;
    if id == "r_loop_in_proof_may_not_use_modifies" && is_in_guarded_while(sources, span) {
        return Some("r_loop_may_not_use_modifies");
    }
    Some(id)
}

/// The explanation of an error, with its last line end.
#[must_use]
pub fn error_detail(id: &str) -> String {
    let mut detail = String::new();
    let mut lines = DETAILS.lines().skip_while(|line| {
        line.strip_prefix(HEADER)
            .is_none_or(|header| header.strip_suffix(NO_LINE_END).unwrap_or(header) != id)
    });
    let Some(header) = lines.next() else {
        return detail;
    };
    for line in lines.take_while(|line| !line.starts_with(HEADER)) {
        detail.push_str(line);
        detail.push('\n');
    }
    if header.ends_with(NO_LINE_END) {
        detail.pop();
    }
    detail
}

#[cfg(test)]
mod tests {
    use super::*;

    fn id(message: &str) -> Option<&'static str> {
        error_id(message, &SourceMap::new(), Span::dummy())
    }

    #[test]
    fn a_message_has_the_identifier_of_dafny() {
        assert_eq!(id("closeparen expected"), Some("p_generic_syntax_error"));
        assert_eq!(
            id("invalid UnaryExpression"),
            Some("p_generic_syntax_error")
        );
        assert_eq!(id("unresolved identifier: y"), None);
        #[allow(clippy::literal_string_with_formatting_args)]
        let assume_id = id(
            "program contains an assume statement (to suppress this warning, annotate the statement with {:axiom})",
        );
        assert_eq!(assume_id, Some("r_assume_statement_without_axiom"));
        assert_eq!(
            id("sorry, arrays of that many dimensions (99999999999) are not supported"),
            Some("p_array_dimension_too_large")
        );
        assert_eq!(
            id("sorry, bitvectors that wide (99999999999) are not supported"),
            Some("p_bitvector_too_large")
        );
    }

    #[test]
    fn each_explanation_can_be_found() {
        let headers = DETAILS.lines().filter_map(|l| l.strip_prefix(HEADER));
        for header in headers {
            let id = header.strip_suffix(NO_LINE_END).unwrap_or(header);
            assert_eq!(error_detail(id).ends_with('\n'), header == id, "{id}");
        }
        assert_eq!(error_detail("r_assume_statement_without_axiom"), "");
    }
}
