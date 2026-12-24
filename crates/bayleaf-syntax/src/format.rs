const INDENT_STR: &str = "  ";

#[derive(Debug, Default, Clone, Copy)]
struct LexState {
    block_comment_depth: usize,
    in_verbatim_string: bool,
    in_header_specs: bool,
}

#[derive(Debug, Default, Clone, Copy)]
struct LineScan {
    leading_closes: usize,
    opens: usize,
    closes: usize,
    ends_with_open_brace: bool,
    ends_with_semicolon: bool,
    /// Whether a token, or a part of one, is on the line.
    has_code: bool,
}

/// One source line and the line end that follows it, which is empty at the end of the file.
struct SourceLine<'a> {
    text: &'a str,
    end: &'a str,
}

/// Format Dafny source deterministically.
///
/// Comments, string literals, blank lines and line ends stay as they are, and so does everything
/// after the line of the last token. A lone CR inside a verbatim string becomes LF, because that
/// is the character that the string holds.
#[must_use]
pub fn format_dafny_source(src: &str) -> String {
    let lines = split_lines(src);
    let mut state = LexState::default();
    let mut last_code_line = None;
    for (idx, line) in lines.iter().enumerate() {
        if scan_code_line(line.text, &mut state).has_code {
            last_code_line = Some(idx);
        }
    }

    let mut state = LexState::default();
    let mut brace_depth = 0_usize;
    let mut out = String::with_capacity(src.len());
    for (idx, line) in lines.iter().enumerate() {
        if last_code_line.is_none_or(|last| idx > last) {
            out.push_str(line.text);
            out.push_str(line.end);
            continue;
        }

        let starts_in_token = state.in_verbatim_string || state.block_comment_depth > 0;
        let content = if starts_in_token {
            line.text
        } else {
            line.text.trim_start()
        };
        let scan = scan_code_line(content, &mut state);
        let ends_in_token = state.in_verbatim_string || state.block_comment_depth > 0;
        let content = if ends_in_token || line.end.is_empty() {
            content
        } else {
            content.trim_end()
        };
        if !starts_in_token && !content.is_empty() {
            let base_depth = brace_depth.saturating_sub(scan.leading_closes);
            let extra = usize::from(state.in_header_specs && is_spec_clause_line(content));
            out.push_str(&INDENT_STR.repeat(base_depth + extra));
        }
        out.push_str(content);
        out.push_str(if state.in_verbatim_string && line.end == "\r" {
            "\n"
        } else {
            line.end
        });

        brace_depth = (brace_depth + scan.opens).saturating_sub(scan.closes);
        if !starts_in_token && !content.is_empty() {
            update_header_spec_state(&mut state, content, scan);
        }
    }
    out
}

/// Split `src` at each LF, CR LF and lone CR.
fn split_lines(src: &str) -> Vec<SourceLine<'_>> {
    let mut lines = Vec::new();
    let mut rest = src;
    while !rest.is_empty() {
        let (text, tail) = rest.split_at(rest.find(['\r', '\n']).unwrap_or(rest.len()));
        let end_len = if tail.starts_with("\r\n") {
            2
        } else {
            tail.len().min(1)
        };
        let (end, next) = tail.split_at(end_len);
        lines.push(SourceLine { text, end });
        rest = next;
    }
    lines
}

fn update_header_spec_state(state: &mut LexState, trimmed: &str, scan: LineScan) {
    if scan.ends_with_open_brace || scan.ends_with_semicolon || scan.leading_closes > 0 {
        state.in_header_specs = false;
        return;
    }
    if is_callable_or_loop_header(trimmed) {
        state.in_header_specs = true;
    } else if trimmed.starts_with('{') {
        state.in_header_specs = false;
    }
}

fn is_spec_clause_line(trimmed: &str) -> bool {
    const PREFIXES: [&str; 10] = [
        "requires",
        "ensures",
        "reads",
        "modifies",
        "decreases",
        "invariant",
        "free requires",
        "free ensures",
        "yield requires",
        "yield ensures",
    ];
    PREFIXES.iter().any(|kw| starts_with_keyword(trimmed, kw))
}

fn is_callable_or_loop_header(trimmed: &str) -> bool {
    const HEADERS: [&str; 15] = [
        "method",
        "lemma",
        "constructor",
        "function",
        "predicate",
        "least lemma",
        "greatest lemma",
        "least predicate",
        "greatest predicate",
        "twostate lemma",
        "twostate function",
        "twostate predicate",
        "iterator",
        "while",
        "for",
    ];
    let stripped = strip_decl_modifiers(trimmed);
    HEADERS.iter().any(|kw| starts_with_keyword(stripped, kw))
}

fn strip_decl_modifiers(mut s: &str) -> &str {
    while let Some(rest) = ["static", "ghost", "opaque"]
        .into_iter()
        .find_map(|kw| strip_keyword(s, kw))
    {
        s = rest.trim_start();
    }
    s
}

/// The text after `kw`, when `text` starts with `kw` as a whole word.
fn strip_keyword<'a>(text: &'a str, kw: &str) -> Option<&'a str> {
    text.strip_prefix(kw)
        .filter(|rest| !rest.starts_with(is_ident_continue_char))
}

fn starts_with_keyword(text: &str, kw: &str) -> bool {
    strip_keyword(text, kw).is_some()
}

const fn is_ident_start_char(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || c == '?'
}

const fn is_ident_continue_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '\'' || c == '?'
}

fn scan_code_line(line: &str, state: &mut LexState) -> LineScan {
    let chars: Vec<char> = line.chars().collect();
    let mut scan = LineScan {
        has_code: state.in_verbatim_string,
        ..LineScan::default()
    };
    let mut idx = 0_usize;
    let mut still_leading = true;
    let mut last_sig_char: Option<char> = None;

    while let Some(&ch) = chars.get(idx) {
        if state.block_comment_depth > 0 {
            if ch == '/' && chars.get(idx + 1) == Some(&'*') {
                state.block_comment_depth += 1;
                idx += 2;
                continue;
            }
            if ch == '*' && chars.get(idx + 1) == Some(&'/') {
                state.block_comment_depth -= 1;
                idx += 2;
                continue;
            }
            idx += 1;
            continue;
        }

        if state.in_verbatim_string {
            if ch == '"' {
                if chars.get(idx + 1) == Some(&'"') {
                    idx += 2;
                } else {
                    state.in_verbatim_string = false;
                    idx += 1;
                }
                continue;
            }
            idx += 1;
            continue;
        }

        if ch == '/' && chars.get(idx + 1) == Some(&'/') {
            break;
        }
        if ch == '/' && chars.get(idx + 1) == Some(&'*') {
            still_leading = false;
            state.block_comment_depth += 1;
            idx += 2;
            continue;
        }
        if ch == '@' && chars.get(idx + 1) == Some(&'"') {
            still_leading = false;
            last_sig_char = Some('"');
            state.in_verbatim_string = true;
            idx += 2;
            continue;
        }
        if ch == '"' {
            still_leading = false;
            last_sig_char = Some('"');
            idx = skip_quoted_literal(&chars, idx + 1, '"');
            continue;
        }
        if ch == '\'' && looks_like_char_literal(&chars, idx) {
            still_leading = false;
            last_sig_char = Some('\'');
            idx = skip_quoted_literal(&chars, idx + 1, '\'');
            continue;
        }
        if is_ident_start_char(ch) {
            still_leading = false;
            let mut last_id = ch;
            idx += 1;
            while let Some(&next) = chars.get(idx)
                && is_ident_continue_char(next)
            {
                last_id = next;
                idx += 1;
            }
            last_sig_char = Some(last_id);
            continue;
        }

        if ch == '}' {
            if still_leading {
                scan.leading_closes += 1;
            }
            scan.closes += 1;
            last_sig_char = Some('}');
        } else if ch == '{' {
            still_leading = false;
            scan.opens += 1;
            last_sig_char = Some('{');
        } else if !ch.is_whitespace() {
            still_leading = false;
            last_sig_char = Some(ch);
        }
        idx += 1;
    }

    scan.has_code |= last_sig_char.is_some();
    scan.ends_with_open_brace = last_sig_char == Some('{');
    scan.ends_with_semicolon = last_sig_char == Some(';');
    scan
}

fn looks_like_char_literal(chars: &[char], quote_idx: usize) -> bool {
    if quote_idx > 0
        && chars
            .get(quote_idx - 1)
            .is_some_and(|c| is_ident_continue_char(*c))
    {
        return false;
    }
    let Some(&next) = chars.get(quote_idx + 1) else {
        return false;
    };
    if next == '\\' {
        return true;
    }
    chars.get(quote_idx + 2) == Some(&'\'')
}

fn skip_quoted_literal(chars: &[char], mut idx: usize, delim: char) -> usize {
    while let Some(&ch) = chars.get(idx) {
        if ch == '\\' {
            idx += 2;
            continue;
        }
        if ch == delim {
            return idx + 1;
        }
        idx += 1;
    }
    idx
}
