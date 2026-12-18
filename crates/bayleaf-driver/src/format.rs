use std::fs;
use std::io::{self, Read as _};
use std::path::Path;

use bayleaf_core::{DafnyOptions, ExitValue, SourceMap};
use bayleaf_syntax::{lex, parse};

use crate::pipeline::validate_options;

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
}

/// Run the `bayleaf format` command.
pub fn run_format(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> ExitValue {
    if let Err(exit) = validate_options(opts, stdout) {
        return exit;
    }

    if opts.inputs.is_empty() && !opts.stdin && stdin_override.is_none() {
        let _ = writeln!(stdout, "CLI: Error: No input files were specified.");
        return ExitValue::PreprocessingError;
    }

    if let Some(src) = read_stdin_if_requested(opts, stdin_override, stdout) {
        return match src {
            Ok(text) => format_stdin_text(&text, opts, stdout),
            Err(exit) => exit,
        };
    }

    let mut needs_formatting = false;
    for path in &opts.inputs {
        let Ok(raw) = fs::read_to_string(path) else {
            let _ = writeln!(stdout, "Error reading file '{}'", path.display());
            return ExitValue::PreprocessingError;
        };

        if !validate_parses(path, false, &raw, opts, stdout) {
            return ExitValue::DafnyError;
        }

        let formatted = format_dafny_source(&raw);
        if opts.format_print {
            let _ = stdout.write_all(formatted.as_bytes());
        } else if opts.format_check {
            if formatted != raw {
                needs_formatting = true;
                let _ = writeln!(stdout, "{} needs formatting", path.display());
            }
        } else if formatted != raw
            && let Err(err) = fs::write(path, &formatted)
        {
            let _ = writeln!(
                stdout,
                "Error writing formatted file '{}': {err}",
                path.display()
            );
            return ExitValue::PreprocessingError;
        }
    }

    if opts.format_check && needs_formatting {
        ExitValue::FormatError
    } else {
        ExitValue::Success
    }
}

fn read_stdin_if_requested(
    opts: &DafnyOptions,
    stdin_override: Option<String>,
    stdout: &mut impl io::Write,
) -> Option<Result<String, ExitValue>> {
    if let Some(s) = stdin_override {
        return Some(Ok(s));
    }
    if opts.stdin {
        let mut buf = String::new();
        if let Err(err) = io::stdin().read_to_string(&mut buf) {
            let _ = writeln!(stdout, "Error reading stdin: {err}");
            return Some(Err(ExitValue::PreprocessingError));
        }
        return Some(Ok(buf));
    }
    None
}

fn format_stdin_text(src: &str, opts: &DafnyOptions, stdout: &mut impl io::Write) -> ExitValue {
    if !validate_parses(Path::new("<stdin>"), true, src, opts, stdout) {
        return ExitValue::DafnyError;
    }
    let formatted = format_dafny_source(src);
    if opts.format_check {
        if formatted == src {
            ExitValue::Success
        } else {
            let _ = writeln!(stdout, "<stdin> needs formatting");
            ExitValue::FormatError
        }
    } else {
        let _ = stdout.write_all(formatted.as_bytes());
        ExitValue::Success
    }
}

fn validate_parses(
    path: &Path,
    is_stdin: bool,
    src: &str,
    opts: &DafnyOptions,
    stdout: &mut impl io::Write,
) -> bool {
    let mut sources = SourceMap::new();
    let file_id = sources.add_file(path, is_stdin, src.to_owned());
    let (tokens, mut diags) = lex(file_id, src, opts.unicode_char);
    let (_, parse_diags) = parse(&tokens, opts);
    diags.extend(parse_diags);
    if diags.is_empty() {
        return true;
    }
    for diag in &diags {
        let rendered = diag.render(&sources, opts.use_basename_for_filename, opts.show_snippets);
        let _ = stdout.write_all(rendered.as_bytes());
    }
    false
}

/// Format Dafny source deterministically while preserving comments, string literals, and blank lines.
#[must_use]
pub fn format_dafny_source(src: &str) -> String {
    let normalized = src.replace("\r\n", "\n").replace('\r', "\n");
    let mut state = LexState::default();
    let mut brace_depth = 0_usize;
    let mut out_lines: Vec<String> = Vec::new();
    let mut consecutive_blanks = 0_usize;
    let mut seen_non_blank = false;

    for raw_line in normalized.split('\n') {
        if state.in_verbatim_string {
            let scan = scan_code_line(raw_line, &mut state);
            out_lines.push(raw_line.to_owned());
            brace_depth = (brace_depth + scan.opens).saturating_sub(scan.closes);
            consecutive_blanks = 0;
            seen_non_blank = true;
            continue;
        }
        if state.block_comment_depth > 0 {
            let scan = scan_code_line(raw_line, &mut state);
            out_lines.push(raw_line.trim_end_matches([' ', '\t']).to_owned());
            brace_depth = (brace_depth + scan.opens).saturating_sub(scan.closes);
            consecutive_blanks = 0;
            seen_non_blank = true;
            continue;
        }

        let lead_trimmed = raw_line.trim_start();
        if lead_trimmed.trim_end().is_empty() {
            if seen_non_blank && consecutive_blanks == 0 {
                out_lines.push(String::new());
            }
            consecutive_blanks += 1;
            continue;
        }

        seen_non_blank = true;
        consecutive_blanks = 0;
        let scan = scan_code_line(lead_trimmed, &mut state);
        let content = if state.in_verbatim_string {
            lead_trimmed
        } else {
            lead_trimmed.trim_end()
        };
        let base_depth = brace_depth.saturating_sub(scan.leading_closes);
        let extra = usize::from(state.in_header_specs && is_spec_clause_line(content));

        let mut line = String::new();
        for _ in 0..(base_depth + extra) {
            line.push_str(INDENT_STR);
        }
        line.push_str(content);
        out_lines.push(line);

        brace_depth = (brace_depth + scan.opens).saturating_sub(scan.closes);
        update_header_spec_state(&mut state, content, scan);
    }

    while out_lines.last().is_some_and(String::is_empty) {
        out_lines.pop();
    }
    if out_lines.is_empty() {
        return String::new();
    }
    let mut joined = out_lines.join("\n");
    joined.push('\n');
    joined
}

fn update_header_spec_state(state: &mut LexState, trimmed: &str, scan: LineScan) {
    if scan.ends_with_open_brace || scan.ends_with_semicolon || scan.leading_closes > 0 {
        state.in_header_specs = false;
        return;
    }
    if is_callable_or_loop_header(trimmed) {
        state.in_header_specs = true;
    } else if !is_spec_clause_line(trimmed) && trimmed.starts_with('{') {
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
    loop {
        let mut advanced = false;
        for kw in ["static", "ghost", "opaque"] {
            if starts_with_keyword(s, kw)
                && let Some(rest) = s.get(kw.len()..)
            {
                s = rest.trim_start();
                advanced = true;
                break;
            }
        }
        if !advanced {
            return s;
        }
    }
}

fn starts_with_keyword(text: &str, kw: &str) -> bool {
    let Some(rest) = text.strip_prefix(kw) else {
        return false;
    };
    rest.is_empty()
        || rest
            .chars()
            .next()
            .is_some_and(|c| !is_ident_continue_char(c))
}

const fn is_ident_start_char(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || c == '?'
}

const fn is_ident_continue_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '\'' || c == '?'
}

fn scan_code_line(line: &str, state: &mut LexState) -> LineScan {
    let chars: Vec<char> = line.chars().collect();
    let mut scan = LineScan::default();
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
