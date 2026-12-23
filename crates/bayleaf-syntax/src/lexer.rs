use bayleaf_core::{Diagnostic, FileId, Span};

use crate::model::token::{Token, TokenKind};

/// Lex a Dafny source string into tokens and diagnostics.
#[must_use]
pub fn lex(file: FileId, text: &str, unicode_char: bool) -> (Vec<Token>, Vec<Diagnostic>) {
    let mut lexer = Lexer::new(file, text, unicode_char);
    lexer.run();
    (lexer.tokens, lexer.diagnostics)
}

struct Lexer<'a> {
    file: FileId,
    text: &'a str,
    bytes: &'a [u8],
    pos: usize,
    unicode_char: bool,
    tokens: Vec<Token>,
    diagnostics: Vec<Diagnostic>,
}

impl<'a> Lexer<'a> {
    fn new(file: FileId, text: &'a str, unicode_char: bool) -> Self {
        let pos = if text.starts_with('\u{FEFF}') { 3 } else { 0 };
        Self {
            file,
            text,
            bytes: text.as_bytes(),
            pos,
            unicode_char,
            tokens: Vec::new(),
            diagnostics: Vec::new(),
        }
    }

    fn span(&self, start: usize, end: usize) -> Span {
        Span::new(
            self.file,
            u32::try_from(start).unwrap_or(u32::MAX),
            u32::try_from(end).unwrap_or(u32::MAX),
        )
    }

    fn peek(&self, offset: usize) -> Option<u8> {
        self.bytes.get(self.pos + offset).copied()
    }

    fn starts_with(&self, pat: &str) -> bool {
        self.text
            .get(self.pos..)
            .is_some_and(|rest| rest.starts_with(pat))
    }

    fn push(&mut self, kind: TokenKind, start: usize, end: usize) {
        self.tokens.push(Token {
            kind,
            span: self.span(start, end),
        });
    }

    #[allow(clippy::too_many_lines)]
    fn run(&mut self) {
        while let Some(b) = self.peek(0) {
            if b.is_ascii_whitespace() {
                self.pos += 1;
                continue;
            }

            // Line comment `//`
            if b == b'/' && self.peek(1) == Some(b'/') {
                self.pos += 2;
                while let Some(c) = self.peek(0) {
                    if c == b'\n' {
                        break;
                    }
                    self.pos += 1;
                }
                continue;
            }

            // Nested block comment `/* ... */`
            if b == b'/' && self.peek(1) == Some(b'*') {
                let start = self.pos;
                self.pos += 2;
                let mut depth = 1_usize;
                while depth > 0 && self.pos < self.bytes.len() {
                    if self.peek(0) == Some(b'/') && self.peek(1) == Some(b'*') {
                        depth += 1;
                        self.pos += 2;
                    } else if self.peek(0) == Some(b'*') && self.peek(1) == Some(b'/') {
                        depth -= 1;
                        self.pos += 2;
                    } else {
                        self.pos += 1;
                    }
                }
                if depth > 0 {
                    self.diagnostics.push(Diagnostic::error(
                        self.span(start, self.pos),
                        "unclosed block comment",
                    ));
                }
                continue;
            }

            // Verbatim string `@"..."`
            if b == b'@' && self.peek(1) == Some(b'"') {
                self.lex_verbatim_string();
                continue;
            }

            // Regular string `"..."`
            if b == b'"' {
                self.lex_string();
                continue;
            }

            // Char literal `'...'`
            if b == b'\'' {
                self.lex_char();
                continue;
            }

            // Numeric literal
            if b.is_ascii_digit() {
                self.lex_number();
                continue;
            }

            // Identifier or keyword (letters, `_`, `?` when standalone-? doesn't happen; Dafny idents start with letter or `_`)
            if is_ident_start(b) {
                self.lex_ident_or_keyword();
                continue;
            }

            // Multi-char operators (longest match first)
            let start = self.pos;
            if self.starts_with("<==>") {
                self.pos += 4;
                self.push(TokenKind::Equiv, start, self.pos);
            } else if self.starts_with("==>") {
                self.pos += 3;
                self.push(TokenKind::Implies, start, self.pos);
            } else if self.starts_with("<==") {
                self.pos += 3;
                self.push(TokenKind::Explies, start, self.pos);
            } else if self.starts_with("-->") {
                self.pos += 3;
                self.push(TokenKind::PartialArrow, start, self.pos);
            } else if self.starts_with("...") {
                self.pos += 3;
                self.push(TokenKind::Ellipsis, start, self.pos);
            } else if self.starts_with("!in") && !self.peek(3).is_some_and(is_ident_continue) {
                self.pos += 3;
                self.push(TokenKind::BangIn, start, self.pos);
            } else if self.starts_with("&&") {
                self.pos += 2;
                self.push(TokenKind::AndAnd, start, self.pos);
            } else if self.starts_with("||") {
                self.pos += 2;
                self.push(TokenKind::OrOr, start, self.pos);
            } else if self.starts_with("==") {
                self.pos += 2;
                self.push(TokenKind::EqEq, start, self.pos);
            } else if self.starts_with("!=") {
                self.pos += 2;
                self.push(TokenKind::Neq, start, self.pos);
            } else if self.starts_with("<=") {
                self.pos += 2;
                self.push(TokenKind::Le, start, self.pos);
            } else if self.starts_with(">=") {
                self.pos += 2;
                self.push(TokenKind::Ge, start, self.pos);
            } else if self.starts_with(":=") {
                self.pos += 2;
                self.push(TokenKind::ColonEq, start, self.pos);
            } else if self.starts_with(":|") {
                self.pos += 2;
                self.push(TokenKind::ColonBar, start, self.pos);
            } else if self.starts_with(":-") {
                self.pos += 2;
                self.push(TokenKind::ColonMinus, start, self.pos);
            } else if self.starts_with("::") {
                self.pos += 2;
                self.push(TokenKind::ColonColon, start, self.pos);
            } else if self.starts_with("..") {
                self.pos += 2;
                self.push(TokenKind::DotDot, start, self.pos);
            } else if self.starts_with("->") {
                self.pos += 2;
                self.push(TokenKind::Arrow, start, self.pos);
            } else if self.starts_with("~>") {
                self.pos += 2;
                self.push(TokenKind::TotalArrow, start, self.pos);
            } else if self.starts_with("=>") {
                self.pos += 2;
                self.push(TokenKind::FatArrow, start, self.pos);
            } else if self.starts_with("!!") {
                self.pos += 2;
                self.push(TokenKind::BangBang, start, self.pos);
            } else if self.starts_with("<<") {
                self.pos += 2;
                self.push(TokenKind::ShiftLeft, start, self.pos);
            } else if self.starts_with(">>") {
                self.pos += 2;
                self.push(TokenKind::ShiftRight, start, self.pos);
            } else if self.starts_with("{:") {
                self.pos += 2;
                self.push(TokenKind::LBraceColon, start, self.pos);
            } else {
                let kind = match b {
                    b'(' => Some(TokenKind::LParen),
                    b')' => Some(TokenKind::RParen),
                    b'{' => Some(TokenKind::LBrace),
                    b'}' => Some(TokenKind::RBrace),
                    b'[' => Some(TokenKind::LBracket),
                    b']' => Some(TokenKind::RBracket),
                    b',' => Some(TokenKind::Comma),
                    b':' => Some(TokenKind::Colon),
                    b';' => Some(TokenKind::Semi),
                    b'.' => Some(TokenKind::Dot),
                    b'=' => Some(TokenKind::Eq),
                    b'<' => Some(TokenKind::Lt),
                    b'>' => Some(TokenKind::Gt),
                    b'!' => Some(TokenKind::Bang),
                    b'+' => Some(TokenKind::Plus),
                    b'-' => Some(TokenKind::Minus),
                    b'*' => Some(TokenKind::Star),
                    b'/' => Some(TokenKind::Slash),
                    b'%' => Some(TokenKind::Percent),
                    b'&' => Some(TokenKind::Amp),
                    b'|' => Some(TokenKind::Pipe),
                    b'^' => Some(TokenKind::Caret),
                    b'~' => Some(TokenKind::Tilde),
                    b'@' => Some(TokenKind::At),
                    b'#' => Some(TokenKind::Hash),
                    b'`' => Some(TokenKind::Backtick),
                    _ => None,
                };
                if let Some(k) = kind {
                    self.pos += 1;
                    self.push(k, start, self.pos);
                } else {
                    let ch_len = self
                        .text
                        .get(self.pos..)
                        .and_then(|s| s.chars().next())
                        .map_or(1, char::len_utf8);
                    self.pos += ch_len;
                    self.diagnostics.push(Diagnostic::error(
                        self.span(start, self.pos),
                        "unexpected character in input",
                    ));
                }
            }
        }

        self.push(TokenKind::Eof, self.pos, self.pos);
    }

    fn lex_ident_or_keyword(&mut self) {
        let start = self.pos;
        self.pos += 1;
        while let Some(b) = self.peek(0) {
            if is_ident_continue(b) {
                self.pos += 1;
            } else {
                break;
            }
        }
        let slice = self.text.get(start..self.pos).unwrap_or("");
        let kind = TokenKind::keyword_from_str(slice)
            .unwrap_or_else(|| TokenKind::Ident(slice.to_owned()));
        self.push(kind, start, self.pos);
    }

    fn lex_number(&mut self) {
        let start = self.pos;
        if self.peek(0) == Some(b'0') && matches!(self.peek(1), Some(b'x' | b'X')) {
            self.pos += 2;
            let mut has_hex = false;
            while let Some(b) = self.peek(0) {
                if b.is_ascii_hexdigit() {
                    has_hex = true;
                    self.pos += 1;
                } else if b == b'_' {
                    self.pos += 1;
                } else {
                    break;
                }
            }
            if !has_hex {
                self.diagnostics.push(Diagnostic::error(
                    self.span(start, self.pos),
                    "hexadecimal literal requires at least one digit",
                ));
            }
            let slice = self.text.get(start..self.pos).unwrap_or("");
            self.push(TokenKind::IntLit(slice.to_owned()), start, self.pos);
            return;
        }

        while let Some(b) = self.peek(0) {
            if b.is_ascii_digit() || b == b'_' {
                self.pos += 1;
            } else {
                break;
            }
        }

        let mut is_real = false;
        // Careful not to consume `..` range/slice operator or `0.Ident` member access!
        if self.peek(0) == Some(b'.') {
            if self.peek(1).is_some_and(|c| c.is_ascii_digit()) {
                is_real = true;
                self.pos += 1;
                while let Some(b) = self.peek(0) {
                    if b.is_ascii_digit() || b == b'_' {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
            } else if self
                .peek(1)
                .is_none_or(|c| c != b'.' && !is_ident_start(c) && c != b':')
            {
                // Trailing-dot real shorthand (e.g. `1.;`, `1_000.`).
                is_real = true;
                self.pos += 1;
            }
        }

        if matches!(self.peek(0), Some(b'e' | b'E')) {
            let exp_offset = if matches!(self.peek(1), Some(b'+' | b'-')) {
                2
            } else {
                1
            };
            if self.peek(exp_offset).is_some_and(|c| c.is_ascii_digit()) {
                is_real = true;
                self.pos += exp_offset;
                while let Some(b) = self.peek(0) {
                    if b.is_ascii_digit() || b == b'_' {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
            }
        }

        let slice = self.text.get(start..self.pos).unwrap_or("");
        if is_real {
            self.push(TokenKind::RealLit(slice.to_owned()), start, self.pos);
        } else {
            self.push(TokenKind::IntLit(slice.to_owned()), start, self.pos);
        }
    }

    fn lex_verbatim_string(&mut self) {
        let start = self.pos;
        self.pos += 2; // @"
        let mut out = String::new();
        let mut closed = false;
        while self.pos < self.bytes.len() {
            if self.peek(0) == Some(b'"') {
                if self.peek(1) == Some(b'"') {
                    out.push('"');
                    self.pos += 2;
                } else {
                    self.pos += 1;
                    closed = true;
                    break;
                }
            } else if let Some(ch) = self.text.get(self.pos..).and_then(|s| s.chars().next()) {
                out.push(ch);
                self.pos += ch.len_utf8();
            } else {
                break;
            }
        }
        if !closed {
            self.diagnostics.push(Diagnostic::error(
                self.span(start, self.pos),
                "unterminated verbatim string literal",
            ));
        }
        self.push(TokenKind::VerbatimStringLit(out), start, self.pos);
    }

    fn lex_string(&mut self) {
        let start = self.pos;
        self.pos += 1; // "
        let mut out = String::new();
        let mut utf16_units: Option<Vec<u16>> = None;
        let mut closed = false;
        while self.pos < self.bytes.len() {
            match self.peek(0) {
                Some(b'"') => {
                    self.pos += 1;
                    closed = true;
                    break;
                }
                Some(b'\n' | b'\r') => break,
                Some(b'\\') => {
                    self.lex_escape(&mut out, &mut utf16_units);
                }
                _ => {
                    if let Some(ch) = self.text.get(self.pos..).and_then(|s| s.chars().next()) {
                        if let Some(units) = &mut utf16_units {
                            let mut buf = [0_u16; 2];
                            units.extend(ch.encode_utf16(&mut buf).iter().copied());
                        }
                        out.push(ch);
                        self.pos += ch.len_utf8();
                    } else {
                        break;
                    }
                }
            }
        }
        if !closed {
            self.diagnostics.push(Diagnostic::error(
                self.span(start, self.pos),
                "unterminated string literal",
            ));
        }
        self.push(TokenKind::StringLit(out, utf16_units), start, self.pos);
    }

    fn lex_char(&mut self) {
        let start = self.pos;
        self.pos += 1; // '
        if self.peek(0).is_some_and(is_ident_start) && self.peek(1) != Some(b'\'') {
            // Tick-prefixed type parameter identifier (e.g. `'a`), if no closing `'` immediately follows.
            let mut look = self.pos + 1;
            while let Some(b) = self.bytes.get(look).copied() {
                if is_ident_continue(b) {
                    look += 1;
                } else {
                    break;
                }
            }
            if self.bytes.get(look).copied() != Some(b'\'') {
                self.pos = look;
                let slice = self.text.get(start..self.pos).unwrap_or("");
                self.push(TokenKind::Ident(slice.to_owned()), start, self.pos);
                return;
            }
        }
        let mut out = String::new();
        let mut utf16_units: Option<Vec<u16>> = None;
        let mut closed = false;
        if self.peek(0) == Some(b'\\') {
            self.lex_escape(&mut out, &mut utf16_units);
            if self.peek(0) == Some(b'\'') {
                self.pos += 1;
                closed = true;
            }
        } else if let Some(ch) = self.text.get(self.pos..).and_then(|s| s.chars().next())
            && ch != '\''
            && ch != '\n'
            && ch != '\r'
        {
            out.push(ch);
            self.pos += ch.len_utf8();
            if self.peek(0) == Some(b'\'') {
                self.pos += 1;
                closed = true;
            }
        }
        if !closed {
            // Advance to closing quote on same line if any, to limit error cascade.
            while let Some(b) = self.peek(0) {
                if b == b'\'' {
                    self.pos += 1;
                    break;
                }
                if b == b'\n' || b == b'\r' {
                    break;
                }
                self.pos += 1;
            }
            self.diagnostics.push(Diagnostic::error(
                self.span(start, self.pos),
                "malformed character literal",
            ));
        }
        let raw_unit = utf16_units.and_then(|u| u.first().copied());
        self.push(TokenKind::CharLit(out, raw_unit), start, self.pos);
    }

    #[allow(clippy::too_many_lines)]
    fn lex_escape(&mut self, out: &mut String, utf16_units: &mut Option<Vec<u16>>) {
        let esc_start = self.pos;
        self.pos += 1; // '\'
        let Some(esc) = self.peek(0) else {
            self.diagnostics.push(Diagnostic::error(
                self.span(esc_start, self.pos),
                "unterminated escape sequence",
            ));
            return;
        };
        let push_ch = |ch: char, out: &mut String, utf16_units: &mut Option<Vec<u16>>| {
            if let Some(units) = utf16_units {
                let mut buf = [0_u16; 2];
                units.extend(ch.encode_utf16(&mut buf).iter().copied());
            }
            out.push(ch);
        };
        match esc {
            b'n' => {
                push_ch('\n', out, utf16_units);
                self.pos += 1;
            }
            b'r' => {
                push_ch('\r', out, utf16_units);
                self.pos += 1;
            }
            b't' => {
                push_ch('\t', out, utf16_units);
                self.pos += 1;
            }
            b'0' => {
                push_ch('\0', out, utf16_units);
                self.pos += 1;
            }
            b'\\' => {
                push_ch('\\', out, utf16_units);
                self.pos += 1;
            }
            b'\'' => {
                push_ch('\'', out, utf16_units);
                self.pos += 1;
            }
            b'"' => {
                push_ch('"', out, utf16_units);
                self.pos += 1;
            }
            b'U' => {
                self.pos += 1;
                if !self.unicode_char {
                    self.diagnostics.push(Diagnostic::error(
                        self.span(esc_start, self.pos),
                        "\\U{...} escape sequences are only allowed with --unicode-char:true",
                    ));
                }
                if self.peek(0) == Some(b'{') {
                    self.pos += 1;
                    let hex_start = self.pos;
                    while self
                        .peek(0)
                        .is_some_and(|c| c.is_ascii_hexdigit() || c == b'_')
                    {
                        self.pos += 1;
                    }
                    let hex_raw = self
                        .text
                        .get(hex_start..self.pos)
                        .unwrap_or("")
                        .replace('_', "");
                    if self.peek(0) == Some(b'}') {
                        self.pos += 1;
                    } else {
                        self.diagnostics.push(Diagnostic::error(
                            self.span(esc_start, self.pos),
                            "expected '}' in \\U{...} escape",
                        ));
                    }
                    if let Ok(cp) = u32::from_str_radix(&hex_raw, 16)
                        && let Some(ch) = char::from_u32(cp)
                    {
                        push_ch(ch, out, utf16_units);
                    } else {
                        self.diagnostics.push(Diagnostic::error(
                            self.span(esc_start, self.pos),
                            "invalid Unicode scalar value in \\U{...} escape",
                        ));
                    }
                } else {
                    self.diagnostics.push(Diagnostic::error(
                        self.span(esc_start, self.pos),
                        "expected '{' after \\U",
                    ));
                }
            }
            b'u' => {
                self.pos += 1;
                if self.unicode_char {
                    self.diagnostics.push(Diagnostic::error(
                        self.span(esc_start, self.pos),
                        "\\uXXXX escape sequences are only allowed with --unicode-char:false",
                    ));
                }
                let hex_start = self.pos;
                for _ in 0..4 {
                    if self.peek(0).is_some_and(|c| c.is_ascii_hexdigit()) {
                        self.pos += 1;
                    }
                }
                let hex = self.text.get(hex_start..self.pos).unwrap_or("");
                if hex.len() == 4 {
                    if let Ok(code_unit) = u16::from_str_radix(hex, 16) {
                        if let Some(ch) = char::from_u32(u32::from(code_unit)) {
                            push_ch(ch, out, utf16_units);
                        } else {
                            let units =
                                utf16_units.get_or_insert_with(|| out.encode_utf16().collect());
                            units.push(code_unit);
                            out.push('\u{FFFD}');
                        }
                    }
                } else {
                    self.diagnostics.push(Diagnostic::error(
                        self.span(esc_start, self.pos),
                        "\\u escape requires exactly 4 hexadecimal digits",
                    ));
                }
            }
            _ => {
                let ch = self
                    .text
                    .get(self.pos..)
                    .and_then(|s| s.chars().next())
                    .unwrap_or('\u{FFFD}');
                self.pos += ch.len_utf8();
                self.diagnostics.push(Diagnostic::error(
                    self.span(esc_start, self.pos),
                    format!("unrecognized escape sequence '\\{ch}'"),
                ));
            }
        }
    }
}

const fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_' || b == b'?'
}

const fn is_ident_continue(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'\'' || b == b'?'
}

#[cfg(test)]
mod tests {
    use bayleaf_core::SourceMap;

    use super::*;

    #[test]
    fn nested_block_comments_and_unicode_modes() {
        let mut sm = SourceMap::new();
        let src = "/* outer /* inner */ still comment */ const c := '\\U{1F600}';";
        let id = sm.add_file("t.dfy", false, src.to_owned());
        let (toks, diags) = lex(id, src, true);
        assert!(diags.is_empty(), "diags: {diags:?}");
        assert!(matches!(
            toks.first().map(|t| &t.kind),
            Some(TokenKind::KwConst)
        ));

        let id2 = sm.add_file("u16.dfy", false, "const c := '\\u0041';".to_owned());
        let (_t2, d2) = lex(id2, "const c := '\\u0041';", true);
        assert_eq!(d2.len(), 1);
        let (_t3, d3) = lex(id2, "const c := '\\u0041';", false);
        assert_eq!(d3, [] as [bayleaf_core::Diagnostic; 0]);
    }
}
