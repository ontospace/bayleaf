use bayleaf_core::{Diagnostic, FileId, Span};

use crate::model::token::{Token, TokenKind};

/// Lex a Dafny source string into tokens and diagnostics.
#[must_use]
pub fn lex(file: FileId, text: &str, unicode_char: bool) -> (Vec<Token>, Vec<Diagnostic>) {
    let mut lexer = Lexer::new(file, text, unicode_char);
    lexer.run();
    (lexer.tokens, lexer.diagnostics)
}

/// Return a JSON array of comment, string, and character ranges in source
/// order.
///
/// The half-open offsets count UTF-16 code units, like JS slice.
/// This also works on fragments. It makes no claim about syntax validity.
///
/// # Panics
/// If the lexer violates its internal range or character boundary invariants.
#[must_use]
pub fn source_ranges(source: &str) -> String {
    let mut lexer = Lexer::new(FileId(0), source, true);
    lexer.ranges = Some(Ranges::default());
    lexer.run();
    let ranges = lexer.ranges.expect("range collection enabled");
    format!("[{}]", ranges.json)
}

/// Only requested by tooling. Translate each byte interval once, including
/// the gap before it, so strings at the end of a large file cost O(n) total.
#[derive(Default)]
struct Ranges {
    byte: usize,
    utf16: usize,
    json: String,
}

struct Lexer<'a> {
    file: FileId,
    text: &'a str,
    bytes: &'a [u8],
    pos: usize,
    last_token_end: usize,
    unicode_char: bool,
    tokens: Vec<Token>,
    diagnostics: Vec<Diagnostic>,
    ranges: Option<Ranges>,
}

impl<'a> Lexer<'a> {
    fn new(file: FileId, text: &'a str, unicode_char: bool) -> Self {
        let pos = if text.starts_with('\u{FEFF}') { 3 } else { 0 };
        Self {
            file,
            text,
            bytes: text.as_bytes(),
            pos,
            last_token_end: pos,
            unicode_char,
            tokens: Vec::with_capacity(text.len() / 5 + 1),
            diagnostics: Vec::new(),
            ranges: None,
        }
    }

    fn record_range(&mut self, kind: &'static str, byte_start: usize) {
        use std::fmt::Write as _;

        if let Some(ranges) = &mut self.ranges {
            let start = ranges.utf16
                + self
                    .text
                    .get(ranges.byte..byte_start)
                    .expect("gap on character boundaries")
                    .encode_utf16()
                    .count();
            let end = start
                + self
                    .text
                    .get(byte_start..self.pos)
                    .expect("token on character boundaries")
                    .encode_utf16()
                    .count();
            if !ranges.json.is_empty() {
                ranges.json.push(',');
            }
            write!(
                ranges.json,
                r#"{{"kind":"{kind}","start":{start},"end":{end}}}"#
            )
            .expect("write range to String");
            ranges.byte = self.pos;
            ranges.utf16 = end;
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
        let gap = self.text.get(self.last_token_end..start).unwrap_or("");
        let after_newline = gap.contains(['\n', '\r']);
        self.last_token_end = end;
        self.tokens.push(Token {
            kind,
            span: self.span(start, end),
            after_newline,
        });
    }

    fn current_char(&self) -> Option<char> {
        self.text.get(self.pos..).and_then(|s| s.chars().next())
    }

    fn eat_while(&mut self, pred: impl Fn(u8) -> bool) {
        while self.peek(0).is_some_and(&pred) {
            self.pos += 1;
        }
    }

    fn run(&mut self) {
        while let Some(b) = self.peek(0) {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.pos += 1;
                continue;
            }

            let start = self.pos;

            // Line comment `//`; a lone CR is a line end too.
            if b == b'/' && self.peek(1) == Some(b'/') {
                self.pos += 2;
                self.eat_while(|c| !matches!(c, b'\n' | b'\r'));
                self.record_range("line-comment", start);
                continue;
            }

            // Nested block comment `/* ... */`; like Dafny, one without an end is not an error.
            if b == b'/' && self.peek(1) == Some(b'*') {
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
                self.record_range("block-comment", start);
                continue;
            }

            // Verbatim string `@"..."`
            if b == b'@' && self.peek(1) == Some(b'"') {
                self.lex_verbatim_string();
                self.record_range("verbatim-string", start);
                continue;
            }

            // Regular string `"..."`
            if b == b'"' {
                self.lex_string();
                self.record_range("string", start);
                continue;
            }

            if b == b'\'' {
                self.lex_char_or_tick_ident();
                continue;
            }

            // Numeric literal
            if b.is_ascii_digit() {
                self.lex_number();
                continue;
            }

            // Identifier or keyword (starts with an ASCII letter, `_`, or `?`)
            if is_ident_start(b) {
                self.lex_ident_or_keyword();
                continue;
            }

            if let Some((len, kind)) = self.match_operator(b) {
                self.pos += len;
                self.push(kind, start, self.pos);
            } else {
                self.pos += self.current_char().map_or(1, char::len_utf8);
                self.push(TokenKind::Invalid, start, self.pos);
            }
        }

        self.push(TokenKind::Eof, self.pos, self.pos);
    }

    fn match_operator(&self, b: u8) -> Option<(usize, TokenKind)> {
        match b {
            b'(' => Some((1, TokenKind::LParen)),
            b')' => Some((1, TokenKind::RParen)),
            b'{' => {
                if self.peek(1) == Some(b':') {
                    Some((2, TokenKind::LBraceColon))
                } else {
                    Some((1, TokenKind::LBrace))
                }
            }
            b'}' => Some((1, TokenKind::RBrace)),
            b'[' => Some((1, TokenKind::LBracket)),
            b']' => Some((1, TokenKind::RBracket)),
            b',' => Some((1, TokenKind::Comma)),
            b';' => Some((1, TokenKind::Semi)),
            b'+' => Some((1, TokenKind::Plus)),
            b'*' => Some((1, TokenKind::Star)),
            b'/' => Some((1, TokenKind::Slash)),
            b'%' => Some((1, TokenKind::Percent)),
            b'^' => Some((1, TokenKind::Caret)),
            b'@' => Some((1, TokenKind::At)),
            b'#' => Some((1, TokenKind::Hash)),
            b'`' => Some((1, TokenKind::Backtick)),
            b'.' => match self.peek(1) {
                Some(b'.') if self.peek(2) == Some(b'.') => Some((3, TokenKind::Ellipsis)),
                Some(b'.') => Some((2, TokenKind::DotDot)),
                _ => Some((1, TokenKind::Dot)),
            },
            b':' => match self.peek(1) {
                Some(b'=') => Some((2, TokenKind::ColonEq)),
                Some(b'|') => Some((2, TokenKind::ColonBar)),
                Some(b'-') => Some((2, TokenKind::ColonMinus)),
                Some(b':') => Some((2, TokenKind::ColonColon)),
                _ => Some((1, TokenKind::Colon)),
            },
            b'=' => match self.peek(1) {
                Some(b'=') if self.peek(2) == Some(b'>') => Some((3, TokenKind::Implies)),
                Some(b'=') => Some((2, TokenKind::EqEq)),
                Some(b'>') => Some((2, TokenKind::FatArrow)),
                _ => Some((1, TokenKind::Eq)),
            },
            b'<' => match self.peek(1) {
                Some(b'=') if self.peek(2) == Some(b'=') && self.peek(3) == Some(b'>') => {
                    Some((4, TokenKind::Equiv))
                }
                Some(b'=') if self.peek(2) == Some(b'=') => Some((3, TokenKind::Explies)),
                Some(b'=') => Some((2, TokenKind::Le)),
                Some(b'<') => Some((2, TokenKind::ShiftLeft)),
                _ => Some((1, TokenKind::Lt)),
            },
            b'>' => match self.peek(1) {
                Some(b'=') => Some((2, TokenKind::Ge)),
                Some(b'>') => Some((2, TokenKind::ShiftRight)),
                _ => Some((1, TokenKind::Gt)),
            },
            b'!' => match self.peek(1) {
                Some(b'i')
                    if self.peek(2) == Some(b'n')
                        && !self.peek(3).is_some_and(is_ident_continue) =>
                {
                    Some((3, TokenKind::BangIn))
                }
                Some(b'=') => Some((2, TokenKind::Neq)),
                Some(b'!') => Some((2, TokenKind::BangBang)),
                _ => Some((1, TokenKind::Bang)),
            },
            b'-' => match self.peek(1) {
                Some(b'-') if self.peek(2) == Some(b'>') => Some((3, TokenKind::PartialArrow)),
                Some(b'>') => Some((2, TokenKind::Arrow)),
                _ => Some((1, TokenKind::Minus)),
            },
            b'&' if self.peek(1) == Some(b'&') => Some((2, TokenKind::AndAnd)),
            b'&' => Some((1, TokenKind::Amp)),
            b'|' if self.peek(1) == Some(b'|') => Some((2, TokenKind::OrOr)),
            b'|' => Some((1, TokenKind::Pipe)),
            b'~' if self.peek(1) == Some(b'>') => Some((2, TokenKind::TotalArrow)),
            b'~' => Some((1, TokenKind::Tilde)),
            _ => None,
        }
    }

    fn lex_ident_or_keyword(&mut self) {
        let start = self.pos;
        self.pos += 1;
        self.eat_while(is_ident_continue);
        let slice = self.text.get(start..self.pos).unwrap_or("");
        let kind = TokenKind::keyword_from_str(slice)
            .unwrap_or_else(|| TokenKind::Ident(slice.to_owned()));
        self.push(kind, start, self.pos);
    }

    /// `digit { [ "_" ] digit }`: an underscore must stand between two digits.
    fn eat_digits(&mut self, is_digit: fn(u8) -> bool) {
        while self.peek(0).is_some_and(is_digit)
            || (self.peek(0) == Some(b'_') && self.peek(1).is_some_and(is_digit))
        {
            self.pos += 1;
        }
    }

    fn lex_number(&mut self) {
        let start = self.pos;
        if self.starts_with("0x") && self.peek(2).is_some_and(|b| b.is_ascii_hexdigit()) {
            self.pos += 2;
            self.eat_digits(|b| b.is_ascii_hexdigit());
            let slice = self.text.get(start..self.pos).unwrap_or("");
            self.push(TokenKind::IntLit(slice.to_owned()), start, self.pos);
            return;
        }

        let is_digit = |b: u8| b.is_ascii_digit();
        self.eat_digits(is_digit);
        let mut is_real = false;
        // A dot without a digit after it is a token of its own: `1.` is one literal only for
        // the parser, because the dot may also start `..` or a member access.
        if self.peek(0) == Some(b'.') && self.peek(1).is_some_and(is_digit) {
            is_real = true;
            self.pos += 1;
            self.eat_digits(is_digit);
        }
        if self.peek(0) == Some(b'e') {
            let exponent = if self.peek(1) == Some(b'-') { 2 } else { 1 };
            if self.peek(exponent).is_some_and(is_digit) {
                is_real = true;
                self.pos += exponent;
                self.eat_digits(is_digit);
            }
        }

        let slice = self.text.get(start..self.pos).unwrap_or("").to_owned();
        let kind = if is_real {
            TokenKind::RealLit(slice)
        } else {
            TokenKind::IntLit(slice)
        };
        self.push(kind, start, self.pos);
    }

    fn lex_verbatim_string(&mut self) {
        let start = self.pos;
        self.pos += 2; // @"
        let mut out = String::new();
        while let Some(ch) = self.current_char() {
            if ch == '"' {
                self.pos += 1;
                if self.peek(0) != Some(b'"') {
                    self.push(TokenKind::VerbatimStringLit(out), start, self.pos);
                    return;
                }
            }
            // Dafny's scanner reads a lone CR as LF.
            let is_lone_cr = ch == '\r' && self.peek(1) != Some(b'\n');
            out.push(if is_lone_cr { '\n' } else { ch });
            self.pos += ch.len_utf8();
        }
        self.push(TokenKind::Invalid, start, self.pos);
    }

    /// Like Dafny's scanner, end a malformed literal in front of the first wrong character. The
    /// parser reports it as a symbol that it does not expect.
    fn lex_string(&mut self) {
        let start = self.pos;
        self.pos += 1; // "
        let mut value = LiteralValue::default();
        loop {
            match self.current_char() {
                Some('"') => {
                    self.pos += 1;
                    break;
                }
                Some('\\') if self.lex_escape(&mut value) => {}
                None | Some('\n' | '\r' | '\\') => {
                    self.push(TokenKind::Invalid, start, self.pos);
                    return;
                }
                Some(ch) => {
                    value.push(ch);
                    self.pos += ch.len_utf8();
                }
            }
        }
        self.push_escape_errors(start, &value);
        self.push(
            TokenKind::StringLit(value.text, value.utf16_units),
            start,
            self.pos,
        );
    }

    /// A character literal or an identifier that starts with `'`, whichever is longer.
    fn lex_char_or_tick_ident(&mut self) {
        let start = self.pos;
        self.pos += 1; // '
        self.eat_while(is_ident_continue);
        // `'''` alone is neither a literal nor an identifier, so the last `'` is its own token.
        let ident_end = if self.text.get(start..self.pos) == Some("'''") {
            start + 2
        } else {
            self.pos
        };

        self.pos = start + 1;
        let mut value = LiteralValue::default();
        let has_char = match self.current_char() {
            Some('\\') => self.lex_escape(&mut value),
            None | Some('\'' | '\n' | '\r') => false,
            Some(ch) => {
                value.push(ch);
                self.pos += ch.len_utf8();
                true
            }
        };
        if has_char && self.peek(0) == Some(b'\'') && self.pos + 1 >= ident_end {
            self.pos += 1;
            self.push_escape_errors(start, &value);
            let raw_unit = value.utf16_units.and_then(|u| u.first().copied());
            self.record_range("char", start);
            self.push(TokenKind::CharLit(value.text, raw_unit), start, self.pos);
            return;
        }
        self.pos = ident_end;
        let name = self.text.get(start..ident_end).unwrap_or("").to_owned();
        self.push(TokenKind::Ident(name), start, ident_end);
    }

    /// Decode the escape sequence at the current position. If it is malformed, stop at the first
    /// wrong character and give `false`.
    fn lex_escape(&mut self, value: &mut LiteralValue) -> bool {
        self.pos += 1; // '\'
        let simple = match self.peek(0) {
            Some(b'n') => '\n',
            Some(b'r') => '\r',
            Some(b't') => '\t',
            Some(b'0') => '\0',
            Some(literal @ (b'\\' | b'\'' | b'"')) => char::from(literal),
            Some(b'u') => return self.lex_utf16_escape(value),
            Some(b'U') => return self.lex_code_point_escape(value),
            _ => return false,
        };
        self.pos += 1;
        value.push(simple);
        true
    }

    /// `\uXXXX`
    fn lex_utf16_escape(&mut self, value: &mut LiteralValue) -> bool {
        self.pos += 1; // u
        let mut unit = 0_u16;
        for _ in 0..4 {
            let Some(digit) = self.peek(0).and_then(|b| char::from(b).to_digit(16)) else {
                return false;
            };
            unit = (unit << 4) | u16::try_from(digit).unwrap_or(0);
            self.pos += 1;
        }
        if self.unicode_char {
            value
                .errors
                .push("\\u escape sequences are not permitted when Unicode chars are enabled");
        }
        if let Some(ch) = char::from_u32(u32::from(unit)) {
            value.push(ch);
        } else {
            let text = &value.text;
            let units = value
                .utf16_units
                .get_or_insert_with(|| text.encode_utf16().collect());
            units.push(unit);
            value.text.push('\u{FFFD}');
        }
        true
    }

    /// `\U{X..X}`, where an underscore can separate two digits.
    fn lex_code_point_escape(&mut self, value: &mut LiteralValue) -> bool {
        self.pos += 1; // U
        if self.peek(0) != Some(b'{') {
            return false;
        }
        self.pos += 1;
        let start = self.pos;
        if self.peek(0).is_some_and(|b| b.is_ascii_hexdigit()) {
            self.eat_digits(|b| b.is_ascii_hexdigit());
        }
        if self.pos == start || self.peek(0) != Some(b'}') {
            return false;
        }
        let digits = self
            .text
            .get(start..self.pos)
            .unwrap_or("")
            .replace('_', "");
        self.pos += 1;
        let mut code_point = u32::from_str_radix(&digits, 16).unwrap_or(u32::MAX);
        if !self.unicode_char {
            // One character, so that this is the only error of a character literal.
            code_point = u32::MAX;
            value
                .errors
                .push("\\U escape sequences are not permitted when Unicode chars are disabled");
        } else if digits.len() > 6 {
            value
                .errors
                .push("\\U{X..X} escape sequence must have at most six hex digits");
        } else if code_point >= 0x11_0000 {
            value
                .errors
                .push("\\U{X..X} escape sequence must be less than 0x110000");
        } else if char::from_u32(code_point).is_none() {
            value
                .errors
                .push("\\U{X..X} escape sequence must not be a surrogate");
        }
        value.push(char::from_u32(code_point).unwrap_or('\u{FFFD}'));
        true
    }

    fn push_escape_errors(&mut self, start: usize, value: &LiteralValue) {
        let span = self.span(start, self.pos);
        self.diagnostics
            .extend(value.errors.iter().map(|msg| Diagnostic::error(span, *msg)));
    }
}

/// The decoded text of a string or character literal.
#[derive(Default)]
struct LiteralValue {
    text: String,
    /// The UTF-16 code units, present once the text has a lone surrogate.
    utf16_units: Option<Vec<u16>>,
    /// Escape sequences that are well-formed but not permitted.
    errors: Vec<&'static str>,
}

impl LiteralValue {
    fn push(&mut self, ch: char) {
        if let Some(units) = &mut self.utf16_units {
            let mut buf = [0_u16; 2];
            units.extend_from_slice(ch.encode_utf16(&mut buf));
        }
        self.text.push(ch);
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
    fn source_ranges_use_utf16_and_distinguish_ticks_and_nested_comments() {
        let input = "\u{feff}x' /*😀/*x*/y*/\"//\" 'z' //🎨\r\n@\"a\"\"b\nc\" /* end";
        assert_eq!(
            source_ranges(input),
            concat!(
                r#"[{"kind":"block-comment","start":4,"end":16},"#,
                r#"{"kind":"string","start":16,"end":20},"#,
                r#"{"kind":"char","start":21,"end":24},"#,
                r#"{"kind":"line-comment","start":25,"end":29},"#,
                r#"{"kind":"verbatim-string","start":31,"end":40},"#,
                r#"{"kind":"block-comment","start":41,"end":47}]"#
            )
        );
        assert_eq!(source_ranges("'x'longer name'"), "[]");
    }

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

    #[test]
    fn all_operators_lex_to_expected_kind() {
        let mut sm = SourceMap::new();
        for (text, expected) in crate::model::token::OPERATORS {
            let id = sm.add_file("op.dfy", false, (*text).to_owned());
            let (toks, diags) = lex(id, text, true);
            assert!(diags.is_empty(), "operator {text:?} diags: {diags:?}");
            assert_eq!(
                toks.first().map(|t| &t.kind),
                Some(expected),
                "operator {text:?} lexed to wrong token"
            );
        }
    }
}
