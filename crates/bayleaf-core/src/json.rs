//! Minimal, zero-dependency, slice-safe JSON parser for WASM entry points.

/// Parsed JSON value supporting the subset needed for options and virtual files.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JsonVal {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Array(Vec<Self>),
    Object(Vec<(String, Self)>),
}

impl JsonVal {
    #[must_use]
    pub fn get(&self, key: &str) -> Option<&Self> {
        let Self::Object(entries) = self else {
            return None;
        };
        entries.iter().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    #[must_use]
    pub const fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            _ => None,
        }
    }

    #[must_use]
    pub const fn as_i64(&self) -> Option<i64> {
        match self {
            Self::Int(n) => Some(*n),
            _ => None,
        }
    }

    #[must_use]
    pub fn as_u64(&self) -> Option<u64> {
        self.as_i64().and_then(|n| u64::try_from(n).ok())
    }

    #[must_use]
    pub fn as_u32(&self) -> Option<u32> {
        self.as_i64().and_then(|n| u32::try_from(n).ok())
    }

    #[must_use]
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    #[must_use]
    pub fn as_array(&self) -> Option<&[Self]> {
        match self {
            Self::Array(items) => Some(items.as_slice()),
            _ => None,
        }
    }
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    const fn new(input: &'a str) -> Self {
        Self {
            bytes: input.as_bytes(),
            pos: 0,
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while let Some(b) = self.peek() {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn expect_byte(&mut self, expected: u8) -> Result<(), String> {
        if self.peek() == Some(expected) {
            self.pos += 1;
            Ok(())
        } else {
            Err(format!(
                "expected '{}' at byte offset {}",
                expected as char, self.pos
            ))
        }
    }

    fn consume_literal(&mut self, lit: &[u8]) -> Result<(), String> {
        let end = self.pos.saturating_add(lit.len());
        if self.bytes.get(self.pos..end) == Some(lit) {
            self.pos = end;
            Ok(())
        } else {
            Err(format!("invalid literal at byte offset {}", self.pos))
        }
    }

    fn parse_value(&mut self) -> Result<JsonVal, String> {
        self.skip_ws();
        match self.peek() {
            Some(b'n') => {
                self.consume_literal(b"null")?;
                Ok(JsonVal::Null)
            }
            Some(b't') => {
                self.consume_literal(b"true")?;
                Ok(JsonVal::Bool(true))
            }
            Some(b'f') => {
                self.consume_literal(b"false")?;
                Ok(JsonVal::Bool(false))
            }
            Some(b'"') => self.parse_string().map(JsonVal::Str),
            Some(b'[') => self.parse_array(),
            Some(b'{') => self.parse_object(),
            Some(b'-' | b'0'..=b'9') => self.parse_int().map(JsonVal::Int),
            Some(b) => Err(format!(
                "unexpected byte 0x{b:02x} at byte offset {}",
                self.pos
            )),
            None => Err("unexpected end of JSON input".to_owned()),
        }
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        let end = self.pos.saturating_add(4);
        let slice = self
            .bytes
            .get(self.pos..end)
            .ok_or_else(|| "truncated \\u escape".to_owned())?;
        let text =
            std::str::from_utf8(slice).map_err(|_| "invalid UTF-8 in \\u escape".to_owned())?;
        let code =
            u16::from_str_radix(text, 16).map_err(|_| format!("invalid hex escape '\\u{text}'"))?;
        self.pos = end;
        Ok(code)
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.expect_byte(b'"')?;
        let mut out = String::new();
        while let Some(b) = self.peek() {
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = self
                    .peek()
                    .ok_or_else(|| "unterminated escape sequence".to_owned())?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{08}'),
                    b'f' => out.push('\u{0C}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let first = self.parse_hex4()?;
                        if (0xD800..=0xDBFF).contains(&first) {
                            self.consume_literal(b"\\u")?;
                            let second = self.parse_hex4()?;
                            if !(0xDC00..=0xDFFF).contains(&second) {
                                return Err("invalid UTF-16 surrogate pair".to_owned());
                            }
                            let combined = 0x10000
                                + ((u32::from(first) - 0xD800) << 10)
                                + (u32::from(second) - 0xDC00);
                            let ch = char::from_u32(combined)
                                .ok_or_else(|| "invalid Unicode scalar value".to_owned())?;
                            out.push(ch);
                        } else {
                            let ch = char::from_u32(u32::from(first))
                                .ok_or_else(|| "unpaired UTF-16 surrogate".to_owned())?;
                            out.push(ch);
                        }
                    }
                    other => {
                        return Err(format!("invalid escape '\\{}'", other as char));
                    }
                }
            } else if b < 0x20 {
                return Err(format!(
                    "unescaped control character at byte offset {}",
                    self.pos
                ));
            } else if b < 0x80 {
                out.push(b as char);
                self.pos += 1;
            } else {
                let start = self.pos;
                self.pos += 1;
                while let Some(cont) = self.peek() {
                    if (cont & 0xC0) == 0x80 {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
                let utf8 = self
                    .bytes
                    .get(start..self.pos)
                    .ok_or_else(|| "invalid UTF-8 sequence".to_owned())?;
                let s = std::str::from_utf8(utf8)
                    .map_err(|_| "invalid UTF-8 in JSON string".to_owned())?;
                out.push_str(s);
            }
        }
        Err("unterminated JSON string".to_owned())
    }

    fn parse_int(&mut self) -> Result<i64, String> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        let digit_start = self.pos;
        while let Some(b) = self.peek() {
            if b.is_ascii_digit() {
                self.pos += 1;
            } else {
                break;
            }
        }
        if self.pos == digit_start {
            return Err(format!("invalid number at byte offset {start}"));
        }
        if matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
            return Err(format!(
                "floating-point numbers are unsupported at byte offset {start}"
            ));
        }
        let slice = self
            .bytes
            .get(start..self.pos)
            .ok_or_else(|| "invalid number slice".to_owned())?;
        let text = std::str::from_utf8(slice).map_err(|_| "invalid UTF-8 in number".to_owned())?;
        text.parse::<i64>()
            .map_err(|_| format!("integer out of range: {text}"))
    }

    fn parse_array(&mut self) -> Result<JsonVal, String> {
        self.expect_byte(b'[')?;
        self.skip_ws();
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonVal::Array(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(JsonVal::Array(items));
                }
                _ => {
                    return Err(format!(
                        "expected ',' or ']' in array at byte offset {}",
                        self.pos
                    ));
                }
            }
        }
    }

    fn parse_object(&mut self) -> Result<JsonVal, String> {
        self.expect_byte(b'{')?;
        self.skip_ws();
        let mut entries = Vec::new();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonVal::Object(entries));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            self.expect_byte(b':')?;
            let val = self.parse_value()?;
            entries.push((key, val));
            self.skip_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(JsonVal::Object(entries));
                }
                _ => {
                    return Err(format!(
                        "expected ',' or '}}' in object at byte offset {}",
                        self.pos
                    ));
                }
            }
        }
    }
}

/// Parse a JSON string into a [`JsonVal`].
///
/// # Errors
/// Returns a descriptive syntax error string if `input` is invalid JSON or uses floats.
pub fn parse_json(input: &str) -> Result<JsonVal, String> {
    let mut parser = Parser::new(input);
    let val = parser.parse_value()?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() {
        return Err(format!("trailing characters at byte offset {}", parser.pos));
    }
    Ok(val)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_nested_json_with_escapes_and_unicode() {
        let input = r#"{"ok":true,"n":-42,"empty":null,"files":[{"path":"a.dfy","content":"hi\n\"😀\"\u0041"}]}"#;
        let val = parse_json(input).expect("parse");
        assert_eq!(val.get("ok").and_then(JsonVal::as_bool), Some(true));
        assert_eq!(val.get("n").and_then(JsonVal::as_i64), Some(-42));
        assert_eq!(val.get("empty"), Some(&JsonVal::Null));
        let files = val.get("files").and_then(JsonVal::as_array).expect("files");
        assert_eq!(
            files[0].get("content").and_then(JsonVal::as_str),
            Some("hi\n\"😀\"A")
        );
    }

    #[test]
    fn parses_utf16_surrogate_pair_escape() {
        let val = parse_json(r#""\uD83D\uDE00""#).expect("surrogate pair");
        assert_eq!(val.as_str(), Some("😀"));
    }

    #[test]
    fn rejects_invalid_json_and_trailing_tokens() {
        assert!(parse_json("{\"a\":1} extra").is_err());
        assert!(parse_json("[1,2,]").is_err());
        assert!(parse_json("1.5").is_err());
    }
}
