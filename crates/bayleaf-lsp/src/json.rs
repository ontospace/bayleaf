use std::collections::BTreeMap;
use std::fmt::Write as _;

const MAX_JSON_DEPTH: usize = 256;

/// Minimal zero-dependency JSON AST for JSON-RPC 2.0 / LSP messaging.
#[derive(Debug, Clone, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Str(String),
    Array(Vec<Self>),
    Object(BTreeMap<String, Self>),
}

impl Json {
    #[must_use]
    pub fn object(entries: Vec<(&str, Self)>) -> Self {
        Self::Object(
            entries
                .into_iter()
                .map(|(k, v)| (k.to_owned(), v))
                .collect(),
        )
    }

    #[must_use]
    pub fn get(&self, key: &str) -> Option<&Self> {
        match self {
            Self::Object(map) => map.get(key),
            _ => None,
        }
    }

    #[must_use]
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s.as_str()),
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
    pub fn as_array(&self) -> Option<&[Self]> {
        match self {
            Self::Array(items) => Some(items.as_slice()),
            _ => None,
        }
    }

    #[must_use]
    pub fn to_json_string(&self) -> String {
        let mut out = String::new();
        self.write_to(&mut out);
        out
    }

    fn write_to(&self, out: &mut String) {
        match self {
            Self::Null => out.push_str("null"),
            Self::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Self::Int(n) => {
                let _ = write!(out, "{n}");
            }
            Self::Float(n) => {
                if n.is_finite() {
                    let _ = write!(out, "{n}");
                } else {
                    out.push_str("null");
                }
            }
            Self::Str(s) => write_escaped_str(out, s),
            Self::Array(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    item.write_to(out);
                }
                out.push(']');
            }
            Self::Object(map) => {
                out.push('{');
                for (i, (k, v)) in map.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    write_escaped_str(out, k);
                    out.push(':');
                    v.write_to(out);
                }
                out.push('}');
            }
        }
    }
}

fn write_escaped_str(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let code = c as u32;
                let _ = write!(out, "\\u{code:04x}");
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// Parse a UTF-8 JSON document into [`Json`].
///
/// # Errors
/// Returns a parse error description if the input is malformed JSON or exceeds the nesting limit.
pub fn parse_json(input: &str) -> Result<Json, String> {
    let chars: Vec<char> = input.chars().collect();
    let mut parser = JsonParser {
        chars: &chars,
        pos: 0,
        depth: 0,
    };
    let val = parser.parse_value()?;
    parser.skip_ws();
    if parser.pos < parser.chars.len() {
        return Err("trailing characters after JSON value".to_owned());
    }
    Ok(val)
}

struct JsonParser<'a> {
    chars: &'a [char],
    pos: usize,
    depth: usize,
}

const fn is_rfc8259_ws(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\n' | '\r')
}

impl JsonParser<'_> {
    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        while self.peek().is_some_and(is_rfc8259_ws) {
            self.pos += 1;
        }
    }

    fn expect_char(&mut self, expected: char) -> Result<(), String> {
        self.skip_ws();
        match self.peek() {
            Some(c) if c == expected => {
                self.pos += 1;
                Ok(())
            }
            other => Err(format!("expected '{expected}', found {other:?}")),
        }
    }

    fn parse_value(&mut self) -> Result<Json, String> {
        self.skip_ws();
        match self.peek() {
            Some('n') => self.parse_null(),
            Some('t' | 'f') => self.parse_bool(),
            Some('"') => self.parse_string().map(Json::Str),
            Some('[') => self.parse_nested('[', Self::parse_array_inner),
            Some('{') => self.parse_nested('{', Self::parse_object_inner),
            Some(c) if c == '-' || c.is_ascii_digit() => self.parse_number(),
            other => Err(format!("unexpected JSON token {other:?}")),
        }
    }

    fn parse_literal(&mut self, lit: &str) -> bool {
        let mut idx = self.pos;
        for expected in lit.chars() {
            if self.chars.get(idx) == Some(&expected) {
                idx += 1;
            } else {
                return false;
            }
        }
        self.pos = idx;
        true
    }

    fn parse_null(&mut self) -> Result<Json, String> {
        if self.parse_literal("null") {
            Ok(Json::Null)
        } else {
            Err("invalid null literal".to_owned())
        }
    }

    fn parse_bool(&mut self) -> Result<Json, String> {
        if self.parse_literal("true") {
            Ok(Json::Bool(true))
        } else if self.parse_literal("false") {
            Ok(Json::Bool(false))
        } else {
            Err("invalid boolean literal".to_owned())
        }
    }

    /// Append the run of ASCII digits at the cursor to `buf`, returning its length.
    fn take_digits(&mut self, buf: &mut String) -> usize {
        let start = buf.len();
        while let Some(d) = self.peek().filter(char::is_ascii_digit) {
            buf.push(d);
            self.pos += 1;
        }
        buf.len() - start
    }

    fn parse_number(&mut self) -> Result<Json, String> {
        let mut buf = String::new();
        if self.peek() == Some('-') {
            buf.push('-');
            self.pos += 1;
        }
        match self.peek() {
            Some('0') => {
                buf.push('0');
                self.pos += 1;
                if self.peek().is_some_and(|c| c.is_ascii_digit()) {
                    return Err("leading zero in JSON number".to_owned());
                }
            }
            Some(c) if c.is_ascii_digit() => {
                self.take_digits(&mut buf);
            }
            _ => return Err(format!("invalid number '{buf}'")),
        }

        let mut is_float = false;
        if self.peek() == Some('.') {
            is_float = true;
            buf.push('.');
            self.pos += 1;
            if self.take_digits(&mut buf) == 0 {
                return Err(format!("missing fraction digits in number '{buf}'"));
            }
        }

        if matches!(self.peek(), Some('e' | 'E')) {
            is_float = true;
            buf.push('e');
            self.pos += 1;
            if let Some(sign @ ('+' | '-')) = self.peek() {
                buf.push(sign);
                self.pos += 1;
            }
            if self.take_digits(&mut buf) == 0 {
                return Err(format!("missing exponent digits in number '{buf}'"));
            }
        }

        if !is_float && let Ok(n) = buf.parse::<i64>() {
            return Ok(Json::Int(n));
        }
        // Integers outside the i64 range fall back to a float.
        let kind = if is_float { "number" } else { "integer" };
        let f = buf
            .parse::<f64>()
            .map_err(|_| format!("invalid {kind} '{buf}'"))?;
        if !f.is_finite() {
            return Err(format!("non-finite {kind} '{buf}'"));
        }
        Ok(Json::Float(f))
    }

    fn parse_hex4(&mut self) -> Result<u16, String> {
        let mut hex = String::with_capacity(4);
        for _ in 0..4 {
            let h = self.peek().ok_or_else(|| "short \\u escape".to_owned())?;
            if !h.is_ascii_hexdigit() {
                return Err(format!("invalid hex digit '{h}' in \\u escape"));
            }
            self.pos += 1;
            hex.push(h);
        }
        u16::from_str_radix(&hex, 16).map_err(|_| format!("invalid unicode escape \\u{hex}"))
    }

    /// Decode the code point following `\u`; unpaired surrogates become U+FFFD.
    fn parse_unicode_escape(&mut self) -> Result<char, String> {
        let code = u32::from(self.parse_hex4()?);
        if (0xD800..=0xDBFF).contains(&code)
            && self.chars.get(self.pos) == Some(&'\\')
            && self.chars.get(self.pos + 1) == Some(&'u')
        {
            let saved = self.pos;
            self.pos += 2;
            let low = u32::from(self.parse_hex4()?);
            if (0xDC00..=0xDFFF).contains(&low) {
                let scalar = 0x1_0000 + ((code - 0xD800) << 10) + (low - 0xDC00);
                return Ok(char::from_u32(scalar).unwrap_or(char::REPLACEMENT_CHARACTER));
            }
            self.pos = saved;
        }
        Ok(char::from_u32(code).unwrap_or(char::REPLACEMENT_CHARACTER))
    }

    fn parse_string(&mut self) -> Result<String, String> {
        self.expect_char('"')?;
        let mut out = String::new();
        while let Some(c) = self.peek() {
            self.pos += 1;
            if c == '"' {
                return Ok(out);
            }
            if (c as u32) < 0x20 {
                return Err("unescaped control character in JSON string".to_owned());
            }
            if c == '\\' {
                let esc = self
                    .peek()
                    .ok_or_else(|| "unterminated escape".to_owned())?;
                self.pos += 1;
                match esc {
                    '"' | '\\' | '/' => out.push(esc),
                    'b' => out.push('\u{0008}'),
                    'f' => out.push('\u{000C}'),
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    'u' => out.push(self.parse_unicode_escape()?),
                    other => return Err(format!("invalid JSON escape '\\{other}'")),
                }
            } else {
                out.push(c);
            }
        }
        Err("unterminated JSON string".to_owned())
    }

    /// Consume `open` and run `inner` one nesting level deeper.
    fn parse_nested(
        &mut self,
        open: char,
        inner: fn(&mut Self) -> Result<Json, String>,
    ) -> Result<Json, String> {
        if self.depth >= MAX_JSON_DEPTH {
            return Err(format!(
                "JSON nesting exceeds maximum depth of {MAX_JSON_DEPTH}"
            ));
        }
        self.expect_char(open)?;
        self.depth += 1;
        let res = inner(self);
        self.depth -= 1;
        res
    }

    fn parse_array_inner(&mut self) -> Result<Json, String> {
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(']') {
            self.pos += 1;
            return Ok(Json::Array(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.peek() {
                Some(',') => self.pos += 1,
                Some(']') => {
                    self.pos += 1;
                    return Ok(Json::Array(items));
                }
                other => return Err(format!("expected ',' or ']' in array, found {other:?}")),
            }
        }
    }

    fn parse_object_inner(&mut self) -> Result<Json, String> {
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some('}') {
            self.pos += 1;
            return Ok(Json::Object(map));
        }
        loop {
            let key = self.parse_string()?;
            self.expect_char(':')?;
            let val = self.parse_value()?;
            map.insert(key, val);
            self.skip_ws();
            match self.peek() {
                Some(',') => self.pos += 1,
                Some('}') => {
                    self.pos += 1;
                    return Ok(Json::Object(map));
                }
                other => return Err(format!("expected ',' or '}}' in object, found {other:?}")),
            }
        }
    }
}
