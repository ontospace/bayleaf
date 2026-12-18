use std::io::{self, BufRead, Write};

use crate::json::{Json, parse_json};

/// Maximum allowed LSP message body size (64 MiB).
pub const MAX_CONTENT_LENGTH: usize = 64 * 1024 * 1024;

/// Read a single `Content-Length` framed LSP JSON message, returning `Ok(None)` on clean EOF.
///
/// # Errors
/// Returns an `io::Error` if the header is malformed, exceeds [`MAX_CONTENT_LENGTH`], or body
/// UTF-8/JSON parsing fails.
pub fn read_message(reader: &mut impl BufRead) -> io::Result<Option<Json>> {
    let mut content_length: Option<usize> = None;
    let mut header = String::new();
    loop {
        header.clear();
        let n = reader.read_line(&mut header)?;
        if n == 0 {
            return Ok(None);
        }
        let trimmed = header.trim();
        if trimmed.is_empty() {
            break;
        }
        if let Some((k, v)) = trimmed.split_once(':')
            && k.trim().eq_ignore_ascii_case("Content-Length")
        {
            let len = v
                .trim()
                .parse::<usize>()
                .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
            if len > MAX_CONTENT_LENGTH {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("Content-Length {len} exceeds 64 MiB limit"),
                ));
            }
            content_length = Some(len);
        }
    }

    let len = content_length.ok_or_else(|| {
        io::Error::new(io::ErrorKind::InvalidData, "missing Content-Length header")
    })?;
    if len > MAX_CONTENT_LENGTH {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("Content-Length {len} exceeds 64 MiB limit"),
        ));
    }
    let mut buf = vec![0_u8; len];
    reader.read_exact(&mut buf)?;
    let text = String::from_utf8(buf).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    let json = parse_json(&text).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    Ok(Some(json))
}

/// Write a single `Content-Length` framed LSP JSON message.
///
/// # Errors
/// Returns an `io::Error` if writing to stdout/writer fails.
pub fn write_message(writer: &mut impl Write, msg: &Json) -> io::Result<()> {
    let body = msg.to_json_string();
    write!(writer, "Content-Length: {}\r\n\r\n", body.len())?;
    writer.write_all(body.as_bytes())?;
    writer.flush()
}
