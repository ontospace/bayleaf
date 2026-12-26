//! Decimal literal parsing and canonical diagnostic formatting for `fp32`/`fp64`.

/// Parsed exact decimal literal `mantissa * 10^exp10`, stripped of leading and trailing zeros.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DecimalLit {
    pub digits: String,
    pub exp10: i64,
}

impl DecimalLit {
    /// Canonical Dafny diagnostic formatting, e.g. `0.1` -> `"1e-1"`, `3.14` -> `"314e-2"`.
    #[must_use]
    pub fn canonical(&self) -> String {
        if self.digits == "0" {
            return "0".to_owned();
        }
        if self.exp10 == 0 {
            self.digits.clone()
        } else {
            format!("{}e{}", self.digits, self.exp10)
        }
    }
}

/// Parses a Dafny real/decimal literal string (e.g. `"0.1"`, `".5"`, `"42."`, `"1.23e-10"`,
/// `"1_000.5"`).
#[must_use]
pub fn parse_decimal_lit(raw: &str) -> Option<DecimalLit> {
    let s = raw.trim().replace('_', "");
    let s = s.strip_prefix('-').unwrap_or(&s);
    let (mantissa, exp_part) = match s.split_once(['e', 'E']) {
        Some((m, e)) => (m, e.parse::<i64>().ok()?),
        None => (s, 0_i64),
    };
    let (int_part, frac_part) = match mantissa.split_once('.') {
        Some((i, f)) => (i, f),
        None => (mantissa, ""),
    };
    if !int_part.bytes().all(|b| b.is_ascii_digit())
        || !frac_part.bytes().all(|b| b.is_ascii_digit())
    {
        return None;
    }
    let mut digits = format!("{int_part}{frac_part}");
    let frac_len = i64::try_from(frac_part.len()).ok()?;
    let mut exp10 = exp_part.checked_sub(frac_len)?;

    let trimmed_leading = digits.trim_start_matches('0');
    if trimmed_leading.is_empty() {
        return Some(DecimalLit {
            digits: "0".to_owned(),
            exp10: 0,
        });
    }
    let trimmed_trailing = trimmed_leading.trim_end_matches('0');
    let trailing_zeros = trimmed_leading.len().saturating_sub(trimmed_trailing.len());
    exp10 = exp10.checked_add(i64::try_from(trailing_zeros).ok()?)?;
    digits = trimmed_trailing.to_owned();
    Some(DecimalLit { digits, exp10 })
}

/// Converts a decimal literal string into exact IEEE-754 `f32` bits.
#[must_use]
pub fn fp_lit_bits32(raw: &str, is_neg: bool) -> u32 {
    let clean: String = raw.chars().filter(|c| *c != '_').collect();
    let bits = clean.parse::<f32>().unwrap_or(0.0).to_bits();
    if is_neg { bits | (1u32 << 31) } else { bits }
}

/// Converts a decimal literal string into exact IEEE-754 `f64` bits.
#[must_use]
pub fn fp_lit_bits64(raw: &str, is_neg: bool) -> u64 {
    let clean: String = raw.chars().filter(|c| *c != '_').collect();
    let bits = clean.parse::<f64>().unwrap_or(0.0).to_bits();
    if is_neg { bits | (1u64 << 63) } else { bits }
}
