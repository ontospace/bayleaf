//! A signed integer of any size, with only the operations that the interval analysis needs.

use std::cmp::Ordering;
use std::fmt;

const LIMB_DIGITS: usize = 9;
const LIMB: u64 = 1_000_000_000;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct BigInt {
    /// False for zero.
    is_negative: bool,
    /// Decimal digits in groups of nine, the lowest group first, without zero groups at the end.
    limbs: Vec<u32>,
}

#[allow(clippy::cast_possible_truncation)]
const fn low_limb(n: u64) -> u32 {
    (n % LIMB) as u32
}

fn magnitude_cmp(a: &[u32], b: &[u32]) -> Ordering {
    let by_length = a.len().cmp(&b.len());
    by_length.then_with(|| a.iter().rev().cmp(b.iter().rev()))
}

fn magnitude_add(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len().max(b.len()) + 1);
    let mut carry = 0;
    for i in 0..a.len().max(b.len()) {
        let digit = |n: &[u32]| u64::from(n.get(i).copied().unwrap_or(0));
        let sum = digit(a) + digit(b) + carry;
        out.push(low_limb(sum));
        carry = sum / LIMB;
    }
    if carry > 0 {
        out.push(low_limb(carry));
    }
    out
}

/// `a - b`, for `b <= a`.
fn magnitude_sub(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut borrow = 0;
    let digits = a.iter().enumerate().map(|(i, x)| {
        let taken = u64::from(b.get(i).copied().unwrap_or(0)) + borrow;
        borrow = u64::from(u64::from(*x) < taken);
        low_limb(u64::from(*x) + borrow * LIMB - taken)
    });
    digits.collect()
}

impl BigInt {
    fn new(is_negative: bool, mut limbs: Vec<u32>) -> Self {
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        Self {
            is_negative: is_negative && !limbs.is_empty(),
            limbs,
        }
    }

    pub(super) const fn zero() -> Self {
        Self {
            is_negative: false,
            limbs: Vec::new(),
        }
    }

    /// The value of a text of decimal digits.
    pub(super) fn parse(digits: &str) -> Option<Self> {
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let groups = digits.as_bytes().rchunks(LIMB_DIGITS);
        let limbs = groups.map(|g| g.iter().fold(0, |n, d| n * 10 + u32::from(d - b'0')));
        Some(Self::new(false, limbs.collect()))
    }

    pub(super) const fn is_negative(&self) -> bool {
        self.is_negative
    }

    pub(super) const fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    pub(super) fn neg(&self) -> Self {
        Self::new(!self.is_negative, self.limbs.clone())
    }

    pub(super) fn abs(&self) -> Self {
        Self::new(false, self.limbs.clone())
    }

    pub(super) fn add(&self, other: &Self) -> Self {
        if self.is_negative == other.is_negative {
            return Self::new(self.is_negative, magnitude_add(&self.limbs, &other.limbs));
        }
        if magnitude_cmp(&self.limbs, &other.limbs) == Ordering::Less {
            Self::new(other.is_negative, magnitude_sub(&other.limbs, &self.limbs))
        } else {
            Self::new(self.is_negative, magnitude_sub(&self.limbs, &other.limbs))
        }
    }

    pub(super) fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    pub(super) fn mul(&self, other: &Self) -> Self {
        let mut limbs = vec![0; self.limbs.len() + other.limbs.len()];
        for (i, x) in self.limbs.iter().enumerate() {
            let mut carry = 0;
            let row = other.limbs.iter().copied().chain(std::iter::once(0));
            for (slot, y) in limbs.iter_mut().skip(i).zip(row) {
                let sum = u64::from(*slot) + u64::from(*x) * u64::from(y) + carry;
                *slot = low_limb(sum);
                carry = sum / LIMB;
            }
        }
        Self::new(self.is_negative != other.is_negative, limbs)
    }
}

impl From<i8> for BigInt {
    fn from(n: i8) -> Self {
        Self::new(n < 0, vec![u32::from(n.unsigned_abs())])
    }
}

impl From<bool> for BigInt {
    fn from(is_one: bool) -> Self {
        Self::from(i8::from(is_one))
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.is_negative, other.is_negative) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => magnitude_cmp(&self.limbs, &other.limbs),
            (true, true) => magnitude_cmp(&other.limbs, &self.limbs),
        }
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_negative {
            f.write_str("-")?;
        }
        let mut groups = self.limbs.iter().rev();
        write!(f, "{}", groups.next().copied().unwrap_or(0))?;
        groups.try_for_each(|g| write!(f, "{g:09}"))
    }
}

#[cfg(test)]
mod tests {
    use super::BigInt;

    fn big(n: i128) -> BigInt {
        let Some(abs) = BigInt::parse(&n.unsigned_abs().to_string()) else {
            panic!("{n} is an integer");
        };
        if n < 0 { abs.neg() } else { abs }
    }

    #[test]
    fn agrees_with_machine_integers() {
        let limb = 1_000_000_000_i128;
        let near = |n: i128| [n - 1, n, n + 1];
        let mut values: Vec<i128> = [0, limb, limb * limb, 123_456_789_012]
            .into_iter()
            .flat_map(near)
            .collect();
        values.extend(values.clone().iter().map(|n| -n));
        for &a in &values {
            assert_eq!(big(a).to_string(), a.to_string());
            for &b in &values {
                assert_eq!(big(a).add(&big(b)), big(a + b), "{a} + {b}");
                assert_eq!(big(a).sub(&big(b)), big(a - b), "{a} - {b}");
                assert_eq!(big(a).cmp(&big(b)), a.cmp(&b), "{a} <=> {b}");
                if let Some(product) = a.checked_mul(b) {
                    assert_eq!(big(a).mul(&big(b)), big(product), "{a} * {b}");
                }
            }
        }
        assert_eq!(BigInt::parse("007"), Some(big(7)));
        assert!(BigInt::parse("").is_none() && BigInt::parse("-1").is_none());
    }
}
