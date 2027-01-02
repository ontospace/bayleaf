//! Exact signed integer operations used by interval analysis and closed arithmetic calls.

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

    pub(super) const fn limb_count(&self) -> usize {
        self.limbs.len()
    }

    /// Euclidean division. Unlike truncation or floor division, the remainder is in
    /// `[0, |b|)` for **both** signs of the divisor. There is no value at zero.
    pub(super) fn div_mod(&self, b: &Self) -> Option<(Self, Self)> {
        if b.is_zero() {
            return None;
        }
        let divisor = b.abs();
        let (mut q, mut r) = self.unsigned_div_mod(&divisor);
        if self.is_negative && !r.is_zero() {
            q = q.add(&Self::from(1));
            r = divisor.sub(&r);
        }
        if self.is_negative != b.is_negative {
            q = q.neg();
        }
        Some((q, r))
    }

    /// Long division of magnitudes, one base-10^9 digit at a time. At each step
    /// the previous remainder is smaller than the divisor, so a quotient digit
    /// fits in one limb. Use native division for a single-limb divisor.
    fn unsigned_div_mod(&self, divisor: &Self) -> (Self, Self) {
        let mut q = vec![0; self.limbs.len()];
        let digits = q.iter_mut().zip(&self.limbs).rev();
        if let &[d] = divisor.limbs.as_slice() {
            let mut r = 0;
            for (slot, limb) in digits {
                let n = r * LIMB + u64::from(*limb);
                *slot = low_limb(n / u64::from(d));
                r = n % u64::from(d);
            }
            return (Self::new(false, q), Self::new(false, vec![low_limb(r)]));
        }
        let mut r = Self::zero();
        for (slot, limb) in digits {
            if *limb != 0 || !r.is_zero() {
                r.limbs.insert(0, *limb);
            }
            if &r < divisor {
                continue;
            }
            let product = |digit| divisor.mul(&Self::new(false, vec![low_limb(digit)]));
            let (mut lo, mut hi) = (1, LIMB);
            while hi - lo > 1 {
                let mid = u64::midpoint(lo, hi);
                if product(mid) <= r {
                    lo = mid;
                } else {
                    hi = mid;
                }
            }
            *slot = low_limb(lo);
            r = r.sub(&product(lo));
        }
        (Self::new(false, q), r)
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
                let expected = (b != 0).then(|| (big(a.div_euclid(b)), big(a.rem_euclid(b))));
                assert_eq!(big(a).div_mod(&big(b)), expected, "{a} / {b}");
            }
        }
        assert_eq!(BigInt::parse("007"), Some(big(7)));
        assert!(BigInt::parse("").is_none() && BigInt::parse("-1").is_none());
    }

    #[test]
    fn wide_euclidean_division_handles_interior_zeros_and_largest_limbs() {
        let q = BigInt::parse(&format!(
            "{}{}{}",
            "9".repeat(126),
            "0".repeat(117),
            "9".repeat(324)
        ))
        .expect("wide quotient");
        let d = BigInt::parse(&format!("1{}1", "0".repeat(630))).expect("wide divisor");
        for r in [big(0), big(1), d.sub(&big(1))] {
            for divisor in [&d, &d.neg()] {
                for quotient in [&q, &q.neg()] {
                    let n = divisor.mul(quotient).add(&r);
                    assert_eq!(n.div_mod(divisor), Some((quotient.clone(), r.clone())));
                }
            }
        }
    }
}
