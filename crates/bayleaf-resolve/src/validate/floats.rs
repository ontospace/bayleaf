//! Exact decimal-to-IEEE-754 representability checking for `fp32` and `fp64` literals.
//!
//! Uses exact unsigned arbitrary-precision integer arithmetic (`Vec<u32>` limbs, little-endian)
//! so literals of any length are checked without floating-point rounding bugs.

use crate::model::floats::{DecimalLit, parse_decimal_lit};
use crate::model::hir::{FpKind, TypedExpr, TypedExprKind};
use crate::model::scope::ResolverCtx;
use crate::model::types::Ty;
use crate::model::visitor::{HirVisitor, walk_expr};
use bayleaf_core::Span;

/// Checks all `RealLit` and `ApproxLit` expressions whose finalized type is `fp32` or `fp64`.
pub(super) fn check_fp_literals(ctx: &ResolverCtx, diags: &mut Vec<(Span, String)>) {
    let mut checker = FpLitChecker { diags };
    for f in &ctx.program.functions {
        if !f.is_included {
            crate::model::visitor::walk_function(&mut checker, f);
        }
    }
    for m in &ctx.program.methods {
        if !m.is_included {
            crate::model::visitor::walk_method(&mut checker, m);
        }
    }
    for c in &ctx.program.consts {
        if !c.is_included
            && let Some(init) = &c.init
        {
            checker.visit_expr(init);
        }
    }
    for s in &ctx.program.subsets {
        if !ctx.included_files.contains(&s.span.file.source()) {
            checker.visit_expr(&s.constraint);
            if let crate::model::hir::TypedWitness::Expr(w) = &s.witness {
                checker.visit_expr(w);
            }
        }
    }
    for n in &ctx.program.newtypes {
        if !ctx.included_files.contains(&n.span.file.source()) {
            if let Some(expr) = &n.constraint {
                checker.visit_expr(expr);
            }
            if let crate::model::hir::TypedWitness::Expr(w) = &n.witness {
                checker.visit_expr(w);
            }
        }
    }
}

struct FpLitChecker<'a> {
    diags: &'a mut Vec<(Span, String)>,
}

impl HirVisitor for FpLitChecker<'_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        let kind = match expr.ty.unwrap_newtype_and_subset_base() {
            Ty::Fp32 => Some(FpKind::Fp32),
            Ty::Fp64 => Some(FpKind::Fp64),
            _ => None,
        };
        if let Some(kind) = kind {
            match &expr.kind {
                TypedExprKind::RealLit(raw) => {
                    if !is_exact_in_fp(raw, kind) {
                        let canon =
                            parse_decimal_lit(raw).map_or_else(|| raw.clone(), |d| d.canonical());
                        let name = kind.as_str();
                        self.diags.push((
                            expr.span,
                            format!(
                                "The literal {canon} is not exactly representable as an {name} value. Use the approximate literal syntax ~{canon} to explicitly acknowledge rounding."
                            ),
                        ));
                    }
                }
                TypedExprKind::ApproxLit { text, .. } if is_exact_in_fp(text, kind) => {
                    let canon =
                        parse_decimal_lit(text).map_or_else(|| text.clone(), |d| d.canonical());
                    let name = kind.as_str();
                    self.diags.push((
                        expr.span,
                        format!(
                            "Approximate literal prefix ~ is not allowed on {canon} because it is exactly representable as an {name} value."
                        ),
                    ));
                }
                _ => {}
            }
        }
        walk_expr(self, expr);
    }
}

/// Returns `true` iff the exact non-negative decimal literal is exactly representable in IEEE-754
/// `fp32` (binary32) or `fp64` (binary64).
#[must_use]
pub fn is_exact_in_fp(raw: &str, kind: FpKind) -> bool {
    let Some(lit) = parse_decimal_lit(raw) else {
        return false;
    };
    is_decimal_exact(&lit, kind)
}

fn is_decimal_exact(lit: &DecimalLit, kind: FpKind) -> bool {
    if lit.digits == "0" {
        return true;
    }
    let (prec, emin, emax, max_exact_digits): (usize, i64, i64, usize) = match kind {
        // 2^24 * 5^149 < 10^112; 2^53 * 5^1074 < 10^767.
        FpKind::Fp32 => (24, -126, 127, 112),
        FpKind::Fp64 => (53, -1022, 1023, 767),
    };
    let min_subnormal_exp = emin - i64::try_from(prec - 1).unwrap_or(0);
    if lit.exp10 < min_subnormal_exp || lit.digits.len() > max_exact_digits {
        return false;
    }

    // Quick decimal magnitude bounds to avoid huge allocations for absurd exponents.
    let approx_digits = i64::try_from(lit.digits.len()).unwrap_or(i64::MAX / 4);
    let approx_exp10 = lit.exp10.saturating_add(approx_digits - 1);
    // 10^309 > f64::MAX; 10^-325 < f64 min subnormal.
    let (lo_bound, hi_bound) = match kind {
        FpKind::Fp32 => (-47_i64, 40_i64),
        FpKind::Fp64 => (-326_i64, 310_i64),
    };
    if approx_exp10 > hi_bound || approx_exp10 < lo_bound {
        return false;
    }

    let mut num = BigU::from_decimal(&lit.digits);
    let mut exp2 = lit.exp10;

    if lit.exp10 < 0 {
        // Need 5^k to divide `num` evenly where k = -exp10.
        let k = usize::try_from(-lit.exp10).unwrap_or(usize::MAX);
        // Any terminating decimal with non-zero digits after decimal point has factor 5^k
        // only if `num` is divisible by 5^k; for large k that can only happen if `num` has
        // at least `k * log2(5) > 2*k` bits.
        if num.bit_len() < k.saturating_mul(2) {
            return false;
        }
        for _ in 0..k {
            if num.div_rem_u32(5) != 0 {
                return false;
            }
        }
    } else if lit.exp10 > 0 {
        let k = usize::try_from(lit.exp10).unwrap_or(usize::MAX);
        for _ in 0..k {
            num.mul_u32(5);
        }
    }

    // Factor out all powers of 2 from `num`.
    let tz = num.trailing_zeros();
    num.shr_bits(tz);
    exp2 = exp2.saturating_add(i64::try_from(tz).unwrap_or(0));

    let sig_bits = num.bit_len();
    let unbiased_exp = exp2.saturating_add(i64::try_from(sig_bits.saturating_sub(1)).unwrap_or(0));

    if unbiased_exp > emax {
        return false;
    }
    if unbiased_exp >= emin {
        sig_bits <= prec
    } else {
        exp2 >= min_subnormal_exp
    }
}

/// Minimal little-endian base-2^32 unsigned integer.
struct BigU {
    limbs: Vec<u32>,
}

impl BigU {
    fn from_decimal(digits: &str) -> Self {
        let mut out = Self { limbs: Vec::new() };
        for b in digits.bytes() {
            if !b.is_ascii_digit() {
                continue;
            }
            out.mul_add_u32(10, u32::from(b - b'0'));
        }
        out
    }

    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }

    fn mul_u32(&mut self, factor: u32) {
        self.mul_add_u32(factor, 0);
    }

    fn mul_add_u32(&mut self, factor: u32, add: u32) {
        let mut carry = u64::from(add);
        let f = u64::from(factor);
        for limb in &mut self.limbs {
            let prod = u64::from(*limb) * f + carry;
            *limb = u32::try_from(prod & 0xFFFF_FFFF).unwrap_or(0);
            carry = prod >> 32;
        }
        if carry > 0 {
            self.limbs
                .push(u32::try_from(carry & 0xFFFF_FFFF).unwrap_or(0));
        }
        self.trim();
    }

    fn div_rem_u32(&mut self, divisor: u32) -> u32 {
        let mut rem = 0_u64;
        let d = u64::from(divisor);
        for limb in self.limbs.iter_mut().rev() {
            let cur = (rem << 32) | u64::from(*limb);
            *limb = u32::try_from(cur / d).unwrap_or(0);
            rem = cur % d;
        }
        self.trim();
        u32::try_from(rem).unwrap_or(0)
    }

    fn trailing_zeros(&self) -> usize {
        let mut total = 0_usize;
        for &limb in &self.limbs {
            if limb == 0 {
                total = total.saturating_add(32);
            } else {
                total = total.saturating_add(limb.trailing_zeros() as usize);
                break;
            }
        }
        total
    }

    fn shr_bits(&mut self, bits: usize) {
        if bits == 0 || self.limbs.is_empty() {
            return;
        }
        let word_shift = bits / 32;
        let bit_shift = bits % 32;
        if word_shift >= self.limbs.len() {
            self.limbs.clear();
            return;
        }
        self.limbs.drain(0..word_shift);
        if bit_shift > 0 {
            let mut carry = 0_u32;
            for limb in self.limbs.iter_mut().rev() {
                let next_carry = *limb << (32 - bit_shift);
                *limb = (*limb >> bit_shift) | carry;
                carry = next_carry;
            }
        }
        self.trim();
    }

    fn bit_len(&self) -> usize {
        let Some(&top) = self.limbs.last() else {
            return 0;
        };
        (self.limbs.len() - 1) * 32 + (32 - top.leading_zeros() as usize)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_and_inexact_fp32_fp64_literals() {
        for exact in [
            "0.0", "0.5", "0.25", "0.125", "1.5", "42.", ".5", "1.0e3", "1.6e1",
        ] {
            assert!(is_exact_in_fp(exact, FpKind::Fp32), "fp32 exact: {exact}");
            assert!(is_exact_in_fp(exact, FpKind::Fp64), "fp64 exact: {exact}");
        }
        for inexact in ["0.1", "0.2", "0.3", "3.14159", "1.23e-10"] {
            assert!(
                !is_exact_in_fp(inexact, FpKind::Fp32),
                "fp32 inexact: {inexact}"
            );
            assert!(
                !is_exact_in_fp(inexact, FpKind::Fp64),
                "fp64 inexact: {inexact}"
            );
        }
        assert!(!is_exact_in_fp("16777217.0", FpKind::Fp32));
        assert!(is_exact_in_fp("16777217.0", FpKind::Fp64));
        assert!(!is_exact_in_fp("9007199254740993.0", FpKind::Fp64));
        // Subnormal, overflow, zero/negative, underscore, and huge-digit O(1) bounds.
        assert!(is_exact_in_fp("0", FpKind::Fp32));
        assert!(is_exact_in_fp("-0.0", FpKind::Fp64));
        assert!(is_exact_in_fp("1_024.5", FpKind::Fp32));
        assert!(!is_exact_in_fp("1.401298464324817e-45", FpKind::Fp32));
        assert!(!is_exact_in_fp("1e40", FpKind::Fp32));
        assert!(!is_exact_in_fp("1e309", FpKind::Fp64));
        let huge = format!("0.{}", "1".repeat(50_000));
        assert!(!is_exact_in_fp(&huge, FpKind::Fp32));
        assert!(!is_exact_in_fp(&huge, FpKind::Fp64));
    }

    #[test]
    fn canonical_formatting_matches_dafny() {
        assert_eq!(
            parse_decimal_lit("0.1").map(|d| d.canonical()).as_deref(),
            Some("1e-1")
        );
        assert_eq!(
            parse_decimal_lit("3.14159")
                .map(|d| d.canonical())
                .as_deref(),
            Some("314159e-5")
        );
        assert_eq!(
            parse_decimal_lit("1.23e-10")
                .map(|d| d.canonical())
                .as_deref(),
            Some("123e-12")
        );
        assert_eq!(
            parse_decimal_lit("-0.5").map(|d| d.canonical()).as_deref(),
            Some("5e-1")
        );
    }
}
