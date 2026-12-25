//! Newtypes that Dafny compiles to a signed native integer.

use bayleaf_resolve::hir::{TypedExpr, TypedExprKind};
use bayleaf_resolve::types::{LocalId, Ty};
use bayleaf_syntax::{BinOp, UnOp};

use crate::dast::{CompiledProgram, collect_conjuncts};

/// The width of the signed native type of `ty`, if its minimum is a value of `ty`.
///
/// The attribute `{:nativeType}` is not in the typed program, so it has no effect here.
pub fn signed_width_with_minimum(cp: &CompiledProgram<'_>, ty: &Ty) -> Option<u32> {
    let (low, high) = bounds(cp, ty);
    let (low, high) = (low?, high?);
    [8_u32, 16, 32, 64]
        .into_iter()
        .find(|width| low == -(1_i128 << (width - 1)) && high < 1_i128 << (width - 1))
}

/// The smallest and the largest value that the constraints of a type permit.
fn bounds(cp: &CompiledProgram<'_>, ty: &Ty) -> (Option<i128>, Option<i128>) {
    let (base, binder, constraint) = match ty {
        Ty::Nat => return (Some(0), None),
        // Dafny does not look at the constraint of a subset type of a newtype.
        Ty::Subset { base, .. } if matches!(strip_subsets(base), Ty::Newtype { .. }) => {
            return bounds(cp, base);
        }
        Ty::Subset { id, base, .. } => {
            let subset = cp.subsets.get(id);
            (
                base.as_ref(),
                subset.map(|s| &s.binder),
                subset.map(|s| &s.constraint),
            )
        }
        Ty::Newtype { id, .. } => match cp.newtypes.get(id) {
            // Without its own constraint, a newtype has the native type of the newtype below it.
            Some(n) if n.constraint.is_none() => {
                let base = strip_subsets(&n.base);
                return match base {
                    Ty::Newtype { .. } => bounds(cp, base),
                    _ => (None, None),
                };
            }
            Some(n) => (&n.base, n.binder.as_ref(), n.constraint.as_ref()),
            None => return (None, None),
        },
        _ => return (None, None),
    };
    let (mut low, mut high) = bounds(cp, base);
    let (Some(binder), Some(constraint)) = (binder, constraint) else {
        return (low, high);
    };
    let mut conjuncts = Vec::new();
    collect_conjuncts(constraint, &mut conjuncts);
    for (op, left, right) in conjuncts.into_iter().flat_map(comparisons) {
        let (op, value) = if is_local(left, binder.id) {
            (op, constant(right))
        } else if is_local(right, binder.id) {
            let flipped = match op {
                BinOp::Lt => BinOp::Gt,
                BinOp::Le => BinOp::Ge,
                BinOp::Gt => BinOp::Lt,
                BinOp::Ge => BinOp::Le,
                other => other,
            };
            (flipped, constant(left))
        } else {
            continue;
        };
        let Some(value) = value else {
            continue;
        };
        match op {
            BinOp::Ge => low = low.max(Some(value)),
            BinOp::Gt => low = low.max(Some(value + 1)),
            BinOp::Le => high = Some(high.map_or(value, |h| h.min(value))),
            BinOp::Lt => high = Some(high.map_or(value - 1, |h| h.min(value - 1))),
            _ => {}
        }
    }
    (low, high)
}

pub fn strip_subsets(mut ty: &Ty) -> &Ty {
    while let Ty::Subset { base: inner, .. } | Ty::Ghost(inner) = ty {
        ty = inner;
    }
    ty
}

/// The native integer type that Dafny chooses for a bit-vector type or a newtype, by its name in
/// Rust. Only Rust has a type with 128 bits.
pub fn native_type(cp: &CompiledProgram<'_>, ty: &Ty) -> Option<&'static str> {
    match strip_subsets(ty) {
        Ty::BitVec(width) => match width {
            0..=8 => Some("u8"),
            9..=16 => Some("u16"),
            17..=32 => Some("u32"),
            33..=64 => Some("u64"),
            65..=128 => Some("u128"),
            _ => None,
        },
        ty @ Ty::Newtype { base, .. } => {
            if !matches!(cp.unwrap_ty(ty), Ty::Int | Ty::Nat) {
                return native_type(cp, base);
            }
            let (low, high) = bounds(cp, ty);
            let (low, high) = (low?, high?);
            // Dafny takes the first type in this order that has all values.
            [
                ("u8", 0, 0xff),
                ("i8", -0x80, 0x7f),
                ("u16", 0, 0xffff),
                ("i16", -0x8000, 0x7fff),
                ("u32", 0, 0xffff_ffff),
                ("i32", -0x8000_0000, 0x7fff_ffff),
                ("u64", 0, i128::from(u64::MAX)),
                ("i64", i128::from(i64::MIN), i128::from(i64::MAX)),
                ("u128", 0, i128::MAX),
                ("i128", i128::MIN, i128::MAX),
            ]
            .into_iter()
            .find(|(_, min, max)| *min <= low && high <= *max)
            .map(|(name, _, _)| name)
        }
        _ => None,
    }
}

/// The comparisons in `a < b` or in a chain such as `a <= b < c`.
fn comparisons(expr: &TypedExpr) -> Vec<(BinOp, &TypedExpr, &TypedExpr)> {
    match &expr.kind {
        TypedExprKind::Binary { op, left, right } => vec![(*op, left, right)],
        TypedExprKind::ChainedRel { first, ops } => {
            let lefts = std::iter::once(&**first).chain(ops.iter().map(|(_, e)| e));
            let pairs = lefts.zip(ops);
            pairs
                .map(|(left, (op, right))| (*op, left, right))
                .collect()
        }
        _ => Vec::new(),
    }
}

fn is_local(expr: &TypedExpr, id: LocalId) -> bool {
    match &expr.kind {
        TypedExprKind::Cast { expr, .. } => is_local(expr, id),
        kind => matches!(kind, TypedExprKind::Local(local, _) if *local == id),
    }
}

fn constant(expr: &TypedExpr) -> Option<i128> {
    match &expr.kind {
        TypedExprKind::IntLit(text) => {
            let text = text.replace('_', "");
            text.strip_prefix("0x").map_or_else(
                || text.parse().ok(),
                |digits| i128::from_str_radix(digits, 16).ok(),
            )
        }
        TypedExprKind::RealLit(text) => {
            let (integer, fraction) = text.split_once('.')?;
            let is_integer = fraction.bytes().all(|digit| digit == b'0');
            is_integer.then(|| integer.replace('_', "").parse().ok())?
        }
        TypedExprKind::CharLit(text, unit) => {
            (unit.map(i128::from)).or_else(|| text.chars().next().map(|c| i128::from(u32::from(c))))
        }
        TypedExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => constant(expr)?.checked_neg(),
        TypedExprKind::ConstRef(_, _, Some(init), _) => constant(init),
        TypedExprKind::Cast { expr, .. } => constant(expr),
        TypedExprKind::Binary { op, left, right } => {
            let (left, right) = (constant(left)?, constant(right)?);
            match op {
                BinOp::Add => left.checked_add(right),
                BinOp::Sub => left.checked_sub(right),
                BinOp::Mul => left.checked_mul(right),
                _ => None,
            }
        }
        _ => None,
    }
}
