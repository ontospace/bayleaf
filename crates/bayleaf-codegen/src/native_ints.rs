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

/// The smallest and the largest value that the constraints of a newtype permit.
fn bounds(cp: &CompiledProgram<'_>, ty: &Ty) -> (Option<i128>, Option<i128>) {
    let Ty::Newtype { id, .. } = ty else {
        return match ty {
            Ty::Subset { base, .. } => bounds(cp, base),
            _ => (None, None),
        };
    };
    let Some(newtype) = cp.newtypes.get(id) else {
        return (None, None);
    };
    let (mut low, mut high) = bounds(cp, &newtype.base);
    let (Some(binder), Some(constraint)) = (&newtype.binder, &newtype.constraint) else {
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
        TypedExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => constant(expr)?.checked_neg(),
        TypedExprKind::ConstRef(_, _, Some(init)) => constant(init),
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
