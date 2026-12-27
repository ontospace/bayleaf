//! Checks of the operand types of shifts, bitwise operators and equalities.

use bayleaf_core::Span;
use bayleaf_syntax::BinOp;

use crate::model::hir::ResolvedProgram;
use crate::model::scope::{OperandCheck, ResolverCtx};
use crate::model::types::Ty;
use crate::passes::expr_resolve::{is_assignable_subtype, resolve_failed_ty};
use crate::passes::local_types::{deep_base_type, is_reference, needs_downcast};
use crate::passes::mismatch::{has_other_arguments, nullable};

/// Reports the operands that are no bitvectors. A number without another type is an `int` now.
pub fn check_deferred_operands(ctx: &mut ResolverCtx) {
    for check in std::mem::take(&mut ctx.deferred_operands) {
        let OperandCheck {
            op,
            left,
            right,
            is_open,
            span,
        } = check;
        if matches!(op, BinOp::Eq | BinOp::Neq) {
            let left = resolve_failed_ty(&ctx.unifier, &left);
            let right = resolve_failed_ty(&ctx.unifier, &right);
            if !is_open && !is_comparable(&ctx.program, ctx.type_system_refresh, &left, &right) {
                ctx.error(
                    span,
                    format!("arguments must have comparable types (got {left} and {right})"),
                );
            }
            continue;
        }
        if matches!(op, BinOp::In | BinOp::NotIn) {
            check_membership(ctx, op, &left, &right, span);
            continue;
        }
        let symbol = match op {
            BinOp::ShiftLeft => "<<",
            BinOp::ShiftRight => ">>",
            BinOp::BitAnd => "&",
            BinOp::BitOr => "|",
            BinOp::BitXor => "^",
            _ => continue,
        };
        let is_shift = matches!(op, BinOp::ShiftLeft | BinOp::ShiftRight);
        let left = resolve_failed_ty(&ctx.unifier, &left);
        let right = resolve_failed_ty(&ctx.unifier, &right);
        let is_known = |ty: &Ty| !matches!(ty, Ty::Error | Ty::Proxy(_));
        let is_bitvector = |ty: &Ty| matches!(ty.unwrap_newtype_and_subset_base(), Ty::BitVec(_));
        if is_known(&left) && !is_bitvector(&left) {
            let left = operand_type(&left);
            if ctx.type_system_refresh {
                let message =
                    format!("type of {symbol} must be of a bitvector type (instead got {left})");
                ctx.error(span, message);
            } else if is_shift {
                let message =
                    format!("type of {symbol} must be a bitvector type (instead got {left})");
                ctx.error(span, message);
            } else {
                for argument in ["first", "second"] {
                    let message = format!(
                        "{argument} argument to {symbol} must be of a bitvector type (instead got {left})"
                    );
                    ctx.error(span, message);
                }
            }
        }
        let is_amount = is_bitvector(&right)
            || matches!(right.unwrap_newtype_and_subset_base(), Ty::Int | Ty::Nat);
        if is_shift && is_known(&right) && !is_amount {
            ctx.error(
                span,
                format!(
                    "type of right argument to {symbol} ({right}) must be an integer-numeric or bitvector type"
                ),
            );
        }
    }
}

/// Reports a value of type `left` that cannot be an element of a value of type `right`.
fn check_membership(ctx: &mut ResolverCtx, op: BinOp, left: &Ty, right: &Ty, span: Span) {
    let left = resolve_failed_ty(&ctx.unifier, left);
    let right = resolve_failed_ty(&ctx.unifier, right);
    let is_known = |ty: &Ty| !matches!(ty, Ty::Error | Ty::Proxy(_));
    if !is_known(&left) || !is_known(&right) {
        return;
    }
    let detail = match right.unwrap_newtype_and_subset_base() {
        Ty::Seq(elem)
        | Ty::Set(elem)
        | Ty::ISet(elem)
        | Ty::MultiSet(elem)
        | Ty::Map(elem, _)
        | Ty::IMap(elem, _) => {
            let program = &ctx.program;
            let is_element = !is_known(elem)
                || (is_assignable_subtype(program, &left, elem)
                    || is_assignable_subtype(program, elem, &left))
                    && !has_other_arguments(program, &left, elem);
            if ctx.type_system_refresh || is_element {
                return;
            }
            format!(" (expecting element type to be assignable to {elem} (got {left}))")
        }
        _ => String::new(),
    };
    let op = if op == BinOp::In { "in" } else { "!in" };
    let (op, kinds) = if ctx.type_system_refresh {
        (format!("'{op}'"), "a set, a multiset, a sequence")
    } else {
        (format!("\"{op}\""), "a set, multiset, or sequence")
    };
    ctx.error(
        span,
        format!(
            "second argument to {op} must be {kinds} with elements of type {left}, or a map with domain {left} (instead got {right}){detail}"
        ),
    );
}

/// Whether values of these types can be equal. Only references and collections of them can fail:
/// the other types were compared when the expression was resolved.
fn is_comparable(program: &ResolvedProgram, refresh: bool, left: &Ty, right: &Ty) -> bool {
    match (left.unwrap_subset_base(), right.unwrap_subset_base()) {
        (Ty::Seq(a), Ty::Seq(b))
        | (Ty::Set(a), Ty::Set(b))
        | (Ty::ISet(a), Ty::ISet(b))
        | (Ty::MultiSet(a), Ty::MultiSet(b)) => is_comparable(program, refresh, a, b),
        (Ty::Map(k1, v1), Ty::Map(k2, v2)) | (Ty::IMap(k1, v1), Ty::IMap(k2, v2)) => {
            is_comparable(program, refresh, k1, k2) && is_comparable(program, refresh, v1, v2)
        }
        (
            Ty::Class { id, args, .. },
            Ty::Class {
                id: other,
                args: others,
                ..
            },
        ) if id == other && args.len() == others.len() => {
            (args.iter().zip(others)).all(|(a, b)| can_be_same(refresh, a, b))
        }
        (
            Ty::Array { dims, elem, .. },
            Ty::Array {
                dims: other,
                elem: other_elem,
                ..
            },
        ) if dims == other => can_be_same(refresh, elem, other_elem),
        (a, b) if is_reference(a) && is_reference(b) => {
            !needs_downcast(program, a, b) || !needs_downcast(program, b, a)
        }
        _ => true,
    }
}

/// Whether two type arguments of a class can be the same type.
fn can_be_same(refresh: bool, a: &Ty, b: &Ty) -> bool {
    fn is_open(refresh: bool, ty: &Ty) -> bool {
        let mut found = match ty {
            Ty::Proxy(_) | Ty::Opaque { .. } | Ty::Error => true,
            Ty::TypeParam { .. } => !refresh,
            _ => false,
        };
        let _ = ty.map_children(&mut |child| {
            found |= is_open(refresh, child);
            child.clone()
        });
        found
    }
    // The new type system compares the types without their constraints.
    fn without_constraint(ty: &Ty) -> Ty {
        nullable(&operand_type(ty).map_children(&mut without_constraint))
    }
    // A class has a different identity in a refining module, but the same name.
    is_open(refresh, a)
        || is_open(refresh, b)
        || if refresh {
            without_constraint(a).to_string() == without_constraint(b).to_string()
        } else {
            // The verifier compares the types inside of a type argument.
            let head = |ty: &Ty| ty.map_children(&mut deep_base_type).to_string();
            head(a) == head(b)
        }
}

/// An operator does not keep the constraint of a subset type.
fn operand_type(ty: &Ty) -> Ty {
    match ty.unwrap_subset_base() {
        Ty::Nat => Ty::Int,
        base => base.clone(),
    }
}
