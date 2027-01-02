//! Operator requirements after operand inference.

use super::subtraction;

use bayleaf_core::Span;
use bayleaf_syntax::{BinOp, UnOp};

use crate::model::hir::{ResolvedProgram, TypedExpr, TypedExprKind};
use crate::model::scope::{OperandCheck, OrderingPhase, ResolverCtx};
use crate::model::types::Ty;
use crate::passes::expr_resolve::{is_assignable_subtype, resolve_failed_ty};
use crate::passes::local_types::{deep_base_type, is_reference, needs_downcast};
use crate::passes::mismatch::{has_other_arguments, inferred, nullable};

/// Confirm a literal after the pre-type of the other operand is known. For
/// fixed scalar types the confirmation belongs to the enclosing declaration.
pub(super) fn confirm_literal(ctx: &mut ResolverCtx, kind: String, target: &Ty, span: Span) {
    if matches!(target, Ty::Int | Ty::Nat | Ty::Real | Ty::Bool) {
        let target = if *target == Ty::Nat { &Ty::Int } else { target };
        ctx.operand_error(
            span,
            format!("{kind} used as if it had type {target}"),
            OrderingPhase::Confirmation,
        );
    } else {
        ctx.deferred_operands.push(OperandCheck::Literal {
            kind,
            target: target.clone(),
            span,
        });
    }
}

pub(super) fn literal(expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::IntLit(_) | TypedExprKind::RealLit(_) => true,
        TypedExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => literal(expr),
        _ => false,
    }
}

/// In legacy inference a unary operator has the type of its operand.
/// Numeric literals supply an integer or real family until defaulting.
pub(super) fn default_number(expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::Unary { expr, .. } => default_number(expr),
        TypedExprKind::IntLit(_) | TypedExprKind::RealLit(_) => true,
        _ => false,
    }
}

/// A binary operator has a separate result proxy. A literal-only
/// calculation has no declared lower bound that could fix this proxy.
pub(super) fn numeric_calculation(expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod,
            left,
            right,
        } => numeric_calculation(left) && numeric_calculation(right),
        TypedExprKind::Unary { expr, .. } => numeric_calculation(expr),
        _ => default_number(expr),
    }
}

fn inferred_name(ty: &Ty) -> String {
    if ty.is_string() {
        "seq<char>".to_owned()
    } else {
        ty.to_string()
    }
}

/// Legacy inference constrains both arguments against the result of an
/// arithmetic operator. If neither argument fixes it, a concrete target can
/// fix the result first. Check each argument before checking the operator.
pub(super) fn legacy_result(
    ctx: &mut ResolverCtx,
    op: BinOp,
    left: &TypedExpr,
    right: &TypedExpr,
    expected: Option<&Ty>,
    span: Span,
) -> Option<Ty> {
    if ctx.type_system_refresh {
        return None;
    }
    let symbol = match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Mod => "%",
        _ => return None,
    };
    let result = operand_type(&ctx.unifier.resolve(expected?));
    if matches!(result, Ty::Proxy(_) | Ty::Error)
        || left.ty == result && right.ty == result
        || !numeric_calculation(left)
        || !numeric_calculation(right)
    {
        return None;
    }
    let mut conflict = false;
    for (position, expression) in [("left", left), ("right", right)] {
        let operand = operand_type(&resolve_failed_ty(&ctx.unifier, &expression.ty));
        if is_assignable_subtype(&ctx.program, &operand, &result) {
            continue;
        }
        conflict = true;
        let shown = inferred_name(&result);
        ctx.operand_error(span,format!(
            "type of {position} argument to {symbol} ({operand}) must agree with the result type ({shown})"
        ), OrderingPhase::LegacyArgument);
    }
    conflict.then_some(result)
}

pub(super) fn different_number_types(left: &Ty, right: &Ty) -> bool {
    matches!(
        (left, right),
        (Ty::Int | Ty::Nat, Ty::Real | Ty::Bool)
            | (Ty::Real, Ty::Int | Ty::Nat | Ty::Bool)
            | (Ty::Bool, Ty::Int | Ty::Nat | Ty::Real)
    )
}

/// The refreshed resolver leaves the subtype constraint for the right
/// operand of subtraction guarded until it can rule out a map. A concrete
/// equality operand can already fix the result while the left pre-type is
/// still open. Report the actual failing constraint at the minus sign.
fn guarded_difference(
    ctx: &mut ResolverCtx,
    difference: &TypedExpr,
    other: &TypedExpr,
    operand: &Ty,
    result: &Ty,
) -> bool {
    let TypedExprKind::Binary {
        op: BinOp::Sub,
        left,
        ..
    } = &difference.kind
    else {
        return false;
    };
    if !literal(left) || literal(other) || matches!(operand, Ty::Bool) || matches!(result, Ty::Bool)
    {
        return false;
    }
    ctx.operand_error(
        difference.span,
        format!(
            "type of left argument to - ({operand}) must agree with the result type ({result})"
        ),
        OrderingPhase::GuardedResult,
    );
    true
}

pub(super) fn number_equality_error(
    ctx: &mut ResolverCtx,
    left: &TypedExpr,
    right: &TypedExpr,
    lt: &Ty,
    rt: &Ty,
    span: Span,
) {
    if ctx.type_system_refresh
        && (guarded_difference(ctx, left, right, lt, rt)
            || guarded_difference(ctx, right, left, rt, lt))
    {
        return;
    }
    let message = format!("arguments must have comparable types (got {lt} and {rt})");
    if !ctx.type_system_refresh
        && matches!(left.ty, Ty::Proxy(_))
        && matches!(right.ty, Ty::Proxy(_))
    {
        ctx.operand_error(span, message, OrderingPhase::DefaultedEquality);
    } else if ctx.type_system_refresh || literal(left) || literal(right) {
        ctx.operand_error(span, message, OrderingPhase::Confirmation);
    } else {
        ctx.equatable_error(span, message);
    }
}

/// In a sum or product, a declared operand fixes the result type before
/// numeric literals default. Keep that type after reporting a conflict so
/// that the enclosing expression is checked against the same constraints.
pub(super) fn mixed_number_result(
    ctx: &mut ResolverCtx,
    op: BinOp,
    left: &TypedExpr,
    right: &TypedExpr,
    span: Span,
) -> Option<Ty> {
    let symbol = match op {
        BinOp::Add => "+",
        // The guarded right-operand rule for subtraction has its own
        // diagnostic in resolve_arith_binary_ty.
        BinOp::Sub if !ctx.type_system_refresh => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        _ => return None,
    };
    let family = |ty: &Ty| match resolve_failed_ty(&ctx.unifier, ty) {
        Ty::Int | Ty::Nat => Some(Ty::Int),
        Ty::Real => Some(Ty::Real),
        _ => None,
    };
    if !matches!(left.ty, Ty::Int | Ty::Nat | Ty::Real | Ty::Proxy(_)) {
        return None;
    }
    let (lhs, rhs) = (family(&left.ty)?, family(&right.ty)?);
    if lhs == rhs {
        return None;
    }
    let (position, operand, result, ty) = if literal(left) && !literal(right) {
        ("left", lhs, rhs, &right.ty)
    } else {
        ("right", rhs, lhs, &left.ty)
    };
    let message = format!(
        "type of {position} argument to {symbol} ({operand}) must agree with the result type ({result})"
    );
    if literal(right) {
        let phase = if ctx.type_system_refresh {
            OrderingPhase::Guarded
        } else {
            OrderingPhase::Confirmation
        };
        ctx.operand_error(span, message, phase);
    } else {
        ctx.error(span, message);
    }
    Some(ty.clone())
}

/// All uses of a number have contributed their types by now. In particular,
/// `!1` can acquire a bitvector type from a later use of its result.
pub fn check_deferred_operands(ctx: &mut ResolverCtx) {
    let checks = std::mem::take(&mut ctx.deferred_operands);
    let maps = subtraction::infer(ctx, &checks);
    // A free variable used by `!` defaults to bool only after all bounds
    // have been collected. Every operator sharing this variable sees it.
    for check in &checks {
        if let OperandCheck::Unary {
            op: UnOp::Not,
            operand,
            ..
        } = check
            && matches!(resolve_failed_ty(&ctx.unifier, operand), Ty::Proxy(_))
        {
            ctx.unifier.unify(operand, &Ty::Bool);
        }
    }
    for (index, check) in checks.into_iter().enumerate() {
        let phase = if !ctx.type_system_refresh
            && matches!(
                check,
                OperandCheck::Unary {
                    defaulted_number: true,
                    ..
                }
            ) {
            OrderingPhase::DefaultedNumber
        } else {
            OrderingPhase::Confirmation
        };
        let start = ctx.diagnostics.len();
        check_operand(ctx, check);
        for error in &ctx.diagnostics[start..] {
            ctx.ordering_phases
                .insert((error.span, error.message.clone()), (phase, index));
        }
    }
    for map in maps {
        map.confirm(ctx);
    }
}

fn check_operand(ctx: &mut ResolverCtx, check: OperandCheck) {
    let (op, left, right, is_open, span) = match check {
        OperandCheck::Subtraction { .. } => return,
        OperandCheck::Unary {
            op, operand, span, ..
        } => {
            check_unary(ctx, op, &operand, span, true);
            return;
        }
        OperandCheck::Arithmetic { op, result, span } => {
            check_arithmetic(ctx, op, &result, span);
            return;
        }
        OperandCheck::Literal { kind, target, span } => {
            let target = inferred(&resolve_failed_ty(&ctx.unifier, &target));
            ctx.error(span, format!("{kind} used as if it had type {target}"));
            return;
        }
        OperandCheck::Binary {
            op,
            left,
            right,
            is_open,
            span,
        } => (op, left, right, is_open, span),
    };
    if matches!(op, BinOp::Eq | BinOp::Neq) {
        let left = resolve_failed_ty(&ctx.unifier, &left);
        let right = resolve_failed_ty(&ctx.unifier, &right);
        if !is_open && !is_comparable(&ctx.program, ctx.type_system_refresh, &left, &right) {
            ctx.error(
                span,
                format!("arguments must have comparable types (got {left} and {right})"),
            );
        }
        return;
    }
    if matches!(op, BinOp::In | BinOp::NotIn) {
        check_membership(ctx, op, &left, &right, span);
        return;
    }
    let symbol = match op {
        BinOp::ShiftLeft => "<<",
        BinOp::ShiftRight => ">>",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        _ => return,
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
            let message = format!("type of {symbol} must be a bitvector type (instead got {left})");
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
    let is_amount =
        is_bitvector(&right) || matches!(right.unwrap_newtype_and_subset_base(), Ty::Int | Ty::Nat);
    if is_shift && is_known(&right) && !is_amount {
        ctx.error(
                span,
                format!(
                    "type of right argument to {symbol} ({right}) must be an integer-numeric or bitvector type"
                ),
            );
    }
}

fn numeric_or_bitvector(base: &Ty) -> bool {
    matches!(
        base,
        Ty::Int | Ty::Nat | Ty::Real | Ty::Fp32 | Ty::Fp64 | Ty::BitVec(_)
    )
}

pub(super) fn check_unary(
    ctx: &mut ResolverCtx,
    op: UnOp,
    operand: &Ty,
    span: Span,
    inferred: bool,
) {
    let ty = resolve_failed_ty(&ctx.unifier, operand);
    let base = ty.unwrap_ghost().unwrap_newtype_and_subset_base();
    let message = match op {
        _ if matches!(base, Ty::Error) => return,
        UnOp::Neg if numeric_or_bitvector(base) => return,
        UnOp::Neg if ctx.type_system_refresh => {
            "type of unary - must be of a numeric or bitvector type"
        }
        UnOp::Neg => "the argument of a unary minus must have numeric or bitvector type",
        UnOp::Not | UnOp::BitNot if matches!(base, Ty::BitVec(_)) => return,
        UnOp::Not if matches!(base, Ty::Bool) => return,
        UnOp::Not | UnOp::BitNot => {
            "logical/bitwise negation expects a boolean or bitvector argument"
        }
    };
    let ty = if inferred && !ctx.type_system_refresh {
        inferred_name(&ty)
    } else {
        ty.to_string()
    };
    ctx.error(span, format!("{message} (instead got {ty})"));
}

/// A declared operand can decide the legacy operator before its parent is checked.
pub(super) fn require_arithmetic(
    ctx: &mut ResolverCtx,
    op: BinOp,
    result: &Ty,
    span: Span,
    inferred: bool,
) {
    if !ctx.type_system_refresh && !inferred && !super::stmt_resolve::ty_has_proxy(result) {
        check_arithmetic(ctx, op, result, span);
    } else {
        ctx.deferred_operands.push(OperandCheck::Arithmetic {
            op,
            result: result.clone(),
            span,
        });
    }
}

/// Type unification checks that the arguments agree. The common type must
/// also support the operator, even if context fixed it during error recovery.
fn check_arithmetic(ctx: &mut ResolverCtx, op: BinOp, result: &Ty, span: Span) {
    let ty = resolve_failed_ty(&ctx.unifier, result);
    let base = ty.unwrap_ghost().unwrap_newtype_and_subset_base();
    if matches!(
        base,
        Ty::Error | Ty::Proxy(_) | Ty::Int | Ty::Nat | Ty::BitVec(_)
    ) || op != BinOp::Mod && numeric_or_bitvector(base)
    {
        return;
    }
    let set = matches!(base, Ty::Set(_) | Ty::ISet(_) | Ty::MultiSet(_));
    let additive = set || matches!(base, Ty::Map(..) | Ty::IMap(..) | Ty::Ordinal | Ty::Char);
    let message = match op {
        BinOp::Add if !additive && !matches!(base, Ty::Seq(_)) => format!(
            "type of + must be of a numeric type, a bitvector type, ORDINAL, char, a sequence type, or a set-like or map-like type (instead got {ty})"
        ),
        BinOp::Sub if !additive && !ctx.type_system_refresh => format!(
            "type of - must be of a numeric type, bitvector type, ORDINAL, char, or a set-like or map-like type (instead got {ty})"
        ),
        BinOp::Sub if !additive => format!(
            "type of - must be of a numeric type, a bitvector type, ORDINAL, char, or a set-like or map-like type (instead got {ty})"
        ),
        BinOp::Mul if !set => format!(
            "type of * must be of a numeric type, bitvector type, or a set-like type (instead got {ty})"
        ),
        BinOp::Div => format!("arguments to / must be numeric or bitvector types (got {ty})"),
        BinOp::Mod if !ctx.type_system_refresh => {
            format!("arguments to % must be integer-numeric or bitvector types (got {ty})")
        }
        BinOp::Mod => format!("type of % must be integer-numeric or bitvector types (got {ty})"),
        _ => return,
    };
    ctx.error(span, message);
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
