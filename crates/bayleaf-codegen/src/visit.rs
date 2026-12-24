//! Generic traversal of the executable parts of typed expressions.

use bayleaf_resolve::hir::{TypedExpr, TypedExprKind};

/// Calls `f` on each direct subexpression that can be evaluated at run time.
///
/// Specifications and triggers are not visited, and the statement of a statement expression is not
/// visited either.
#[allow(clippy::too_many_lines)]
pub fn for_each_child<'a>(expr: &'a TypedExpr, f: &mut dyn FnMut(&'a TypedExpr)) {
    match &expr.kind {
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Local(..)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Unreachable
        | TypedExprKind::Error
        | TypedExprKind::ConstRef(_, _, None) => {}
        TypedExprKind::ConstRef(_, _, Some(e))
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::Cardinality(e)
        | TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::IsType { expr: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e)
        | TypedExprKind::StmtExpr { expr: e, .. }
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. }
        | TypedExprKind::Lambda { body: e, .. } => f(e),
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. }
        | TypedExprKind::NewObject { args: xs, .. }
        | TypedExprKind::Unchanged { exprs: xs, .. } => xs.iter().for_each(f),
        TypedExprKind::SeqComprehension { len: a, init: b }
        | TypedExprKind::Binary {
            left: a, right: b, ..
        } => {
            f(a);
            f(b);
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                f(k);
                f(v);
            }
        }
        TypedExprKind::SetComprehension {
            range,
            term,
            map_val,
            ..
        } => [range, term, map_val]
            .into_iter()
            .flatten()
            .for_each(|e| f(e)),
        TypedExprKind::ChainedRel { first, ops } => {
            f(first);
            ops.iter().for_each(|(_, r)| f(r));
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            f(receiver);
            updates.iter().for_each(|(_, v)| f(v));
        }
        TypedExprKind::FunctionCall {
            receiver,
            prefix_k,
            args,
            ..
        } => {
            [receiver, prefix_k]
                .into_iter()
                .flatten()
                .for_each(|e| f(e));
            args.iter().for_each(f);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            f(k);
            f(left);
            f(right);
        }
        TypedExprKind::Apply { callee: e, args }
        | TypedExprKind::ArrowRequires { callee: e, args }
        | TypedExprKind::ArrowReads { callee: e, args }
        | TypedExprKind::Index {
            receiver: e,
            indices: args,
        } => {
            f(e);
            args.iter().for_each(f);
        }
        TypedExprKind::IndexUpdate {
            receiver: a,
            index: b,
            value: c,
        }
        | TypedExprKind::If {
            cond: a,
            then_branch: b,
            else_branch: c,
        } => {
            f(a);
            f(b);
            f(c);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            f(receiver);
            [start, end].into_iter().flatten().for_each(|e| f(e));
        }
        TypedExprKind::Let { rhs, body, .. } => {
            rhs.iter().for_each(&mut *f);
            f(body);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            f(scrutinee);
            cases.iter().for_each(|c| f(&c.body));
        }
        TypedExprKind::Quantifier { range, body, .. } => {
            range.iter().for_each(|e| f(e));
            f(body);
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            receiver.iter().for_each(|e| f(e));
            indices.iter().for_each(f);
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            dims.iter().for_each(&mut *f);
            init.iter().for_each(|e| f(e));
        }
    }
}
