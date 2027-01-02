//! Before `new;`, the receiver is not allocated. As in Dafny's
//! CheckDividedConstructorInitVisitor, it may occur in values being assembled
//! in its own fields, but must not reach calls, locals or other objects.
use bayleaf_core::Span;
use bayleaf_syntax::BinOp;

use crate::model::hir::{
    TypedAssignLhs, TypedAssignRhs, TypedExpr, TypedExprKind, TypedStmt, TypedStmtKind,
};
use crate::model::scope::ResolverCtx;
use crate::model::types::Ty;
use crate::model::visitor::{HirVisitor, walk_expr, walk_stmt};

pub(super) fn check(ctx: &ResolverCtx, body: &[TypedStmt], diags: &mut Vec<(Span, String)>) {
    let mut init = Init { ctx, diags };
    for stmt in body {
        if matches!(stmt.kind, TypedStmtKind::ConstructorDivider) {
            break;
        }
        init.visit_stmt(stmt);
    }
}

struct Init<'a> {
    ctx: &'a ResolverCtx,
    diags: &'a mut Vec<(Span, String)>,
}

fn is_this(e: &TypedExpr) -> bool {
    matches!(e.kind, TypedExprKind::This)
}

impl Init<'_> {
    fn escape(&mut self, at: Span) {
        self.diags.push((at,
            "in the first division of the constructor body (before 'new;'), 'this' can only be used to assign to its fields".to_owned()));
    }

    /// Only value constructors and collection operations may carry a
    /// reference to the pending receiver into a pending field.
    fn field_value(&mut self, e: &TypedExpr) {
        use TypedExprKind as E;
        match &e.kind {
            E::This => {}
            E::FieldRead { receiver, .. } | E::ConstRef(_, _, Some(receiver), _)
                if is_this(receiver) => {}
            E::Tuple(args)
            | E::SeqDisplay(args)
            | E::MultiSetDisplay(args)
            | E::SetDisplay { elems: args, .. }
            | E::DatatypeCtor { args, .. } => {
                for arg in args {
                    self.field_value(arg);
                }
            }
            E::MapDisplay { entries, .. } => {
                for (key, value) in entries {
                    self.field_value(key);
                    self.field_value(value);
                }
            }
            E::Binary {
                op: BinOp::Add | BinOp::Sub | BinOp::Mul,
                left,
                right,
            } if matches!(
                e.ty.unwrap_subset_base(),
                Ty::Set(_)
                    | Ty::ISet(_)
                    | Ty::MultiSet(_)
                    | Ty::Map(..)
                    | Ty::IMap(..)
                    | Ty::Seq(_)
            ) =>
            {
                self.field_value(left);
                self.field_value(right);
            }
            E::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.visit_expr(cond);
                self.field_value(then_branch);
                self.field_value(else_branch);
            }
            _ => self.visit_expr(e),
        }
    }
}

impl HirVisitor for Init<'_> {
    fn visit_expr(&mut self, e: &TypedExpr) {
        match &e.kind {
            TypedExprKind::This => self.escape(e.span),
            TypedExprKind::Assigned(_) => {}
            TypedExprKind::ConstRef(id, _, Some(receiver), _)
                if is_this(receiver)
                    && self.ctx.const_decl(*id).is_some_and(|c| c.init.is_some()) => {}
            _ => walk_expr(self, e),
        }
    }

    fn visit_stmt(&mut self, s: &TypedStmt) {
        if let TypedStmtKind::Assign { lhs, rhs } = &s.kind {
            for (i, target) in lhs.iter().enumerate() {
                if matches!(target, TypedAssignLhs::Field { receiver, .. } if is_this(receiver)) {
                    if let Some(TypedAssignRhs::Expr(value)) = rhs.get(i) {
                        self.field_value(value);
                    }
                } else {
                    self.visit_assign_lhs(target);
                    if let Some(value) = rhs.get(i) {
                        self.visit_assign_rhs(value);
                    }
                }
            }
            for value in rhs.iter().skip(lhs.len()) {
                self.visit_assign_rhs(value);
            }
            return;
        }
        if let TypedStmtKind::MethodCall {
            outs,
            receiver,
            prefix_k,
            args,
            by_block,
            ..
        } = &s.kind
        {
            // Method out-arguments are ordinary uses of their receivers.
            // Dafny visits them before the receiver of the call.
            for out in outs {
                self.visit_assign_lhs(out);
            }
            if let Some(receiver) = receiver {
                self.visit_expr(receiver);
            } else if let Some(open) = self.ctx.call_tokens.get(&s.span)
                && let Some(at) = self.ctx.this_method_receivers.get(open)
            {
                self.escape(*at);
            }
            if let Some(k) = prefix_k {
                self.visit_expr(k);
            }
            for arg in args {
                self.visit_expr(arg);
            }
            for stmt in by_block.iter().flatten() {
                self.visit_stmt(stmt);
            }
            return;
        }
        walk_stmt(self, s);
    }
}
