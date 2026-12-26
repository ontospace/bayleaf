//! The rules of `--enforce-determinism` for statements.

use bayleaf_core::Span;
use bayleaf_syntax::{AssignRhs, Expr, Stmt, VarInit};

use crate::model::scope::{LocalScope, ResolverCtx};

/// Reports a statement that can have more than one result. Only the enclosing function or method
/// matters: a ghost statement in compiled code is not exempt.
pub fn check_stmt(ctx: &mut ResolverCtx, scope: &LocalScope, stmt: &Stmt) {
    if !ctx.enforce_determinism || scope.in_ghost_code {
        return;
    }
    let mut forbid = |span: Span, what: &str| {
        ctx.error(
            span,
            format!("{what} forbidden by the --enforce-determinism option"),
        );
    };
    match stmt {
        Stmt::VarDecl {
            init: Some(VarInit::Assign(rhs)),
            ..
        }
        | Stmt::Assign { rhs, .. } => {
            for value in rhs {
                if let AssignRhs::Havoc(span) = value {
                    forbid(*span, "nondeterministic assignment");
                }
            }
        }
        Stmt::Return { values, .. } | Stmt::Yield { values, .. } => {
            // The parser makes this expression from `*`.
            for value in values {
                if let Expr::Wildcard(span) = value {
                    forbid(*span, "nondeterministic assignment");
                }
            }
        }
        Stmt::VarDecl {
            init: Some(VarInit::SuchThat { op_span, .. }),
            ..
        }
        | Stmt::AssignSuchThat { op_span, .. } => forbid(*op_span, "assign-such-that statement"),
        Stmt::If {
            is_binding: true,
            span,
            ..
        } => forbid(*span, "binding if statement"),
        Stmt::If {
            cond: None, span, ..
        } => forbid(*span, "nondeterministic if statement"),
        Stmt::IfCase { cases, span } => {
            if cases.len() >= 2 && scope.case_loop != Some(*span) {
                forbid(*span, "case-based if statement");
            }
        }
        Stmt::While { span, .. } if is_case_loop(stmt) => forbid(*span, "case-based loop"),
        Stmt::While {
            cond: None, span, ..
        } => {
            // Dafny underlines only the keyword.
            let keyword = Span {
                end: span.start + 5,
                ..*span
            };
            forbid(keyword, "nondeterministic loop");
        }
        Stmt::Modify {
            body: None, span, ..
        } => forbid(*span, "modify statement without a body"),
        _ => {}
    }
}

/// Did the parser make this loop from `while { case .. }`? Then its only statement has the cases,
/// at the location of the loop.
#[must_use]
pub fn is_case_loop(stmt: &Stmt) -> bool {
    matches!(stmt, Stmt::While { body: Some(body), span, .. } if body.span == *span)
}
