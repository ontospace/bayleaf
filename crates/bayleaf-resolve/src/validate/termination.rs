//! Loops and calls that need not terminate, in methods that must terminate.

use bayleaf_core::Span;

use crate::model::hir::{
    MethodHir, TypedDecreases, TypedExpr, TypedExprKind, TypedStmt, TypedStmtKind,
};
use crate::model::scope::ResolverCtx;
use crate::model::types::DefId;
use crate::passes::decl_resolve::PendingUnits;

use super::meta::is_inc;
use super::visitor::{HirVisitor, walk_expr, walk_stmt};

const LOOP: &str = "a possibly infinite loop is allowed only if the enclosing method is declared (with 'decreases *') to be possibly non-terminating";
const EXPLICIT: &str =
    "a 'for' loop is allowed an explicit 'decreases' clause only if the end-expression is '*'";
const CALL: &str = "a call to a possibly non-terminating method is allowed only if the calling method is also declared (with 'decreases *') to be possibly non-terminating";

pub(super) fn validate_termination(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
) -> Vec<(Span, String)> {
    let mut check = TerminationCheck {
        ctx,
        may_diverge: false,
        diags: Vec::new(),
    };
    for method in &ctx.program.methods {
        if !is_inc(pending, method.span) {
            check.may_diverge = need_not_terminate(method);
            let body = method.body.iter().flatten();
            body.for_each(|s| check.visit_stmt(s));
        }
    }
    check.may_diverge = false;
    for function in &ctx.program.functions {
        if !function.is_included && !is_inc(pending, function.span) {
            let body = function.by_method.iter().flatten();
            body.for_each(|s| check.visit_stmt(s));
        }
    }
    for class in &ctx.program.classes {
        if !is_inc(pending, class.span) {
            let body = class.iterator_body.iter().flatten();
            body.for_each(|s| check.visit_stmt(s));
        }
    }
    for c in &ctx.program.consts {
        if !c.is_included
            && !is_inc(pending, c.span)
            && let Some(init) = &c.init
        {
            check.visit_expr(init);
        }
    }
    check.diags
}

fn need_not_terminate(method: &MethodHir) -> bool {
    has_star(&method.decreases).is_some()
}

fn has_star(decreases: &[TypedDecreases]) -> Option<Span> {
    decreases.iter().find_map(|d| {
        if let TypedDecreases::Star(span) = d {
            Some(*span)
        } else {
            None
        }
    })
}

struct TerminationCheck<'a> {
    ctx: &'a ResolverCtx,
    /// Whether the enclosing method has `decreases *`.
    may_diverge: bool,
    diags: Vec<(Span, String)>,
}

impl TerminationCheck<'_> {
    fn call(&mut self, method: DefId, span: Span) {
        if self.may_diverge || !self.ctx.method(method).is_some_and(need_not_terminate) {
            return;
        }
        let position = (self.ctx.call_positions.iter())
            .filter(|(callee, at)| {
                *callee == method
                    && at.file == span.file
                    && (span.start..span.end).contains(&at.start)
            })
            .map(|(_, at)| *at)
            .min_by_key(|at| at.start);
        self.diags.push((position.unwrap_or(span), CALL.to_owned()));
    }
}

impl HirVisitor for TerminationCheck<'_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        if let TypedExprKind::NewObject {
            ctor_id: Some(ctor),
            ..
        } = &expr.kind
        {
            self.call(*ctor, expr.span);
        }
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        match &stmt.kind {
            TypedStmtKind::MethodCall { method, .. } => self.call(*method, stmt.span),
            TypedStmtKind::For {
                decreases,
                end: Some(_),
                ..
            } => {
                let at = decreases.first().map(|first| match first {
                    TypedDecreases::Star(span) => *span,
                    TypedDecreases::Expr(e) => e.span,
                });
                self.diags
                    .extend(at.map(|span| (span, EXPLICIT.to_owned())));
                let star = has_star(decreases).filter(|_| !self.may_diverge);
                self.diags.extend(star.map(|span| (span, LOOP.to_owned())));
            }
            TypedStmtKind::While { decreases, .. } if !self.may_diverge => {
                let star = has_star(decreases);
                self.diags.extend(star.map(|span| (span, LOOP.to_owned())));
            }
            TypedStmtKind::For { decreases, .. } if !self.may_diverge => {
                if let Some(span) = has_star(decreases) {
                    self.diags.push((span, LOOP.to_owned()));
                } else if decreases.is_empty() {
                    self.diags.push((
                        stmt.span,
                        format!(
                            "{LOOP} (or you can add a 'decreases' clause to this 'for' loop if you want to prove that it does indeed terminate)"
                        ),
                    ));
                }
            }
            _ => {}
        }
        walk_stmt(self, stmt);
    }
}
