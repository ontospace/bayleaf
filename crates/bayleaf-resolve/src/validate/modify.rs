//! The resolution rules of Dafny for `modify` statements and for the `modifies` clauses of methods
//! and loops, and for the changes that ghost methods can make.

use std::collections::HashSet;

use bayleaf_core::Span;
use bayleaf_syntax::MethodKind;

use super::ghost::{assign_lhs_is_ghost, is_valid_reads_ty};
use super::meta::{ValidationMeta, is_inc};
use super::visitor::{HirVisitor, walk_expr, walk_stmt};
use crate::model::hir::{TypedAssignLhs, TypedExpr, TypedExprKind, TypedStmt, TypedStmtKind};
use crate::model::scope::ResolverCtx;
use crate::model::types::Ty;
use crate::passes::decl_resolve::PendingUnits;

pub fn check_modified_frames(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
    diags: &mut Vec<(Span, String)>,
) {
    let mut checker = Checker {
        ctx,
        meta,
        ghost_member: None,
        proof: None,
        diags,
    };
    let program = &ctx.program;
    for m in &program.methods {
        if m.is_included || is_inc(pending, m.span) {
            continue;
        }
        checker.check_types(&m.modifies);
        checker.proof = match m.kind {
            MethodKind::Method | MethodKind::Constructor => None,
            MethodKind::Lemma => Some("a lemma"),
            MethodKind::LeastLemma => Some("a least lemma"),
            MethodKind::GreatestLemma => Some("a greatest lemma"),
            MethodKind::TwostateLemma => Some("a twostate lemma"),
        };
        checker.ghost_member = match m.kind {
            MethodKind::Constructor => None,
            MethodKind::Method => meta.is_method_ghost(m).then_some("method"),
            MethodKind::Lemma => Some("lemma"),
            MethodKind::LeastLemma => Some("least lemma"),
            MethodKind::GreatestLemma => Some("greatest lemma"),
            MethodKind::TwostateLemma => Some("twostate lemma"),
        };
        m.body.iter().flatten().for_each(|s| checker.visit_stmt(s));
        checker.proof = None;
        checker.ghost_member = None;
    }
    for f in &program.functions {
        if f.is_included || is_inc(pending, f.span) {
            continue;
        }
        f.body.iter().for_each(|e| checker.visit_expr(e));
        let by_method = f.by_method.iter().flatten();
        by_method.for_each(|s| checker.visit_stmt(s));
    }
    for c in &program.classes {
        if !is_inc(pending, c.span) {
            let body = c.iterator_body.iter().flatten();
            body.for_each(|s| checker.visit_stmt(s));
        }
    }
}

struct Checker<'a> {
    ctx: &'a ResolverCtx,
    meta: &'a ValidationMeta,
    /// The kind of the current method if it is ghost.
    ghost_member: Option<&'static str>,
    /// The innermost proof around the current statement. It cannot change the heap.
    proof: Option<&'static str>,
    diags: &'a mut Vec<(Span, String)>,
}

impl Checker<'_> {
    fn check_types(&mut self, frames: &[TypedExpr]) {
        for e in frames {
            let element = match e.ty.unwrap_newtype_and_subset_base() {
                Ty::Set(t) | Ty::ISet(t) | Ty::Seq(t) | Ty::MultiSet(t) => t,
                ty => ty,
            };
            let is_object = match element.unwrap_newtype_and_subset_base() {
                Ty::TypeParam { .. }
                | Ty::Arrow { .. }
                | Ty::Set(_)
                | Ty::ISet(_)
                | Ty::Seq(_)
                | Ty::MultiSet(_) => false,
                ty => is_valid_reads_ty(ty, self.ctx.referrers),
            };
            let is_location = matches!(e.kind, TypedExprKind::MemLoc { .. });
            if !is_object && !is_location && !is_empty_display(e) {
                let message = format!(
                    "a modifies-clause expression must denote an object, a single field location like o`x or a`[i] of type (object, field)  (with `--referrers`), or a set/iset/multiset/seq of objects or single field locations (with `--referrers`) (instead got {})",
                    e.ty
                );
                self.diags.push((e.span, message));
            }
        }
    }

    /// All statements of a ghost method are ghost, so they cannot change what compiled code reads.
    fn check_ghost_stmt(&mut self, member: &str, stmt: &TypedStmt) {
        let context = "is not allowed in this context (because this is a ghost method or because the statement is guarded by a specification-only expression)";
        match &stmt.kind {
            TypedStmtKind::Assign { lhs, .. } => {
                for target in lhs {
                    let what = match target {
                        TypedAssignLhs::Local(..) => continue,
                        TypedAssignLhs::Field { .. } => "non-ghost field",
                        TypedAssignLhs::Index { .. } => "array element",
                    };
                    let is_ghost =
                        assign_lhs_is_ghost(self.ctx, self.meta, &HashSet::new(), target);
                    let message = if !is_ghost {
                        format!(
                            "assignment to {what} is not allowed in this context, because this is a ghost {member}"
                        )
                    } else if member.ends_with("lemma") {
                        format!("a {member} is not allowed to make heap updates")
                    } else {
                        continue;
                    };
                    self.diags.push((stmt.span, message));
                }
            }
            TypedStmtKind::MethodCall { method, .. } => {
                let callee = self.ctx.method(*method);
                if callee.is_some_and(|m| !self.meta.is_method_ghost(m)) {
                    let message = if member.ends_with("lemma") {
                        "in a lemma, calls are allowed only to lemmas"
                    } else {
                        "only ghost methods can be called from this context"
                    };
                    self.diags.push((stmt.span, message.to_owned()));
                }
            }
            TypedStmtKind::Print(_) => {
                self.diags
                    .push((stmt.span, format!("print statement {context}")));
            }
            TypedStmtKind::Expect { .. } => {
                self.diags
                    .push((stmt.span, format!("expect statement {context}")));
            }
            _ => {}
        }
    }

    fn visit_proof(&mut self, proof: &'static str, stmts: &[TypedStmt]) {
        let outer = self.proof.replace(proof);
        for s in stmts {
            self.visit_stmt(s);
        }
        self.proof = outer;
    }
}

impl HirVisitor for Checker<'_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        let is_new = matches!(
            expr.kind,
            TypedExprKind::NewObject { .. } | TypedExprKind::NewArray { .. }
        );
        if let Some(member) = self.ghost_member.filter(|m| is_new && m.ends_with("lemma")) {
            let message = format!("a {member} is not allowed to use 'new'");
            self.diags.push((expr.span, message));
        }
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        if let Some(member) = self.ghost_member {
            self.check_ghost_stmt(member, stmt);
        }
        match &stmt.kind {
            TypedStmtKind::Modify { frames, .. } => {
                self.check_types(frames);
                if let Some(proof) = self.proof {
                    let message = format!("a modify statement is not allowed in {proof}");
                    self.diags.push((stmt.span, message));
                }
            }
            TypedStmtKind::While { modifies, .. } | TypedStmtKind::For { modifies, .. } => {
                self.check_types(modifies);
                if let (Some(proof), [first, ..]) = (self.proof, modifies.as_slice()) {
                    let message =
                        format!("a loop in {proof} is not allowed to use 'modifies' clauses");
                    self.diags.push((first.span, message));
                }
            }
            TypedStmtKind::Assert {
                expr,
                by_block: Some(body),
                ..
            } => {
                self.visit_expr(expr);
                self.visit_proof("a by block", body);
                return;
            }
            TypedStmtKind::Forall {
                body: Some(body), ..
            } => {
                self.visit_proof("a forall statement", body);
                return;
            }
            TypedStmtKind::Calc { lines, .. } => {
                for line in lines {
                    self.visit_expr(&line.expr);
                    let hints = line.hints.iter();
                    hints.for_each(|h| self.visit_proof("a hint", h));
                }
                return;
            }
            _ => {}
        }
        walk_stmt(self, stmt);
    }
}

/// An empty display has no type for its elements, which Dafny takes from the context.
fn is_empty_display(e: &TypedExpr) -> bool {
    match &e.kind {
        TypedExprKind::SetDisplay { elems, .. }
        | TypedExprKind::SeqDisplay(elems)
        | TypedExprKind::MultiSetDisplay(elems) => elems.is_empty(),
        TypedExprKind::If {
            then_branch,
            else_branch,
            ..
        } => is_empty_display(then_branch) && is_empty_display(else_branch),
        _ => false,
    }
}
