//! What a proof may change. A lemma, a `by` block, the hint of a `calc` and the body of a `forall`
//! statement may not update the heap, and the last three update only variables that they declare.

use std::collections::HashSet;

use bayleaf_core::Span;
use bayleaf_syntax::MethodKind;

use super::ghost::{GHOST_CALL, assign_lhs_is_ghost, target_token};
use super::meta::{ValidationMeta, is_inc};
use super::visitor::{HirVisitor, walk_expr, walk_stmt};
use crate::model::hir::{
    TypedAssignLhs, TypedAssignRhs, TypedDecreases, TypedExpr, TypedExprKind, TypedStmt,
    TypedStmtKind, TypedWitness, VarDeclHir,
};
use crate::model::scope::ResolverCtx;
use crate::model::types::LocalId;
use crate::passes::decl_resolve::PendingUnits;
use crate::passes::stmt_resolve::is_lemma_kind;

/// The innermost proof around the visited node.
struct Proof {
    /// Dafny's name for it, as in "a by block".
    name: &'static str,
    /// The variables that it may update. A lemma may update all its variables.
    declared: Option<HashSet<LocalId>>,
    /// The one assignment of `forall x | R { a[x] := e; }` is an update of the heap.
    is_heap_update: bool,
}

struct Checker<'a> {
    ctx: &'a ResolverCtx,
    meta: &'a ValidationMeta,
    proof: Option<Proof>,
    diags: Vec<(Span, String)>,
    /// The `forall` statements that have an error for their update of the heap.
    aggregate_updates: Vec<Span>,
}

pub(super) struct LocalityErrors {
    pub diags: Vec<(Span, String)>,
    aggregate_updates: Vec<Span>,
}

impl LocalityErrors {
    /// Does an error of a proof replace this error of the ghost checks?
    pub(super) fn replaces(&self, span: Span, message: &str) -> bool {
        (message == GHOST_CALL && self.diags.iter().any(|(s, _)| *s == span))
            || (message.starts_with("assignment to ")
                && self
                    .aggregate_updates
                    .iter()
                    .any(|s| s.file == span.file && s.start <= span.start && span.end <= s.end))
    }
}

pub(super) fn validate_locality(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
) -> LocalityErrors {
    let mut checker = Checker {
        ctx,
        meta,
        proof: None,
        diags: Vec::new(),
        aggregate_updates: Vec::new(),
    };
    let program = &ctx.program;
    for f in &program.functions {
        if f.is_included || is_inc(pending, f.span) {
            continue;
        }
        let specs = f.requires.iter().chain(&f.ensures).map(|c| &c.expr);
        for e in specs.chain(&f.reads).chain(&f.body) {
            checker.visit_expr(e);
        }
        checker.measures(&f.decreases);
        checker.stmts(f.by_method.iter().flatten());
    }
    for m in &program.methods {
        if m.is_included || is_inc(pending, m.span) {
            continue;
        }
        for c in m.requires.iter().chain(&m.ensures) {
            checker.visit_expr(&c.expr);
        }
        checker.measures(&m.decreases);
        let lemma = match m.kind {
            MethodKind::Lemma => Some("a lemma"),
            MethodKind::LeastLemma => Some("a least lemma"),
            MethodKind::GreatestLemma => Some("a greatest lemma"),
            MethodKind::TwostateLemma => Some("a twostate lemma"),
            MethodKind::Method | MethodKind::Constructor => None,
        };
        if let Some(name) = lemma {
            checker.proof = Some(Proof {
                name,
                declared: None,
                is_heap_update: false,
            });
        }
        checker.stmts(m.body.iter().flatten());
        checker.proof = None;
    }
    for c in &program.classes {
        if !is_inc(pending, c.span) {
            checker.stmts(c.iterator_body.iter().flatten());
        }
    }
    for c in &program.consts {
        if !c.is_included
            && !is_inc(pending, c.span)
            && let Some(init) = &c.init
        {
            checker.visit_expr(init);
        }
    }
    let subsets = program
        .subsets
        .iter()
        .map(|s| (s.span, Some(&s.constraint), &s.witness));
    let newtypes = program
        .newtypes
        .iter()
        .map(|n| (n.span, n.constraint.as_ref(), &n.witness));
    for (span, constraint, witness) in subsets.chain(newtypes) {
        if is_inc(pending, span) {
            continue;
        }
        if let Some(e) = constraint {
            checker.visit_expr(e);
        }
        if let TypedWitness::Expr(e) | TypedWitness::Ghost(e) = witness {
            checker.visit_expr(e);
        }
    }
    LocalityErrors {
        diags: checker.diags,
        aggregate_updates: checker.aggregate_updates,
    }
}

impl Checker<'_> {
    fn stmts<'s>(&mut self, stmts: impl IntoIterator<Item = &'s TypedStmt>) {
        for s in stmts {
            self.visit_stmt(s);
        }
    }

    fn measures(&mut self, measures: &[TypedDecreases]) {
        for d in measures {
            self.visit_decreases(d);
        }
    }

    /// Visits `stmts` as the body of the proof `name`.
    fn enter(&mut self, name: &'static str, stmts: &[TypedStmt], is_heap_update: bool) {
        let outer = self.proof.replace(Proof {
            name,
            declared: Some(HashSet::new()),
            is_heap_update,
        });
        self.stmts(stmts);
        self.proof = outer;
    }

    /// Reports an error when the visited node is in a proof.
    fn report(&mut self, span: Span, message: impl FnOnce(&str) -> String) {
        if let Some(proof) = &self.proof {
            self.diags.push((span, message(proof.name)));
        }
    }

    fn check_local(&mut self, lhs: &TypedAssignLhs) {
        if let TypedAssignLhs::Local(id, _, _, span) = lhs
            && let Some(proof) = &self.proof
            && proof.declared.as_ref().is_some_and(|d| !d.contains(id))
        {
            self.report(*span, |proof| {
                format!("{proof} is not allowed to update a variable it doesn't declare")
            });
        }
    }

    fn check_target(&mut self, lhs: &TypedAssignLhs) {
        self.check_local(lhs);
        if matches!(lhs, TypedAssignLhs::Field { .. })
            && self.proof.as_ref().is_some_and(|p| !p.is_heap_update)
            && assign_lhs_is_ghost(self.ctx, self.meta, &HashSet::new(), lhs)
        {
            self.report(target_token(lhs), |proof| {
                format!("{proof} is not allowed to make heap updates")
            });
        }
    }

    fn check_call(&mut self, token: Span) {
        self.report(token, |proof| {
            format!("in {proof}, calls are allowed only to lemmas")
        });
    }

    fn check_forall(
        &mut self,
        span: Span,
        range: Option<&TypedExpr>,
        ensures: &[TypedExpr],
        body: Option<&[TypedStmt]>,
    ) {
        let heap_update = heap_update_of_forall(ensures, body);
        if heap_update.is_some() && self.proof.is_some() {
            self.aggregate_updates.push(span);
            self.report(span, |proof| {
                format!("{proof} is not allowed to perform an aggregate heap update")
            });
        }
        for e in range.into_iter().chain(ensures) {
            self.visit_expr(e);
        }
        if let Some(body) = body {
            self.enter("a forall statement", body, heap_update.is_some());
        }
    }

    fn check_loop_frame(&mut self, loop_span: Span) {
        if let Some(token) = self.ctx.loop_frame_tokens.get(&loop_span) {
            self.report(*token, |proof| {
                format!("a loop in {proof} is not allowed to use 'modifies' clauses")
            });
        }
    }
}

impl HirVisitor for Checker<'_> {
    fn visit_var_decl(&mut self, var: &VarDeclHir) {
        if let Some(declared) = self.proof.as_mut().and_then(|p| p.declared.as_mut()) {
            declared.insert(var.id);
        }
    }

    fn visit_expr(&mut self, expr: &TypedExpr) {
        if matches!(
            expr.kind,
            TypedExprKind::NewObject { .. } | TypedExprKind::NewArray { .. }
        ) {
            let is_heap_update = self.proof.as_ref().is_some_and(|p| p.is_heap_update);
            self.report(expr.span, |proof| {
                if is_heap_update {
                    "new allocation not supported in aggregate assignments".to_owned()
                } else {
                    format!("{proof} is not allowed to use 'new'")
                }
            });
            if matches!(
                expr.kind,
                TypedExprKind::NewObject {
                    ctor_id: Some(_),
                    ..
                }
            ) && let Some(token) = self.ctx.call_tokens.get(&expr.span)
            {
                self.check_call(*token);
            }
        }
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        match &stmt.kind {
            TypedStmtKind::Assert {
                expr,
                by_block: Some(by_block),
                ..
            } => {
                self.visit_expr(expr);
                self.enter("a by block", by_block, false);
            }
            TypedStmtKind::MethodCall {
                method,
                receiver,
                prefix_k,
                args,
                outs,
                by_block,
                ..
            } => {
                for lhs in outs {
                    self.check_local(lhs);
                }
                if self
                    .ctx
                    .method(*method)
                    .is_some_and(|m| !is_lemma_kind(m.kind))
                {
                    let token = self.ctx.call_tokens.get(&stmt.span);
                    self.check_call(token.copied().unwrap_or(stmt.span));
                }
                for e in receiver.iter().chain(prefix_k.as_deref()).chain(args) {
                    self.visit_expr(e);
                }
                for lhs in outs {
                    self.visit_assign_lhs(lhs);
                }
                if let Some(by_block) = by_block {
                    self.enter("a by block", by_block, false);
                }
            }
            TypedStmtKind::Calc {
                default_op_k,
                lines,
                ..
            } => {
                if let Some(k) = default_op_k {
                    self.visit_expr(k);
                }
                for line in lines {
                    self.visit_expr(&line.expr);
                    if let Some(k) = &line.op_k {
                        self.visit_expr(k);
                    }
                    for hint in &line.hints {
                        self.enter("a hint", hint, false);
                    }
                }
            }
            TypedStmtKind::Forall {
                range,
                ensures,
                body,
                ..
            } => {
                self.check_forall(stmt.span, range.as_ref(), ensures, body.as_deref());
            }
            TypedStmtKind::Assign { lhs, rhs } => {
                for l in lhs {
                    self.check_target(l);
                    self.visit_assign_lhs(l);
                }
                for r in rhs {
                    if let TypedAssignRhs::Expr(e) = r {
                        self.visit_expr(e);
                    }
                }
            }
            TypedStmtKind::AssignSuchThat { lhs, .. } => {
                for l in lhs {
                    self.check_local(l);
                }
                walk_stmt(self, stmt);
            }
            TypedStmtKind::While { .. } | TypedStmtKind::For { .. } => {
                self.check_loop_frame(stmt.span);
                walk_stmt(self, stmt);
            }
            TypedStmtKind::Block(_) if self.ctx.modify_spans.contains(&stmt.span) => {
                self.report(stmt.span, |proof| {
                    format!("a modify statement is not allowed in {proof}")
                });
                walk_stmt(self, stmt);
            }
            _ => walk_stmt(self, stmt),
        }
    }
}

/// The assignment of a `forall` statement that updates the heap, as in `forall x | R { a[x] := e; }`.
pub(super) fn heap_update_of_forall<'s>(
    ensures: &[TypedExpr],
    body: Option<&'s [TypedStmt]>,
) -> Option<&'s TypedAssignLhs> {
    match single_stmt(body?)? {
        TypedStmtKind::Assign { lhs, .. } if ensures.is_empty() => match lhs.as_slice() {
            [target] => Some(target),
            _ => None,
        },
        _ => None,
    }
}

/// The statement of a body that has only one, also when it is in a block.
fn single_stmt(body: &[TypedStmt]) -> Option<&TypedStmtKind> {
    match body {
        [
            TypedStmt {
                kind: TypedStmtKind::Block(inner),
                ..
            },
        ] => single_stmt(inner),
        [stmt] => Some(&stmt.kind),
        _ => None,
    }
}
