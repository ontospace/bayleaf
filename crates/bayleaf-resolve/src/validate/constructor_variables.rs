//! Check open datatype constructor arguments after type inference. Rank
//! comparisons permit different types and cannot infer these arguments.

use super::visitor::{HirVisitor, walk_expr};
use crate::model::hir::{TypedExpr, TypedExprKind, VarDeclHir};
use crate::model::scope::ResolverCtx;
use crate::model::types::Ty;
use crate::model::visitor::{walk_function, walk_method};
use bayleaf_core::Span;
use bayleaf_syntax::BinOp;
use std::collections::{HashMap, HashSet};

pub(super) fn errors(
    ctx: &ResolverCtx,
    mut unresolved: HashSet<Span>,
    mut reported: HashSet<u32>,
) -> Vec<(Span, String)> {
    if unresolved.is_empty() {
        return Vec::new();
    }
    let mut errors = Vec::new();
    let mut next = HashMap::new();
    let program = &ctx.program;
    let mut members: Vec<_> = program
        .functions
        .iter()
        .filter(|f| !f.is_included)
        .map(|f| (f.id, &f.module_path))
        .chain(
            program
                .methods
                .iter()
                .filter(|m| !m.is_included)
                .map(|m| (m.id, &m.module_path)),
        )
        .chain(
            program
                .consts
                .iter()
                .filter(|c| !c.is_included)
                .map(|c| (c.id, &c.module_path)),
        )
        .collect();
    members.sort_unstable_by_key(|(id, _)| *id);
    for (id, module) in members {
        let mut names = Names {
            ctx,
            unresolved: &mut unresolved,
            reported: &mut reported,
            next: next.entry(module).or_default(),
            errors: &mut errors,
        };
        if let Some(f) = ctx.function(id) {
            walk_function(&mut names, f);
            for s in f.by_method.iter().flatten() {
                names.visit_stmt(s);
            }
        } else if let Some(m) = ctx.method(id) {
            walk_method(&mut names, m);
        } else if let Some(init) = ctx.const_decl(id).and_then(|c| c.init.as_ref()) {
            names.visit_expr(init);
        }
    }
    errors
}

/// Dafny prints pre-type proxy numbers in module order. Its resolver allocates
/// a result proxy even when the native unifier already knows a boolean result.
/// This walk is only for diagnostics once inference has found an open operand.
struct Names<'a> {
    ctx: &'a ResolverCtx,
    unresolved: &'a mut HashSet<Span>,
    reported: &'a mut HashSet<u32>,
    next: &'a mut u32,
    errors: &'a mut Vec<(Span, String)>,
}

impl Names<'_> {
    fn constructor(&mut self, expr: &TypedExpr, args: &[Ty]) {
        let mut ty = self.ctx.unifier.resolve(&expr.ty);
        let report = self.unresolved.remove(&expr.span)
            && !self
                .ctx
                .unifier
                .open_variables(&ty)
                .is_subset(self.reported);
        for (i, arg) in args.iter().enumerate() {
            if matches!(arg, Ty::Proxy(_)) {
                if let Ty::Datatype { args, .. } = &mut ty
                    && let Some(slot @ Ty::Proxy(_)) = args.get_mut(i)
                {
                    *slot = Ty::Proxy(*self.next);
                }
                *self.next += 1;
            }
        }
        if report {
            self.reported
                .extend(self.ctx.unifier.open_variables(&expr.ty));
            let of = if self.ctx.type_system_refresh {
                format!(" ('{ty}')")
            } else {
                String::new()
            };
            self.errors.push((
                expr.span,
                format!("the type{of} of this expression is underspecified"),
            ));
        }
    }
}

impl HirVisitor for Names<'_> {
    fn visit_var_decl(&mut self, var: &VarDeclHir) {
        if self.ctx.open_vars.contains_key(&var.id) || self.ctx.inferred_locals.contains(&var.id) {
            *self.next += 1;
        }
    }

    fn visit_expr(&mut self, expr: &TypedExpr) {
        use TypedExprKind as E;
        match &expr.kind {
            E::ChainedRel { first, ops } => {
                self.visit_expr(first);
                for (i, (op, right)) in ops.iter().enumerate() {
                    self.visit_expr(right);
                    *self.next +=
                        1 + u32::from(matches!(op, BinOp::Le | BinOp::Ge)) + u32::from(i != 0);
                }
                return;
            }
            E::DatatypeCtor { type_args, .. } => self.constructor(expr, type_args),
            E::FunctionCall { type_args, .. } => {
                *self.next += u32::try_from(type_args.len()).unwrap_or_default();
            }
            E::SetDisplay { .. } | E::SeqDisplay(_) | E::MultiSetDisplay(_) => *self.next += 1,
            E::MapDisplay { .. } => *self.next += 2,
            _ => {}
        }
        walk_expr(self, expr);
        *self.next += match &expr.kind {
            // Non-strict ordering also introduces a common supertype.
            E::Binary {
                op: BinOp::Le | BinOp::Ge | BinOp::Disjoint,
                ..
            } => 2,
            E::BoolLit(_)
            | E::IntLit(_)
            | E::RealLit(_)
            | E::CharLit(..)
            | E::Null
            | E::Binary { .. }
            | E::Quantifier { .. }
            | E::Unary { .. }
            | E::Cardinality(_)
            | E::SetDisplay { .. }
            | E::SeqDisplay(_)
            | E::MultiSetDisplay(_)
            | E::MapDisplay { .. }
            | E::Index { .. }
            | E::Slice { .. }
            | E::If { .. } => 1,
            _ => 0,
        };
    }
}
