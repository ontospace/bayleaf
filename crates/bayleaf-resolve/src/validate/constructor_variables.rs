//! Report unresolved constructor and collection arguments in Dafny's
//! pre-type allocation order. Constructors and displays share proxies.

use super::visitor::{HirVisitor, walk_expr};
use crate::model::hir::{TypedExpr, TypedExprKind, VarDeclHir};
use crate::model::scope::ResolverCtx;
use crate::model::types::{DefId, Ty};
use bayleaf_core::Span;
use bayleaf_syntax::BinOp;
use std::collections::{HashMap, HashSet};

pub(super) fn errors(
    ctx: &ResolverCtx,
    mut unresolved: HashSet<Span>,
    mut reported: HashSet<u32>,
) -> Vec<(Span, String)> {
    if unresolved.is_empty() && ctx.open_displays.is_empty() {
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
    members.extend(program.subsets.iter().map(|s| (s.id, &s.module_path)));
    members.extend(program.newtypes.iter().map(|t| (t.id, &t.module_path)));
    members.extend(program.datatypes.iter().map(|d| (d.id, &d.module_path)));
    members.extend(
        program
            .classes
            .iter()
            .filter(|c| c.is_iterator)
            .map(|c| (c.id, &c.module_path)),
    );
    members.sort_unstable_by_key(|(id, _)| *id);
    for (id, module) in members {
        let mut names = Names {
            ctx,
            unresolved: &mut unresolved,
            reported: &mut reported,
            next: next.entry(module).or_default(),
            errors: &mut errors,
            displays: Vec::new(),
            numbers: HashMap::new(),
            delayed: HashMap::new(),
        };
        names.visit_member(id);
        names.report_displays();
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
    displays: Vec<(Span, Ty)>,
    numbers: HashMap<u32, u32>,
    delayed: HashMap<u32, u32>,
}

impl Names<'_> {
    fn visit_member(&mut self, id: DefId) {
        let ctx = self.ctx;
        if let Some(f) = ctx.function(id) {
            // The pre-type resolver processes function decreases after
            // ensures but before the body. On methods they precede ensures.
            for e in f
                .requires
                .iter()
                .map(|c| &c.expr)
                .chain(&f.reads)
                .chain(f.ensures.iter().map(|c| &c.expr))
            {
                self.visit_expr(e);
            }
            for d in &f.decreases {
                self.visit_decreases(d);
            }
            if let Some(e) = &f.body {
                self.visit_expr(e);
            }
            for s in f.by_method.iter().flatten() {
                self.visit_stmt(s);
            }
        } else if let Some(m) = ctx.method(id) {
            for e in m
                .requires
                .iter()
                .map(|c| &c.expr)
                .chain(&m.reads)
                .chain(&m.modifies)
            {
                self.visit_expr(e);
            }
            for d in &m.decreases {
                self.visit_decreases(d);
            }
            for c in &m.ensures {
                self.visit_expr(&c.expr);
            }
            for s in m.body.iter().flatten() {
                self.visit_stmt(s);
            }
        } else if let Some(init) = ctx.const_decl(id).and_then(|c| c.init.as_ref()) {
            self.visit_expr(init);
        } else if let Some(s) = ctx.subset(id) {
            self.visit_expr(&s.constraint);
            if let Some(witness) = s.witness.expr() {
                self.visit_expr(witness);
            }
        } else if let Some(t) = ctx.newtype(id) {
            for e in t.constraint.iter().chain(t.witness.expr()) {
                self.visit_expr(e);
            }
        } else if let Some(d) = ctx.datatype(id) {
            for e in d
                .ctors
                .iter()
                .flat_map(|c| &c.params)
                .filter_map(|p| p.default.as_deref())
            {
                self.visit_expr(e);
            }
        } else if let Some(c) = ctx.class_decl(id) {
            for stmt in c.iterator_body.iter().flatten() {
                self.visit_stmt(stmt);
            }
        }
    }

    /// Display heads get default advice first. A collection returned by
    /// an operator instead gets its head from operand constraints. When
    /// that result is used as an operand, its element bounds are equated
    /// after direct display bounds (PreTypeConstraints.TryEquateBounds).
    fn operand(&mut self, operand: &TypedExpr) {
        self.visit_expr(operand);
        if !self.numbers.is_empty() && matches!(operand.kind, TypedExprKind::Binary { .. }) {
            let ty = self.ctx.unifier.resolve(&operand.ty);
            ty.for_each_child(&mut |arg| {
                if let Ty::Proxy(id) = arg
                    && let Some(n) = self.numbers.get(id)
                {
                    self.delayed.insert(*id, *n);
                }
            });
        }
    }

    fn display(&mut self, expr: &TypedExpr, arity: u32) {
        if self.ctx.open_displays.contains(&expr.span) {
            let ty = self.ctx.unifier.resolve(&expr.ty);
            let mut next = *self.next;
            ty.for_each_child(&mut |arg| {
                if let Ty::Proxy(id) = arg {
                    // A common type for multiple displays can refer to
                    // the proxy of a later operand, even at the first use.
                    self.numbers.insert(*id, next);
                }
                next += 1;
            });
            self.displays.push((expr.span, ty));
        }
        *self.next += arity;
    }

    fn report_displays(&mut self) {
        fn rename(ty: &Ty, numbers: &HashMap<u32, u32>) -> Ty {
            if let Ty::Proxy(id) = ty
                && let Some(n) = numbers.get(id)
            {
                return Ty::Proxy(*n);
            }
            ty.map_children(&mut |child| rename(child, numbers))
        }
        self.numbers.extend(self.delayed.drain());
        for (span, ty) in &self.displays {
            let open = self.ctx.unifier.open_variables(ty);
            if open.is_subset(self.reported) {
                continue;
            }
            self.reported.extend(open);
            let of = if self.ctx.type_system_refresh {
                format!(" ('{}')", rename(ty, &self.numbers))
            } else {
                String::new()
            };
            self.errors.push((
                *span,
                format!("the type{of} of this expression is underspecified"),
            ));
        }
    }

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
            E::SetDisplay { .. } | E::SeqDisplay(_) | E::MultiSetDisplay(_) => {
                self.display(expr, 1);
            }
            E::MapDisplay { .. } => self.display(expr, 2),
            _ => {}
        }
        if let E::Binary { left, right, .. } = &expr.kind {
            self.operand(left);
            self.operand(right);
        } else {
            walk_expr(self, expr);
        }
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
