//! Loops and `forall` statements without a body.

use std::collections::{HashMap, HashSet};

use bayleaf_core::Span;

use crate::model::hir::{
    LoopFrame, TypedDecreases, TypedExpr, TypedExprKind, TypedStmt, TypedStmtKind, VarDeclHir,
};
use crate::model::scope::ResolverCtx;
use crate::model::types::{LocalId, Ty};
use crate::model::visitor::{HirVisitor, PatternVars, guard_vars, walk_expr, walk_stmt};

/// Finds the frame of each loop without a body. `passes::warnings` warns about them.
pub(super) fn find_missing_bodies(ctx: &mut ResolverCtx) {
    let mut finder = Finder {
        ctx,
        fixed: HashSet::new(),
        assignable: HashMap::new(),
        loops: HashMap::new(),
    };
    let program = &finder.ctx.program;
    for m in &program.methods {
        finder.assignable.extend(names(&m.returns));
        m.body.iter().flatten().for_each(|s| finder.visit_stmt(s));
    }
    for f in &program.functions {
        finder.assignable.extend(names(&f.return_var));
        f.body.iter().for_each(|e| finder.visit_expr(e));
        f.by_method
            .iter()
            .flatten()
            .for_each(|s| finder.visit_stmt(s));
    }
    for c in &program.classes {
        c.iterator_body
            .iter()
            .flatten()
            .for_each(|s| finder.visit_stmt(s));
    }
    ctx.program.bodyless_loops = finder.loops;
}

fn names<'a>(
    vars: impl IntoIterator<Item = &'a VarDeclHir>,
) -> impl Iterator<Item = (LocalId, String)> {
    vars.into_iter().map(|v| (v.id, v.name.clone()))
}

struct Finder<'a> {
    ctx: &'a ResolverCtx,
    /// The variables of binding guards. They cannot change, but the HIR declares them as locals.
    fixed: HashSet<LocalId>,
    /// The locals and out-parameters.
    assignable: HashMap<LocalId, String>,
    loops: HashMap<Span, LoopFrame>,
}

impl HirVisitor for Finder<'_> {
    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        match &stmt.kind {
            TypedStmtKind::If { then_branch, .. } => {
                self.fixed.extend(guard_vars(then_branch, stmt.span));
            }
            TypedStmtKind::IfCase { cases } => {
                for (_, body, span) in cases {
                    self.fixed.extend(guard_vars(body, *span));
                }
            }
            TypedStmtKind::VarDecl { vars, .. } => {
                let vars = vars.iter().filter(|v| !self.fixed.contains(&v.id));
                self.assignable.extend(names(vars));
            }
            TypedStmtKind::Match { cases, .. } => {
                let mut found = PatternVars(Vec::new());
                for c in cases {
                    found.visit_pattern(&c.pattern);
                }
                self.assignable.extend(found.0);
            }
            TypedStmtKind::While {
                cond,
                invariants,
                decreases,
                modifies,
                body: None,
            } => {
                let specs = invariants.iter().map(|i| &i.expr);
                let exprs = cond.iter().chain(specs).chain(measures(decreases));
                self.add_loop(stmt.span, None, exprs, modifies);
            }
            TypedStmtKind::For {
                var,
                start,
                end,
                invariants,
                decreases,
                modifies,
                body: None,
                ..
            } => {
                let specs = invariants.iter().map(|i| &i.expr);
                let range = std::iter::once(start).chain(end);
                let exprs = range.chain(specs).chain(measures(decreases));
                self.add_loop(stmt.span, Some(var), exprs, modifies);
            }
            _ => {}
        }
        walk_stmt(self, stmt);
    }
}

impl Finder<'_> {
    fn add_loop<'e>(
        &mut self,
        span: Span,
        index: Option<&VarDeclHir>,
        exprs: impl Iterator<Item = &'e TypedExpr>,
        modifies: &[TypedExpr],
    ) {
        let mut reads = LoopReads {
            ctx: self.ctx,
            assignable: &self.assignable,
            in_old: false,
            locals: index.iter().map(|v| v.id).collect(),
            heap: !modifies.is_empty(),
        };
        exprs.for_each(|e| reads.visit_expr(e));
        let LoopReads { locals, heap, .. } = reads;

        // A refining module has a copy of the loop at the same position, with other variables.
        let entry = self.loops.entry(span).or_default();
        entry.locals.extend(locals);
        entry.heap |= heap;
    }
}

fn measures(decreases: &[TypedDecreases]) -> impl Iterator<Item = &TypedExpr> {
    decreases.iter().filter_map(|d| match d {
        TypedDecreases::Expr(e) => Some(e),
        TypedDecreases::Star(_) => None,
    })
}

/// What the expressions of a loop read, as `FreeVariablesUtil.ComputeFreeVariables` finds it.
struct LoopReads<'a> {
    ctx: &'a ResolverCtx,
    assignable: &'a HashMap<LocalId, String>,
    in_old: bool,
    /// In the order of the first use.
    locals: Vec<LocalId>,
    heap: bool,
}

impl HirVisitor for LoopReads<'_> {
    // The statement part of a statement expression does not count.
    fn visit_stmt(&mut self, _: &TypedStmt) {}

    fn visit_expr(&mut self, expr: &TypedExpr) {
        let reads_heap = match &expr.kind {
            TypedExprKind::Local(id, _) => {
                if self.assignable.contains_key(id) && !self.locals.contains(id) {
                    self.locals.push(*id);
                }
                false
            }
            TypedExprKind::Old { expr: inner, .. } => {
                let outer = std::mem::replace(&mut self.in_old, true);
                self.visit_expr(inner);
                self.in_old = outer;
                return;
            }
            TypedExprKind::FieldRead {
                receiver, field, ..
            } => !self.is_immutable_field(&receiver.ty, field),
            TypedExprKind::Index { receiver, .. } | TypedExprKind::Slice { receiver, .. } => {
                matches!(receiver.ty.unwrap_subset_base(), Ty::Array { .. })
            }
            TypedExprKind::FunctionCall { func, .. } => self
                .ctx
                .function(*func)
                .is_some_and(|f| f.reads_star || !f.reads.is_empty()),
            TypedExprKind::Apply { .. }
            | TypedExprKind::ArrowRequires { .. }
            | TypedExprKind::ArrowReads { .. }
            | TypedExprKind::Allocated(_)
            | TypedExprKind::Unchanged { .. } => true,
            _ => false,
        };
        self.heap |= reads_heap && !self.in_old;
        walk_expr(self, expr);
    }
}

impl LoopReads<'_> {
    fn is_immutable_field(&self, receiver: &Ty, field: &str) -> bool {
        let Ty::Class { id, .. } = receiver.unwrap_subset_base() else {
            return false;
        };
        let class = self.ctx.program.classes.iter().find(|c| c.id == *id);
        class.is_some_and(|c| c.immutable_fields.iter().any(|f| f == field))
    }
}
