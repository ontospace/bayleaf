//! Loops and `forall` statements without a body.

use std::collections::{HashMap, HashSet};

use bayleaf_core::Span;

use super::visitor::{HirVisitor, walk_expr, walk_pattern, walk_stmt};
use crate::model::hir::{
    LoopFrame, TypedDecreases, TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind,
    TypedVarInit, VarDeclHir,
};
use crate::model::scope::ResolverCtx;
use crate::model::types::{LocalId, Ty};

/// Finds the frame of each loop without a body, and warns about the missing bodies.
pub(super) fn find_missing_bodies(ctx: &mut ResolverCtx) {
    let mut finder = Finder {
        ctx,
        fixed: HashSet::new(),
        assignable: HashMap::new(),
        loops: HashMap::new(),
        warnings: Vec::new(),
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
    let Finder {
        loops, warnings, ..
    } = finder;
    ctx.program.bodyless_loops = loops;
    for (span, message) in warnings {
        ctx.warning(span, message);
    }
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
    warnings: Vec<(Span, String)>,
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
            TypedStmtKind::Forall {
                body: None,
                binders,
                ensures,
                ..
            } => {
                if ensures.is_empty() && !binders.is_empty() {
                    self.warnings.push((
                        stmt.span,
                        "the conclusion of the body of this forall statement will not be known outside the forall statement; consider using an 'ensures' clause".to_owned(),
                    ));
                }
                self.warnings
                    .push((stmt.span, "this forall statement has no body".to_owned()));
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

        let frame: Vec<&str> = locals
            .iter()
            .filter_map(|id| match index {
                Some(v) if v.id == *id => Some(v.name.as_str()),
                _ => self.assignable.get(id).map(String::as_str),
            })
            .chain(heap.then_some("$Heap"))
            .collect();
        let detail = if frame.is_empty() {
            String::new()
        } else {
            format!(" (loop frame: {})", frame.join(", "))
        };
        let mut shown = span;
        if index.is_none() {
            // Dafny underlines only the keyword of a `while` loop.
            shown.end = span.end.min(span.start + 5);
        }
        self.warnings
            .push((shown, format!("this loop has no body{detail}")));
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

/// The variables of `if x :| P { body }`, which resolution declares at the start of `body`.
fn guard_vars(body: &[TypedStmt], guard: Span) -> impl Iterator<Item = LocalId> {
    let vars = match body.first() {
        Some(TypedStmt {
            kind:
                TypedStmtKind::VarDecl {
                    vars,
                    init: Some(TypedVarInit::SuchThat { .. }),
                },
            span,
        }) if *span == guard => vars.as_slice(),
        _ => &[],
    };
    vars.iter().map(|v| v.id)
}

struct PatternVars(Vec<(LocalId, String)>);

impl HirVisitor for PatternVars {
    fn visit_pattern(&mut self, pat: &TypedPattern) {
        walk_pattern(self, pat);
    }

    fn visit_var_decl(&mut self, var: &VarDeclHir) {
        self.0.push((var.id, var.name.clone()));
    }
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
