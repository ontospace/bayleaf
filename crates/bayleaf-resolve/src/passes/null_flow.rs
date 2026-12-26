//! Which expressions can have a value of a type with `null`, for the warnings about `null` tests.
//!
//! Dafny infers the type of a variable from all its values. The other passes use the first value,
//! and give a wider type only to the variable that gets a value with `null`, not to a variable
//! that has its type from that one. A warning needs a type that is certain.

use std::collections::{HashMap, HashSet};

use crate::model::hir::{
    ResolvedProgram, TypedAssignLhs, TypedAssignRhs, TypedExpr, TypedExprKind, TypedPattern,
    TypedStmt, TypedStmtKind, TypedVarInit, VarDeclHir,
};
use crate::model::scope::ResolverCtx;
use crate::model::types::{LocalId, Ty};
use crate::model::visitor::{HirVisitor, PatternVars, walk_expr, walk_stmt};

/// The variables without a declared type that can have a value with `null`.
pub struct NullFlow<'a> {
    ctx: &'a ResolverCtx,
    nullable: HashSet<LocalId>,
    /// Variables and the variables from which they get values.
    sources: HashMap<LocalId, HashSet<LocalId>>,
}

impl<'a> NullFlow<'a> {
    #[must_use]
    pub fn new(ctx: &'a ResolverCtx) -> Self {
        let mut flow = Self {
            ctx,
            nullable: HashSet::new(),
            sources: HashMap::new(),
        };
        flow.visit_program(&ctx.program);
        loop {
            let found: Vec<LocalId> = (flow.sources.iter())
                .filter(|(id, sources)| {
                    !flow.nullable.contains(id)
                        && sources.iter().any(|source| flow.nullable.contains(source))
                })
                .map(|(id, _)| *id)
                .collect();
            if found.is_empty() {
                return flow;
            }
            flow.nullable.extend(found);
        }
    }

    /// Is it possible that Dafny infers a type with `null` in the type of `expr`?
    #[must_use]
    pub fn can_be_null(&self, expr: &TypedExpr) -> bool {
        let values = self.values(expr);
        let is_nullable = |id: &LocalId| self.nullable.contains(id);
        values.has_null || values.locals.iter().any(is_nullable)
    }

    fn values(&self, expr: &TypedExpr) -> Values<'a> {
        let mut values = Values {
            ctx: self.ctx,
            has_null: false,
            locals: HashSet::new(),
        };
        values.visit_expr(expr);
        values
    }

    fn visit_program(&mut self, program: &ResolvedProgram) {
        for f in &program.functions {
            let clauses = f.requires.iter().chain(&f.ensures);
            for e in clauses.map(|clause| &clause.expr).chain(&f.body) {
                self.visit_expr(e);
            }
            for stmt in f.by_method.iter().flatten() {
                self.visit_stmt(stmt);
            }
        }
        for m in &program.methods {
            for clause in m.requires.iter().chain(&m.ensures) {
                self.visit_expr(&clause.expr);
            }
            for stmt in m.body.iter().flatten() {
                self.visit_stmt(stmt);
            }
        }
        for class in &program.classes {
            for stmt in class.iterator_body.iter().flatten() {
                self.visit_stmt(stmt);
            }
        }
        for init in program.consts.iter().filter_map(|c| c.init.as_ref()) {
            self.visit_expr(init);
        }
    }

    fn add_values(&mut self, id: LocalId, value: &TypedExpr) {
        let values = self.values(value);
        if values.has_null {
            self.nullable.insert(id);
        }
        self.sources.entry(id).or_default().extend(values.locals);
    }

    fn add_type(&mut self, id: LocalId, ty: &Ty) {
        if has_null(&self.ctx.unifier.resolve(ty)) {
            self.nullable.insert(id);
        }
    }

    fn assign(&mut self, ids: &[Option<LocalId>], rhs: &[TypedAssignRhs]) {
        for (at, id) in ids.iter().enumerate() {
            let Some(id) = id.filter(|id| self.ctx.inferred_locals.contains(id)) else {
                continue;
            };
            // A pattern with more than one variable takes its parts from one value.
            let value = if ids.len() == rhs.len() {
                rhs.get(at)
            } else {
                rhs.first()
            };
            if let Some(TypedAssignRhs::Expr(value)) = value {
                self.add_values(id, value);
            }
        }
    }

    fn bind_pattern(&mut self, pattern: &TypedPattern, value: &TypedExpr) {
        let mut vars = PatternVars(Vec::new());
        vars.visit_pattern(pattern);
        for (id, _) in vars.0 {
            self.add_values(id, value);
        }
    }

    fn bind_in(&mut self, vars: &[VarDeclHir], range: Option<&TypedExpr>) {
        if let Some(range) = range {
            for var in vars {
                self.add_values(var.id, range);
            }
        }
    }
}

fn assigned_local(lhs: &TypedAssignLhs) -> Option<LocalId> {
    match lhs {
        TypedAssignLhs::Local(id, ..) => Some(*id),
        _ => None,
    }
}

impl HirVisitor for NullFlow<'_> {
    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        match &stmt.kind {
            TypedStmtKind::VarDecl { vars, init } => {
                let inferred = |var: &&VarDeclHir| self.ctx.inferred_locals.contains(&var.id);
                let known: Vec<_> = vars.iter().filter(inferred).collect();
                for var in known {
                    self.add_type(var.id, &var.ty);
                }
                let ids: Vec<_> = vars.iter().map(|var| Some(var.id)).collect();
                match init {
                    Some(TypedVarInit::Assign(rhs)) => self.assign(&ids, rhs),
                    Some(TypedVarInit::SuchThat { predicate, .. }) => {
                        self.bind_in(vars, Some(predicate));
                    }
                    None => {}
                }
            }
            TypedStmtKind::Assign { lhs, rhs } => {
                let ids: Vec<_> = lhs.iter().map(assigned_local).collect();
                self.assign(&ids, rhs);
            }
            TypedStmtKind::MethodCall {
                method,
                type_args,
                receiver,
                args,
                outs,
                ..
            } => {
                let is_inferred = |id: &LocalId| self.ctx.inferred_locals.contains(id);
                let ids: Vec<_> = (outs.iter().filter_map(assigned_local))
                    .filter(is_inferred)
                    .collect();
                for id in ids {
                    let returns = self.ctx.method(*method).map(|m| &m.returns);
                    for out in returns.into_iter().flatten() {
                        self.add_type(id, &out.ty);
                    }
                    let generic_args = args.iter().filter(|_| !type_args.is_empty());
                    let owner = receiver.iter().filter(|e| has_type_args(&e.ty));
                    for value in generic_args.chain(owner) {
                        self.add_values(id, value);
                    }
                }
            }
            TypedStmtKind::Match { scrutinee, cases } => {
                for case in cases {
                    self.bind_pattern(&case.pattern, scrutinee);
                }
            }
            TypedStmtKind::Forall { binders, range, .. } => self.bind_in(binders, range.as_ref()),
            _ => {}
        }
        walk_stmt(self, stmt);
    }

    fn visit_expr(&mut self, expr: &TypedExpr) {
        match &expr.kind {
            TypedExprKind::Let { vars, rhs, .. } => {
                for (at, var) in vars.iter().enumerate() {
                    if let Some(value) = rhs.get(at).or_else(|| rhs.first()) {
                        self.add_values(var.id, value);
                    }
                }
            }
            TypedExprKind::Match { scrutinee, cases } => {
                for case in cases {
                    self.bind_pattern(&case.pattern, scrutinee);
                }
            }
            TypedExprKind::Quantifier { binders, range, .. }
            | TypedExprKind::SetComprehension { binders, range, .. } => {
                self.bind_in(binders, range.as_deref());
            }
            _ => {}
        }
        walk_expr(self, expr);
    }
}

/// The values that an expression can have: the variables among them, and whether one of the others
/// has `null` in its type.
struct Values<'a> {
    ctx: &'a ResolverCtx,
    has_null: bool,
    locals: HashSet<LocalId>,
}

impl HirVisitor for Values<'_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        match &expr.kind {
            TypedExprKind::Null => self.has_null = true,
            // A cast has the type that it names.
            TypedExprKind::Cast { .. } => {}
            TypedExprKind::Local(id, _) => {
                self.has_null |= has_null(&self.ctx.unifier.resolve(&expr.ty));
                self.locals.insert(*id);
            }
            TypedExprKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                self.visit_expr(then_branch);
                self.visit_expr(else_branch);
            }
            TypedExprKind::StmtExpr { expr: value, .. }
            | TypedExprKind::Let { body: value, .. } => self.visit_expr(value),
            TypedExprKind::Match { cases, .. } => {
                for case in cases {
                    self.visit_expr(&case.body);
                }
            }
            // The declaration of the member gives the type, except its type parameters.
            TypedExprKind::FieldRead { receiver, .. } => {
                self.has_null |= has_null(&self.ctx.unifier.resolve(&expr.ty));
                if has_type_args(&receiver.ty) {
                    self.visit_expr(receiver);
                }
            }
            TypedExprKind::FunctionCall {
                type_args,
                receiver,
                args,
                ..
            } => {
                self.has_null |= has_null(&self.ctx.unifier.resolve(&expr.ty));
                let generic_args = args.iter().filter(|_| !type_args.is_empty());
                let owner = receiver.iter().filter(|e| has_type_args(&e.ty));
                for value in generic_args.chain(owner.map(AsRef::as_ref)) {
                    self.visit_expr(value);
                }
            }
            _ => {
                self.has_null |= has_null(&self.ctx.unifier.resolve(&expr.ty));
                walk_expr(self, expr);
            }
        }
    }

    fn visit_stmt(&mut self, _: &TypedStmt) {}
}

fn has_type_args(ty: &Ty) -> bool {
    !matches!(ty, Ty::Class { args, .. } | Ty::Trait { args, .. } | Ty::Datatype { args, .. }
        if args.is_empty())
}

/// Has the type, or a type in it, the value `null`?
fn has_null(ty: &Ty) -> bool {
    if let Ty::Class { nullable: true, .. }
    | Ty::Trait { nullable: true, .. }
    | Ty::Array { nullable: true, .. }
    | Ty::Object { nullable: true } = ty
    {
        return true;
    }
    let mut found = false;
    let _ = ty.map_children(&mut |child| {
        found |= has_null(child);
        Ty::Error
    });
    found
}
