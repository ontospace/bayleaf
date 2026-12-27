//! The types that the later operands of an operator give to local variables in the old type system.
//!
//! The operands of an operator have one common type. Dafny reads them from left to right. The first
//! operand with a known type, such as `n: int` in `i > n`, decides the common type, and each variable
//! before it, here `i`, gets that type immediately. The values of the variable then have no effect.

use std::collections::{HashMap, HashSet};

use crate::model::hir::{
    TypedAssignLhs, TypedAssignRhs, TypedExpr, TypedExprKind, TypedStmt, TypedStmtKind,
};
use crate::model::scope::{LocalScope, ResolverCtx};
use crate::model::types::{LocalId, Ty};
use crate::model::visitor::{HirVisitor, walk_expr, walk_stmt};
use crate::passes::mismatch::has_no_other_type;
use bayleaf_syntax::BinOp;

/// What an expression says about the common type of the operands.
enum Operand {
    Known(Ty),
    /// The variables that have this type, each one below a number of displays.
    Open(Vec<(LocalId, usize)>),
}

pub struct FirstOperands<'a> {
    ctx: &'a ResolverCtx,
    scope: &'a LocalScope,
    /// The variables with a type that comes from an operator.
    pub types: HashMap<LocalId, Ty>,
    /// The bound variables that have a value with a declared type before this place.
    assigned: HashSet<LocalId>,
}

impl<'a> FirstOperands<'a> {
    pub fn new(ctx: &'a ResolverCtx, scope: &'a LocalScope) -> Self {
        Self {
            ctx,
            scope,
            types: HashMap::new(),
            assigned: HashSet::new(),
        }
    }

    fn known(&self, ty: &Ty) -> Operand {
        let ty = self.ctx.unifier.resolve(ty);
        let base = ty.unwrap_subset_base();
        if has_no_other_type(&self.ctx.program, base) {
            Operand::Known(base.clone())
        } else {
            Operand::Open(Vec::new())
        }
    }

    fn local(&self, id: LocalId, ty: &Ty) -> Operand {
        if let Some(ty) = self.types.get(&id) {
            return Operand::Known(ty.clone());
        }
        let is_open = self.ctx.open_vars.contains_key(&id)
            || self.ctx.inferred_locals.contains(&id)
                && (self.scope.first_types.get(&id)).is_none_or(|first| {
                    let first_type = self.ctx.unifier.resolve(&first.ty);
                    first.is_number || !has_no_other_type(&self.ctx.program, &first_type)
                });
        if is_open {
            Operand::Open(vec![(id, 0)])
        } else {
            self.known(ty)
        }
    }

    /// Gives the type `ty` to the variables.
    fn force(&mut self, vars: Vec<(LocalId, usize)>, ty: &Ty) {
        for (id, depth) in vars {
            let mut ty = ty;
            for _ in 0..depth {
                match ty {
                    Ty::Seq(elem) | Ty::Set(elem) | Ty::ISet(elem) | Ty::MultiSet(elem) => {
                        ty = elem;
                    }
                    _ => return,
                }
            }
            self.types.entry(id).or_insert_with(|| ty.clone());
        }
    }

    fn common<'e>(&mut self, operands: impl IntoIterator<Item = &'e TypedExpr>) -> Operand {
        let mut vars = Vec::new();
        let mut known = None;
        for operand in operands {
            match self.operand(operand) {
                _ if known.is_some() => {}
                Operand::Open(more) => vars.extend(more),
                Operand::Known(ty) => {
                    self.force(std::mem::take(&mut vars), &ty);
                    known = Some(ty);
                }
            }
        }
        known.map_or(Operand::Open(vars), Operand::Known)
    }

    fn display<'e>(&mut self, elems: impl IntoIterator<Item = &'e TypedExpr>, ty: &Ty) -> Operand {
        match self.common(elems) {
            Operand::Known(_) => self.known(ty),
            Operand::Open(vars) => Operand::Open(
                vars.into_iter()
                    .map(|(id, depth)| (id, depth + 1))
                    .collect(),
            ),
        }
    }

    /// A comparison of two values. For `<` and `>`, Dafny first finds out whether an operand is a
    /// datatype. This gives a bound variable the base type of its values up to here.
    fn comparison(&mut self, op: BinOp, left: &TypedExpr, right: &TypedExpr) {
        self.common([left, right]);
        let operands: &[&TypedExpr] = match op {
            BinOp::Lt => &[left],
            BinOp::Gt => &[left, right],
            _ => &[],
        };
        for operand in operands {
            if let TypedExprKind::Local(id, _) = &operand.kind
                && self.assigned.contains(id)
            {
                let ty = self.ctx.unifier.resolve(&operand.ty);
                self.force(vec![(*id, 0)], ty.unwrap_subset_base());
            }
        }
    }

    fn operand(&mut self, expr: &TypedExpr) -> Operand {
        match &expr.kind {
            TypedExprKind::Local(id, _) => self.local(*id, &expr.ty),
            TypedExprKind::IntLit(_) | TypedExprKind::RealLit(_) => Operand::Open(Vec::new()),
            TypedExprKind::Unary { expr: inner, .. } if expr.ty != Ty::Bool => self.operand(inner),
            TypedExprKind::Binary { op, left, right } => match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => {
                    self.common([&**left, &**right])
                }
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    self.comparison(*op, left, right);
                    self.known(&expr.ty)
                }
                _ => {
                    walk_expr(self, expr);
                    self.known(&expr.ty)
                }
            },
            TypedExprKind::ChainedRel { first, ops } => {
                let mut left: &TypedExpr = first;
                for (op, right) in ops {
                    match op {
                        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                            self.comparison(*op, left, right);
                        }
                        _ => {
                            self.visit_expr(left);
                            self.visit_expr(right);
                        }
                    }
                    left = right;
                }
                self.known(&expr.ty)
            }
            TypedExprKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                self.visit_expr(cond);
                self.common([&**then_branch, &**else_branch])
            }
            TypedExprKind::Match { scrutinee, cases } => {
                self.visit_expr(scrutinee);
                self.common(cases.iter().map(|case| &case.body))
            }
            TypedExprKind::SeqDisplay(elems)
            | TypedExprKind::SetDisplay { elems, .. }
            | TypedExprKind::MultiSetDisplay(elems) => self.display(elems, &expr.ty),
            TypedExprKind::MapDisplay { entries, .. } => {
                self.common(entries.iter().map(|(key, _)| key));
                self.common(entries.iter().map(|(_, value)| value));
                Operand::Open(Vec::new())
            }
            _ => {
                walk_expr(self, expr);
                self.known(&expr.ty)
            }
        }
    }
}

impl HirVisitor for FirstOperands<'_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        self.operand(expr);
    }

    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        walk_stmt(self, stmt);
        if let TypedStmtKind::Assign {
            lhs: targets,
            rhs: values,
        } = &stmt.kind
        {
            for (target, value) in targets.iter().zip(values) {
                if let (TypedAssignLhs::Local(id, ..), TypedAssignRhs::Expr(_)) = (target, value)
                    && self.ctx.open_vars.contains_key(id)
                {
                    self.assigned.insert(*id);
                }
            }
        }
    }
}
