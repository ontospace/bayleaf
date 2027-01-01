//! The printable pre-type of an integer expression in Dafny's refreshed type system.
//!
//! Pre-type inference erases the constraints of a subset declaration, but a proxy
//! bound to a transparent synonym retains that synonym. Converting a resolved
//! pre-type back to a type recovers the constraints hidden behind the synonym.
//! The semantic `Ty` used for representation and assignability already expands
//! synonyms, so retain this part of pre-type inference separately.

use std::collections::{HashMap, HashSet};

use bayleaf_core::Span;
use bayleaf_syntax::{BinOp, UnOp};

use crate::model::hir::{TypedExpr, TypedExprKind};
use crate::model::types::{LocalId, Ty};

use super::written_types::Shape;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Head {
    Int,
    NatSynonym,
}

impl Head {
    pub(super) fn from_shape(shape: &Shape) -> Self {
        if shape.ty == Ty::Nat && shape.def.is_some() {
            Self::NatSynonym
        } else {
            Self::Int
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum PreType {
    Fixed(Head),
    Proxy(usize),
}

type Bound = (PreType, PreType);

#[derive(Default)]
pub(super) struct NatSynonyms {
    pub(super) checks: HashSet<Span>,
    pub(super) binders: HashMap<LocalId, Ty>,
}

#[derive(Default)]
pub(super) struct NumericPretypes {
    types: Vec<Option<Head>>,
    bounds: Vec<Bound>,
    guarded: Vec<Guard>,
    defaults: Vec<PreType>,
    values: HashMap<Span, PreType>,
    locals: HashMap<LocalId, PreType>,
    implicit_binders: HashSet<LocalId>,
    checks: Vec<(Span, PreType)>,
}

enum Guard {
    Compatible(PreType, PreType),
    CommonSupertype(PreType, PreType),
}

impl NumericPretypes {
    pub(super) fn applies(ty: &Ty) -> bool {
        matches!(ty.unwrap_ghost(), Ty::Int | Ty::Nat)
    }

    fn proxy(&mut self) -> PreType {
        let next = self.types.len();
        self.types.push(None);
        PreType::Proxy(next)
    }

    fn get(&self, expr: &TypedExpr) -> Option<PreType> {
        self.values.get(&expr.span).copied()
    }

    pub(super) fn declare(&mut self, id: LocalId, head: Option<Head>) {
        if !self.locals.contains_key(&id) {
            let ty = head.map_or_else(|| self.proxy(), PreType::Fixed);
            self.locals.insert(id, ty);
        }
    }

    pub(super) fn note_binder(&mut self, id: LocalId) {
        self.implicit_binders.insert(id);
    }

    pub(super) fn is_binder(&self, id: LocalId) -> bool {
        self.implicit_binders.contains(&id)
    }

    pub(super) fn assign(&mut self, id: LocalId, expr: &TypedExpr) {
        if let (Some(&target), Some(value)) = (self.locals.get(&id), self.get(expr)) {
            self.bounds.push((target, value));
        }
    }

    pub(super) fn expect(&mut self, head: Head, expr: &TypedExpr) {
        if let Some(value) = self.get(expr) {
            self.bounds.push((PreType::Fixed(head), value));
        }
    }

    fn bounds_for(&mut self, parts: impl IntoIterator<Item = PreType>) -> PreType {
        let ty = self.proxy();
        self.bounds.extend(parts.into_iter().map(|part| (ty, part)));
        ty
    }

    fn compare(&mut self, op: BinOp, left: &TypedExpr, right: &TypedExpr) {
        let (Some(left), Some(right)) = (self.get(left), self.get(right)) else {
            return;
        };
        match op {
            BinOp::Eq | BinOp::Neq => self.guarded.push(Guard::Compatible(left, right)),
            BinOp::Lt | BinOp::Gt => self.guarded.push(Guard::CommonSupertype(left, right)),
            BinOp::Le | BinOp::Ge => {
                self.bounds_for([left, right]);
            }
            _ => {}
        }
    }

    pub(super) fn expression(&mut self, expr: &TypedExpr, head: Head, signed: bool) {
        if let TypedExprKind::Binary { op, left, right } = &expr.kind {
            self.compare(*op, left, right);
        } else if let TypedExprKind::ChainedRel { first, ops } = &expr.kind {
            let mut left = first.as_ref();
            for (op, right) in ops {
                self.compare(*op, left, right);
                left = right;
            }
        }
        if !Self::applies(&expr.ty) {
            return;
        }
        let fixed = PreType::Fixed(head);
        let mut check = false;
        let ty = match &expr.kind {
            TypedExprKind::Local(id, _) => self.locals.get(id).copied().unwrap_or(fixed),
            TypedExprKind::IntLit(_) | TypedExprKind::Cardinality(_) => {
                let ty = self.proxy();
                self.defaults.push(ty);
                // A signed literal has one check on the complete value.
                check = !signed;
                ty
            }
            TypedExprKind::Unary {
                op: UnOp::Neg,
                expr,
            } => {
                check = true;
                self.bounds_for(self.get(expr))
            }
            TypedExprKind::Binary {
                op: op @ (BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod),
                left,
                right,
            } => {
                let left = self.get(left);
                let right = self.get(right);
                check = true;
                if *op == BinOp::Sub {
                    // The right-hand bound in Dafny is delayed because map subtraction
                    // allows operands with different heads. Its left-hand bound is immediate.
                    if let (Some(left), Some(right)) = (left, right) {
                        self.guarded.push(Guard::Compatible(left, right));
                    }
                    self.bounds_for(left)
                } else {
                    self.bounds_for(left.into_iter().chain(right))
                }
            }
            TypedExprKind::If {
                then_branch,
                else_branch,
                ..
            } => self.bounds_for(
                [self.get(then_branch), self.get(else_branch)]
                    .into_iter()
                    .flatten(),
            ),
            TypedExprKind::Match { cases, .. } => {
                let parts: Vec<_> = cases
                    .iter()
                    .filter_map(|case| self.get(&case.body))
                    .collect();
                self.bounds_for(parts)
            }
            TypedExprKind::Old { expr, .. }
            | TypedExprKind::Let { body: expr, .. }
            | TypedExprKind::StmtExpr { expr, .. } => self.get(expr).unwrap_or(fixed),
            _ => fixed,
        };
        self.values.insert(expr.span, ty);
        if check {
            self.checks.push((expr.span, ty));
        }
    }

    fn head(&self, ty: PreType) -> Option<Head> {
        match ty {
            PreType::Fixed(head) => Some(head),
            PreType::Proxy(id) => self.types[id],
        }
    }

    fn apply_bounds(&mut self) -> bool {
        let mut assignments = Vec::new();
        for (supertype, subtype) in std::mem::take(&mut self.bounds) {
            match (self.head(supertype), self.head(subtype)) {
                (Some(head), None) => assignments.push((subtype, head)),
                (None, Some(head)) => assignments.push((supertype, head)),
                (None, None) => self.bounds.push((supertype, subtype)),
                (Some(_), Some(_)) => {}
            }
        }
        for (ty, head) in &assignments {
            if let PreType::Proxy(id) = ty {
                // Dafny processes the equality queue in insertion order. A type
                // already set has the same integer representation, even if a
                // later bound uses another name for it.
                self.types[*id].get_or_insert(*head);
            }
        }
        !assignments.is_empty()
    }

    fn apply_guards(&mut self) -> bool {
        let mut changed = false;
        for guard in std::mem::take(&mut self.guarded) {
            let (left, right) = match guard {
                Guard::Compatible(left, right) | Guard::CommonSupertype(left, right) => {
                    (left, right)
                }
            };
            if self.head(left).is_none() && self.head(right).is_none() {
                self.guarded.push(guard);
                continue;
            }
            match guard {
                Guard::Compatible(..) => self.bounds.push((left, right)),
                Guard::CommonSupertype(..) => {
                    self.bounds_for([left, right]);
                }
            }
            changed = true;
        }
        changed
    }

    pub(super) fn finish(mut self, synonyms: &mut NatSynonyms) {
        while self.apply_bounds() | self.apply_guards() {}
        for ty in std::mem::take(&mut self.defaults) {
            if let PreType::Proxy(id) = ty {
                self.types[id].get_or_insert(Head::Int);
            }
        }
        while self.apply_bounds() | self.apply_guards() {}
        synonyms.checks.extend(
            self.checks.iter().filter_map(|(span, ty)| {
                (self.head(*ty) == Some(Head::NatSynonym)).then_some(*span)
            }),
        );
        for &id in &self.implicit_binders {
            if self.locals.get(&id).and_then(|ty| self.head(*ty)) == Some(Head::NatSynonym) {
                synonyms.binders.insert(id, Ty::Nat);
            }
        }
    }
}
