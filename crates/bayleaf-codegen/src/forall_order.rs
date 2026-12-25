//! Dafny's rule for the `forall` statements that it can run as a loop of assignments.

use std::collections::HashSet;

use bayleaf_core::Span;
use bayleaf_resolve::hir::{
    TypedAssignLhs, TypedAssignRhs, TypedExpr, TypedExprKind, TypedStmt, TypedStmtKind,
    TypedVarInit, VarDeclHir,
};
use bayleaf_resolve::types::{DefId, LocalId, Ty};
use bayleaf_resolve::validate::visitor::{HirVisitor, walk_expr, walk_stmt};
use bayleaf_syntax::ArrowKind;

use crate::dast::CompiledProgram;
use crate::target_limits::has_declared_type;

/// The assignment `lhs := rhs` in `forall binders | range { lhs := rhs; }`.
pub struct ForallAssignment<'a> {
    binders: &'a [VarDeclHir],
    range: Option<&'a TypedExpr>,
    lhs: &'a TypedAssignLhs,
    rhs: &'a TypedExpr,
}

/// Finds the assignment in the body of a `forall` statement with bound variables.
#[must_use]
pub fn forall_assignment<'a>(
    binders: &'a [VarDeclHir],
    range: Option<&'a TypedExpr>,
    body: &'a [TypedStmt],
) -> Option<ForallAssignment<'a>> {
    let [stmt] = body else {
        return None;
    };
    match &stmt.kind {
        TypedStmtKind::Block(body) => forall_assignment(binders, range, body),
        TypedStmtKind::Assign { lhs, rhs } => match (lhs.as_slice(), rhs.as_slice()) {
            ([lhs], [TypedAssignRhs::Expr(rhs)]) if !binders.is_empty() => Some(ForallAssignment {
                binders,
                range,
                lhs,
                rhs,
            }),
            _ => None,
        },
        _ => None,
    }
}

/// Whether a function comes from a lambda expression that reads nothing. The resolver gives each
/// lambda expression the type `~>`.
fn is_pure_lambda(cp: &CompiledProgram<'_>, callee: &TypedExpr) -> bool {
    match &callee.kind {
        TypedExprKind::Local(id, _) => {
            let locals = cp.pure_lambdas.get_or_init(|| PureLambdas::find(cp));
            locals.contains(id)
        }
        _ => reads_nothing(callee),
    }
}

fn reads_nothing(expr: &TypedExpr) -> bool {
    matches!(&expr.kind, TypedExprKind::Lambda { reads, reads_star, .. } if reads.is_empty() && !reads_star)
}

/// Finds the variables without a declared type that get such a lambda expression.
struct PureLambdas<'a, 'b> {
    cp: &'b CompiledProgram<'a>,
    found: HashSet<LocalId>,
}

impl<'a, 'b> PureLambdas<'a, 'b> {
    fn find(cp: &'b CompiledProgram<'a>) -> HashSet<LocalId> {
        let mut lambdas = Self {
            cp,
            found: HashSet::new(),
        };
        let methods = cp.program.methods.iter().filter_map(|m| m.body.as_ref());
        let functions = (cp.program.functions.iter()).filter_map(|f| f.by_method.as_ref());
        for stmt in methods.chain(functions).flatten() {
            lambdas.visit_stmt(stmt);
        }
        lambdas.found
    }
}

impl HirVisitor for PureLambdas<'_, '_> {
    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        if let TypedStmtKind::VarDecl {
            vars,
            init: Some(TypedVarInit::Assign(values)),
        } = &stmt.kind
        {
            for (var, value) in vars.iter().zip(values) {
                if let TypedAssignRhs::Expr(value) = value
                    && reads_nothing(value)
                    && !has_declared_type(self.cp, var.span)
                {
                    self.found.insert(var.id);
                }
            }
        }
        walk_stmt(self, stmt);
    }
}

impl ForallAssignment<'_> {
    /// The array and the location of the left side if it is an element of an array with more dimensions.
    #[must_use]
    pub fn array_with_dims_over(&self, limit: usize) -> Option<(&TypedExpr, Span)> {
        match self.lhs {
            TypedAssignLhs::Index {
                receiver,
                indices,
                span,
                ..
            } if indices.len() > limit => Some((receiver.as_ref(), *span)),
            _ => None,
        }
    }

    /// Whether Dafny assigns in the loop. Otherwise it calculates all values before it assigns.
    #[must_use]
    pub fn is_sequential(&self, cp: &CompiledProgram<'_>) -> bool {
        let check = |parts: &[&TypedExpr], is_allowed: &dyn Fn(&TypedExpr) -> bool| {
            let mut check = Check {
                is_allowed,
                passes: true,
            };
            let parts = parts.iter().copied();
            for part in parts.chain(self.range).chain([self.rhs]) {
                check.visit_expr(part);
            }
            check.passes
        };
        let var = match self.binders {
            [var] => Some(var.id),
            _ => None,
        };
        let is_var =
            |e: &TypedExpr| matches!(e.kind, TypedExprKind::Local(id, _) if Some(id) == var);
        let is_pure = |e: &TypedExpr| match &e.kind {
            TypedExprKind::Apply { callee, .. } if is_pure_lambda(cp, callee) => true,
            TypedExprKind::Apply { callee, .. } => !matches!(
                cp.unwrap_ty(&callee.ty),
                Ty::Arrow {
                    kind: ArrowKind::Total,
                    ..
                }
            ),
            _ => true,
        };
        match self.lhs {
            TypedAssignLhs::Index {
                receiver, indices, ..
            } => {
                let mut parts = vec![receiver.as_ref()];
                parts.extend(indices);
                if !check(&parts, &is_pure) {
                    return false;
                }
                if let [index] = indices.as_slice() {
                    let no_array =
                        |e: &TypedExpr| element_access(cp, e).is_none_or(|a| !a.of_array);
                    let only_var = |e: &TypedExpr| {
                        element_access(cp, e).is_none_or(|a| a.index.is_some_and(is_var))
                    };
                    check(&parts, &no_array)
                        || (is_var(index) && check(&[receiver.as_ref()], &only_var))
                } else {
                    check(
                        &parts,
                        &|e| !matches!(&e.kind, TypedExprKind::Index { indices, .. } if indices.len() > 1),
                    )
                }
            }
            TypedAssignLhs::Field {
                receiver,
                owner,
                field,
                ..
            } => {
                let object = |e: &TypedExpr| field_object(e, *owner, field).cloned();
                let parts = [receiver.as_ref()];
                check(&parts, &is_pure)
                    && (check(&parts, &|e| object(e).is_none())
                        || (is_var(receiver)
                            && check(&[], &|e| object(e).is_none_or(|object| is_var(&object)))))
            }
            TypedAssignLhs::Local(..) => true,
        }
    }
}

struct ElementAccess<'a> {
    of_array: bool,
    /// `None` for a slice.
    index: Option<&'a TypedExpr>,
}

/// Splits `s[i]` and `s[a..b]`, where `s` is a sequence, a map, a multiset or an array.
fn element_access<'a>(cp: &CompiledProgram<'_>, e: &'a TypedExpr) -> Option<ElementAccess<'a>> {
    let (receiver, index) = match &e.kind {
        TypedExprKind::Index { receiver, indices } => match indices.as_slice() {
            [index] => (receiver, Some(index)),
            _ => return None,
        },
        TypedExprKind::Slice { receiver, .. } => (receiver, None),
        _ => return None,
    };
    let of_array = matches!(cp.unwrap_ty(&receiver.ty), Ty::Array { .. });
    Some(ElementAccess { of_array, index })
}

/// The object of `object.field`.
fn field_object<'a>(e: &'a TypedExpr, owner: Option<DefId>, name: &str) -> Option<&'a TypedExpr> {
    match &e.kind {
        TypedExprKind::FieldRead {
            receiver,
            owner: of,
            field,
        } if field == name && *of == owner => Some(receiver),
        _ => None,
    }
}

struct Check<'c> {
    is_allowed: &'c dyn Fn(&TypedExpr) -> bool,
    passes: bool,
}

impl HirVisitor for Check<'_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        if (self.is_allowed)(expr) {
            walk_expr(self, expr);
        } else {
            self.passes = false;
        }
    }
}
