//! The checks of refining modules that need the types of the merged declarations.

use std::collections::HashSet;

use bayleaf_core::Span;
use bayleaf_syntax::TypeCharacteristic;

use super::meta::ValidationMeta;
use super::types::{
    contains_no_references, supports_auto_init, supports_equality, supports_nonempty,
};
use crate::model::hir::{
    TypedAssignLhs, TypedAssignRhs, TypedExprKind, TypedStmt, TypedStmtKind, TypedVarInit,
};
use crate::model::scope::{ResolverCtx, TypeDef};
use crate::model::types::{LocalId, Ty};
use crate::model::visitor::{HirVisitor, walk_stmt};
use crate::passes::decl_resolve::PendingUnits;

pub fn validate_refinements(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
    diags: &mut Vec<(Span, String)>,
) {
    validate_omitted_signatures(pending, diags);
    let mut found = Vec::new();
    validate_replaced_types(ctx, pending, meta, &mut found);
    validate_added_assignments(ctx, pending, &mut found);
    if found.is_empty() {
        return;
    }
    // Dafny looks at these rules only if the module has no other errors than those of its merge.
    let new_errors = ctx.diagnostics.iter().skip(pending.merge_errors);
    let errors: Vec<Span> = (new_errors.map(|d| d.span))
        .chain(diags.iter().map(|(span, _)| *span))
        .collect();
    let contains = |outer: &Span, at: Span| {
        outer.file == at.file && (outer.start..outer.end).contains(&at.start)
    };
    let has_errors = |at: Span| {
        let modules = pending.refining.iter().zip(1..);
        let inner = modules
            .filter(|(module, _)| contains(module, at))
            .max_by_key(|(module, _)| module.start);
        inner.is_some_and(|(module, copy)| {
            (errors.iter()).any(|&e| e.file.copy() == copy || contains(module, e))
        })
    };
    diags.extend(found.into_iter().filter(|(at, _)| !has_errors(*at)));
}

/// Reports `...` in place of a signature that no refined module gives.
fn validate_omitted_signatures(pending: &PendingUnits, diags: &mut Vec<(Span, String)>) {
    let functions = (pending.functions.iter()).filter(|f| f.decl.is_refining);
    let functions = functions.map(|f| (f.decl.name.span, "function", "functions"));
    let methods = (pending.methods.iter()).filter(|m| m.decl.is_refining);
    let methods = methods.map(|m| {
        (
            m.decl.name.as_ref().map_or(m.decl.span, |n| n.span),
            "method",
            "methods",
        )
    });
    let iterators = (pending.iterators.iter()).filter(|i| i.decl.is_refining);
    let iterators = iterators.map(|i| (i.decl.name.span, "iterator", "methods"));
    for (at, what, only_in) in functions.chain(methods).chain(iterators) {
        let message = format!("{what} signature can be omitted only in refining {only_in}");
        diags.push((at, message));
    }
}

/// Checks that a type has the characteristics of the abstract type that it replaces.
fn validate_replaced_types(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
    diags: &mut Vec<(Span, String)>,
) {
    for (module, new) in &pending.type_replacements {
        let Some(ty) = (ctx.modules[*module].types.get(&new.name.name))
            .and_then(|definition| declared_type(ctx, definition))
        else {
            continue;
        };
        let checks: [(TypeCharacteristic, &str, &str, &dyn Fn() -> bool); 4] = [
            (
                TypeCharacteristic::Equality,
                "==",
                "support equality",
                &|| supports_equality(meta, &ty),
            ),
            (
                TypeCharacteristic::AutoInit,
                "0",
                "support auto-initialization",
                &|| supports_auto_init(ctx, meta, &ty),
            ),
            (TypeCharacteristic::NonEmpty, "00", "be nonempty", &|| {
                supports_nonempty(ctx, meta, &ty)
            }),
            (
                TypeCharacteristic::NoReference,
                "!new",
                "contain no references",
                &|| contains_no_references(ctx, meta, &ty),
            ),
        ];
        let declared = |c: &TypeCharacteristic| new.characteristics.contains(c);
        let missing = (checks.iter()).find(|(c, _, _, holds)| declared(c) && !holds());
        if let Some((_, _, need, _)) = missing {
            let marks: Vec<&str> = (checks.iter())
                .filter(|(c, ..)| declared(c))
                .map(|(_, mark, ..)| *mark)
                .collect();
            let message = format!(
                "to be a refinement of {} declared with ({}), {} must {need}",
                new.refined,
                marks.join(","),
                new.what
            );
            diags.push((new.name.span, message));
        }
    }
}

/// The type that a definition gives, with its own type parameters.
fn declared_type(ctx: &ResolverCtx, definition: &TypeDef) -> Option<Ty> {
    let program = &ctx.program;
    let args = |params: &[crate::model::hir::TypeParamHir]| {
        let param = |p: &crate::model::hir::TypeParamHir| Ty::TypeParam {
            id: p.id,
            name: p.name.clone(),
        };
        params.iter().map(param).collect::<Vec<_>>()
    };
    Some(match definition {
        TypeDef::Synonym { rhs, .. } => rhs.clone(),
        TypeDef::Newtype { id, name, base } => Ty::Newtype {
            id: *id,
            name: name.clone(),
            base: Box::new(base.clone()),
        },
        TypeDef::Datatype(id) => {
            let d = ctx.datatype(*id)?;
            Ty::Datatype {
                id: *id,
                name: d.name.clone(),
                args: args(&d.type_params),
            }
        }
        TypeDef::Subset(id) => {
            let s = ctx.subset(*id)?;
            Ty::Subset {
                id: *id,
                name: s.name.clone(),
                base: Box::new(s.base.clone()),
                args: args(&s.type_params),
            }
        }
        TypeDef::Opaque(id) => {
            let o = program.opaques.iter().find(|o| o.id == *id)?;
            Ty::Opaque {
                id: *id,
                name: o.name.clone(),
                args: args(&o.type_params),
            }
        }
        TypeDef::Class { id, name } => Ty::Class {
            id: *id,
            name: name.clone(),
            args: args(&program.classes.iter().find(|c| c.id == *id)?.type_params),
            nullable: false,
        },
        TypeDef::Trait { id, name } => Ty::Trait {
            id: *id,
            name: name.clone(),
            args: args(&program.traits.iter().find(|t| t.id == *id)?.type_params),
            nullable: false,
        },
    })
}

/// Checks the assignments that a refining method adds to an inherited body.
fn validate_added_assignments(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    diags: &mut Vec<(Span, String)>,
) {
    if pending.added_assignments.is_empty() {
        return;
    }
    let methods = (ctx.program.methods.iter()).filter(|m| !m.span.is_copy());
    let iterators = ctx.program.classes.iter().filter(|c| c.is_iterator);
    let bodies = (methods.filter_map(|m| m.body.as_ref()))
        .chain(iterators.filter_map(|c| c.iterator_body.as_ref()));
    for body in bodies {
        let mut checker = RefinementChecker {
            ctx,
            added: &pending.added_assignments,
            own_locals: HashSet::new(),
            diags,
        };
        for stmt in body {
            checker.visit_stmt(stmt);
        }
    }
}

struct RefinementChecker<'a> {
    ctx: &'a ResolverCtx,
    added: &'a HashSet<Span>,
    /// The local variables that the refining method itself declares.
    own_locals: HashSet<LocalId>,
    diags: &'a mut Vec<(Span, String)>,
}

impl HirVisitor for RefinementChecker<'_> {
    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        match &stmt.kind {
            TypedStmtKind::VarDecl { vars, init } if !stmt.span.is_copy() => {
                self.own_locals.extend(vars.iter().map(|v| v.id));
                if let Some(TypedVarInit::Assign(rhs)) = init
                    && self.added.contains(&stmt.span)
                {
                    check_refinement_rhs_side_effects(self.ctx, rhs, self.diags);
                }
            }
            TypedStmtKind::Assign { lhs, rhs } if self.added.contains(&stmt.span) => {
                self.check_targets(lhs);
                check_refinement_rhs_side_effects(self.ctx, rhs, self.diags);
            }
            TypedStmtKind::AssignSuchThat { lhs, .. }
            | TypedStmtKind::MethodCall { outs: lhs, .. }
                if self.added.contains(&stmt.span) =>
            {
                self.check_targets(lhs);
            }
            _ => {}
        }
        walk_stmt(self, stmt);
    }
}

impl RefinementChecker<'_> {
    fn check_targets(&mut self, lhs: &[TypedAssignLhs]) {
        for target in lhs {
            let (at, message) = match target {
                TypedAssignLhs::Local(id, name, _, at) if !self.own_locals.contains(id) => (
                    *at,
                    format!(
                        "refinement method cannot assign to variable defined in parent module ('{name}')"
                    ),
                ),
                TypedAssignLhs::Field {
                    receiver,
                    field,
                    span,
                    ..
                } if self.is_inherited_field(&receiver.ty, field) => (
                    *span,
                    format!(
                        "refinement method cannot assign to a field defined in parent module ('{field}')"
                    ),
                ),
                TypedAssignLhs::Index { span, .. } => (
                    *span,
                    "new assignments in a refinement method can only assign to state that the module defines (which never includes array elements)".to_owned(),
                ),
                _ => continue,
            };
            self.diags.push((at, message));
        }
    }

    fn is_inherited_field(&self, receiver: &Ty, field: &str) -> bool {
        let (Ty::Class { id, .. } | Ty::Trait { id, .. }) = receiver else {
            return false;
        };
        let classes = self.ctx.program.classes.iter().filter(|c| c.id == *id);
        let traits = self.ctx.program.traits.iter().filter(|t| t.id == *id);
        (classes.flat_map(|c| &c.fields))
            .chain(traits.flat_map(|t| &t.fields))
            .any(|f| f.name == field && f.span.is_copy())
    }
}

fn check_refinement_rhs_side_effects(
    ctx: &ResolverCtx,
    rhs: &[TypedAssignRhs],
    diags: &mut Vec<(Span, String)>,
) {
    for r in rhs {
        if let TypedAssignRhs::Expr(e) = r
            && let TypedExprKind::NewObject {
                ctor_id: Some(cid), ..
            } = &e.kind
            && let Some(ctor) = ctx.method(*cid)
            && ctor
                .modifies
                .iter()
                .any(|me| !matches!(me.kind, TypedExprKind::This))
        {
            diags.push((
                e.span,
                "assignment RHS in refinement method is not allowed to affect previously defined state"
                    .to_owned(),
            ));
        }
    }
}
