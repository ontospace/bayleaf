//! Types of frame expressions: `reads`, `modifies`, `unchanged` and `fresh`.

use std::collections::HashSet;

use bayleaf_core::Span;

use crate::model::hir::{TypedExpr, TypedExprKind, TypedStmt, TypedStmtKind};
use crate::model::scope::ResolverCtx;
use crate::model::types::{DefId, Ty};
use crate::passes::decl_resolve::PendingUnits;

use super::bounds::frame_span;
use super::meta::ValidationMeta;
use crate::model::visitor::{HirVisitor, walk_expr, walk_stmt};

pub(super) fn validate_frames(
    ctx: &ResolverCtx,
    _pending: &PendingUnits,
    meta: &ValidationMeta,
) -> Vec<(Span, String)> {
    let is_lib = |span: Span| ctx.library_files.contains(&span.file.source());
    let mut check = FrameCheck {
        ctx,
        meta,
        diags: Vec::new(),
    };
    for function in &ctx.program.functions {
        if is_lib(function.span) {
            continue;
        }
        check.frame(Frame::Reads, &function.reads);
        for clause in function.requires.iter().chain(&function.ensures) {
            check.visit_expr(&clause.expr);
        }
        function.body.iter().for_each(|b| check.visit_expr(b));
    }
    for constant in &ctx.program.consts {
        if !is_lib(constant.span) {
            constant.init.iter().for_each(|i| check.visit_expr(i));
        }
    }
    let iterators = || ctx.program.classes.iter().filter(|c| c.is_iterator);
    let iterator_methods: HashSet<DefId> = iterators().flat_map(|c| c.methods.clone()).collect();
    for method in &ctx.program.methods {
        if is_lib(method.span) {
            continue;
        }
        check.frame(Frame::Reads, &method.reads);
        // The frame of `MoveNext` comes from the iterator, which has its own check.
        if !iterator_methods.contains(&method.id) {
            check.frame(Frame::Modifies, &method.modifies);
        }
        for clause in method.requires.iter().chain(&method.ensures) {
            check.visit_expr(&clause.expr);
        }
        let body = method.body.iter().flatten();
        body.for_each(|s| check.visit_stmt(s));
    }
    for class in iterators() {
        if !is_lib(class.span) {
            check.iterator_frame(Frame::Reads, &class.iterator_reads);
            check.iterator_frame(Frame::Modifies, &class.iterator_modifies);
            let body = class.iterator_body.iter().flatten();
            body.for_each(|s| check.visit_stmt(s));
        }
    }
    check.diags
}

/// Whether the value is an empty display in all cases. Its elements have no type of their own.
fn is_empty_display(expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::Lambda { body, .. }
        | TypedExprKind::Let { body, .. }
        | TypedExprKind::StmtExpr { expr: body, .. } => is_empty_display(body),
        TypedExprKind::If {
            then_branch,
            else_branch,
            ..
        } => is_empty_display(then_branch) && is_empty_display(else_branch),
        TypedExprKind::Match { cases, .. } => cases.iter().all(|c| is_empty_display(&c.body)),
        TypedExprKind::SetDisplay { elems, .. }
        | TypedExprKind::SeqDisplay(elems)
        | TypedExprKind::MultiSetDisplay(elems) => elems.is_empty(),
        _ => false,
    }
}

/// Dafny gives the position of the parenthesis for a call, and of the name for a function.
pub(super) fn position(ctx: &ResolverCtx, expr: &TypedExpr) -> Span {
    let TypedExprKind::FunctionCall { func, args, .. } = &expr.kind else {
        return frame_span(expr);
    };
    let from_end = |length: usize| {
        let length = u32::try_from(length).unwrap_or_default();
        expr.span.end.saturating_sub(length)
    };
    let start = match (ctx.function(*func), args.first()) {
        (_, Some(arg)) => arg.span.start.saturating_sub(1),
        (Some(function), None) if is_arrow(&expr.ty) && !is_arrow(&function.return_ty) => {
            from_end(function.name.len())
        }
        (_, None) => from_end("()".len()),
    };
    Span {
        start: start.max(expr.span.start),
        ..expr.span
    }
}

/// The position of the parenthesis of the call at `call`, which Dafny gives in errors. `end` is
/// the text from the parenthesis if the call has no argument.
pub(super) fn call_parenthesis(call: Span, args: &[TypedExpr], end: &str) -> Span {
    let end = u32::try_from(end.len()).unwrap_or_default();
    let start = match args.first() {
        Some(arg) if !arg.is_default_argument(call) => arg.span.start.saturating_sub(1),
        _ => call.end.saturating_sub(end),
    };
    Span {
        start: start.max(call.start),
        ..call
    }
}

/// The position of the field name at the end of a location.
fn field_position(expr: &TypedExpr, field: Option<&str>) -> Span {
    let length = u32::try_from(field.unwrap_or_default().len()).unwrap_or_default();
    Span {
        start: expr.span.end.saturating_sub(length),
        ..expr.span
    }
}

fn is_arrow(ty: &Ty) -> bool {
    matches!(ty.unwrap_newtype_and_subset_base(), Ty::Arrow { .. })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Frame {
    Reads,
    Modifies,
    Unchanged,
}

struct FrameCheck<'a> {
    ctx: &'a ResolverCtx,
    meta: &'a ValidationMeta,
    diags: Vec<(Span, String)>,
}

impl FrameCheck<'_> {
    fn frame(&mut self, frame: Frame, exprs: &[TypedExpr]) {
        const LOCATION: &str = "an object, a single field location like o`x or a`[i] of type (object, field)  (with `--referrers`)";
        const LOCATIONS: &str =
            "a set/iset/multiset/seq of objects or single field locations (with `--referrers`)";
        for expr in exprs {
            // The inferred type of this receiver was never determined. A
            // fallback used to finish the HIR is not a user-supplied type.
            if matches!(expr.kind, TypedExprKind::Local(id, _) if self.ctx.open_lambda_parameters.contains(&id))
            {
                continue;
            }
            let is_valid = self.ctx.referrers && matches!(expr.kind, TypedExprKind::MemLoc { .. })
                || is_empty_display(expr)
                || self.is_location_or_collection(&expr.ty)
                || frame == Frame::Reads && self.is_function_to_collection(&expr.ty);
            if is_valid {
                continue;
            }
            if let Some(trait_name) = self.non_reference_trait_name(frame, &expr.ty) {
                let kind = match frame {
                    Frame::Reads => "a reads clause",
                    Frame::Modifies => "a modifies clause",
                    Frame::Unchanged => "an unchanged expression",
                };
                self.diags.push((
                    position(self.ctx, expr),
                    format!(
                        "{kind} can only refer to reference types (consider declaring the trait '{trait_name}' with 'extends object')"
                    ),
                ));
                continue;
            }
            let (clause, function) = match frame {
                Frame::Reads => ("a reads-clause", true),
                Frame::Modifies => ("a modifies-clause", false),
                Frame::Unchanged => ("an unchanged", false),
            };
            let choices = if function {
                format!("{LOCATION}, {LOCATIONS}, or a function to {LOCATIONS}")
            } else {
                format!("{LOCATION}, or {LOCATIONS}")
            };
            self.diags.push((
                position(self.ctx, expr),
                format!(
                    "{clause} expression must denote {choices} (instead got {})",
                    expr.ty
                ),
            ));
        }
    }

    /// Dafny adds the frame of an iterator to a set of objects, so other collections are errors.
    fn iterator_frame(&mut self, frame: Frame, exprs: &[TypedExpr]) {
        let clause = if frame == Frame::Reads {
            "reads"
        } else {
            "modifies"
        };
        for expr in exprs {
            let is_other_collection = !is_empty_display(expr)
                && !matches!(expr.ty.unwrap_newtype_and_subset_base(), Ty::Set(_))
                && (self.is_collection(&expr.ty)
                    || frame == Frame::Reads && self.is_function_to_collection(&expr.ty));
            if let TypedExprKind::MemLoc { field, .. } = &expr.kind {
                self.diags.push((
                    field_position(expr, field.as_deref()),
                    format!(
                        "sorry, a {clause} clause for an iterator is not allowed to designate specific fields"
                    ),
                ));
            } else if is_other_collection {
                self.diags.push((
                    position(self.ctx, expr),
                    format!(
                        "type of right argument to + ({}) must agree with the result type (set<object?>)",
                        expr.ty
                    ),
                ));
            } else {
                self.frame(frame, std::slice::from_ref(expr));
            }
        }
    }

    fn fresh(&mut self, expr: &TypedExpr, span: Span) {
        let is_valid = match expr.ty.unwrap_newtype_and_subset_base() {
            Ty::Set(elem) | Ty::ISet(elem) | Ty::Seq(elem) => self.is_reference(elem),
            _ => self.is_reference(&expr.ty),
        };
        if !is_valid {
            let span = if self.ctx.type_system_refresh {
                position(self.ctx, expr)
            } else {
                span
            };
            self.diags.push((
                span,
                format!(
                    "the argument of a fresh expression must denote an object or a set or sequence of objects (instead got {})",
                    expr.ty
                ),
            ));
        }
    }

    fn non_reference_trait_name(&self, frame: Frame, ty: &Ty) -> Option<String> {
        let base = ty.unwrap_newtype_and_subset_base();
        let target = match base {
            Ty::Set(elem) | Ty::ISet(elem) | Ty::MultiSet(elem) | Ty::Seq(elem) => elem,
            Ty::Arrow { ret, .. } if frame == Frame::Reads => {
                match ret.unwrap_newtype_and_subset_base() {
                    Ty::Set(elem) | Ty::ISet(elem) | Ty::MultiSet(elem) | Ty::Seq(elem) => elem,
                    _ => return None,
                }
            }
            _ => base,
        };
        let target = target.unwrap_newtype_and_subset_base();
        let target = if self.ctx.referrers
            && let Ty::Tuple(parts) = target
            && let [object, field] = parts.as_slice()
            && matches!(
                field.unwrap_newtype_and_subset_base(),
                Ty::Field | Ty::Proxy(_) | Ty::Error
            ) {
            object.unwrap_newtype_and_subset_base()
        } else {
            target
        };
        if let Ty::Trait { id, .. } = target
            && !self.meta.datatype_rules.is_reference_trait(*id)
            && let Some(t) = self.ctx.trait_decl(*id)
        {
            return Some(t.name.clone());
        }
        None
    }

    fn is_location_or_collection(&self, ty: &Ty) -> bool {
        self.is_location(ty) || self.is_collection(ty)
    }

    fn is_function_to_collection(&self, ty: &Ty) -> bool {
        matches!(ty.unwrap_newtype_and_subset_base(), Ty::Arrow { ret, .. } if self.is_collection(ret))
    }

    fn is_collection(&self, ty: &Ty) -> bool {
        matches!(
            ty.unwrap_newtype_and_subset_base(),
            Ty::Set(elem) | Ty::ISet(elem) | Ty::MultiSet(elem) | Ty::Seq(elem)
                if self.is_location(elem)
        )
    }

    fn is_location(&self, ty: &Ty) -> bool {
        if self.ctx.referrers
            && let Ty::Tuple(parts) = ty.unwrap_newtype_and_subset_base()
            && let [object, field] = parts.as_slice()
        {
            return self.is_reference(object)
                && matches!(
                    field.unwrap_newtype_and_subset_base(),
                    Ty::Field | Ty::Proxy(_) | Ty::Error
                );
        }
        self.is_reference(ty)
    }

    fn is_reference(&self, ty: &Ty) -> bool {
        match ty.unwrap_newtype_and_subset_base() {
            Ty::Class { .. } | Ty::Object { .. } | Ty::Array { .. } | Ty::Proxy(_) | Ty::Error => {
                true
            }
            Ty::Trait { id, .. } => self.meta.datatype_rules.is_reference_trait(*id),
            _ => false,
        }
    }
}

impl HirVisitor for FrameCheck<'_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        match &expr.kind {
            TypedExprKind::Lambda { reads, .. } => self.frame(Frame::Reads, reads),
            TypedExprKind::Unchanged { exprs, .. } => self.frame(Frame::Unchanged, exprs),
            TypedExprKind::Fresh { expr: inner, .. } => self.fresh(inner, expr.span),
            _ => {}
        }
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        match &stmt.kind {
            TypedStmtKind::While { modifies, .. } | TypedStmtKind::For { modifies, .. } => {
                self.frame(Frame::Modifies, modifies);
            }
            TypedStmtKind::Modify { frames, .. } => self.frame(Frame::Modifies, frames),
            _ => {}
        }
        walk_stmt(self, stmt);
    }
}
