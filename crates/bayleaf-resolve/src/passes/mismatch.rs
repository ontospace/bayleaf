//! The texts and positions of Dafny for values that their target does not accept.

use bayleaf_core::Span;
use bayleaf_syntax::{Expr, TypeVariance};

use crate::model::hir::{ResolvedProgram, TypedExpr, TypedExprKind};
use crate::model::scope::{LocalScope, Mismatch, ResolverCtx};
use crate::model::types::Ty;
use crate::passes::expr_resolve::{is_assignable_subtype_opts, resolve_expr, resolve_failed_ty};
use crate::passes::local_types::{
    Snapshot, check_value, has_object_branch, is_reference, needs_downcast, variance_of,
};

/// What a value is for.
#[derive(Debug, Clone)]
pub enum Target {
    /// `:=`, unless there are more values.
    Assignment {
        op: Option<Span>,
    },
    /// The type of an object or array that `new` makes.
    New {
        op: Option<Span>,
    },
    Return {
        stmt: Option<Span>,
    },
    Constant {
        name: String,
        span: Span,
    },
    Body {
        name: Span,
    },
    /// Such as `at index 1 for method in-parameter 'x'`.
    Argument(String),
    /// The value in `s[i := value]`, with the name of the collection type.
    Update(&'static str),
    Element,
}

/// The parameters of a callee, for messages.
#[derive(Debug, Clone, Default)]
pub struct Callee {
    /// Such as `method in-parameter`.
    pub kind: String,
    pub names: Vec<String>,
}

impl Callee {
    /// The parameters of a value of a function type.
    #[must_use]
    pub fn application() -> Self {
        Self {
            kind: "function application parameter".to_owned(),
            names: Vec::new(),
        }
    }

    #[must_use]
    pub fn argument(&self, index: usize, count: usize) -> Target {
        self.argument_for(index, index, count)
    }

    /// The target for the argument at `index` of `count`, which is for the given parameter.
    #[must_use]
    pub fn argument_for(&self, param: usize, index: usize, count: usize) -> Target {
        let at = if count > 1 {
            format!("at index {index} ")
        } else {
            String::new()
        };
        let name = (self.names.get(param))
            .filter(|name| !name.is_empty() && !name.starts_with("__anon"))
            .map_or_else(String::new, |name| format!(" '{name}'"));
        Target::Argument(format!("{at}for {}{name}", self.kind))
    }
}

fn literal_kind(value: &TypedExpr) -> Option<String> {
    let kind = match &value.kind {
        TypedExprKind::IntLit(..) => "integer",
        TypedExprKind::RealLit(..) => "real",
        TypedExprKind::BoolLit(..) => "boolean",
        TypedExprKind::CharLit(..) => "character",
        TypedExprKind::StringLit(text, ..) => return Some(format!("string literal \"{text}\"")),
        _ => return None,
    };
    Some(format!("{kind} literal"))
}

/// Reports that `value` has the type `got` where `want` was expected.
pub fn report_value(ctx: &mut ResolverCtx, value: &TypedExpr, got: &Ty, want: &Ty) {
    let literal = literal_kind(value);
    if ctx.type_system_refresh
        && let Some(literal) = &literal
    {
        let want = inferred(want);
        ctx.error(
            value.span,
            format!("{literal} used as if it had type {want}"),
        );
        return;
    }
    let got = shown_type(ctx, value, got.clone());
    report(ctx, value.span, literal.is_some(), &got, want);
}

/// The type `got` of `value` in a message. In the old type system, the common type of two classes
/// is `object?`.
fn shown_type(ctx: &ResolverCtx, value: &TypedExpr, got: Ty) -> Ty {
    let is_joined = matches!(
        value.kind,
        TypedExprKind::If { .. } | TypedExprKind::Match { .. }
    );
    if is_joined && !ctx.type_system_refresh && matches!(got, Ty::Object { .. }) {
        return Ty::Object { nullable: true };
    }
    got
}

/// Reports an array or object of the type `got` where `want` was expected.
pub fn report(ctx: &mut ResolverCtx, span: Span, is_literal: bool, got: &Ty, want: &Ty) {
    ctx.mismatches.push(Mismatch {
        diagnostic: ctx.diagnostics.len(),
        span,
        got: got.clone(),
        want: want.clone(),
        is_literal,
    });
    ctx.error(
        span,
        format!("type mismatch: expected '{want}', got '{got}'"),
    );
}

/// Resolves a value for a target of type `want`, which must accept the value.
pub fn resolve_value(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    expr: &Expr,
    want: Option<&Ty>,
    target: &Target,
) -> TypedExpr {
    let start = ctx.diagnostics.len();
    let snapshot = has_values(expr).then(|| Snapshot::take(ctx));
    let mut value = resolve_expr(ctx, scope, expr, want);
    if let Some(want) = want
        && ctx.diagnostics.len() == start
    {
        check_value(ctx, scope, &value, want);
    }
    if let Some(snapshot) = snapshot {
        if let Some(want) = want
            && has_wrong_elements(ctx, start, value.span)
        {
            snapshot.restore(ctx);
            value = resolve_expr(ctx, scope, expr, None);
            if ctx.diagnostics.len() == start {
                if is_reference(&ctx.unifier.resolve(&value.ty)) && has_object_branch(ctx, &value) {
                    // The target decides the type, and the value gets a check at run time.
                    return value;
                }
                let got = resolve_failed_ty(&ctx.unifier, &value.ty);
                let want = resolve_failed_ty(&ctx.unifier, want);
                let got = shown_type(ctx, &value, got);
                report(ctx, value.span, false, &got, &want);
            }
            value.ty = Ty::Error;
        } else {
            snapshot.keep(ctx);
        }
    }
    retarget(ctx, scope, start, &value, target);
    value
}

/// Whether the expression only collects other values.
fn has_values(expr: &Expr) -> bool {
    match expr {
        Expr::SeqDisplay(elems, _)
        | Expr::SetDisplay { elems, .. }
        | Expr::MultisetDisplay { elems, .. } => !elems.is_empty(),
        Expr::MapDisplay { entries, .. } => !entries.is_empty(),
        Expr::If { .. } => true,
        Expr::Paren(inner, _) => has_values(inner),
        _ => false,
    }
}

/// Whether the only errors after `start` are elements of a display with a wrong type.
fn has_wrong_elements(ctx: &mut ResolverCtx, start: usize, display: Span) -> bool {
    let mut new = ctx.mismatches.clone();
    new.retain(|m| m.diagnostic >= start);
    let is_complete = new.len() == ctx.diagnostics.len() - start;
    new.retain(|m| m.span != display);
    if new.is_empty() || !is_complete {
        return false;
    }
    let has_number = |m: &Mismatch| {
        m.is_literal && matches!(m.got.unwrap_subset_base(), Ty::Int | Ty::Nat | Ty::Real)
    };
    if !new.iter().any(has_number) {
        return true;
    }
    for Mismatch {
        diagnostic,
        got,
        want,
        ..
    } in new
    {
        ctx.diagnostics[diagnostic].message = format!(
            "All elements of display must have some common supertype (got {got}, but needed type or type of previous elements is {want})"
        );
    }
    false
}

/// Replaces the general text for `value` by the one for its target.
pub fn retarget(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    start: usize,
    value: &TypedExpr,
    target: &Target,
) {
    let Some(mismatch) = ctx.mismatches.last().cloned() else {
        return;
    };
    if mismatch.diagnostic < start
        || mismatch.span != value.span
        || mismatch.diagnostic + 1 != ctx.diagnostics.len()
        || matches!(target, Target::Element)
    {
        return;
    }
    ctx.mismatches.pop();
    ctx.diagnostics.truncate(mismatch.diagnostic);
    let refresh = ctx.type_system_refresh;
    let (got, want) = (mismatch.got, mismatch.want);
    let shown = if refresh && has_inferred_references(scope, value) {
        inferred(&got)
    } else {
        got.clone()
    };
    let (span, message) = match target {
        Target::Assignment { op } => (
            op.unwrap_or(value.span),
            format!("RHS (of type {shown}) not assignable to LHS (of type {want})"),
        ),
        Target::Return { stmt } if refresh => (
            stmt.unwrap_or(value.span),
            format!("RHS (of type {shown}) not assignable to LHS (of type {want})"),
        ),
        Target::Constant { span, .. } if refresh => (
            *span,
            format!("RHS (of type {shown}) not assignable to LHS (of type {want})"),
        ),
        Target::New { op } => {
            let array = (refresh && matches!(got, Ty::Array { .. })).then(|| nullable(&got));
            let shown = array.as_ref().unwrap_or(&got);
            (
                op.unwrap_or(value.span),
                format!("type {shown} is not assignable to LHS (of type {want})"),
            )
        }
        Target::Return { stmt } => (
            stmt.unwrap_or(value.span),
            format!("Method return value mismatch (expected {want}, got {shown})"),
        ),
        Target::Constant { name, span } => (
            *span,
            format!(
                "type for constant '{name}' is '{want}', but its initialization value type is '{shown}'"
            ),
        ),
        Target::Body { name } => (
            *name,
            format!("Function body type mismatch (expected {want}, got {shown})"),
        ),
        Target::Argument(what) => (
            value.span,
            format!("incorrect argument type {what} (expected {want}, found {shown})"),
        ),
        Target::Update("sequence") => {
            let message = format!(
                "sequence update requires the value to have the element type of the sequence (got {shown})"
            );
            ctx.error(value.span, message);
            return;
        }
        Target::Update(kind) => {
            let message = format!(
                "{kind} update requires the value to have the range type {want} (got {shown})"
            );
            ctx.error(value.span, message);
            return;
        }
        Target::Element => return,
    };
    for detail in details(&ctx.program, refresh, &got, &want) {
        let text = format!("{message}{detail}");
        ctx.error(
            span,
            if refresh {
                text
            } else {
                without_numbers(&text)
            },
        );
    }
}

/// The old type system prints a type variable as `?`, without a number.
#[must_use]
pub fn without_numbers(text: &str) -> String {
    let mut result = String::new();
    let mut in_variable = false;
    for c in text.chars() {
        in_variable = c == '?' || in_variable && c.is_ascii_digit();
        if c == '?' || !in_variable {
            result.push(c);
        }
    }
    result
}

/// Whether the new type system prints the classes in the type of this value as `C?`.
fn has_inferred_references(scope: &LocalScope, value: &TypedExpr) -> bool {
    match &value.kind {
        TypedExprKind::Local(id, _) => scope.unannotated_locals.contains(id),
        TypedExprKind::SeqDisplay(..)
        | TypedExprKind::SetDisplay { .. }
        | TypedExprKind::MapDisplay { .. }
        | TypedExprKind::If { .. } => true,
        _ => false,
    }
}

#[must_use]
pub fn nullable(ty: &Ty) -> Ty {
    let mut ty = ty.clone();
    if let Ty::Class { nullable, .. }
    | Ty::Trait { nullable, .. }
    | Ty::Array { nullable, .. }
    | Ty::Object { nullable } = &mut ty
    {
        *nullable = true;
    }
    ty
}

/// The type as the new type system prints it when no declaration names it.
#[must_use]
pub fn inferred(ty: &Ty) -> Ty {
    nullable(&ty.map_children(&mut |child| inferred(child)))
}

/// The type parameters that do not agree, one text for each error of Dafny.
fn details(program: &ResolvedProgram, refresh: bool, got: &Ty, want: &Ty) -> Vec<String> {
    let mut result = Vec::new();
    for part in parts(program, got, want) {
        let agree = match part.variance {
            TypeVariance::Covariant => fits(program, refresh, part.got, part.want),
            TypeVariance::Contravariant => fits(program, refresh, part.want, part.got),
            TypeVariance::Invariant | TypeVariance::Nonvariant => part.got == part.want,
        };
        if agree {
            continue;
        }
        let text = part.describe(refresh);
        let (inner_got, inner_want) = if part.variance == TypeVariance::Contravariant {
            (part.want, part.got)
        } else {
            (part.got, part.want)
        };
        for detail in details(program, refresh, inner_got, inner_want) {
            result.push(format!(" ({text}){detail}"));
        }
        if !refresh {
            break;
        }
    }
    if result.is_empty() {
        result.push(String::new());
    }
    result
}

fn fits(program: &ResolvedProgram, refresh: bool, got: &Ty, want: &Ty) -> bool {
    is_assignable_subtype_opts(refresh, program, got, want)
        && !(refresh && needs_downcast(program, got, want))
}

/// A pair of type arguments.
struct Part<'a> {
    variance: TypeVariance,
    /// The position, when there is more than one type parameter.
    index: Option<usize>,
    name: String,
    is_class: bool,
    got: &'a Ty,
    want: &'a Ty,
}

impl Part<'_> {
    fn describe(&self, refresh: bool) -> String {
        let Self {
            got, want, name, ..
        } = self;
        if refresh {
            return match self.variance {
                TypeVariance::Covariant => {
                    format!("covariant type parameter '{name}' would require {want} :> {got}")
                }
                TypeVariance::Contravariant => {
                    format!("contravariant type parameter '{name}' would require {got} :> {want}")
                }
                TypeVariance::Invariant | TypeVariance::Nonvariant => {
                    format!("non-variant type parameter '{name}' would require {want} = {got}")
                }
            };
        }
        let at = |before: &str| {
            (self.index).map_or_else(String::new, |index| format!("{before}{index}"))
        };
        if self.is_class {
            let at = at(" at index ");
            return format!("nonvariance for type parameter{at} expects {want} = {got}");
        }
        let at = at(" ");
        match self.variance {
            TypeVariance::Covariant => {
                format!("covariant type parameter{at} would require {got} <: {want}")
            }
            TypeVariance::Contravariant => {
                format!("contravariant type parameter{at} would require {want} <: {got}")
            }
            TypeVariance::Invariant | TypeVariance::Nonvariant => {
                format!("non-variant type parameter{at} would require {want} = {got}")
            }
        }
    }
}

fn parts<'a>(program: &ResolvedProgram, got: &'a Ty, want: &'a Ty) -> Vec<Part<'a>> {
    use TypeVariance::{Contravariant, Covariant, Nonvariant};
    let mut pairs: Vec<(TypeVariance, String, &Ty, &Ty)> = Vec::new();
    let mut is_class = false;
    match (got.unwrap_subset_base(), want.unwrap_subset_base()) {
        (Ty::Seq(a), Ty::Seq(b))
        | (Ty::Set(a), Ty::Set(b))
        | (Ty::ISet(a), Ty::ISet(b))
        | (Ty::MultiSet(a), Ty::MultiSet(b)) => pairs.push((Covariant, "T".to_owned(), a, b)),
        (Ty::Map(k1, v1), Ty::Map(k2, v2)) | (Ty::IMap(k1, v1), Ty::IMap(k2, v2)) => {
            pairs.push((Covariant, "T".to_owned(), k1, k2));
            pairs.push((Covariant, "U".to_owned(), v1, v2));
        }
        (Ty::Tuple(a), Ty::Tuple(b)) if a.len() == b.len() => {
            for (index, (a, b)) in a.iter().zip(b).enumerate() {
                pairs.push((Covariant, format!("T{index}"), a, b));
            }
        }
        (
            Ty::Arrow { params, ret, .. },
            Ty::Arrow {
                params: params2,
                ret: ret2,
                ..
            },
        ) if params.len() == params2.len() => {
            for (index, (a, b)) in params.iter().zip(params2).enumerate() {
                pairs.push((Contravariant, format!("T{index}"), a, b));
            }
            pairs.push((Covariant, "R".to_owned(), ret, ret2));
        }
        (
            Ty::Datatype { id, args, .. },
            Ty::Datatype {
                id: id2,
                args: args2,
                ..
            },
        ) if id == id2 => {
            let decl = program.find_datatype(*id);
            for (index, (a, b)) in args.iter().zip(args2).enumerate() {
                let name = decl
                    .and_then(|d| d.type_params.get(index))
                    .map_or_else(String::new, |tp| tp.name.clone());
                pairs.push((variance_of(program, *id, index), name, a, b));
            }
        }
        (
            Ty::Class { id, args, .. },
            Ty::Class {
                id: id2,
                args: args2,
                ..
            },
        ) if id == id2 => {
            is_class = true;
            let decl = program.find_class(*id);
            for (index, (a, b)) in args.iter().zip(args2).enumerate() {
                let name = decl
                    .and_then(|d| d.type_params.get(index))
                    .map_or_else(String::new, |tp| tp.name.clone());
                pairs.push((Nonvariant, name, a, b));
            }
        }
        (
            Ty::Array { dims, elem, .. },
            Ty::Array {
                dims: dims2,
                elem: elem2,
                ..
            },
        ) if dims == dims2 => {
            is_class = true;
            pairs.push((Nonvariant, "arg".to_owned(), elem, elem2));
        }
        _ => {}
    }
    let has_index = pairs.len() > 1;
    (pairs.into_iter().enumerate())
        .map(|(index, (variance, name, got, want))| Part {
            variance,
            index: has_index.then_some(index),
            name,
            is_class,
            got,
            want,
        })
        .collect()
}
