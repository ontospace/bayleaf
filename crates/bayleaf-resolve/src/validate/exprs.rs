use std::collections::HashSet;

use bayleaf_core::Span;
use bayleaf_syntax::{BinOp, FunctionKind, QuantKind, UnOp};

use crate::model::hir::{TypedExpr, TypedExprKind, TypedPattern};
use crate::model::scope::ResolverCtx;
use crate::model::types::{DefId, Ty};
use crate::passes::decl_resolve::PendingUnits;

use super::call_graph::CallGraph;
use super::casts::CastRules;
use super::frames::call_parenthesis;
use super::meta::{ValidationMeta, is_inc};
use crate::model::visitor::{HirVisitor, walk_expr, walk_function, walk_pattern};

/// Gives the errors for `as` and `is`, which Dafny finds in an earlier stage than the other errors.
pub(super) fn validate_expressions(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
    diags: &mut Vec<(Span, String)>,
) -> Vec<(Span, String)> {
    let mut validator = ExprValidator {
        ctx,
        meta,
        casts: CastRules::new(ctx, pending),
        cast_errors: Vec::new(),
        reported: ctx.diagnostics.iter().map(|d| d.span).collect(),
        diags,
    };
    for st in &ctx.program.subsets {
        if !is_inc(pending, st.span) {
            validator.visit_expr(&st.constraint);
        }
    }
    for nt in &ctx.program.newtypes {
        if !is_inc(pending, nt.span)
            && let Some(c) = &nt.constraint
        {
            validator.visit_expr(c);
        }
    }
    for c in &ctx.program.consts {
        if !c.is_included
            && !is_inc(pending, c.span)
            && let Some(init) = &c.init
        {
            validator.visit_expr(init);
        }
    }
    for f in &ctx.program.functions {
        if f.is_included || is_inc(pending, f.span) {
            continue;
        }
        for cl in f.requires.iter().chain(&f.ensures) {
            validator.visit_expr(&cl.expr);
        }
        for r in &f.reads {
            validator.visit_expr(r);
        }
        for d in &f.decreases {
            validator.visit_decreases(d);
        }
        if let Some(b) = &f.body {
            validator.visit_expr(b);
        }
        if let Some(bm) = &f.by_method {
            for s in bm {
                validator.visit_stmt(s);
            }
        }
    }
    for m in &ctx.program.methods {
        if m.is_included || is_inc(pending, m.span) {
            continue;
        }
        for cl in m.requires.iter().chain(&m.ensures) {
            validator.visit_expr(&cl.expr);
        }
        for d in &m.decreases {
            validator.visit_decreases(d);
        }
        if let Some(b) = &m.body {
            for s in b {
                validator.visit_stmt(s);
            }
        }
    }

    validator.cast_errors
}

struct ExprValidator<'a> {
    ctx: &'a ResolverCtx,
    meta: &'a ValidationMeta,
    casts: CastRules<'a>,
    cast_errors: Vec<(Span, String)>,
    /// The positions of the errors from the earlier passes.
    reported: HashSet<Span>,
    diags: &'a mut Vec<(Span, String)>,
}

impl HirVisitor for ExprValidator<'_> {
    #[allow(clippy::too_many_lines)]
    fn visit_expr(&mut self, expr: &TypedExpr) {
        // An expression without a meaning must have an error, or the program would be accepted.
        if self.ctx.diagnostics.is_empty()
            && matches!((&expr.kind, &expr.ty), (TypedExprKind::Error, Ty::Error))
        {
            self.diags
                .push((expr.span, "unresolved expression".to_owned()));
        }
        match &expr.kind {
            TypedExprKind::IntLit(s) => {
                if let Ty::BitVec(width) = expr.ty.unwrap_newtype_and_subset_base()
                    && !bv_literal_fits(s, *width)
                {
                    let literal = crate::passes::redundant_branches::integer(s);
                    self.diags.push((
                        expr.span,
                        format!(
                            "literal ({literal}) is too large for the bitvector type bv{width}"
                        ),
                    ));
                }
            }
            TypedExprKind::FunctionCall { func, args, .. } => {
                let is_fn_value =
                    args.is_empty() && matches!(expr.ty.unwrap_subset_base(), Ty::Arrow { .. });
                if !is_fn_value
                    && let Some(&(min, max)) = self.meta.fn_arity.get(func)
                    && (args.len() < min || args.len() > max)
                {
                    let name = self
                        .ctx
                        .function(*func)
                        .map_or("function", |f| f.name.as_str());
                    self.diags.push((
                        expr.span,
                        format!(
                            "wrong number of arguments (function '{name}' expects between {min} and {max}, got {})",
                            args.len()
                        ),
                    ));
                }
            }
            TypedExprKind::DatatypeCtor {
                datatype,
                ctor_idx,
                args,
                ..
            } => {
                if let Some(&(min, max)) = self.meta.ctor_arity.get(&(*datatype, *ctor_idx))
                    && (args.len() < min || args.len() > max)
                {
                    self.diags.push((
                        expr.span,
                        format!(
                            "wrong number of arguments (datatype constructor expects between {min} and {max}, got {})",
                            args.len()
                        ),
                    ));
                }
            }
            TypedExprKind::IsType {
                expr: inner,
                target,
            } if !self.reported.contains(&expr.span)
                && !self.ctx.inferred_real_tests.contains(&expr.span) =>
            {
                let error = self.casts.test_error(&inner.ty, target);
                self.cast_errors.extend(error.map(|msg| (expr.span, msg)));
            }
            TypedExprKind::Index { receiver, indices } => {
                if let Ty::Array { dims, .. } = receiver.ty.unwrap_subset_base() {
                    if indices.len() != *dims {
                        self.diags.push((
                            expr.span,
                            format!(
                                "wrong number of indices for multi-selection (expected {dims}, got {})",
                                indices.len()
                            ),
                        ));
                    }
                    if *dims > 1 || indices.len() > 1 {
                        for (position, idx) in indices.iter().enumerate() {
                            let base = idx.ty.unwrap_newtype_and_subset_base();
                            if !base.is_int_family()
                                && !matches!(base, Ty::BitVec(_) | Ty::Proxy(_) | Ty::Error)
                            {
                                self.diags.push((
                                    idx.span,
                                    format!(
                                        "array selection requires integer- or bitvector-based numeric indices (got {} for index {position})",
                                        idx.ty
                                    ),
                                ));
                            }
                        }
                    }
                }
            }
            TypedExprKind::SeqDisplay(elems)
            | TypedExprKind::SetDisplay { elems, .. }
            | TypedExprKind::MultiSetDisplay(elems) => {
                check_collection_elems_compat(elems, self.diags);
            }
            TypedExprKind::Cast { expr: inner, to } if !self.reported.contains(&expr.span) => {
                let error = self.casts.cast_error(&inner.ty, to);
                self.cast_errors.extend(error.map(|msg| (expr.span, msg)));
            }
            _ => {}
        }
        walk_expr(self, expr);
    }

    fn visit_pattern(&mut self, pat: &TypedPattern) {
        check_ctor_pattern(self.ctx, pat, self.diags);
        walk_pattern(self, pat);
    }
}

fn bv_literal_fits(lit: &str, width: u32) -> bool {
    const LOW_64_MASK: u128 = 0xFFFF_FFFF_FFFF_FFFF;
    let cleaned: String = lit.chars().filter(|&c| c != '_').collect();
    if let Some(hex) = cleaned
        .strip_prefix("0x")
        .or_else(|| cleaned.strip_prefix("0X"))
    {
        if hex.is_empty() {
            return false;
        }
        let trimmed = hex.trim_start_matches('0');
        let mut chars = trimmed.chars();
        let Some(first) = chars.next() else {
            return true;
        };
        let Some(top_nibble) = first.to_digit(16) else {
            return false;
        };
        let top_bits = 32 - top_nibble.leading_zeros();
        let rest_bits = u128::try_from(chars.count())
            .unwrap_or(u128::MAX)
            .saturating_mul(4);
        let bit_len = u128::from(top_bits).saturating_add(rest_bits);
        return bit_len <= u128::from(width);
    }
    if cleaned.is_empty() {
        return false;
    }
    let mut limbs: Vec<u64> = Vec::new();
    for ch in cleaned.chars() {
        let Some(d) = ch.to_digit(10) else {
            return false;
        };
        let mut carry = u128::from(d);
        for limb in &mut limbs {
            let prod = u128::from(*limb) * 10 + carry;
            *limb = u64::try_from(prod & LOW_64_MASK).unwrap_or(0);
            carry = prod >> 64;
        }
        if carry != 0 {
            limbs.push(u64::try_from(carry).unwrap_or(0));
        }
    }
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    let Some(&top) = limbs.last() else {
        return true;
    };
    let top_bits = 64 - top.leading_zeros();
    let rest_bits = u128::try_from(limbs.len().saturating_sub(1))
        .unwrap_or(u128::MAX)
        .saturating_mul(64);
    let bit_len = u128::from(top_bits).saturating_add(rest_bits);
    bit_len <= u128::from(width)
}

#[derive(PartialEq, Eq, Clone, Copy)]
enum ElemCat {
    Bool,
    Int,
    Real,
    Char,
    BitVec(u32),
    Seq,
    Set,
    ISet,
    MultiSet,
    Map,
    IMap,
    Tuple(usize),
    Datatype(DefId),
    Newtype(DefId),
}

fn elem_ty_category(ty: &Ty) -> Option<ElemCat> {
    match ty.unwrap_subset_base() {
        Ty::Bool => Some(ElemCat::Bool),
        Ty::Int | Ty::Nat => Some(ElemCat::Int),
        Ty::Real => Some(ElemCat::Real),
        Ty::Char => Some(ElemCat::Char),
        Ty::BitVec(w) => Some(ElemCat::BitVec(*w)),
        Ty::Seq(_) => Some(ElemCat::Seq),
        Ty::Set(_) => Some(ElemCat::Set),
        Ty::ISet(_) => Some(ElemCat::ISet),
        Ty::MultiSet(_) => Some(ElemCat::MultiSet),
        Ty::Map(_, _) => Some(ElemCat::Map),
        Ty::IMap(_, _) => Some(ElemCat::IMap),
        Ty::Tuple(ts) => Some(ElemCat::Tuple(ts.len())),
        Ty::Datatype { id, .. } => Some(ElemCat::Datatype(*id)),
        Ty::Newtype { id, .. } => Some(ElemCat::Newtype(*id)),
        _ => None,
    }
}

fn check_collection_elems_compat(elems: &[TypedExpr], diags: &mut Vec<(Span, String)>) {
    let mut first: Option<(ElemCat, &Ty)> = None;
    for elem in elems {
        if let Some(cat) = elem_ty_category(&elem.ty) {
            if let Some((f_cat, f_ty)) = first {
                if cat != f_cat {
                    diags.push((
                        elem.span,
                        format!(
                            "all elements of display must have some common supertype (got '{}', expected '{}')",
                            elem.ty, f_ty
                        ),
                    ));
                }
            } else {
                first = Some((cat, &elem.ty));
            }
        }
    }
}

/// A constructor with parameters needs its arguments. The caller visits the parts of `pat`.
fn check_ctor_pattern(ctx: &ResolverCtx, pat: &TypedPattern, diags: &mut Vec<(Span, String)>) {
    if let TypedPattern::Ctor {
        datatype,
        ctor_idx,
        args,
        span,
        ..
    } = pat
        && args.is_empty()
        && let Some(dt) = ctx.datatype(*datatype)
        && let Some(ctor) = dt.ctors.get(*ctor_idx)
        && !ctor.params.is_empty()
    {
        diags.push((
            *span,
            format!(
                "constructor '{}' expects {} arguments, found 0",
                ctor.name,
                ctor.params.len()
            ),
        ));
    }
}

/// The functions that are used as values, without arguments.
struct NakedFunctions<'a> {
    ctx: &'a ResolverCtx,
    found: Vec<(DefId, Span)>,
}

impl NakedFunctions<'_> {
    /// A call of a function without parameters can also give an arrow value.
    fn is_naked(&self, func: DefId, ty: &Ty) -> bool {
        let is_arrow = |ty: &Ty| matches!(ty.unwrap_subset_base(), Ty::Arrow { .. });
        is_arrow(ty)
            && !(self.ctx.function(func))
                .is_some_and(|f| f.params.is_empty() && is_arrow(&f.return_ty))
    }
}

impl HirVisitor for NakedFunctions<'_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        if let TypedExprKind::Apply { callee, args } = &expr.kind
            && let TypedExprKind::FunctionCall {
                receiver,
                args: callee_args,
                ..
            } = &callee.kind
            && callee_args.is_empty()
        {
            for e in receiver.as_deref().into_iter().chain(args) {
                self.visit_expr(e);
            }
            return;
        }
        if let TypedExprKind::FunctionCall { func, args, .. } = &expr.kind
            && args.is_empty()
            && self.is_naked(*func, &expr.ty)
        {
            self.found.push((*func, expr.span));
        }
        walk_expr(self, expr);
    }
}

/// The calls of functions in a `decreases` clause.
struct FunctionCalls(Vec<(DefId, Span)>);

impl HirVisitor for FunctionCalls {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        if let TypedExprKind::FunctionCall { func, args, .. } = &expr.kind {
            self.0
                .push((*func, call_parenthesis(expr.span, args, "()")));
        }
        walk_expr(self, expr);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Polarity {
    Positive,
    Negative,
    Neither,
}

impl Polarity {
    fn flip(self) -> Self {
        match self {
            Self::Positive => Self::Negative,
            Self::Negative => Self::Positive,
            Self::Neither => Self::Neither,
        }
    }
}

fn expr_calls_scc(graph: &CallGraph, self_id: DefId, expr: &TypedExpr) -> bool {
    let mut calls = FunctionCalls(Vec::new());
    calls.visit_expr(expr);
    calls
        .0
        .into_iter()
        .any(|(target, _)| graph.in_same_component(self_id, target))
}

#[allow(clippy::too_many_lines)]
#[allow(clippy::too_many_arguments)]
fn check_pred_polarity(
    ctx: &ResolverCtx,
    meta: &super::meta::ValidationMeta,
    graph: &CallGraph,
    self_id: DefId,
    kind_label: &str,
    expr: &TypedExpr,
    polarity: Polarity,
    diags: &mut Vec<(Span, String)>,
) {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            args,
            receiver,
            ..
        } => {
            if polarity != Polarity::Positive && graph.in_same_component(self_id, *func) {
                diags.push((
                    expr.span,
                    format!(
                        "a {kind_label} predicate can be called recursively only in positive positions"
                    ),
                ));
            }
            if let Some(r) = receiver {
                check_pred_polarity(
                    ctx,
                    meta,
                    graph,
                    self_id,
                    kind_label,
                    r,
                    Polarity::Neither,
                    diags,
                );
            }
            for a in args {
                check_pred_polarity(
                    ctx,
                    meta,
                    graph,
                    self_id,
                    kind_label,
                    a,
                    Polarity::Neither,
                    diags,
                );
            }
        }
        TypedExprKind::Unary {
            op: UnOp::Not,
            expr: inner,
        } => {
            check_pred_polarity(
                ctx,
                meta,
                graph,
                self_id,
                kind_label,
                inner,
                polarity.flip(),
                diags,
            );
        }
        TypedExprKind::Binary {
            op: BinOp::Implies,
            left,
            right,
        } => {
            check_pred_polarity(
                ctx,
                meta,
                graph,
                self_id,
                kind_label,
                left,
                polarity.flip(),
                diags,
            );
            check_pred_polarity(
                ctx, meta, graph, self_id, kind_label, right, polarity, diags,
            );
        }
        TypedExprKind::Binary {
            op: BinOp::Explies,
            left,
            right,
        } => {
            check_pred_polarity(ctx, meta, graph, self_id, kind_label, left, polarity, diags);
            check_pred_polarity(
                ctx,
                meta,
                graph,
                self_id,
                kind_label,
                right,
                polarity.flip(),
                diags,
            );
        }
        TypedExprKind::Binary {
            op: BinOp::And | BinOp::Or,
            left,
            right,
        } => {
            check_pred_polarity(ctx, meta, graph, self_id, kind_label, left, polarity, diags);
            check_pred_polarity(
                ctx, meta, graph, self_id, kind_label, right, polarity, diags,
            );
        }
        TypedExprKind::Binary {
            op: BinOp::Equiv | BinOp::Eq | BinOp::Neq,
            left,
            right,
        } if matches!(left.ty, Ty::Bool) => {
            check_pred_polarity(
                ctx,
                meta,
                graph,
                self_id,
                kind_label,
                left,
                Polarity::Neither,
                diags,
            );
            check_pred_polarity(
                ctx,
                meta,
                graph,
                self_id,
                kind_label,
                right,
                Polarity::Neither,
                diags,
            );
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            check_pred_polarity(
                ctx,
                meta,
                graph,
                self_id,
                kind_label,
                cond,
                Polarity::Neither,
                diags,
            );
            check_pred_polarity(
                ctx,
                meta,
                graph,
                self_id,
                kind_label,
                then_branch,
                polarity,
                diags,
            );
            check_pred_polarity(
                ctx,
                meta,
                graph,
                self_id,
                kind_label,
                else_branch,
                polarity,
                diags,
            );
        }
        TypedExprKind::Quantifier {
            kind, range, body, ..
        } => {
            let forbidden = matches!(
                (kind_label, kind),
                ("greatest", bayleaf_syntax::QuantKind::Exists)
                    | ("least", bayleaf_syntax::QuantKind::Forall)
            );
            let calls_in_q = range
                .as_deref()
                .is_some_and(|r| expr_calls_scc(graph, self_id, r))
                || expr_calls_scc(graph, self_id, body);
            if forbidden
                && calls_in_q
                && let Some(bounds) = super::bounds::bounds_of_expr(ctx, meta, expr)
            {
                let mut reported = false;
                for (var, pool) in &bounds {
                    if !super::bounds::pool_is_finite(pool.as_ref())
                        && (super::bounds::may_involve_ordinal(ctx, meta, &var.ty)
                            || super::bounds::pool_is_non_finite_rank(pool.as_ref()))
                    {
                        let qword = if *kind == bayleaf_syntax::QuantKind::Exists {
                            "existential"
                        } else {
                            "universal"
                        };
                        diags.push((
                            expr.span,
                            format!(
                                "a {kind_label} predicate can be called recursively only in positive positions and cannot sit inside an unbounded {qword} quantifier over '{}', because values of that type may involve ORDINAL",
                                var.ty
                            ),
                        ));
                        reported = true;
                        break;
                    }
                }
                if reported {
                    return;
                }
            }
            if let Some(r) = range {
                let range_pol = match kind {
                    QuantKind::Forall => polarity.flip(),
                    QuantKind::Exists => polarity,
                };
                check_pred_polarity(ctx, meta, graph, self_id, kind_label, r, range_pol, diags);
            }
            check_pred_polarity(ctx, meta, graph, self_id, kind_label, body, polarity, diags);
        }
        TypedExprKind::SetComprehension {
            kind: bayleaf_syntax::CompKind::Iset | bayleaf_syntax::CompKind::Imap,
            range,
            term,
            map_val,
            ..
        } => {
            if range
                .as_deref()
                .is_some_and(|r| expr_calls_scc(graph, self_id, r))
                || term
                    .as_deref()
                    .is_some_and(|t| expr_calls_scc(graph, self_id, t))
                || map_val
                    .as_deref()
                    .is_some_and(|m| expr_calls_scc(graph, self_id, m))
            {
                diags.push((
                    expr.span,
                    format!(
                        "a {kind_label} predicate can be called recursively only in positive positions"
                    ),
                ));
            }
        }
        TypedExprKind::Match {
            scrutinee, cases, ..
        } => {
            check_pred_polarity(
                ctx,
                meta,
                graph,
                self_id,
                kind_label,
                scrutinee,
                Polarity::Neither,
                diags,
            );
            for c in cases {
                check_pred_polarity(
                    ctx, meta, graph, self_id, kind_label, &c.body, polarity, diags,
                );
            }
        }
        TypedExprKind::Let { body, .. } => {
            check_pred_polarity(ctx, meta, graph, self_id, kind_label, body, polarity, diags);
        }
        TypedExprKind::StmtExpr { expr: inner, .. } => {
            check_pred_polarity(
                ctx, meta, graph, self_id, kind_label, inner, polarity, diags,
            );
        }
        _ => {}
    }
}

/// The errors for uses of a function in its own cycle: as a value, in a `decreases` clause, and of
/// an extreme predicate in a position that is not positive.
pub(super) fn check_recursion(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &super::meta::ValidationMeta,
    graph: &CallGraph,
    diags: &mut Vec<(Span, String)>,
) {
    for f in &ctx.program.functions {
        if is_inc(pending, f.span) {
            continue;
        }
        let mut naked = NakedFunctions {
            ctx,
            found: Vec::new(),
        };
        walk_function(&mut naked, f);
        for (target, span) in naked.found {
            if graph.in_same_component(f.id, target) {
                diags.push((
                    span,
                    "cannot use naked function in recursive setting. Possible solution: eta expansion."
                        .to_owned(),
                ));
            }
        }
        let mut calls = FunctionCalls(Vec::new());
        for d in &f.decreases {
            calls.visit_decreases(d);
        }
        for (target, span) in calls.0 {
            if target == f.id {
                diags.push((
                    span,
                    "a decreases clause is not allowed to call the enclosing function".to_owned(),
                ));
            } else if graph.in_same_component(f.id, target) {
                let target_name = ctx.function(target).map_or("callee", |t| t.name.as_str());
                let caller = graph.name(&ctx.program, f.id);
                diags.push((
                    span,
                    format!(
                        "the decreases clause of function '{caller}' is not allowed to call '{target_name}', because they are mutually recursive"
                    ),
                ));
            }
        }
        if matches!(
            f.kind,
            FunctionKind::GreatestPredicate | FunctionKind::LeastPredicate
        ) && let Some(body) = &f.body
        {
            let kind_label = match f.kind {
                FunctionKind::LeastPredicate => "least",
                _ => "greatest",
            };
            check_pred_polarity(
                ctx,
                meta,
                graph,
                f.id,
                kind_label,
                body,
                Polarity::Positive,
                diags,
            );
        }
    }
}
