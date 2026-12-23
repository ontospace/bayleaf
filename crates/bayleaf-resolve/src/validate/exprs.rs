use std::collections::{BTreeSet, HashMap, HashSet};

use bayleaf_core::Span;
use bayleaf_syntax::{BinOp, FunctionKind, QuantKind, UnOp};

use crate::model::hir::{TypedDecreases, TypedExpr, TypedExprKind, TypedPattern};
use crate::model::scope::ResolverCtx;
use crate::model::types::{DefId, Ty};
use crate::passes::decl_resolve::PendingUnits;

use super::meta::{ValidationMeta, is_inc};
use super::types::{is_cast_or_is_compatible, is_static_subset_of};
use super::visitor::{HirVisitor, walk_expr, walk_pattern};

pub(super) fn validate_expressions(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
    diags: &mut Vec<(Span, String)>,
) {
    let mut validator = ExprValidator { ctx, meta, diags };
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

    check_recursion_and_coinductive(ctx, pending, diags);
}

struct ExprValidator<'a> {
    ctx: &'a ResolverCtx,
    meta: &'a ValidationMeta,
    diags: &'a mut Vec<(Span, String)>,
}

impl HirVisitor for ExprValidator<'_> {
    #[allow(clippy::too_many_lines)]
    fn visit_expr(&mut self, expr: &TypedExpr) {
        match &expr.kind {
            TypedExprKind::IntLit(s) => {
                if let Ty::BitVec(width) = expr.ty.unwrap_newtype_and_subset_base() {
                    check_bv_literal(s, *width, expr.span, self.diags);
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
            } => {
                if !is_cast_or_is_compatible(self.ctx, &inner.ty, target) {
                    self.diags.push((
                        expr.span,
                        format!(
                            "type test for type '{target}' must be from an expression assignable to it (got '{}')",
                            inner.ty
                        ),
                    ));
                } else if !self.ctx.type_system_refresh
                    && matches!(target, Ty::Nat | Ty::Subset { .. })
                    && !matches!(
                        target.unwrap_newtype_and_subset_base(),
                        Ty::Class { .. } | Ty::Trait { .. } | Ty::Object { .. } | Ty::Array { .. }
                    )
                    && !is_static_subset_of(&inner.ty, target)
                {
                    self.diags.push((
                        expr.span,
                        format!(
                            "in the legacy resolver, a type test to '{target}' requires the expression to already be of type '{target}' or a subset of it (got '{}')",
                            inner.ty
                        ),
                    ));
                }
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
                        for idx in indices {
                            let base = idx.ty.unwrap_newtype_and_subset_base();
                            if !base.is_int_family()
                                && !matches!(base, Ty::BitVec(_) | Ty::Proxy(_) | Ty::Error)
                            {
                                self.diags.push((
                                    idx.span,
                                    format!(
                                        "multi-element selection expression must have an integer or bitvector type (got '{}')",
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
            TypedExprKind::Cast { expr: inner, to } => {
                if let (Ty::Class { id: i1, .. }, Ty::Class { id: i2, .. }) = (
                    inner.ty.unwrap_newtype_and_subset_base(),
                    to.unwrap_newtype_and_subset_base(),
                ) && i1 == i2
                    && !is_cast_or_is_compatible(self.ctx, &inner.ty, to)
                {
                    self.diags.push((
                        expr.span,
                        format!(
                            "a type cast to a reference type ({to}) must be from a compatible type (got {}); this cast could never succeed",
                            inner.ty
                        ),
                    ));
                }
            }
            _ => {}
        }
        walk_expr(self, expr);
    }

    fn visit_pattern(&mut self, pat: &TypedPattern) {
        check_pat_dup_vars(pat, &mut HashSet::new(), self.diags);
        check_hir_pattern_inner(self.ctx, pat, self.diags);
        walk_pattern(self, pat);
    }
}

fn check_bv_literal(lit: &str, width: u32, span: Span, diags: &mut Vec<(Span, String)>) {
    if !bv_literal_fits(lit, width) {
        diags.push((span, format!("literal '{lit}' out of range for bv{width}")));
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

fn check_pat_dup_vars<'a>(
    pat: &'a TypedPattern,
    seen: &mut HashSet<&'a str>,
    diags: &mut Vec<(Span, String)>,
) {
    match pat {
        TypedPattern::Var(v) => {
            if !v.name.is_empty() && !v.name.starts_with('_') && !seen.insert(v.name.as_str()) {
                diags.push((
                    v.span,
                    format!("Duplicate parameter name in pattern: {}", v.name),
                ));
            }
        }
        TypedPattern::Ctor { args, .. } => {
            for a in args {
                check_pat_dup_vars(a, seen, diags);
            }
        }
        TypedPattern::Tuple { elems, .. } => {
            for e in elems {
                check_pat_dup_vars(e, seen, diags);
            }
        }
        TypedPattern::Or { .. } | TypedPattern::Wildcard(..) | TypedPattern::Lit(_) => {}
    }
}

fn pattern_binds_vars(pat: &TypedPattern) -> bool {
    match pat {
        TypedPattern::Var(_) => true,
        TypedPattern::Ctor { args, .. } => args.iter().any(pattern_binds_vars),
        TypedPattern::Tuple { elems, .. } => elems.iter().any(pattern_binds_vars),
        TypedPattern::Or { left, right, .. } => {
            pattern_binds_vars(left) || pattern_binds_vars(right)
        }
        TypedPattern::Wildcard(..) | TypedPattern::Lit(_) => false,
    }
}

fn check_hir_pattern_inner(ctx: &ResolverCtx, pat: &TypedPattern, diags: &mut Vec<(Span, String)>) {
    match pat {
        TypedPattern::Or {
            left, right, span, ..
        } => {
            if pattern_binds_vars(left) || pattern_binds_vars(right) {
                diags.push((
                    *span,
                    "Disjunctive patterns may not bind variables".to_owned(),
                ));
            }
            check_hir_pattern_inner(ctx, left, diags);
            check_hir_pattern_inner(ctx, right, diags);
        }
        TypedPattern::Ctor {
            datatype,
            ctor_idx,
            args,
            span,
            ..
        } => {
            if args.is_empty()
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
            for a in args {
                check_hir_pattern_inner(ctx, a, diags);
            }
        }
        TypedPattern::Tuple { elems, .. } => {
            for e in elems {
                check_hir_pattern_inner(ctx, e, diags);
            }
        }
        _ => {}
    }
}

struct FnCallCollector {
    calls: BTreeSet<DefId>,
    naked: Vec<(DefId, Span)>,
}

impl HirVisitor for FnCallCollector {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        match &expr.kind {
            TypedExprKind::FunctionCall {
                func,
                receiver,
                prefix_k,
                args,
                ..
            } => {
                if args.is_empty() && matches!(expr.ty.unwrap_subset_base(), Ty::Arrow { .. }) {
                    self.naked.push((*func, expr.span));
                }
                self.calls.insert(*func);
                if let Some(r) = receiver {
                    self.visit_expr(r);
                }
                if let Some(k) = prefix_k {
                    self.visit_expr(k);
                }
                for a in args {
                    self.visit_expr(a);
                }
            }
            TypedExprKind::Apply { callee, args } => {
                if let TypedExprKind::FunctionCall {
                    func,
                    receiver,
                    args: cargs,
                    ..
                } = &callee.kind
                    && cargs.is_empty()
                {
                    self.calls.insert(*func);
                    if let Some(r) = receiver {
                        self.visit_expr(r);
                    }
                } else {
                    self.visit_expr(callee);
                }
                for a in args {
                    self.visit_expr(a);
                }
            }
            _ => walk_expr(self, expr),
        }
    }
}

fn fn_can_reach(adj: &HashMap<DefId, HashSet<DefId>>, src: DefId, dst: DefId) -> bool {
    let mut seen = HashSet::new();
    let mut stack = vec![src];
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) {
            continue;
        }
        if let Some(nexts) = adj.get(&cur) {
            for &nx in nexts {
                if nx == dst {
                    return true;
                }
                stack.push(nx);
            }
        }
    }
    false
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

#[allow(clippy::too_many_lines)]
fn check_pred_polarity(
    adj: &HashMap<DefId, HashSet<DefId>>,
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
            if polarity != Polarity::Positive
                && (*func == self_id || fn_can_reach(adj, *func, self_id))
            {
                diags.push((
                    expr.span,
                    format!(
                        "a {kind_label} predicate can be called recursively only in positive positions"
                    ),
                ));
            }
            if let Some(r) = receiver {
                check_pred_polarity(adj, self_id, kind_label, r, Polarity::Neither, diags);
            }
            for a in args {
                check_pred_polarity(adj, self_id, kind_label, a, Polarity::Neither, diags);
            }
        }
        TypedExprKind::Unary {
            op: UnOp::Not,
            expr: inner,
        } => {
            check_pred_polarity(adj, self_id, kind_label, inner, polarity.flip(), diags);
        }
        TypedExprKind::Binary {
            op: BinOp::Implies,
            left,
            right,
        } => {
            check_pred_polarity(adj, self_id, kind_label, left, polarity.flip(), diags);
            check_pred_polarity(adj, self_id, kind_label, right, polarity, diags);
        }
        TypedExprKind::Binary {
            op: BinOp::Explies,
            left,
            right,
        } => {
            check_pred_polarity(adj, self_id, kind_label, left, polarity, diags);
            check_pred_polarity(adj, self_id, kind_label, right, polarity.flip(), diags);
        }
        TypedExprKind::Binary {
            op: BinOp::And | BinOp::Or,
            left,
            right,
        } => {
            check_pred_polarity(adj, self_id, kind_label, left, polarity, diags);
            check_pred_polarity(adj, self_id, kind_label, right, polarity, diags);
        }
        TypedExprKind::Binary {
            op: BinOp::Equiv | BinOp::Eq | BinOp::Neq,
            left,
            right,
        } if matches!(left.ty, Ty::Bool) => {
            check_pred_polarity(adj, self_id, kind_label, left, Polarity::Neither, diags);
            check_pred_polarity(adj, self_id, kind_label, right, Polarity::Neither, diags);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            check_pred_polarity(adj, self_id, kind_label, cond, Polarity::Neither, diags);
            check_pred_polarity(adj, self_id, kind_label, then_branch, polarity, diags);
            check_pred_polarity(adj, self_id, kind_label, else_branch, polarity, diags);
        }
        TypedExprKind::Quantifier {
            kind, range, body, ..
        } => {
            if let Some(r) = range {
                let range_pol = match kind {
                    QuantKind::Forall => polarity.flip(),
                    QuantKind::Exists => polarity,
                };
                check_pred_polarity(adj, self_id, kind_label, r, range_pol, diags);
            }
            check_pred_polarity(adj, self_id, kind_label, body, polarity, diags);
        }
        TypedExprKind::Match {
            scrutinee, cases, ..
        } => {
            check_pred_polarity(
                adj,
                self_id,
                kind_label,
                scrutinee,
                Polarity::Neither,
                diags,
            );
            for c in cases {
                check_pred_polarity(adj, self_id, kind_label, &c.body, polarity, diags);
            }
        }
        TypedExprKind::Let { body, .. } => {
            check_pred_polarity(adj, self_id, kind_label, body, polarity, diags);
        }
        TypedExprKind::StmtExpr { expr: inner, .. } => {
            check_pred_polarity(adj, self_id, kind_label, inner, polarity, diags);
        }
        _ => {}
    }
}

fn check_recursion_and_coinductive(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    diags: &mut Vec<(Span, String)>,
) {
    let mut adj: HashMap<DefId, HashSet<DefId>> = HashMap::new();
    let mut naked_in_fn: HashMap<DefId, Vec<(DefId, Span)>> = HashMap::new();
    let mut dec_calls_in_fn: HashMap<DefId, Vec<(DefId, Span)>> = HashMap::new();

    for f in &ctx.program.functions {
        let mut collector = FnCallCollector {
            calls: BTreeSet::new(),
            naked: Vec::new(),
        };
        if let Some(b) = &f.body {
            collector.visit_expr(b);
        }
        for r in &f.requires {
            collector.visit_expr(&r.expr);
        }
        let mut reads_collector = FnCallCollector {
            calls: collector.calls,
            naked: Vec::new(),
        };
        for r in &f.reads {
            reads_collector.visit_expr(r);
        }
        let mut calls: HashSet<DefId> = reads_collector.calls.into_iter().collect();
        let mut dec_calls = Vec::new();
        for d in &f.decreases {
            if let TypedDecreases::Expr(e) = d {
                let mut dc = FnCallCollector {
                    calls: BTreeSet::new(),
                    naked: Vec::new(),
                };
                dc.visit_expr(e);
                for cid in dc.calls {
                    calls.insert(cid);
                    dec_calls.push((cid, e.span));
                }
            }
        }
        adj.insert(f.id, calls);
        naked_in_fn.insert(f.id, collector.naked);
        dec_calls_in_fn.insert(f.id, dec_calls);
    }

    for f in &ctx.program.functions {
        if is_inc(pending, f.span) {
            continue;
        }
        if let Some(naked) = naked_in_fn.get(&f.id) {
            for &(target, span) in naked {
                if target == f.id || fn_can_reach(&adj, target, f.id) {
                    diags.push((
                        span,
                        "cannot use naked function in recursive setting. Possible solution: eta expansion.".to_owned(),
                    ));
                }
            }
        }
        if let Some(dcs) = dec_calls_in_fn.get(&f.id) {
            for &(target, span) in dcs {
                if target == f.id || fn_can_reach(&adj, target, f.id) {
                    let tname = ctx.function(target).map_or("callee", |tf| tf.name.as_str());
                    diags.push((
                        span,
                        format!(
                            "the decreases clause of function '{}' is not allowed to call '{tname}', because they are mutually recursive",
                            f.name
                        ),
                    ));
                }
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
            check_pred_polarity(&adj, f.id, kind_label, body, Polarity::Positive, diags);
        }
    }
}
