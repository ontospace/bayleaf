//! The parts of a proposition that Dafny proves one at a time (`BoogieGenerator.TrSplitExpr`), and
//! where it reports each part.

use std::collections::HashMap;

use bayleaf_core::Span;
use bayleaf_resolve::{FunctionHir, LocalId, Ty, TypedExpr, TypedExprKind};
use bayleaf_syntax::{BinOp, UnOp};

use crate::ir::ast::{AssertMeta, BBinOp, BUnOp, BoogieCmd, BoogieExpr};
use crate::lower::LowerCtx;
use crate::lower::expr::{expr_any, lower_assert_expr};

/// One part of a proposition.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GoalPart {
    /// The message belongs to the individual clause, including after
    /// specialization and splitting of function preconditions.
    pub error_message: Option<String>,
    pub at: Span,
    /// The parts of predicate bodies that `at` calls, from the outer to the inner.
    pub nested: Vec<Span>,
    pub cond: BoogieExpr,
}

/// A proposition as its parts. Their conjunction is the proposition.
#[derive(Debug, Clone)]
pub struct Goal {
    pub whole: BoogieExpr,
    pub parts: Vec<GoalPart>,
    /// Dafny proves something else than the whole expression, and so it reports the part and not
    /// the statement.
    pub is_split: bool,
}

/// What an error about a part says and where it is.
pub struct GoalError<'a> {
    /// The position of the error. If this is `None`, the error is at the part.
    pub at: Option<Span>,
    pub message: &'a str,
    pub kind: &'static str,
}

/// Splits `check`, which is `expr` as `lower_assert_expr` translates it.
pub(super) fn split_goal(ctx: &LowerCtx<'_>, expr: &TypedExpr, check: BoogieExpr) -> Goal {
    let mut parts = Vec::new();
    let whole = check.clone();
    let is_split = Splitter {
        ctx,
        actuals: HashMap::new(),
    }
    .split(expr, check, true, &|cond| cond, &mut parts);
    Goal {
        whole,
        parts,
        is_split,
    }
}

/// Adds the check of `whole`, for which Dafny makes the checks in `parts`.
pub(super) fn push_goal(
    ctx: &mut LowerCtx<'_>,
    whole: BoogieExpr,
    mut parts: Vec<BoogieCmd>,
    out: &mut Vec<BoogieCmd>,
) {
    match parts.as_mut_slice() {
        [BoogieCmd::Assert(_, cond)] => *cond = whole,
        [_, rest @ ..]
            if !rest
                .iter()
                .flat_map(BoogieCmd::checks)
                .any(|m| m.is_split_here) =>
        {
            ctx.renumber_parts(&mut parts);
            out.push(BoogieCmd::Goal { whole, parts });
            return;
        }
        _ => {}
    }
    out.append(&mut parts);
}

impl Goal {
    pub fn with_error(mut self, message: Option<&str>) -> Self {
        if let Some(text) = message {
            for part in &mut self.parts {
                part.error_message = Some(text.to_owned());
            }
        }
        self
    }

    /// Adds an obligation for each part. The part is a related location if `error` has a position.
    pub fn emit(
        self,
        ctx: &mut LowerCtx<'_>,
        error: &GoalError<'_>,
        out: &mut Vec<BoogieCmd>,
        mut change: impl FnMut(&mut AssertMeta),
    ) {
        let mut parts = Vec::with_capacity(self.parts.len());
        for part in self.parts {
            part.emit(ctx, error, &mut parts, &mut change);
        }
        push_goal(ctx, self.whole, parts, out);
    }
}

impl GoalPart {
    pub fn emit(
        self,
        ctx: &mut LowerCtx<'_>,
        error: &GoalError<'_>,
        out: &mut Vec<BoogieCmd>,
        mut change: impl FnMut(&mut AssertMeta),
    ) {
        let (at, related) = error.at.map_or((self.at, None), |at| (at, Some(self.at)));
        let mut meta = ctx.alloc_assert(at, related, error.message, error.kind);
        if self.error_message.is_some() {
            if meta.related.is_some() {
                meta.related_message = self.error_message;
            } else {
                meta.error_message = self.error_message;
            }
        }
        meta.nested = self.nested;
        change(&mut meta);
        out.push(BoogieCmd::Assert(meta, self.cond));
    }
}

struct Splitter<'c, 'p> {
    ctx: &'c LowerCtx<'p>,
    // Dafny substitutes actuals before splitting an inlined predicate.
    // A leaf that is exactly a formal inherits the argument's origin.
    actuals: HashMap<LocalId, Span>,
}

type Wrap<'w> = &'w dyn Fn(BoogieExpr) -> BoogieExpr;

impl Splitter<'_, '_> {
    /// Adds the parts of `check` with `wrap` around each. If `positive` is false, the parts are
    /// those of a proposition that a negation in `wrap` applies to. The result tells whether Dafny
    /// changes the expression.
    #[allow(clippy::too_many_lines)]
    fn split(
        &self,
        expr: &TypedExpr,
        check: BoogieExpr,
        positive: bool,
        wrap: Wrap<'_>,
        out: &mut Vec<GoalPart>,
    ) -> bool {
        use TypedExprKind as K;
        if matches!(expr.kind, K::Binary { .. }) && is_one_quantifier(expr, expr.span) {
            return self.whole(expr, wrap(check), out);
        }
        match (&expr.kind, check) {
            (
                K::Binary {
                    op: op @ (BinOp::And | BinOp::Or),
                    left,
                    right,
                },
                BoogieExpr::Binary(low, l, r),
            ) if (*op == BinOp::And) == positive
                && low == if positive { BBinOp::And } else { BBinOp::Or } =>
            {
                self.split(left, *l, positive, wrap, out);
                self.split(right, *r, positive, wrap, out);
                true
            }
            (
                K::Binary {
                    op: op @ (BinOp::Implies | BinOp::Explies),
                    left,
                    right,
                },
                BoogieExpr::Binary(BBinOp::Implies, l, r),
            ) => {
                let (premise, conclusion) = if *op == BinOp::Implies {
                    (left, right)
                } else {
                    (right, left)
                };
                if positive {
                    let wrap = |c| wrap(BoogieExpr::implies((*l).clone(), c));
                    self.split(conclusion, *r, true, &wrap, out);
                } else {
                    let wrap = |c| wrap(BoogieExpr::implies(c, (*r).clone()));
                    self.split(premise, *l, true, &wrap, out);
                }
                true
            }
            (
                K::Unary {
                    op: UnOp::Not,
                    expr: inner,
                },
                BoogieExpr::Unary(BUnOp::Not, c),
            ) => {
                let mut parts = Vec::new();
                let wrap = |c| wrap(BoogieExpr::Unary(BUnOp::Not, Box::new(c)));
                if self.split(inner, (*c).clone(), !positive, &wrap, &mut parts) {
                    out.append(&mut parts);
                    true
                } else {
                    self.whole(expr, wrap(*c), out)
                }
            }
            (
                K::If {
                    then_branch,
                    else_branch,
                    ..
                },
                BoogieExpr::Ite(c, t, e),
            ) => {
                let op = if positive {
                    BBinOp::Implies
                } else {
                    BBinOp::And
                };
                let not = BoogieExpr::Unary(BUnOp::Not, c.clone());
                let condition = *c;
                let then = |p| wrap(BoogieExpr::bin(op, condition.clone(), p));
                let other = |p| wrap(BoogieExpr::bin(op, not.clone(), p));
                self.split(then_branch, *t, positive, &then, out);
                self.split(else_branch, *e, positive, &other, out);
                true
            }
            (
                K::Let {
                    vars,
                    is_such_that: false,
                    rhs,
                    body,
                    ..
                },
                BoogieExpr::Let(binds, low),
            ) => self.split_let(
                expr,
                (vars.len() >= 2 && rhs.len() == 1, body),
                (binds, low),
                positive,
                wrap,
                out,
            ),
            (
                K::StmtExpr { stmt, expr: inner },
                BoogieExpr::Binary(BBinOp::Implies, premise, goal),
            ) if positive && super::expr::statement_conclusion(stmt).is_some() => {
                let wrap = |c| wrap(BoogieExpr::implies((*premise).clone(), c));
                self.split(inner, *goal, positive, &wrap, out);
                true
            }
            (K::StmtExpr { expr: inner, .. }, check) => {
                self.split(inner, check, positive, wrap, out);
                true
            }
            (K::Old { expr: inner, .. }, check) => self.split(inner, check, positive, wrap, out),
            (K::FunctionCall { func, .. }, check) if positive => {
                self.split_call(expr, *func, check, wrap, out)
            }
            (_, check) => self.whole(expr, wrap(check), out),
        }
    }

    fn split_let(
        &self,
        expr: &TypedExpr,
        (is_tuple, body): (bool, &TypedExpr),
        (binds, low): (Vec<(String, BoogieExpr)>, Box<BoogieExpr>),
        positive: bool,
        wrap: Wrap<'_>,
        out: &mut Vec<GoalPart>,
    ) -> bool {
        let mut parts = Vec::new();
        let outer = |c| wrap(BoogieExpr::Let(binds.clone(), Box::new(c)));
        let is_split = match *low {
            BoogieExpr::Let(elems, low) if is_tuple => {
                let inner = |c| outer(BoogieExpr::Let(elems.clone(), Box::new(c)));
                self.split(body, *low, positive, &inner, &mut parts)
            }
            low => self.split(body, low, positive, &outer, &mut parts),
        };
        if !is_split {
            // The only part is the whole proposition, and Dafny reports it at the `var`.
            for part in &mut parts {
                part.at = expr.span;
            }
        }
        out.append(&mut parts);
        is_split
    }

    fn split_call(
        &self,
        expr: &TypedExpr,
        func: bayleaf_resolve::DefId,
        check: BoogieExpr,
        wrap: Wrap<'_>,
        out: &mut Vec<GoalPart>,
    ) -> bool {
        let callee = (self.ctx.functions_by_id.get(&func).copied())
            .filter(|f| !f.is_opaque && !self.ctx.contains_hide);
        let Some(body) = callee.and_then(|f| f.body.as_ref()) else {
            return self.whole(expr, wrap(check), out);
        };
        if let BoogieExpr::Binary(BBinOp::Or, call, unfolded) = check {
            // `call || (canCall && body)`
            if let BoogieExpr::Binary(BBinOp::And, can_call, low) = *unfolded {
                let mut parts = Vec::new();
                let wrap = |c| {
                    let part = BoogieExpr::and((*can_call).clone(), c);
                    wrap(BoogieExpr::or((*call).clone(), part))
                };
                let actuals = match (&expr.kind, callee) {
                    (TypedExprKind::FunctionCall { args, .. }, Some(f)) => f
                        .params
                        .iter()
                        .zip(args)
                        .map(|(p, a)| (p.id, self.origin(a)))
                        .collect(),
                    _ => HashMap::new(),
                };
                Self {
                    ctx: self.ctx,
                    actuals,
                }
                .split(body, *low, true, &wrap, &mut parts);
                for mut part in parts {
                    part.nested.insert(0, part.at);
                    part.at = expr.span;
                    out.push(part);
                }
                return true;
            }
            let check = BoogieExpr::Binary(BBinOp::Or, call, unfolded);
            self.whole(expr, wrap(check), out);
            return true;
        }
        self.whole(expr, wrap(check), out);
        true
    }

    fn origin(&self, expr: &TypedExpr) -> Span {
        if let TypedExprKind::Local(id, _) = &expr.kind {
            return self.actuals.get(id).copied().unwrap_or(expr.span);
        }
        expr.span
    }

    /// Keeps `expr` in one piece. Dafny then only changes how far recursive functions unfold.
    fn whole(&self, expr: &TypedExpr, cond: BoogieExpr, out: &mut Vec<GoalPart>) -> bool {
        // The Boogie expression for a Boolean goal cancels pairs of leading
        // negations. Use its origin while preserving the entire condition.
        let mut inner = expr;
        let mut negated = false;
        while let TypedExprKind::Unary {
            op: UnOp::Not,
            expr: operand,
        } = &inner.kind
            && matches!(inner.ty.unwrap_subset_base(), Ty::Bool)
        {
            negated = !negated;
            inner = operand;
        }
        let origin = if negated { expr } else { inner };
        // Dafny reports the call of a function value at the function.
        let at = match &origin.kind {
            TypedExprKind::Apply { callee, .. } => callee.span,
            _ => self.origin(origin),
        };
        out.push(GoalPart {
            error_message: None,
            at,
            nested: Vec::new(),
            cond,
        });
        matches!(expr.ty.unwrap_subset_base(), Ty::Bool) && calls_with_fuel(self.ctx, expr)
    }
}

/// Whether `expr` has only parts of one quantifier of the program, the one at `span`, that Dafny
/// does not split.
fn is_one_quantifier(expr: &TypedExpr, span: Span) -> bool {
    expr.span == span
        && match &expr.kind {
            TypedExprKind::Quantifier { no_split, .. } => *no_split,
            TypedExprKind::Binary {
                op: BinOp::And | BinOp::Or,
                left,
                right,
            } => is_one_quantifier(left, span) && is_one_quantifier(right, span),
            _ => false,
        }
}

/// The parts of the preconditions of `callee` for the arguments `call_args` of `callee#pre`.
pub(super) fn precondition_parts(
    ctx: &mut LowerCtx<'_>,
    callee: &FunctionHir,
    owner_args: &[Ty],
    type_args: &[Ty],
    call_args: &[BoogieExpr],
) -> (Option<BoogieExpr>, Vec<GoalPart>) {
    let this = callee.this_param.as_ref().filter(|_| !callee.is_static);
    let params = this.into_iter().chain(&callee.params);
    let first = call_args.len() - params.clone().count();
    let mut env = HashMap::new();
    let mut binds = Vec::new();
    for (param, arg) in params.zip(call_args.iter().skip(first)) {
        let value = match arg {
            BoogieExpr::Var(_) | BoogieExpr::IntLit(_) | BoogieExpr::BoolLit(_) => arg.clone(),
            _ => {
                let name = ctx.fresh_part_var("pre_arg");
                binds.push((name.clone(), arg.clone()));
                BoogieExpr::Var(name)
            }
        };
        env.insert(param.id, value);
    }

    let owner_tags = ctx.owner_tag_args(callee.enclosing_datatype, callee.is_static, owner_args);
    let tags: Vec<_> = (callee.type_params.iter().zip(type_args))
        .map(|(tp, ty)| (tp.id, ctx.type_tag_expr(ty), ty.clone()))
        .collect();
    let caller_tags = ctx.active_type_param_tags.clone();
    let caller_tys = ctx.active_type_param_tys.clone();
    let caller_this = (ctx.cur_this.clone(), ctx.cur_this_sort.clone());
    ctx.bind_owner_tags(callee.enclosing_datatype, owner_tags);
    for (id, tag, ty) in tags {
        ctx.active_type_param_tags.insert(id, tag);
        ctx.active_type_param_tys.insert(id, ty);
    }
    if let Some(this) = this {
        ctx.cur_this = env.get(&this.id).cloned();
        ctx.cur_this_sort = Some(ctx.sort_of_ty(&this.ty));
    }
    // A binder may occur inside a predicate inlined while lowering a
    // clause. The erased #pre cannot represent the instantiated domain.
    let previous = std::mem::take(&mut ctx.instantiated_binder);
    let mut clauses = Vec::new();
    let mut parts = Vec::new();
    for requires in &callee.requires {
        let check = lower_assert_expr(ctx, &requires.expr, &env, None);
        let goal =
            split_goal(ctx, &requires.expr, check).with_error(requires.error_message.as_deref());
        clauses.push(goal.whole);
        parts.extend(goal.parts);
    }
    let specialize = std::mem::replace(&mut ctx.instantiated_binder, previous);
    let mut whole = (specialize && !type_args.is_empty()).then(|| {
        // Keep every implicit parameter guard from #pre.
        this.into_iter()
            .chain(&callee.params)
            .filter_map(|p| ctx.type_constraint(env.get(&p.id)?, &p.ty))
            .chain(clauses)
            .fold(BoogieExpr::BoolLit(true), BoogieExpr::and)
    });
    ctx.active_type_param_tags = caller_tags;
    ctx.active_type_param_tys = caller_tys;
    (ctx.cur_this, ctx.cur_this_sort) = caller_this;

    if !binds.is_empty() {
        for part in &mut parts {
            let cond = std::mem::replace(&mut part.cond, BoogieExpr::BoolLit(true));
            part.cond = BoogieExpr::Let(binds.clone(), Box::new(cond));
        }
        whole = whole.map(|cond| BoogieExpr::Let(binds, Box::new(cond)));
    }
    (whole, parts)
}

/// One of the expressions that can be the result of a function body. Dafny checks a postcondition
/// for each of them.
pub(super) struct BodyResult {
    pub at: Span,
    path: Vec<PathStep>,
}

#[derive(Clone)]
enum PathStep {
    If(BoogieExpr),
    Let(Vec<(String, BoogieExpr)>),
}

impl BodyResult {
    /// `cond` for this result only.
    pub fn when_reached(&self, cond: BoogieExpr) -> BoogieExpr {
        self.path.iter().rev().fold(cond, |cond, step| match step {
            PathStep::If(test) => BoogieExpr::implies(test.clone(), cond),
            PathStep::Let(binds) => BoogieExpr::Let(binds.clone(), Box::new(cond)),
        })
    }
}

/// The results of `body`, which `lowered` is the translation of.
pub(super) fn body_results(
    ctx: &LowerCtx<'_>,
    body: &TypedExpr,
    lowered: &BoogieExpr,
) -> Vec<BodyResult> {
    let mut results = Vec::new();
    collect_results(ctx, body, lowered, &mut Vec::new(), &mut results);
    if let [only] = results.as_mut_slice() {
        only.path.clear();
    }
    results
}

fn collect_results(
    ctx: &LowerCtx<'_>,
    expr: &TypedExpr,
    lowered: &BoogieExpr,
    path: &mut Vec<PathStep>,
    out: &mut Vec<BodyResult>,
) {
    let depth = path.len();
    match (&expr.kind, lowered) {
        (
            TypedExprKind::If {
                then_branch,
                else_branch,
                ..
            },
            BoogieExpr::Ite(test, then, other),
        ) => {
            path.push(PathStep::If((**test).clone()));
            collect_results(ctx, then_branch, then, path, out);
            path.truncate(depth);
            let not = BoogieExpr::Unary(BUnOp::Not, test.clone());
            path.push(PathStep::If(not));
            collect_results(ctx, else_branch, other, path, out);
        }
        (
            TypedExprKind::Let {
                vars,
                is_such_that: false,
                rhs,
                body,
                ..
            },
            BoogieExpr::Let(binds, low),
        ) => {
            path.push(PathStep::Let(binds.clone()));
            let mut low = &**low;
            if vars.len() >= 2
                && rhs.len() == 1
                && let BoogieExpr::Let(elems, inner) = low
            {
                path.push(PathStep::Let(elems.clone()));
                low = inner;
            }
            collect_results(ctx, body, low, path, out);
        }
        (TypedExprKind::StmtExpr { expr: inner, .. }, _) => {
            collect_results(ctx, inner, lowered, path, out);
        }
        _ => out.push(BodyResult {
            at: ctx.value_span(expr),
            path: path.clone(),
        }),
    }
    path.truncate(depth);
}

/// Whether `expr` calls a function that has a fuel argument in Dafny (`Function.IsFuelAware`).
fn calls_with_fuel(ctx: &LowerCtx<'_>, expr: &TypedExpr) -> bool {
    expr_any(expr, &mut |e| {
        matches!(&e.kind, TypedExprKind::FunctionCall { func, .. }
            if ctx.functions_by_id.get(func).is_some_and(|f| f.is_recursive || f.fuel.is_some()))
    })
}
