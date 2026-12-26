//! Bounds for the variables of quantifiers and comprehensions, as `BoundsDiscovery.cs` in Dafny
//! 4.11.0 finds them.
//!
//! Dafny gives each variable the bound with the highest preference, also when a bound with a lower
//! preference has more useful properties. Then two rules use the bounds: a finite set or map needs
//! finite bounds, and a declaration whose value cannot depend on the heap needs bounds that do not
//! depend on the allocated references.

use std::collections::HashSet;

use bayleaf_core::Span;
use bayleaf_syntax::{BinOp, CompKind, FunctionKind, QuantKind, UnOp};

use crate::model::hir::{
    FunctionHir, SpecClauseHir, TypedDecreases, TypedExpr, TypedExprKind, VarDeclHir,
};
use crate::model::scope::ResolverCtx;
use crate::model::types::{DefId, LocalId, Ty};
use crate::passes::decl_resolve::PendingUnits;

use super::meta::{ValidationMeta, is_inc};
use super::types::{contains_no_references, is_enumerable_ty, is_finite_ty};
use crate::model::visitor::{HirVisitor, walk_expr};

/// The bound variables that occur in an expression.
type Vars = Vec<LocalId>;

/// `BoundedPool` in Dafny.
#[derive(Clone, Default)]
#[allow(clippy::struct_excessive_bools)]
pub(super) struct Pool {
    preference: u8,
    finite: bool,
    enumerable: bool,
    alloc_independent: bool,
    /// True when the bound came from a rank relation `x < y` whose upper bound may hold an `imap`/`iset`.
    non_finite_rank: bool,
    /// The variables in the lower and the upper limit of an integer range.
    int_range: Option<(Option<Vars>, Option<Vars>)>,
}

impl Pool {
    fn new(preference: u8, finite: bool, enumerable: bool) -> Self {
        Self {
            preference,
            finite,
            enumerable,
            alloc_independent: true,
            non_finite_rank: false,
            int_range: None,
        }
    }

    fn exact() -> Self {
        Self::new(15, true, true)
    }

    fn int_range(lo: Option<Vars>, hi: Option<Vars>) -> Self {
        let closed = lo.is_some() && hi.is_some();
        Self {
            int_range: Some((lo, hi)),
            ..Self::new(if closed { 5 } else { 4 }, closed, true)
        }
    }

    fn best(found: Vec<Self>) -> Option<Self> {
        let (mut lows, mut highs, mut pools) = (Vec::new(), Vec::new(), Vec::new());
        for pool in found {
            match pool.int_range {
                Some((Some(lo), None)) => lows.push(lo),
                Some((None, Some(hi))) => highs.push(hi),
                _ => pools.push(pool),
            }
        }
        let (mut lows, mut highs) = (lows.into_iter(), highs.into_iter());
        loop {
            let (lo, hi) = (lows.next(), highs.next());
            if lo.is_none() && hi.is_none() {
                break;
            }
            pools.push(Self::int_range(lo, hi));
        }
        pools
            .into_iter()
            .reduce(|best, pool| match (&best.int_range, &pool.int_range) {
                (Some((lo, hi)), Some((other_lo, other_hi))) => Self::int_range(
                    lo.clone().or_else(|| other_lo.clone()),
                    hi.clone().or_else(|| other_hi.clone()),
                ),
                _ if (pool.preference, pool.finite) > (best.preference, best.finite) => pool,
                _ => best,
            })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RelOp {
    Eq,
    Lt,
    Le,
    In,
    Subset,
    /// The left datatype value is a part of the right one.
    Rank,
}

enum Fact<'a> {
    Rel(RelOp, &'a TypedExpr, &'a TypedExpr),
    /// `0 <= x`, for the type `nat`.
    NonNegative,
    Other(&'a TypedExpr),
}

/// A condition that holds for all values. A condition from the type of a variable has the name of
/// the variable in the type declaration, and `alias` maps it to the bound variable.
struct Conjunct<'a> {
    alias: Option<(LocalId, LocalId)>,
    fact: Fact<'a>,
}

struct Discovery<'a> {
    ctx: &'a ResolverCtx,
    meta: &'a ValidationMeta,
    conjuncts: Vec<Conjunct<'a>>,
}

impl<'a> Discovery<'a> {
    fn new(ctx: &'a ResolverCtx, meta: &'a ValidationMeta, vars: &[VarDeclHir]) -> Self {
        let mut found = Self {
            ctx,
            meta,
            conjuncts: Vec::new(),
        };
        for var in vars {
            found.add_type_constraints(var.id, &var.ty);
        }
        found
    }

    fn add_type_constraints(&mut self, var: LocalId, ty: &Ty) {
        let ctx = self.ctx;
        let base = match ty {
            Ty::Nat => {
                self.conjuncts.push(Conjunct {
                    alias: Some((var, var)),
                    fact: Fact::NonNegative,
                });
                return;
            }
            Ty::Subset { id, base, .. } => {
                if let Some(decl) = ctx.subset(*id) {
                    self.add(&decl.constraint, true, Some((decl.binder.id, var)));
                }
                base
            }
            Ty::Newtype { id, base, .. } => {
                if let Some(decl) = ctx.newtype(*id)
                    && let (Some(binder), Some(constraint)) = (&decl.binder, &decl.constraint)
                {
                    self.add(constraint, true, Some((binder.id, var)));
                }
                base
            }
            _ => return,
        };
        self.add_type_constraints(var, base);
    }

    /// `NormalizedConjuncts` in Dafny. With `polarity` false, adds the conjuncts of `!expr`.
    fn add(&mut self, expr: &'a TypedExpr, polarity: bool, alias: Option<(LocalId, LocalId)>) {
        match &expr.kind {
            TypedExprKind::Binary { op, left, right } => match (op, polarity) {
                (BinOp::And, true) | (BinOp::Or, false) => {
                    self.add(left, polarity, alias);
                    self.add(right, polarity, alias);
                }
                (BinOp::Implies, false) => {
                    self.add(left, true, alias);
                    self.add(right, false, alias);
                }
                (BinOp::Explies, false) => {
                    self.add(right, true, alias);
                    self.add(left, false, alias);
                }
                _ => self.add_relation(*op, left, right, polarity, alias),
            },
            TypedExprKind::Unary {
                op: UnOp::Not,
                expr,
            } => self.add(expr, !polarity, alias),
            TypedExprKind::ChainedRel { first, ops } if polarity || ops.len() == 1 => {
                let mut left = first.as_ref();
                for (op, right) in ops {
                    self.add_relation(*op, left, right, polarity, alias);
                    left = right;
                }
            }
            _ if polarity => self.conjuncts.push(Conjunct {
                alias,
                fact: Fact::Other(expr),
            }),
            _ => {}
        }
    }

    fn add_relation(
        &mut self,
        op: BinOp,
        left: &'a TypedExpr,
        right: &'a TypedExpr,
        polarity: bool,
        alias: Option<(LocalId, LocalId)>,
    ) {
        let ty = left.ty.unwrap_newtype_and_subset_base();
        let is_collection = matches!(
            ty,
            Ty::Set(_) | Ty::ISet(_) | Ty::MultiSet(_) | Ty::Seq(_) | Ty::Map(..) | Ty::IMap(..)
        );
        // One side can have another type, such as a type parameter.
        let is_rank = [left, right]
            .iter()
            .any(|e| matches!(e.ty.unwrap_newtype_and_subset_base(), Ty::Datatype { .. }));
        let fact = match (op, polarity) {
            (BinOp::Eq, true) => Fact::Rel(RelOp::Eq, left, right),
            (BinOp::Neq, false) if !is_collection => Fact::Rel(RelOp::Eq, left, right),
            (BinOp::In, true) | (BinOp::NotIn, false) => Fact::Rel(RelOp::In, left, right),
            (BinOp::Le, true) if matches!(ty, Ty::Set(_) | Ty::ISet(_)) => {
                Fact::Rel(RelOp::Subset, left, right)
            }
            (BinOp::Lt, true) if is_rank => Fact::Rel(RelOp::Rank, left, right),
            (BinOp::Gt, true) if is_rank => Fact::Rel(RelOp::Rank, right, left),
            _ if !matches!(ty, Ty::Int | Ty::Nat) => return,
            (BinOp::Lt, true) | (BinOp::Ge, false) => Fact::Rel(RelOp::Lt, left, right),
            (BinOp::Le, true) | (BinOp::Gt, false) => Fact::Rel(RelOp::Le, left, right),
            (BinOp::Gt, true) | (BinOp::Le, false) => Fact::Rel(RelOp::Lt, right, left),
            (BinOp::Ge, true) | (BinOp::Lt, false) => Fact::Rel(RelOp::Le, right, left),
            _ => return,
        };
        self.conjuncts.push(Conjunct { alias, fact });
    }

    /// The best bounds, and the variables in the order that gives them.
    fn bounds_in_best_order<'v>(
        &self,
        vars: &'v [VarDeclHir],
    ) -> Vec<(&'v VarDeclHir, Option<Pool>)> {
        let forward: Vec<_> = vars.iter().collect();
        let bounds = self.bounds(&forward);
        if vars.len() > 1 {
            let backward: Vec<_> = vars.iter().rev().collect();
            let other = self.bounds(&backward);
            if is_better(&other, &bounds) {
                return backward.into_iter().zip(other).collect();
            }
        }
        forward.into_iter().zip(bounds).collect()
    }

    fn bounds(&self, vars: &[&VarDeclHir]) -> Vec<Option<Pool>> {
        let mut known = vec![None; vars.len()];
        for index in (0..vars.len()).rev() {
            known[index] = Pool::best(self.pools(vars, index, &known));
        }
        known
    }

    fn pools(&self, vars: &[&VarDeclHir], index: usize, known: &[Option<Pool>]) -> Vec<Pool> {
        let var = vars[index];
        let mut pools: Vec<Pool> = self.pool_of_type(&var.ty).into_iter().collect();
        for conjunct in &self.conjuncts {
            let pool = match &conjunct.fact {
                Fact::NonNegative => (conjunct.alias == Some((var.id, var.id)))
                    .then(|| Pool::int_range(Some(Vars::new()), None)),
                Fact::Other(expr) => self.pool_of_condition(expr, var.id, conjunct.alias),
                Fact::Rel(op, left, right) => {
                    Side::isolate(vars, index, known, conjunct.alias, *op, left, right)
                        .and_then(|side| self.pool_of_relation(*op, &side, left, right))
                }
            };
            pools.extend(pool);
        }
        pools
    }

    fn pool_of_type(&self, ty: &Ty) -> Option<Pool> {
        match ty.unwrap_newtype_and_subset_base() {
            Ty::Bool => Some(Pool::new(14, true, true)),
            Ty::Char => Some(Pool::new(5, true, true)),
            Ty::Int | Ty::Nat => Some(Pool::new(1, false, true)),
            base if is_enumerable_ty(self.ctx, base) => Some(Pool::new(8, true, true)),
            base => contains_no_references(self.ctx, self.meta, base)
                .then(|| Pool::new(0, false, false)),
        }
    }

    fn pool_of_condition(
        &self,
        expr: &TypedExpr,
        var: LocalId,
        alias: Option<(LocalId, LocalId)>,
    ) -> Option<Pool> {
        let is_var = |e: &TypedExpr| matches!(&e.kind, TypedExprKind::Local(id, _) if renamed(*id, alias) == var);
        let expr = match &expr.kind {
            TypedExprKind::Old { expr, .. } => expr,
            _ => expr,
        };
        match &expr.kind {
            TypedExprKind::Allocated(inner) if is_var(inner) => Some(Pool {
                finite: true,
                ..Pool::default()
            }),
            TypedExprKind::FunctionCall { func, args, .. } => {
                let params = &self.ctx.function(*func)?.params;
                params
                    .iter()
                    .zip(args)
                    .any(|(param, arg)| param.is_older && is_var(arg))
                    .then(|| Pool::new(0, false, false))
            }
            _ => None,
        }
    }

    fn pool_of_relation(
        &self,
        op: RelOp,
        side: &Side,
        left: &TypedExpr,
        right: &TypedExpr,
    ) -> Option<Pool> {
        let is_infinite = |ty: &Ty| {
            matches!(
                ty.unwrap_newtype_and_subset_base(),
                Ty::ISet(_) | Ty::IMap(..)
            )
        };
        match op {
            RelOp::Eq => Some(Pool::exact()),
            RelOp::Lt | RelOp::Le => {
                let limit = Some(side.other.clone());
                Some(if side.var_is_left {
                    Pool::int_range(None, limit)
                } else {
                    Pool::int_range(limit, None)
                })
            }
            RelOp::In => side
                .var_is_left
                .then(|| Pool::new(10, !is_infinite(&right.ty), true)),
            RelOp::Subset if side.var_is_left => Some(Pool::new(3, !is_infinite(&right.ty), true)),
            RelOp::Subset => Some(Pool {
                preference: 2,
                alloc_independent: contains_no_references(self.ctx, self.meta, &left.ty),
                ..Pool::default()
            }),
            RelOp::Rank => side.var_is_left.then(|| {
                let holds_inf = may_hold_infinite_collection(self.ctx, self.meta, &right.ty);
                let is_inductive = match left.ty.unwrap_newtype_and_subset_base() {
                    Ty::Datatype { id, .. } => {
                        self.ctx.datatype(*id).is_some_and(|d| !d.is_codatatype) && !holds_inf
                    }
                    _ => false,
                };
                Pool {
                    non_finite_rank: holds_inf,
                    ..Pool::new(2, is_inductive, false)
                }
            }),
        }
    }
}

fn is_better(other: &[Option<Pool>], bounds: &[Option<Pool>]) -> bool {
    let score = |pool: &Pool| i32::from(pool.finite) + i32::from(pool.enumerable);
    let mut gain = 0;
    for pair in other.iter().zip(bounds) {
        match pair {
            (Some(_), None) => return true,
            (None, Some(_)) => return false,
            (Some(new), Some(old)) => gain += score(new) - score(old),
            (None, None) => {}
        }
    }
    gain > 0
}

fn renamed(id: LocalId, alias: Option<(LocalId, LocalId)>) -> LocalId {
    match alias {
        Some((from, to)) if from == id => to,
        _ => id,
    }
}

/// A relation with a bound variable alone on one side. `SanitizeForBoundDiscovery` in Dafny.
struct Side {
    var_is_left: bool,
    /// The bound variables of the other side.
    other: Vars,
}

impl Side {
    fn isolate(
        vars: &[&VarDeclHir],
        index: usize,
        known: &[Option<Pool>],
        alias: Option<(LocalId, LocalId)>,
        op: RelOp,
        left: &TypedExpr,
        right: &TypedExpr,
    ) -> Option<Self> {
        let var = vars[index].id;
        let free = |expr: &TypedExpr| {
            let mut finder = FreeVars {
                vars,
                alias,
                found: Vars::new(),
            };
            finder.visit_expr(expr);
            finder.found
        };
        let (in_left, in_right) = (free(left), free(right));
        let mut var_is_left = in_left.contains(&var);
        if var_is_left == in_right.contains(&var) {
            return None;
        }
        let (mut this, mut other) = if var_is_left {
            (left, in_right)
        } else {
            (right, in_left)
        };
        loop {
            this = match &this.kind {
                _ if !matches!(op, RelOp::Eq | RelOp::Lt | RelOp::Le) => break,
                TypedExprKind::Cast { expr, .. }
                    if without_subsets(&expr.ty) == without_subsets(&this.ty) =>
                {
                    expr
                }
                TypedExprKind::Unary {
                    op: UnOp::Neg,
                    expr,
                } => {
                    var_is_left = !var_is_left;
                    expr
                }
                TypedExprKind::Binary {
                    op: op @ (BinOp::Add | BinOp::Sub),
                    left,
                    right,
                } if !matches!(
                    this.ty.unwrap_newtype_and_subset_base(),
                    Ty::Set(_) | Ty::ISet(_) | Ty::MultiSet(_) | Ty::Seq(_) | Ty::Map(..)
                ) =>
                {
                    let (in_left, in_right) = (free(left), free(right));
                    if !in_right.contains(&var) {
                        other.extend(in_right);
                        left
                    } else if !in_left.contains(&var) {
                        other.extend(in_left);
                        var_is_left ^= *op == BinOp::Sub;
                        right
                    } else {
                        break;
                    }
                }
                _ => break,
            };
        }
        while let TypedExprKind::Cast { expr, .. } = &this.kind {
            this = expr;
        }
        if !matches!(&this.kind, TypedExprKind::Local(id, _) if renamed(*id, alias) == var) {
            return None;
        }

        // The other side can use the variables before this one. For a variable after this one, an
        // integer limit of that variable can take its place.
        for later in (index + 1..vars.len()).rev() {
            let id = vars[later].id;
            if !other.contains(&id) {
                continue;
            }
            let (lo, hi) = known[later].as_ref()?.int_range.as_ref()?;
            let limit = match op {
                RelOp::Lt | RelOp::Le if var_is_left => hi.as_ref()?,
                RelOp::Lt | RelOp::Le => lo.as_ref()?,
                _ => return None,
            };
            if limit.contains(&var) {
                return None;
            }
            other.retain(|v| *v != id);
            other.extend(limit);
        }
        Some(Self { var_is_left, other })
    }
}

fn without_subsets(ty: &Ty) -> &Ty {
    match ty.unwrap_subset_base() {
        Ty::Nat => &Ty::Int,
        base => base,
    }
}

struct FreeVars<'a> {
    vars: &'a [&'a VarDeclHir],
    alias: Option<(LocalId, LocalId)>,
    found: Vars,
}

impl HirVisitor for FreeVars<'_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        if let TypedExprKind::Local(id, _) = &expr.kind {
            let id = renamed(*id, self.alias);
            if self.vars.iter().any(|v| v.id == id) && !self.found.contains(&id) {
                self.found.push(id);
            }
        }
        walk_expr(self, expr);
    }
}

pub(super) fn pool_is_finite(pool: Option<&Pool>) -> bool {
    pool.is_some_and(|p| p.finite)
}

pub(super) fn pool_is_non_finite_rank(pool: Option<&Pool>) -> bool {
    pool.is_some_and(|p| p.non_finite_rank)
}

/// True when `ty` may hold an `imap` or `iset` (or an opaque/generic/non-reference-trait type
/// that could stand for one). A rank bound `t < s` below such a value is not finite.
pub(super) fn may_hold_infinite_collection(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ty: &Ty,
) -> bool {
    let mut seen = HashSet::new();
    may_hold_ty_rec(ctx, meta, ty, false, &mut seen)
}

/// True when values of `ty` may involve `ORDINAL` (directly, inside a type, or via a type
/// parameter, opaque type, non-reference trait, `iset`, or `imap`).
pub(super) fn may_involve_ordinal(ctx: &ResolverCtx, meta: &ValidationMeta, ty: &Ty) -> bool {
    let mut seen = HashSet::new();
    may_hold_ty_rec(ctx, meta, ty, true, &mut seen)
}

fn may_hold_ty_rec(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ty: &Ty,
    include_ordinal: bool,
    seen: &mut HashSet<DefId>,
) -> bool {
    match ty.unwrap_newtype_and_subset_base() {
        Ty::Ordinal => include_ordinal,
        Ty::IMap(..) | Ty::ISet(_) | Ty::TypeParam { .. } | Ty::Opaque { .. } => true,
        Ty::Trait { id, .. } => !meta.datatype_rules.is_reference_trait(*id),
        Ty::Seq(t) | Ty::Set(t) | Ty::MultiSet(t) => {
            may_hold_ty_rec(ctx, meta, t, include_ordinal, seen)
        }
        Ty::Map(k, v) => {
            may_hold_ty_rec(ctx, meta, k, include_ordinal, seen)
                || may_hold_ty_rec(ctx, meta, v, include_ordinal, seen)
        }
        Ty::Tuple(ts) => ts
            .iter()
            .any(|t| may_hold_ty_rec(ctx, meta, t, include_ordinal, seen)),
        Ty::Datatype { id, args, .. } => {
            if args
                .iter()
                .any(|a| may_hold_ty_rec(ctx, meta, a, include_ordinal, seen))
            {
                return true;
            }
            if !seen.insert(*id) {
                return false;
            }
            let Some(dt) = ctx.datatype(*id) else {
                return false;
            };
            let subst: Vec<(u32, Ty)> = dt
                .type_params
                .iter()
                .zip(args.iter())
                .map(|(tp, arg)| (tp.id, arg.clone()))
                .collect();
            dt.ctors.iter().flat_map(|c| &c.params).any(|p| {
                let p_ty = if subst.is_empty() {
                    p.ty.clone()
                } else {
                    p.ty.substitute_params(&subst)
                };
                may_hold_ty_rec(ctx, meta, &p_ty, include_ordinal, seen)
            })
        }
        _ => false,
    }
}

pub(super) type Bounds<'a> = Vec<(&'a VarDeclHir, Option<Pool>)>;

/// The bounds of the variables of a quantifier or a comprehension.
pub(super) fn bounds_of_expr<'a>(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    expr: &'a TypedExpr,
) -> Option<Bounds<'a>> {
    let (vars, range, body) = match &expr.kind {
        TypedExprKind::Quantifier {
            kind,
            binders,
            range,
            body,
            ..
        } => (binders, range, Some((body, *kind == QuantKind::Exists))),
        TypedExprKind::SetComprehension { binders, range, .. } => (binders, range, None),
        _ => return None,
    };
    let mut discovery = Discovery::new(ctx, meta, vars);
    if let Some(range) = range {
        discovery.add(range, true, None);
    }
    if let Some((body, polarity)) = body {
        discovery.add(body, polarity, None);
    }
    Some(discovery.bounds_in_best_order(vars))
}

/// The variables that compiled code cannot enumerate.
fn not_enumerable(bounds: Bounds<'_>) -> Vec<&VarDeclHir> {
    bounds
        .into_iter()
        .filter(|(_, pool)| !pool.as_ref().is_some_and(|p| p.finite && p.enumerable))
        .map(|(var, _)| var)
        .collect()
}

pub(super) fn not_enumerable_in_expr<'a>(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    expr: &'a TypedExpr,
) -> Vec<&'a VarDeclHir> {
    bounds_of_expr(ctx, meta, expr).map_or_else(Vec::new, not_enumerable)
}

pub(super) fn not_enumerable_in_range<'a>(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    vars: &'a [VarDeclHir],
    range: Option<&TypedExpr>,
) -> Vec<&'a VarDeclHir> {
    let mut discovery = Discovery::new(ctx, meta, vars);
    if let Some(range) = range {
        discovery.add(range, true, None);
    }
    let ordered: Vec<_> = vars.iter().collect();
    let bounds = discovery.bounds(&ordered);
    not_enumerable(ordered.into_iter().zip(bounds).collect())
}

impl BoundsCheck<'_> {
    fn methods_and_iterators(&mut self, pending: &PendingUnits) {
        let ctx = self.ctx;
        let iterators = || ctx.program.classes.iter().filter(|c| c.is_iterator);
        let iterator_methods: HashSet<DefId> =
            iterators().flat_map(|c| c.methods.clone()).collect();
        let iterator_ctors: HashSet<DefId> = iterators()
            .filter_map(|c| c.methods.first().copied())
            .collect();
        for method in &ctx.program.methods {
            if is_inc(pending, method.span) {
                continue;
            }
            for _ in 0..spec_visits(iterator_methods.contains(&method.id)) {
                self.params(&method.params);
                self.clauses(&method.requires);
                self.frame(&method.reads);
                self.frame(&method.modifies);
                // The constructor of an iterator repeats its frame clauses and measures in `ensures`.
                if !iterator_ctors.contains(&method.id) {
                    self.clauses(&method.ensures);
                }
                self.decreases(&method.decreases);
            }
            method
                .body
                .iter()
                .flatten()
                .for_each(|s| self.visit_stmt(s));
        }
        for class in iterators() {
            if !is_inc(pending, class.span) {
                for _ in 0..spec_visits(true) {
                    self.frame(&class.iterator_modifies);
                    self.frame(&class.iterator_reads);
                    (class.iterator_decreases.iter()).for_each(|d| self.visit_expr(d));
                }
                class
                    .iterator_body
                    .iter()
                    .flatten()
                    .for_each(|s| self.visit_stmt(s));
            }
        }
    }
}

/// Checks the two rules, and gives the errors.
///
/// Dafny checks a module in stages and stops after a stage with errors. So this check gives no
/// error in a module that has an error from an earlier stage.
pub(super) fn validate_bounds(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
) -> Vec<(Span, String)> {
    let mut check = BoundsCheck {
        ctx,
        meta,
        owners: &[],
        in_lambda: false,
        in_old: false,
        in_function: false,
        early: Vec::new(),
        diags: Vec::new(),
    };
    for function in &ctx.program.functions {
        if !is_inc(pending, function.span) {
            check.function(function);
        }
    }
    for constant in &ctx.program.consts {
        if let Some(init) = &constant.init
            && !is_inc(pending, constant.span)
        {
            check.owners = &["const field"];
            check.visit_expr(init);
        }
    }
    for subset in &ctx.program.subsets {
        if !is_inc(pending, subset.span) {
            check.owners = &["subset type"];
            check.visit_expr(&subset.constraint);
            subset
                .witness
                .expr()
                .into_iter()
                .for_each(|w| check.visit_expr(w));
        }
    }
    for newtype in &ctx.program.newtypes {
        if !is_inc(pending, newtype.span) {
            check.owners = &["newtype"];
            newtype.constraint.iter().for_each(|c| check.visit_expr(c));
            newtype
                .witness
                .expr()
                .into_iter()
                .for_each(|w| check.visit_expr(w));
        }
    }
    check.owners = &[];
    for datatype in &ctx.program.datatypes {
        if !is_inc(pending, datatype.span) {
            let params = datatype.ctors.iter().flat_map(|c| &c.params);
            params
                .filter_map(|p| p.default.as_deref())
                .for_each(|d| check.visit_expr(d));
        }
    }
    check.methods_and_iterators(pending);
    let BoundsCheck { early, diags, .. } = check;
    let module_at = |span| pending.module_spans.module_at(span);
    let failed: HashSet<usize> = early
        .iter()
        .map(|(span, _)| module_at(*span))
        .chain(meta.failed_modules.iter().copied())
        .collect();
    let late = diags
        .into_iter()
        .filter(|(span, _)| !failed.contains(&module_at(*span)));
    early.into_iter().chain(late).collect()
}

/// Dafny checks the specification of an iterator, and then the one of the methods that it makes from
/// the iterator.
const fn spec_visits(is_iterator: bool) -> usize {
    if is_iterator { 2 } else { 1 }
}

/// Dafny gives the position of the member name for `f.reads`.
pub(super) fn frame_span(expr: &TypedExpr) -> Span {
    match &expr.kind {
        TypedExprKind::FieldRead { field, .. } => Span {
            start: (expr.span.end).saturating_sub(u32::try_from(field.len()).unwrap_or_default()),
            ..expr.span
        },
        _ => expr.span,
    }
}

struct BoundsCheck<'a> {
    ctx: &'a ResolverCtx,
    meta: &'a ValidationMeta,
    /// The declarations that the expression is a part of, if they cannot depend on the allocated
    /// references. Dafny checks an extreme predicate and its prefix predicate.
    owners: &'static [&'static str],
    in_lambda: bool,
    in_old: bool,
    in_function: bool,
    /// Errors that Dafny finds before it looks for bounds.
    early: Vec<(Span, String)>,
    diags: Vec<(Span, String)>,
}

impl BoundsCheck<'_> {
    fn function(&mut self, function: &FunctionHir) {
        self.owners = if function.reads_star_star {
            &[]
        } else {
            match function.kind {
                FunctionKind::Function | FunctionKind::FunctionMethod => &["function"],
                FunctionKind::Predicate | FunctionKind::PredicateMethod => &["predicate"],
                FunctionKind::LeastPredicate => &["least predicate", "prefix predicate"],
                FunctionKind::GreatestPredicate => &["greatest predicate", "prefix predicate"],
                FunctionKind::TwostateFunction => &["twostate function"],
                FunctionKind::TwostatePredicate => &["twostate predicate"],
            }
        };
        self.in_function = true;
        self.params(&function.params);
        self.clauses(&function.requires);
        self.frame(&function.reads);
        self.clauses(&function.ensures);
        self.decreases(&function.decreases);
        function.body.iter().for_each(|b| self.visit_expr(b));
        self.owners = &[];
        self.in_function = false;
        function
            .by_method
            .iter()
            .flatten()
            .for_each(|s| self.visit_stmt(s));
    }

    fn params(&mut self, params: &[VarDeclHir]) {
        for param in params {
            self.visit_var_decl(param);
        }
    }

    fn clauses(&mut self, clauses: &[SpecClauseHir]) {
        for clause in clauses {
            self.visit_expr(&clause.expr);
        }
    }

    fn decreases(&mut self, decreases: &[TypedDecreases]) {
        for clause in decreases {
            self.visit_decreases(clause);
        }
    }

    /// A frame expression can be a function `f` that gives a set of references. It means the set of
    /// all `obj` with `obj in f(x)` for some `x`, and only the type bounds `x`.
    fn frame(&mut self, frame: &[TypedExpr]) {
        for expr in frame {
            self.frame_function(expr);
            self.visit_expr(expr);
        }
    }

    fn frame_function(&mut self, expr: &TypedExpr) {
        let Ty::Arrow { params, .. } = &expr.ty else {
            return;
        };
        for (index, ty) in params.iter().enumerate() {
            if !contains_no_references(self.ctx, self.meta, ty) {
                self.report_allocation(
                    frame_span(expr),
                    "set comprehension",
                    &format!("_x{index}"),
                    ty,
                    "(implicitly by using a function in a reads clause) ",
                );
            }
        }
    }

    fn report_allocation(&mut self, span: Span, what: &str, name: &str, ty: &Ty, how: &str) {
        let hint = if matches!(ty, Ty::TypeParam { .. } | Ty::Opaque { .. }) {
            format!(" (perhaps declare its type as '{ty}(!new)')")
        } else {
            String::new()
        };
        let mut report = |owner: String| {
            self.diags.push((
                span,
                format!(
                    "a {what} involved in a {owner} {how}is not allowed to depend on the set of \
                     allocated references, but values of '{name}' (of type '{ty}') may contain \
                     references{hint} (see documentation for 'older' parameters)"
                ),
            ));
        };
        if self.in_lambda {
            report("lambda expression".to_owned());
        } else {
            for owner in self.owners {
                report(format!("{owner} definition"));
            }
        }
    }

    /// `finite_ty` is the type of the elements or keys, if the comprehension must be finite.
    fn comprehension(
        &mut self,
        span: Span,
        what: &str,
        finite_ty: Option<&Ty>,
        bounds: &Bounds<'_>,
    ) {
        for (var, pool) in bounds {
            if !pool.as_ref().is_some_and(|p| p.alloc_independent) {
                self.report_allocation(span, what, &var.name, &var.ty, "");
            }
        }
        if finite_ty.is_some_and(|ty| !is_finite_ty(self.ctx, self.meta, ty)) {
            for (var, pool) in bounds {
                if !pool.as_ref().is_some_and(|p| p.finite) {
                    self.diags.push((
                        span,
                        format!(
                            "the result of a {what} must be finite, but Dafny's heuristics can't \
                             figure out how to produce a bounded set of values for '{}'",
                            var.name
                        ),
                    ));
                }
            }
        }
    }
}

impl HirVisitor for BoundsCheck<'_> {
    fn visit_expr(&mut self, expr: &TypedExpr) {
        match &expr.kind {
            TypedExprKind::Lambda { reads, .. } => {
                let outer = std::mem::replace(&mut self.in_lambda, true);
                for read in reads {
                    self.frame_function(read);
                }
                walk_expr(self, expr);
                self.in_lambda = outer;
                return;
            }
            TypedExprKind::Old { expr, .. } => {
                let outer = std::mem::replace(&mut self.in_old, true);
                self.visit_expr(expr);
                self.in_old = outer;
                return;
            }
            TypedExprKind::Allocated(_) => {
                if let Some(owner) = self.owners.first()
                    && !(self.in_old && self.in_function)
                {
                    self.early.push((
                        expr.span,
                        format!(
                            "a {owner} definition is not allowed to depend on the set of \
                             allocated references"
                        ),
                    ));
                }
            }
            TypedExprKind::Quantifier { kind, .. } => {
                let what = match kind {
                    QuantKind::Exists => "exists expression",
                    QuantKind::Forall => "forall expression",
                };
                if let Some(bounds) = bounds_of_expr(self.ctx, self.meta, expr) {
                    self.comprehension(expr.span, what, None, &bounds);
                }
            }
            TypedExprKind::SetComprehension { kind, .. } => {
                let what = match kind {
                    CompKind::Set | CompKind::Iset => "set comprehension",
                    CompKind::Map | CompKind::Imap => "map comprehension",
                };
                let finite_ty = match &expr.ty {
                    Ty::Set(ty) | Ty::Map(ty, _) => Some(ty.as_ref()),
                    _ => None,
                };
                if let Some(bounds) = bounds_of_expr(self.ctx, self.meta, expr) {
                    self.comprehension(expr.span, what, finite_ty, &bounds);
                }
            }
            _ => {}
        }
        walk_expr(self, expr);
    }
}
