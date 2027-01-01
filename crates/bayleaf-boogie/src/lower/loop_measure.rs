//! Loop termination measures: the guesses that Dafny makes for a loop without a `decreases`
//! clause (`FillInDefaultLoopDecreasesVisitor`), and the comparison of two values of a measure
//! (`BoogieGenerator.Decreases`).

use bayleaf_resolve::{Ty, TypedExpr, TypedExprKind};
use bayleaf_syntax::{BinOp, UnOp};

use crate::ir::ast::{BBinOp, BoogieExpr, BoogieSort};
use crate::lower::LowerCtx;

fn binary(op: BinOp, left: TypedExpr, right: TypedExpr, ty: Ty) -> TypedExpr {
    TypedExpr {
        // Dafny gives a guessed expression the position of its first operand.
        span: left.span,
        kind: TypedExprKind::Binary {
            op,
            left: Box::new(left),
            right: Box::new(right),
        },
        ty,
    }
}

fn not(expr: &TypedExpr) -> TypedExpr {
    match &expr.kind {
        TypedExprKind::Unary {
            op: UnOp::Not,
            expr: inner,
        } => (**inner).clone(),
        TypedExprKind::Binary {
            op: op @ (BinOp::Eq | BinOp::Neq),
            left,
            right,
        } => TypedExpr {
            kind: TypedExprKind::Binary {
                op: if *op == BinOp::Eq {
                    BinOp::Neq
                } else {
                    BinOp::Eq
                },
                left: left.clone(),
                right: right.clone(),
            },
            ty: Ty::Bool,
            span: expr.span,
        },
        _ => TypedExpr {
            kind: TypedExprKind::Unary {
                op: UnOp::Not,
                expr: Box::new(expr.clone()),
            },
            ty: Ty::Bool,
            span: expr.span,
        },
    }
}

/// The rewriter makes a conjunction from a chain `a <= b < c`. The text of `b` is then in both
/// parts.
fn is_chain(left: &TypedExpr, right: &TypedExpr) -> bool {
    let (left, right) = (left.span, right.span);
    left.file == right.file && (right.start..right.end).contains(&(left.end - 1))
}

/// The conjuncts of `expr`, also below a negation. Dafny does not split a chain `a <= b < c`, so
/// it makes no guess from a chain.
fn conjuncts(expr: &TypedExpr) -> Vec<TypedExpr> {
    match &expr.kind {
        TypedExprKind::Unary {
            op: UnOp::Not,
            expr: inner,
        } => disjuncts(inner).iter().map(not).collect(),
        TypedExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } if !is_chain(left, right) => {
            let mut out = conjuncts(left);
            out.extend(conjuncts(right));
            out
        }
        _ => vec![expr.clone()],
    }
}

fn disjuncts(expr: &TypedExpr) -> Vec<TypedExpr> {
    match &expr.kind {
        TypedExprKind::Unary {
            op: UnOp::Not,
            expr: inner,
        } => conjuncts(inner).iter().map(not).collect(),
        TypedExprKind::Binary {
            op: BinOp::Or,
            left,
            right,
        } => {
            let mut out = disjuncts(left);
            out.extend(disjuncts(right));
            out
        }
        TypedExprKind::Binary {
            op: op @ (BinOp::Implies | BinOp::Explies),
            left,
            right,
        } => {
            let (premise, conclusion) = if *op == BinOp::Implies {
                (left, right)
            } else {
                (right, left)
            };
            let mut out: Vec<TypedExpr> = conjuncts(premise).iter().map(not).collect();
            out.extend(disjuncts(conclusion));
            out
        }
        _ => vec![expr.clone()],
    }
}

/// `left - right`, on `int` or `real`; characters and bit-vectors are converted to `int`.
fn subtract(left: &TypedExpr, right: &TypedExpr) -> TypedExpr {
    let to = if matches!(left.ty.unwrap_newtype_and_subset_base(), Ty::Real) {
        Ty::Real
    } else {
        Ty::Int
    };
    let convert = |e: &TypedExpr| {
        if *e.ty.unwrap_subset_base() == to || matches!(e.ty.unwrap_subset_base(), Ty::Nat) {
            e.clone()
        } else {
            TypedExpr {
                kind: TypedExprKind::Cast {
                    expr: Box::new(e.clone()),
                    to: to.clone(),
                },
                ty: to.clone(),
                span: e.span,
            }
        }
    };
    binary(BinOp::Sub, convert(left), convert(right), to.clone())
}

fn cardinality(expr: TypedExpr) -> TypedExpr {
    TypedExpr {
        span: expr.span,
        kind: TypedExprKind::Cardinality(Box::new(expr)),
        ty: Ty::Nat,
    }
}

fn if_then_else(cond: TypedExpr, yes: TypedExpr, no: TypedExpr) -> TypedExpr {
    TypedExpr {
        span: cond.span,
        ty: yes.ty.clone(),
        kind: TypedExprKind::If {
            cond: Box::new(cond),
            then_branch: Box::new(yes),
            else_branch: Box::new(no),
        },
    }
}

fn is_empty_display(expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::SetDisplay { elems, .. }
        | TypedExprKind::MultiSetDisplay(elems)
        | TypedExprKind::SeqDisplay(elems) => elems.is_empty(),
        _ => false,
    }
}

/// `|left - right|` for two sets or two multisets.
fn difference_size(left: &TypedExpr, right: &TypedExpr) -> TypedExpr {
    if is_empty_display(left) || is_empty_display(right) {
        return cardinality(left.clone());
    }
    let ty = left.ty.unwrap_subset_base().clone();
    cardinality(binary(BinOp::Sub, left.clone(), right.clone(), ty))
}

/// If one operand is an empty collection, the other operand is the measure.
fn nonempty_operand(left: &TypedExpr, right: &TypedExpr) -> Option<TypedExpr> {
    if is_empty_display(left) {
        Some(right.clone())
    } else {
        is_empty_display(right).then(|| left.clone())
    }
}

fn is_literal(expr: &TypedExpr) -> bool {
    matches!(expr.kind, TypedExprKind::IntLit(_))
}

fn guess_from_conjunct(conjunct: &TypedExpr) -> Option<TypedExpr> {
    let TypedExprKind::Binary { op, left, right } = &conjunct.kind else {
        return None;
    };
    let base = left.ty.unwrap_newtype_and_subset_base();
    let is_number = matches!(
        base,
        Ty::Int | Ty::Nat | Ty::Real | Ty::Char | Ty::BitVec(_)
    );
    match op {
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            let (small, large) = if matches!(op, BinOp::Lt | BinOp::Le) {
                (left, right)
            } else {
                (right, left)
            };
            match base {
                _ if is_number => Some(subtract(large, small)),
                Ty::Ordinal => Some((**large).clone()),
                Ty::Set(_) | Ty::MultiSet(_) => Some(difference_size(large, small)),
                Ty::Seq(_) if is_empty_display(small) => Some((**large).clone()),
                _ => None,
            }
        }
        BinOp::Neq => match base {
            _ if is_number => {
                let in_order = binary(BinOp::Le, (**left).clone(), (**right).clone(), Ty::Bool);
                Some(if_then_else(
                    in_order,
                    subtract(right, left),
                    subtract(left, right),
                ))
            }
            Ty::Ordinal if is_literal(left) => Some((**right).clone()),
            Ty::Ordinal if is_literal(right) => Some((**left).clone()),
            Ty::Set(_) | Ty::MultiSet(_) => nonempty_operand(left, right).or_else(|| {
                Some(binary(
                    BinOp::Add,
                    difference_size(left, right),
                    difference_size(right, left),
                    Ty::Int,
                ))
            }),
            Ty::Seq(_) => nonempty_operand(left, right),
            _ => None,
        },
        _ => None,
    }
}

/// The value of a guess when an earlier conjunct of the guard is false.
///
/// Dafny takes the type of this value from the conjunct and not from the guess. If the two are
/// different, Boogie rejects the program and Dafny crashes; here the value has the type of the
/// guess.
fn neutral_value(guess: &TypedExpr) -> TypedExpr {
    let kind = match guess.ty.unwrap_newtype_and_subset_base() {
        Ty::Real => minus_one(TypedExprKind::RealLit("1.0".to_owned()), guess),
        Ty::Set(_) => TypedExprKind::SetDisplay {
            is_iset: false,
            elems: Vec::new(),
        },
        Ty::MultiSet(_) => TypedExprKind::MultiSetDisplay(Vec::new()),
        Ty::Seq(_) => TypedExprKind::SeqDisplay(Vec::new()),
        Ty::Ordinal => TypedExprKind::IntLit("0".to_owned()),
        _ => minus_one(TypedExprKind::IntLit("1".to_owned()), guess),
    };
    TypedExpr {
        kind,
        ty: guess.ty.unwrap_subset_base().clone(),
        span: guess.span,
    }
}

fn minus_one(one: TypedExprKind, guess: &TypedExpr) -> TypedExprKind {
    let is_real = matches!(one, TypedExprKind::RealLit(_));
    let ty = if is_real { Ty::Real } else { Ty::Int };
    let zero = if is_real {
        TypedExprKind::RealLit("0.0".to_owned())
    } else {
        TypedExprKind::IntLit("0".to_owned())
    };
    let lit = |kind| {
        Box::new(TypedExpr {
            kind,
            ty: ty.clone(),
            span: guess.span,
        })
    };
    TypedExprKind::Binary {
        op: BinOp::Sub,
        left: lit(zero),
        right: lit(one),
    }
}

/// The measure that Dafny guesses for a loop with this guard and no `decreases` clause: one
/// component for each conjunct that has a guess. It is empty if no conjunct has one.
pub(super) fn guess_loop_measure(guard: &TypedExpr) -> Vec<TypedExpr> {
    let mut guesses = Vec::new();
    let mut prefix: Option<TypedExpr> = None;
    for conjunct in conjuncts(guard) {
        if let Some(guess) = guess_from_conjunct(&conjunct) {
            guesses.push(match &prefix {
                Some(p) => {
                    let neutral = neutral_value(&guess);
                    if_then_else(p.clone(), guess, neutral)
                }
                None => guess,
            });
        }
        prefix = Some(match prefix {
            Some(p) => binary(BinOp::And, p, conjunct, Ty::Bool),
            None => conjunct,
        });
    }
    guesses
}

/// One component of a measure, with its values now (`new`) and before (`old`).
pub(super) struct MeasureStep {
    pub(super) less: BoogieExpr,
    pub(super) at_most: BoogieExpr,
    eq: BoogieExpr,
    /// `0 <= old`, for a type without a lower bound of its own, and Dafny's text for the zero.
    bound: Option<(BoogieExpr, &'static str)>,
}

fn and(left: BoogieExpr, right: BoogieExpr) -> BoogieExpr {
    if left == BoogieExpr::BoolLit(false) || right == BoogieExpr::BoolLit(false) {
        BoogieExpr::BoolLit(false)
    } else {
        BoogieExpr::and(left, right)
    }
}

impl MeasureStep {
    /// Induction ranges only over smaller values in the well-founded part of the order.
    /// Unlike a termination check, this bounds the *new* numeric value.
    pub(super) fn for_induction(
        ctx: &LowerCtx<'_>,
        ty: &Ty,
        new: &BoogieExpr,
        old: &BoogieExpr,
    ) -> Self {
        let mut step = Self::new(ctx, ty, new, old);
        if step.bound.is_some()
            && let Some((bound, _)) = Self::new(ctx, ty, old, new).bound
        {
            step.less = BoogieExpr::and(bound, step.less);
        }
        step
    }

    pub(super) fn new(ctx: &LowerCtx<'_>, ty: &Ty, new: &BoogieExpr, old: &BoogieExpr) -> Self {
        let ty = ty.unwrap_newtype_and_subset_base();
        let bin = |op, l: &BoogieExpr, r: &BoogieExpr| BoogieExpr::bin(op, l.clone(), r.clone());
        let ordered = |f: Option<&str>| {
            let wrap = |e: &BoogieExpr| {
                f.map_or_else(|| e.clone(), |name| BoogieExpr::app(name, vec![e.clone()]))
            };
            let (n, o) = (wrap(new), wrap(old));
            Self {
                less: bin(BBinOp::Lt, &n, &o),
                at_most: bin(BBinOp::Le, &n, &o),
                eq: BoogieExpr::eq(n, o),
                bound: None,
            }
        };
        let incomparable = |eq: BoogieExpr| Self {
            less: BoogieExpr::BoolLit(false),
            at_most: eq.clone(),
            eq,
            bound: None,
        };
        let subset = |prefix: &str, n: BoogieExpr, o: BoogieExpr| {
            let less = super::expr::subset_rel(prefix, true, n.clone(), o.clone());
            let at_most = super::expr::subset_rel(prefix, false, n.clone(), o.clone());
            let eq = BoogieExpr::app(format!("{prefix}#Equal"), vec![n, o]);
            Self {
                less,
                at_most,
                eq,
                bound: None,
            }
        };
        let domain = |e: &BoogieExpr| BoogieExpr::app("Map#Domain", vec![e.clone()]);
        match ty {
            Ty::Ghost(inner) => Self::new(ctx, inner, new, old),
            Ty::Tuple(elems) if elems.len() == 1 => Self::new(ctx, &elems[0], new, old),
            Ty::Bool => Self {
                less: BoogieExpr::and(BoogieExpr::not(new.clone()), old.clone()),
                at_most: BoogieExpr::implies(new.clone(), old.clone()),
                eq: bin(BBinOp::Equiv, new, old),
                bound: None,
            },
            Ty::Char => ordered(Some("char#ToInt")),
            Ty::Int | Ty::Nat => Self {
                bound: Some((bin(BBinOp::Le, &BoogieExpr::int(0), old), "0")),
                ..ordered(None)
            },
            // Lowering gives an ordinal the sort `int`. Zero is the smallest ordinal.
            Ty::Ordinal => {
                let zero = BoogieExpr::int(0);
                Self {
                    less: BoogieExpr::or(
                        bin(BBinOp::Lt, new, old),
                        BoogieExpr::and(bin(BBinOp::Eq, new, &zero), bin(BBinOp::Neq, old, &zero)),
                    ),
                    ..ordered(None)
                }
            }
            Ty::BitVec(0) => ordered(None),
            Ty::Real => {
                let one = BoogieExpr::RealLit("1.0".to_owned());
                let zero = BoogieExpr::RealLit("0.0".to_owned());
                Self {
                    less: bin(BBinOp::Le, new, &bin(BBinOp::Sub, old, &one)),
                    bound: Some((bin(BBinOp::Le, &zero, old), "0.0")),
                    ..ordered(None)
                }
            }
            Ty::BitVec(_) => Self {
                less: bin(BBinOp::BvULt, new, old),
                at_most: bin(BBinOp::BvULe, new, old),
                eq: bin(BBinOp::Eq, new, old),
                bound: None,
            },
            Ty::Seq(_) => ordered(Some("Seq#Rank")),
            Ty::Datatype { id, .. }
                if ctx.datatypes_by_id.get(id).is_some_and(|d| d.is_codatatype) =>
            {
                incomparable(bin(BBinOp::Eq, new, old))
            }
            Ty::Datatype { .. } | Ty::Tuple(_) => ordered(Some("DtRank")),
            Ty::Set(_) => subset("Set", new.clone(), old.clone()),
            Ty::Map(_, _) => subset("Set", domain(new), domain(old)),
            Ty::MultiSet(_) => subset("MultiSet", new.clone(), old.clone()),
            Ty::ISet(_) => {
                incomparable(BoogieExpr::app("Set#Equal", vec![new.clone(), old.clone()]))
            }
            Ty::IMap(_, _) => {
                incomparable(BoogieExpr::app("Set#Equal", vec![domain(new), domain(old)]))
            }
            _ => Self::of_references(ctx, (new, ty), (old, ty))
                .unwrap_or_else(|| incomparable(bin(BBinOp::Eq, new, old))),
        }
    }

    /// `null` is below all objects, which have the same rank. `None` if a type has no references.
    fn of_references(
        ctx: &LowerCtx<'_>,
        (new, new_ty): (&BoogieExpr, &Ty),
        (old, old_ty): (&BoogieExpr, &Ty),
    ) -> Option<Self> {
        let is_object = |e: &BoogieExpr, ty: &Ty| match ty {
            _ if ctx.is_ref_ty(ty) => Some(BoogieExpr::bin(
                BBinOp::Neq,
                e.clone(),
                BoogieExpr::var("null"),
            )),
            // A trait without `extends object`, whose values are references for Dafny.
            Ty::Trait { id, .. } if ctx.datatype_rules.is_reference_trait(*id) => {
                Some(BoogieExpr::BoolLit(true))
            }
            _ => None,
        };
        let (n, o) = (is_object(new, new_ty)?, is_object(old, old_ty)?);
        Some(Self {
            less: BoogieExpr::and(BoogieExpr::not(n.clone()), o.clone()),
            at_most: BoogieExpr::implies(n.clone(), o.clone()),
            eq: BoogieExpr::bin(BBinOp::Equiv, n, o),
            bound: None,
        })
    }

    /// `larger decreases to smaller`, or `None` if Dafny cannot compare the two types.
    pub(super) fn for_operands(
        ctx: &LowerCtx<'_>,
        (larger, larger_ty): (&BoogieExpr, &Ty),
        (smaller, smaller_ty): (&BoogieExpr, &Ty),
    ) -> Option<Self> {
        let larger_ty = larger_ty.unwrap_newtype_and_subset_base();
        let smaller_ty = smaller_ty.unwrap_newtype_and_subset_base();
        let rank = |ty: &Ty| match ty {
            Ty::Seq(_) => Some("Seq#Rank"),
            Ty::Tuple(_) => Some("DtRank"),
            Ty::Datatype { id, .. } => ctx
                .datatypes_by_id
                .get(id)
                .is_none_or(|d| !d.is_codatatype)
                .then_some("DtRank"),
            _ => None,
        };
        if let (Some(old_rank), Some(new_rank)) = (rank(larger_ty), rank(smaller_ty)) {
            let old = BoogieExpr::app(old_rank, vec![larger.clone()]);
            let new = BoogieExpr::app(new_rank, vec![smaller.clone()]);
            return Some(Self {
                less: BoogieExpr::bin(BBinOp::Lt, new.clone(), old.clone()),
                at_most: BoogieExpr::bin(BBinOp::Le, new.clone(), old.clone()),
                eq: BoogieExpr::eq(new, old),
                bound: None,
            });
        }
        let references = Self::of_references(ctx, (smaller, smaller_ty), (larger, larger_ty));
        if references.is_some() {
            return references;
        }
        let comparable = match (larger_ty, smaller_ty) {
            (Ty::Int | Ty::Nat, Ty::Int | Ty::Nat)
            | (Ty::Set(_), Ty::Set(_))
            | (Ty::ISet(_), Ty::ISet(_))
            | (Ty::MultiSet(_), Ty::MultiSet(_))
            | (Ty::Map(_, _), Ty::Map(_, _))
            | (Ty::IMap(_, _), Ty::IMap(_, _)) => true,
            // Dafny has no order for the values of these types, not even for the same type.
            (Ty::TypeParam { .. } | Ty::Opaque { .. }, _) => false,
            (l, r) => l == r,
        };
        if !comparable {
            return None;
        }
        let step = Self::new(ctx, larger_ty, smaller, larger);
        Some(if matches!(larger_ty, Ty::Ordinal) {
            Self {
                less: BoogieExpr::bin(BBinOp::Lt, smaller.clone(), larger.clone()),
                ..step
            }
        } else {
            step
        })
    }

    /// The step of a counter that only grows, such as the yield count of an iterator.
    pub(super) fn increasing(new: &BoogieExpr, old: &BoogieExpr) -> Self {
        Self {
            less: BoogieExpr::bin(BBinOp::Lt, old.clone(), new.clone()),
            at_most: BoogieExpr::bin(BBinOp::Le, old.clone(), new.clone()),
            eq: BoogieExpr::eq(new.clone(), old.clone()),
            bound: None,
        }
    }
}

/// The axiom of Dafny's prelude that a sequence without some of its middle elements has a smaller
/// rank. The prelude of bayleaf does not have it, because it makes proofs about other sequences
/// slow, so only a check that compares sequences assumes it.
pub(super) fn sequence_rank_fact() -> BoogieExpr {
    let var = |name: &str| BoogieExpr::var(name);
    let rank = |seq: BoogieExpr| BoogieExpr::app("Seq#Rank", vec![seq]);
    let part = |name: &str, end: &str| BoogieExpr::app(name, vec![var("s"), var(end)]);
    let shorter = rank(BoogieExpr::app(
        "Seq#Append",
        vec![part("Seq#Take", "i"), part("Seq#Drop", "j")],
    ));
    let length = BoogieExpr::app("Seq#Length", vec![var("s")]);
    let in_range = and(
        and(
            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), var("i")),
            BoogieExpr::bin(BBinOp::Lt, var("i"), var("j")),
        ),
        BoogieExpr::bin(BBinOp::Le, var("j"), length),
    );
    BoogieExpr::forall(
        vec![
            ("s".to_owned(), BoogieSort::Seq),
            ("i".to_owned(), BoogieSort::Int),
            ("j".to_owned(), BoogieSort::Int),
        ],
        vec![vec![shorter.clone()]],
        None,
        BoogieExpr::implies(
            in_range,
            BoogieExpr::bin(BBinOp::Lt, shorter, rank(var("s"))),
        ),
    )
}

/// The measure is strictly smaller than before. An empty measure never decreases.
pub(super) fn measure_decreases(steps: &[MeasureStep]) -> BoogieExpr {
    steps
        .iter()
        .rev()
        .fold(BoogieExpr::BoolLit(false), |rest, s| {
            BoogieExpr::or(s.less.clone(), and(s.eq.clone(), rest))
        })
}

/// The measure is not larger than before.
pub(super) fn measure_at_most(steps: &[MeasureStep]) -> BoogieExpr {
    steps
        .iter()
        .rev()
        .fold(BoogieExpr::BoolLit(true), |rest, s| {
            let tail = if rest == BoogieExpr::BoolLit(true) {
                rest
            } else {
                BoogieExpr::implies(s.eq.clone(), rest)
            };
            BoogieExpr::and(s.at_most.clone(), tail)
        })
}

/// The values and the types of the components of a `decreases` clause.
type Clause<'a> = (&'a [BoogieExpr], &'a [Ty]);

/// The steps from `old` to `new`, up to the first pair of types that Dafny cannot compare.
fn clause_steps(ctx: &LowerCtx<'_>, new: Clause<'_>, old: Clause<'_>) -> Vec<MeasureStep> {
    let old = old.0.iter().zip(old.1);
    let new = new.0.iter().zip(new.1);
    old.zip(new)
        .map_while(|(old, new)| MeasureStep::for_operands(ctx, old, new))
        .collect()
}

/// The clause `new` of a callee is below the clause `old` of its caller. A clause that ends is
/// larger than each clause that continues it.
pub(super) fn measure_of_call(ctx: &LowerCtx<'_>, new: Clause<'_>, old: Clause<'_>) -> BoogieExpr {
    let steps = clause_steps(ctx, new, old);
    let ends_first = steps.len() == old.0.len() && old.0.len() < new.0.len();
    steps
        .into_iter()
        .rev()
        .fold(BoogieExpr::BoolLit(ends_first), |rest, s| {
            let less = match s.bound {
                Some((bound, _)) => and(bound, s.less),
                None => s.less,
            };
            BoogieExpr::or(less, and(s.eq, rest))
        })
}

/// Calls check that each numeric component is bounded before checking strict
/// descent. The caller can therefore report the exact failing clause, even
/// when both assertions fail on different paths. A shorter caller tuple ends
/// with an implicit top element, so equality of the prefix suffices.
pub(super) fn call_checks(
    ctx: &LowerCtx<'_>,
    new: Clause<'_>,
    old: Clause<'_>,
) -> (Vec<(usize, String, BoogieExpr)>, BoogieExpr) {
    let steps = clause_steps(ctx, new, old);
    let descent = if steps.len() == old.0.len() && old.0.len() < new.0.len() {
        measure_at_most(&steps)
    } else {
        measure_decreases(&steps)
    };
    let bounds = measure_bounds(&steps, "")
        .into_iter()
        .map(|(k, message, check)| (k, message, with_rank_fact(new.1, old.1, check)))
        .collect();
    (bounds, with_rank_fact(new.1, old.1, descent))
}

/// `term`, with `sequence_rank_fact` if the clauses have sequences.
pub(super) fn with_rank_fact(new: &[Ty], old: &[Ty], term: BoogieExpr) -> BoogieExpr {
    let is_seq = |ty: &Ty| matches!(ty.unwrap_newtype_and_subset_base(), Ty::Seq(_));
    if new.iter().any(is_seq) && old.iter().any(is_seq) {
        BoogieExpr::implies(sequence_rank_fact(), term)
    } else {
        term
    }
}

/// The clause `new` of an overriding member is not above the clause `old` in the trait.
pub(super) fn measure_of_override(
    ctx: &LowerCtx<'_>,
    new: Clause<'_>,
    old: Clause<'_>,
) -> BoogieExpr {
    let steps = clause_steps(ctx, new, old);
    let term = if steps.len() == old.0.len() && old.0.len() <= new.0.len() {
        measure_at_most(&steps)
    } else {
        measure_decreases(&steps)
    };
    with_rank_fact(new.1, old.1, term)
}

/// The checks that each component has a lower bound where the measure uses it, with the index of
/// the component and Dafny's text.
pub(super) fn measure_bounds(
    steps: &[MeasureStep],
    suffix: &str,
) -> Vec<(usize, String, BoogieExpr)> {
    let mut out = Vec::new();
    for (k, step) in steps.iter().enumerate() {
        let Some((bound, zero)) = &step.bound else {
            continue;
        };
        let bounded = steps[..k]
            .iter()
            .fold(bound.clone(), |acc, s| BoogieExpr::or(acc, s.less.clone()));
        let component = if steps.len() == 1 {
            "expression".to_owned()
        } else {
            format!("expression at index {k}")
        };
        out.push((
            k,
            format!("decreases {component} must be bounded below by {zero}{suffix}"),
            BoogieExpr::or(bounded, step.eq.clone()),
        ));
    }
    out
}
