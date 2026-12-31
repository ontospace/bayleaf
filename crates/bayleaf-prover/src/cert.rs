//! Explicit finite proof certificate IR for `bayleaf-prover`.
//!
//! Every derived fact has an explicit justification checked independently by
//! [`crate::checker::verify_proof`].

use bayleaf_boogie::BoogieExpr;

/// Index of a derived fact within the current refutation branch (outer scopes first).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct FactId(pub usize);

/// A complete, self-contained proof certificate refuting `plan.goal_formula`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofCert {
    pub root: Refutation,
}

/// A finite proof tree concluding `false` under the current branch assumptions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refutation {
    pub steps: Vec<ProofStep>,
    pub end: RefutationEnd,
}

/// Terminal rule closing a refutation branch.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RefutationEnd {
    /// Fact `id` is syntactically `BoolLit(false)`.
    FalseFact(FactId),
    /// Fact `id` is `not(BoolLit(true))`.
    NotTrueFact(FactId),
    /// Fact `pos` is `p` and fact `neg` is `not(p)`.
    Contradiction { pos: FactId, neg: FactId },
    /// Fact `id` is `not(t == t)`.
    NotEqRefl(FactId),
    /// Fact `id` is `distinct(t, t)`.
    DistinctRefl(FactId),
    /// Positive `i128` linear combination of inequalities sums to `c <= 0` with `c > 0`.
    ///
    /// Strict inequalities (`<` / `>`) may be tightened by 1 only when both sides are
    /// provably `BoogieSort::Int` (checked independently by the kernel).
    FarkasLia { terms: Vec<(FactId, i128)> },
    /// Case split on a disjunction fact `disj` (`a || b`).
    OrSplit {
        disj: FactId,
        left: Box<Refutation>,
        right: Box<Refutation>,
    },
    /// Case split on an implication fact `imp` (`a => b`) as `not(a)` or `b`.
    ImpliesSplit {
        imp: FactId,
        not_lhs: Box<Refutation>,
        rhs: Box<Refutation>,
    },
    /// Excluded-middle split on a ground boolean term `cond` as `cond` or `not(cond)`.
    BoolSplit {
        cond: BoogieExpr,
        pos: Box<Refutation>,
        neg: Box<Refutation>,
    },
}

/// Single forward deduction step appending one derived fact to the branch environment.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProofStep {
    /// The VC's top-level `plan.goal_formula`.
    Goal,
    /// Equality `bname == expr` from `plan.bool_defs[def_idx]`.
    BoolDef { def_idx: usize },
    /// Unfold a positive boolean definition variable `bname` using `BoolDef` fact `def`.
    ExpandBoolDef { pos: FactId, def: FactId },
    /// Unfold a negated boolean definition variable `not(bname)` using `BoolDef` fact `def`.
    ExpandBoolDefNeg { neg: FactId, def: FactId },
    /// From `a && b`, derive `a`.
    AndElimLeft(FactId),
    /// From `a && b`, derive `b`.
    AndElimRight(FactId),
    /// From `not(not(a))`, derive `a`.
    NotNotElim(FactId),
    /// From `not(a || b)`, derive `not(a)`.
    DeMorganNotOrLeft(FactId),
    /// From `not(a || b)`, derive `not(b)`.
    DeMorganNotOrRight(FactId),
    /// From `not(a => b)`, derive `a`.
    DeMorganNotImpliesLeft(FactId),
    /// From `not(a => b)`, derive `not(b)`.
    DeMorganNotImpliesRight(FactId),
    /// From `a => b` and `a`, derive `b`.
    ImpliesElim { imp: FactId, lhs: FactId },
    /// From `a || b` and `not(b)`, derive `a`.
    OrUnitLeft { disj: FactId, not_rhs: FactId },
    /// From `a || b` and `not(a)`, derive `b`.
    OrUnitRight { disj: FactId, not_lhs: FactId },
    /// From `a <=> b` (or `a == b` on Bool) and `a`, derive `b`.
    EquivElim { eq: FactId, lhs: FactId },
    /// From `a <=> b` (or `a == b` on Bool) and `b`, derive `a`.
    EquivElimRev { eq: FactId, rhs: FactId },
    /// From `a <=> b` (or `a == b` on Bool) and `not(a)`, derive `not(b)`.
    EquivElimNeg { eq: FactId, not_lhs: FactId },
    /// From `a <=> b` (or `a == b` on Bool) and `not(b)`, derive `not(a)`.
    EquivElimNegRev { eq: FactId, not_rhs: FactId },
    /// From `not(a == b)` (or `not(a <=> b)` or `a != b` on Bool) and `a`, derive `not(b)`.
    NotEquivElim { neq: FactId, lhs: FactId },
    /// From `not(a == b)` (or `not(a <=> b)` or `a != b` on Bool) and `b`, derive `not(a)`.
    NotEquivElimRev { neq: FactId, rhs: FactId },
    /// From `not(a == b)` (or `not(a <=> b)` or `a != b` on Bool) and `not(a)`, derive `b`.
    NotEquivElimNeg { neq: FactId, not_lhs: FactId },
    /// From `not(a == b)` (or `not(a <=> b)` or `a != b` on Bool) and `not(b)`, derive `a`.
    NotEquivElimNegRev { neq: FactId, not_rhs: FactId },
    /// Derives `BoolLit(true)`.
    TrueIntro,
    /// Derives `not(BoolLit(false))`.
    NotFalseIntro,
    /// From `a` and `b`, derives `a && b`.
    AndIntro { left: FactId, right: FactId },
    /// From `not(a && b)` and `b`, derives `not(a)`.
    NotAndUnitLeft { neg_and: FactId, rhs: FactId },
    /// From `not(a && b)` and `a`, derives `not(b)`.
    NotAndUnitRight { neg_and: FactId, lhs: FactId },
    /// Expand a non-recursive `define-fun` declaration from `pruned.indices`:
    /// derives `name(args...) == body[params := args]`.
    DefineFunExpand {
        decl_idx: usize,
        args: Vec<BoogieExpr>,
    },
    /// From two distinct `unique: true` constants of equal sort in `pruned.indices`:
    /// derives `left != right`.
    UniqueDistinct { left_decl: usize, right_decl: usize },
    /// Ground instantiation of a `forall` axiom (or ground axiom) in `pruned.indices`.
    AxiomInst {
        decl_idx: usize,
        subst: Vec<(String, BoogieExpr)>,
    },
    /// Reflexivity: derives `term == term`.
    Refl(BoogieExpr),
    /// Symmetry: from `a == b`, derives `b == a`.
    Sym(FactId),
    /// Transitivity: from `a == b` and `b == c`, derives `a == c`.
    Trans { left: FactId, right: FactId },
    /// Congruence for function application: from `a_i == b_i`, derives `f(a...) == f(b...)`.
    Congruence { func: String, eqs: Vec<FactId> },
    /// Congruence for array `select`: from `arr1 == arr2` and `idx1 == idx2`.
    SelectCongruence { arr_eq: FactId, idx_eq: FactId },
    /// Congruence for array `store`.
    StoreCongruence {
        arr_eq: FactId,
        idx_eq: FactId,
        val_eq: FactId,
    },
    /// Rewrite every occurrence of `lhs` with `rhs` inside fact `fact` using equality `eq`.
    SubstFact { fact: FactId, eq: FactId },
    /// Array read-over-write same index: `select(store(a, i, v), i) == v`.
    SelectStoreSame {
        arr: BoogieExpr,
        idx: BoogieExpr,
        val: BoogieExpr,
    },
    /// Array read-over-write different index: from `i != j`, derives
    /// `select(store(a, i, v), j) == select(a, j)`.
    SelectStoreDiff {
        arr: BoogieExpr,
        val: BoogieExpr,
        neq: FactId,
    },
    /// Read from constant array: `select(const_array(ks, vs, v), idx) == v`.
    SelectConstArray {
        idx_sort: bayleaf_boogie::BoogieSort,
        val_sort: bayleaf_boogie::BoogieSort,
        val: BoogieExpr,
        idx: BoogieExpr,
    },
    /// Evaluate a closed ground boolean/integer-literal expression `expr` to `true` or `false`,
    /// deriving `expr == BoolLit(val)` (or `expr` if `val` is `true`, `not(expr)` if `false`).
    BoolEval(BoogieExpr),
    /// Conditional true branch: from `c` (`fact(cond)`), derives `ite(c, then_br, else_br) == then_br`.
    IteTrue {
        cond: FactId,
        then_br: BoogieExpr,
        else_br: BoogieExpr,
    },
    /// Conditional false branch: from `not(c)` (`fact(not_cond)`), derives
    /// `ite(c, then_br, else_br) == else_br`.
    IteFalse {
        not_cond: FactId,
        then_br: BoogieExpr,
        else_br: BoogieExpr,
    },
}

/// Reason a proof certificate was rejected by [`crate::checker::verify_proof`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProofError {
    FactOutOfBounds(usize),
    InvalidBoolDefIndex(usize),
    DeclNotInPruned(usize),
    InvalidDeclKind(usize),
    RuleMismatch(&'static str),
    InvalidSubstitution(&'static str),
    NonUniqueConst(usize, usize),
    SortMismatch(&'static str),
    ArithmeticOverflow,
    InvalidFarkasMultiplier(i128),
    InvalidFarkasResidual,
    SplitDepthExceeded,
    NotGround,
}
