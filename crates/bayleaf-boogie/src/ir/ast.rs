use bayleaf_core::{FileId, Span};

/// Strongly-sorted Boogie 3.5.8 sorts targeting direct SMT-LIB2 emission without fragile erasure.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum BoogieSort {
    Bool,
    Int,
    Char,
    Real,
    Fp32,
    Fp64,
    BitVec(u32),
    Box,
    LayerType,
    Seq,
    Set,
    MultiSet,
    Map,
    Datatype,
    Handle,
    Ref,
    Field,
    Heap,
    Named(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BUnOp {
    Not,
    Neg,
    BvNot,
    BvNeg,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BBinOp {
    Equiv,
    Implies,
    And,
    Or,
    Eq,
    Neq,
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    Mul,
    Div,
    RealDiv,
    Mod,
    BvAdd,
    BvSub,
    BvMul,
    BvUDiv,
    BvURem,
    BvAnd,
    BvOr,
    BvXor,
    BvShl,
    BvLShr,
    BvULt,
    BvULe,
    BvUGt,
    BvUGe,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoogieExpr {
    BoolLit(bool),
    IntLit(String),
    RealLit(String),
    Fp32Lit(u32),
    Fp64Lit(u64),
    BvLit(String, u32),
    BvZeroExtend(u32, Box<Self>),
    BvExtract(u32, u32, Box<Self>),
    BvToInt(Box<Self>),
    IntToBv(u32, Box<Self>),
    Var(String),
    App(String, Vec<Self>),
    Unary(BUnOp, Box<Self>),
    Binary(BBinOp, Box<Self>, Box<Self>),
    Ite(Box<Self>, Box<Self>, Box<Self>),
    Select(Box<Self>, Box<Self>),
    Store(Box<Self>, Box<Self>, Box<Self>),
    ConstArray(BoogieSort, BoogieSort, Box<Self>),
    Let(Vec<(String, Self)>, Box<Self>),
    Quant {
        is_forall: bool,
        vars: Vec<(String, BoogieSort)>,
        triggers: Vec<Vec<Self>>,
        weight: Option<i32>,
        body: Box<Self>,
    },
}

impl BoogieExpr {
    #[must_use]
    pub fn var(name: impl Into<String>) -> Self {
        Self::Var(name.into())
    }

    #[must_use]
    pub fn int(n: i64) -> Self {
        if n < 0 {
            Self::Unary(
                BUnOp::Neg,
                Box::new(Self::IntLit(n.unsigned_abs().to_string())),
            )
        } else {
            Self::IntLit(n.to_string())
        }
    }

    #[must_use]
    pub fn app(name: impl Into<String>, args: Vec<Self>) -> Self {
        Self::App(name.into(), args)
    }

    #[must_use]
    pub fn bin(op: BBinOp, left: Self, right: Self) -> Self {
        Self::Binary(op, Box::new(left), Box::new(right))
    }

    #[must_use]
    #[allow(clippy::should_implement_trait)]
    pub fn not(expr: Self) -> Self {
        Self::Unary(BUnOp::Not, Box::new(expr))
    }

    #[must_use]
    pub fn and(left: Self, right: Self) -> Self {
        if matches!(left, Self::BoolLit(true)) {
            return right;
        }
        if matches!(right, Self::BoolLit(true)) {
            return left;
        }
        Self::bin(BBinOp::And, left, right)
    }

    #[must_use]
    pub fn or(left: Self, right: Self) -> Self {
        if matches!(left, Self::BoolLit(false)) {
            return right;
        }
        if matches!(right, Self::BoolLit(false)) {
            return left;
        }
        Self::bin(BBinOp::Or, left, right)
    }

    #[must_use]
    pub fn implies(left: Self, right: Self) -> Self {
        if matches!(left, Self::BoolLit(true)) {
            return right;
        }
        Self::bin(BBinOp::Implies, left, right)
    }

    #[must_use]
    pub fn eq(left: Self, right: Self) -> Self {
        Self::bin(BBinOp::Eq, left, right)
    }

    #[must_use]
    pub fn neq(left: Self, right: Self) -> Self {
        Self::bin(BBinOp::Neq, left, right)
    }

    #[must_use]
    pub fn forall(
        vars: Vec<(String, BoogieSort)>,
        triggers: Vec<Vec<Self>>,
        weight: Option<i32>,
        body: Self,
    ) -> Self {
        Self::Quant {
            is_forall: true,
            vars,
            triggers,
            weight,
            body: Box::new(body),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[allow(clippy::struct_excessive_bools)]
pub struct AssertMeta {
    pub id: usize,
    pub span: Span,
    pub related: Option<Span>,
    pub related_message: Option<String>,
    /// A source diagnostic. Never use this string to classify or simplify a VC.
    pub error_message: Option<String>,
    /// More locations below `related`: the parts of predicate bodies that do not hold.
    pub nested: Vec<Span>,
    pub message: String,
    pub kind: &'static str,
    pub is_split_here: bool,
    /// Starts a new query for a branch of `if *`. For Dafny, it is the same verification condition.
    pub is_path_split: bool,
    pub is_focus: bool,
    /// Whether the check stays when the code comes from a refined module.
    pub is_forced: bool,
    /// Proof-dependency tracking ID when unsat-core analysis is enabled.
    pub track_id: Option<String>,
}

impl AssertMeta {
    #[must_use]
    pub fn diagnostic_message(&self) -> &str {
        self.error_message.as_deref().unwrap_or(&self.message)
    }

    /// The kind of a check that a value has a type.
    pub const TYPE_CHECK: &'static str = "type check";
    /// A subtype check of a newly formed lambda, without invoking its body.
    pub const LAMBDA_TYPE_CHECK: &'static str = "lambda type check";
    /// The kind of a check of the `reads` clause.
    pub const READS_CHECK: &'static str = "reads check";
    /// The kind of a check of the `reads` clause that is not a fact after the check.
    pub const READS_CHECK_ONLY: &'static str = "reads check without a fact";
    /// An expression check whose successful result is not assumed afterward.
    pub const WF_CHECK_ONLY: &'static str = "well-formedness check without a fact";

    #[must_use]
    pub fn is_non_subsuming(kind: &str) -> bool {
        matches!(kind, Self::WF_CHECK_ONLY | Self::READS_CHECK_ONLY)
    }
    /// The kind of a check of a postcondition of the procedure.
    pub const POSTCONDITION: &'static str = "postcondition violation";
    /// The kind of a check of a loop invariant.
    pub const INVARIANT: &'static str = "invariant violation";
    /// An entry check for a loop with no back edge.
    pub const INVARIANT_NO_BACK_EDGE: &'static str = "invariant violation without a back edge";

    #[must_use]
    pub fn is_reads_check(&self) -> bool {
        self.kind == Self::READS_CHECK || self.kind == Self::READS_CHECK_ONLY
    }

    /// Whether this checks a postcondition of the procedure. A statement with an `ensures` clause of
    /// its own has no related position.
    #[must_use]
    pub fn is_at_exit(&self) -> bool {
        self.kind == Self::POSTCONDITION && self.related.is_some()
    }

    /// Whether this checks a definite-assignment tracker.
    #[must_use]
    pub fn is_definite_assignment(&self) -> bool {
        self.kind == "definite-assignment"
            || self
                .message
                .contains("subject to definite-assignment rules")
    }

    /// Boogie sees a type test or an implication here, not the condition.
    #[must_use]
    pub fn has_opaque_condition(&self) -> bool {
        matches!(
            self.kind,
            Self::TYPE_CHECK
                | Self::LAMBDA_TYPE_CHECK
                | Self::INVARIANT
                | Self::INVARIANT_NO_BACK_EDGE
        )
    }
}

/// The kind of a precondition check at a call that `find-dead-code` does not inline.
pub const CALL_PRECONDITION: &str = "call precondition";

/// A program point that `find-dead-code` reports, Boogie's `assume {:captureState "..."} true`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapturedState {
    /// The source text whose first or last token is the position of the state.
    pub span: Span,
    pub at_end: bool,
    /// Text after the position, for example `: initial state` or `#thenBranch`.
    pub suffix: &'static str,
    /// Whether Dafny starts a new basic block immediately before this state.
    pub starts_block: bool,
    /// The place in Dafny's program among the states with the same name. Zero if it is the same
    /// as in this program.
    pub order: usize,
    /// The printed state. The lowering has no source text and leaves it empty.
    pub name: String,
}

/// A call whose callee `find-dead-code` executes after the effects of the call's specification.
/// The names of `params` and `results` are variables of the callee.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InlineSite {
    pub callee: String,
    pub params: Vec<(String, BoogieExpr)>,
    pub results: Vec<(String, BoogieExpr)>,
    pub heap_before: Option<BoogieExpr>,
    pub heap_after: Option<BoogieExpr>,
}

/// A command that changes which definitions are visible. A definition that is hidden at each check
/// of a verification condition is not in that condition.
///
/// The commands exist only in a declaration that contains a `hide` statement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RevealCmd {
    /// Starts a scope: the matching [`Self::Pop`] restores what is visible now.
    Push,
    Pop,
    HideAll,
    RevealAll,
    /// Hides the definition of one function or constant.
    Hide(String),
    Reveal(String),
    /// Starts the first of two branches of an expression, whose checks are not in a
    /// [`BoogieCmd::If`].
    Fork,
    /// Ends the first branch and starts the second one.
    Else,
    /// Ends the second branch.
    Join,
    /// The branch does not come to its [`Self::Join`].
    Stop,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoogieCmd {
    /// Only for `find-dead-code`.
    Capture(CapturedState),
    /// Only for `find-dead-code`.
    Inline(Box<InlineSite>),
    Assert(AssertMeta, BoogieExpr),
    Assume(BoogieExpr),
    /// An implicit declaration constraint, absent from Boogie's interval analysis.
    AssumeWhere(BoogieExpr),
    /// An assumption tracked by an unsat-core label: lowered as `id ==> expr`.
    TrackedAssume(String, BoogieExpr),
    Reveal(RevealCmd),
    Assign(Vec<(String, BoogieExpr)>),
    Havoc(Vec<String>),
    If {
        cond: Option<BoogieExpr>,
        then_cmds: Vec<Self>,
        else_cmds: Vec<Self>,
    },
    Block(Vec<Self>),
    LoopScope {
        label: Option<String>,
        body: Vec<Self>,
    },
    /// A check of `whole`. Dafny makes the checks in `parts` for it, and these are the checks that
    /// it counts and reports. `parts` has only `Assert` and `Assume`, and `whole` is equivalent to
    /// the conjunction of its checks. One proof of `whole` is faster than one for each part.
    Goal {
        whole: BoogieExpr,
        parts: Vec<Self>,
    },
    Return,
    Break(Option<String>),
    Continue(Option<String>),
    ContinueTarget,
    Label(String, Box<Self>),
}

/// What happens to a check of the refined module.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Check {
    Keep,
    Assume,
    Remove,
}

impl BoogieCmd {
    /// Calls `visit` for this command and for each command in it.
    pub(crate) fn visit_mut(&mut self, visit: &mut impl FnMut(&mut Self)) {
        visit(self);
        match self {
            Self::If {
                then_cmds,
                else_cmds,
                ..
            } => {
                for cmd in then_cmds.iter_mut().chain(else_cmds) {
                    cmd.visit_mut(visit);
                }
            }
            Self::Block(cmds)
            | Self::LoopScope { body: cmds, .. }
            | Self::Goal { parts: cmds, .. } => {
                for cmd in cmds {
                    cmd.visit_mut(visit);
                }
            }
            Self::Label(_, cmd) => cmd.visit_mut(visit),
            Self::Capture(_)
            | Self::Inline(_)
            | Self::Assert(..)
            | Self::Assume(_)
            | Self::AssumeWhere(_)
            | Self::TrackedAssume(..)
            | Self::Reveal(_)
            | Self::Assign(_)
            | Self::Havoc(_)
            | Self::Return
            | Self::Break(_)
            | Self::Continue(_)
            | Self::ContinueTarget => {}
        }
    }

    /// Replaces each `Goal` by its parts.
    pub fn split_goals(&mut self) {
        self.visit_mut(&mut |cmd| cmd.replace_goal(&|_| Check::Remove));
    }

    /// The checks of a `Goal`, or the check of an `Assert`.
    pub fn checks(&self) -> impl Iterator<Item = &AssertMeta> {
        let cmds = match self {
            Self::Goal { parts, .. } => parts.as_slice(),
            cmd => std::slice::from_ref(cmd),
        };
        cmds.iter().filter_map(|cmd| match cmd {
            Self::Assert(meta, _) => Some(meta),
            _ => None,
        })
    }

    /// Prepares a `Goal` for `action` on each check: if not all checks stay, it becomes the
    /// assumption of the whole or a block with its parts.
    pub(crate) fn replace_goal(&mut self, action: &impl Fn(&AssertMeta) -> Check) {
        let all = |goal: &Self, expected| goal.checks().all(|meta| action(meta) == expected);
        if !matches!(self, Self::Goal { .. }) || all(self, Check::Keep) {
            return;
        }
        let is_assumed = all(self, Check::Assume);
        if let Self::Goal { whole, parts } = self {
            *self = if is_assumed {
                Self::Assume(std::mem::replace(whole, BoogieExpr::BoolLit(true)))
            } else {
                Self::Block(std::mem::take(parts))
            };
        }
    }

    /// Assumes the conditions of inherited code. The verification of the refined module proves them.
    pub fn assume_inherited(&mut self) {
        let is_inherited = |meta: &AssertMeta| meta.span.is_copy() && !meta.is_forced;
        self.visit_mut(&mut |cmd| {
            cmd.replace_goal(&|meta| {
                if is_inherited(meta) {
                    Check::Assume
                } else {
                    Check::Keep
                }
            });
            if let Self::Assert(meta, condition) = cmd
                && is_inherited(meta)
            {
                let condition = std::mem::replace(condition, BoogieExpr::BoolLit(true));
                *cmd = Self::Assume(condition);
            }
        });
    }

    /// Keeps the checks also if their location is in inherited code.
    pub fn force_checks(&mut self) {
        self.visit_mut(&mut |cmd| {
            if let Self::Assert(meta, _) = cmd {
                meta.is_forced = true;
            }
        });
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoogieDecl {
    Sort(String),
    Const {
        name: String,
        sort: BoogieSort,
        unique: bool,
        uses: Vec<String>,
    },
    Function {
        name: String,
        params: Vec<(String, BoogieSort)>,
        ret: BoogieSort,
        body: Option<BoogieExpr>,
        uses: Vec<String>,
    },
    Axiom {
        expr: BoogieExpr,
        uses: Vec<String>,
    },
    /// The definition of the function or constant `name`. A [`RevealCmd`] can hide it.
    Definition {
        expr: BoogieExpr,
        name: String,
        uses: Vec<String>,
        track_id: Option<String>,
    },
    /// Axiom emitted only when both `gate` and at least one symbol in `uses` are reachable.
    GatedAxiom {
        expr: BoogieExpr,
        gate: String,
        uses: Vec<String>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[allow(clippy::struct_excessive_bools)]
pub struct BoogieProc {
    pub name: String,
    pub verbose_name: String,
    pub member_name: String,
    pub kind: &'static str,
    pub file_id: FileId,
    pub is_included: bool,
    /// Explicit arithmetic solver of the module that owns the implementation.
    pub arithmetic_solver: Option<u32>,
    pub resource_limit: Option<u64>,
    /// `{:isolate_assertions}`: each assertion is a verification condition of its own.
    pub isolate_assertions: bool,
    pub time_limit: Option<u64>,
    pub span: Span,
    pub params: Vec<(String, BoogieSort)>,
    pub locals: Vec<(String, BoogieSort)>,
    pub body: Vec<BoogieCmd>,
    /// The Dafny source calls a method, or has an assertion that is always true and is not here, as
    /// for a literal of type `nat`. Boogie counts such a procedure as verified also if it has no
    /// other assertion.
    pub has_call: bool,
    /// Potential proof dependencies declared in this procedure (empty when unsat cores are off).
    pub proof_deps: Vec<String>,
    /// Whether this procedure verifies a method or constructor body.
    pub is_method_or_ctor: bool,
    /// Start span of the method/constructor body for function-hiding hints.
    pub body_start: Span,
}

/// The start of the name of each variable that says if a Dafny variable has a value.
pub const TRACKER_PREFIX: &str = "$defass_";

impl BoogieProc {
    /// The procedure asserts that a variable has a value, or it has a check that is literally true.
    /// There is no query for these checks, but Boogie counts the procedure.
    #[must_use]
    pub fn has_known_check(&self) -> bool {
        fn is_known(e: &BoogieExpr) -> bool {
            match e {
                BoogieExpr::Var(name) => name.starts_with(TRACKER_PREFIX),
                BoogieExpr::BoolLit(value) => *value,
                BoogieExpr::Binary(BBinOp::Implies, _, e) => is_known(e),
                _ => false,
            }
        }
        fn in_cmds(cmds: &[BoogieCmd]) -> bool {
            cmds.iter().any(|cmd| match cmd {
                BoogieCmd::Assert(_, e) => is_known(e),
                BoogieCmd::Goal { parts, .. } => in_cmds(parts),
                BoogieCmd::Block(body) | BoogieCmd::LoopScope { body, .. } => in_cmds(body),
                BoogieCmd::If {
                    then_cmds,
                    else_cmds,
                    ..
                } => in_cmds(then_cmds) || in_cmds(else_cmds),
                BoogieCmd::Label(_, inner) => in_cmds(std::slice::from_ref(inner)),
                _ => false,
            })
        }
        in_cmds(&self.body)
    }
}

#[derive(Debug, Default, Clone)]
pub struct BoogieProgram {
    pub prelude_text: String,
    pub core_decl_count: usize,
    pub decls: Vec<BoogieDecl>,
    pub procs: Vec<BoogieProc>,
    pub proof_deps: Vec<crate::ir::proof_dep::ProofDep>,
}
