use bayleaf_core::{Diagnostic, ReportedTokens, Span};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Attribute {
    pub name: String,
    pub is_at_attr: bool,
    /// First string argument of a Dafny error attribute, with its original escapes.
    pub error_message: Option<String>,
    pub args: Vec<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Include {
    pub path: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Program {
    pub includes: Vec<Include>,
    pub decls: Vec<TopDecl>,
    /// The position of `:=` in each assignment and declaration of variables, by the position of
    /// the statement.
    pub assign_ops: std::collections::HashMap<Span, Span>,
    /// The locations of all `_` in the text. Dafny numbers them in this order.
    pub wildcards: Vec<u32>,
    /// The operators before and after each `null` that compare it with another value.
    pub null_operators: Vec<Span>,
    /// The warnings about unusual indentation. `lint_precedence` finds them.
    pub precedence_warnings: Vec<PrecedenceWarning>,
    /// The attributes that have no effect, such as those of an `if`. No statement keeps them.
    pub unused_attrs: Vec<Attribute>,
    /// Where the messages about the expressions are. `parse_file` moves this to the source file.
    pub reported_tokens: ReportedTokens,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrecedenceWarning {
    pub warning: Diagnostic,
    /// The part is on the right. Dafny does not show these warnings for included files.
    pub is_right: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TopDecl {
    Module(ModuleDecl),
    Import(ImportDecl),
    Export(ExportDecl),
    Datatype(DatatypeDecl),
    Class(ClassDecl),
    Trait(TraitDecl),
    TypeDecl(TypeDecl),
    Newtype(NewtypeDecl),
    Const(ConstDecl),
    Field(FieldDecl),
    Function(FunctionDecl),
    Method(MethodDecl),
    Iterator(IteratorDecl),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModuleDecl {
    pub attrs: Vec<Attribute>,
    pub is_abstract: bool,
    pub is_replaceable: bool,
    pub is_replaces: bool,
    pub name: Vec<Ident>,
    pub refines: Option<Vec<Ident>>,
    pub decls: Vec<TopDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImportDecl {
    pub attrs: Vec<Attribute>,
    pub opened: bool,
    pub is_abstract: bool,
    pub local_name: Option<Ident>,
    pub target: Vec<Ident>,
    pub export_sets: Vec<Ident>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExportDecl {
    pub attrs: Vec<Attribute>,
    pub name: Option<Ident>,
    pub is_refining: bool,
    pub extends: Vec<Ident>,
    pub provides: Vec<ExportItem>,
    pub reveals: Vec<ExportItem>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExportItem {
    pub path: Vec<Ident>,
    pub all_members: bool,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TypeVariance {
    Invariant,
    Covariant,
    Contravariant,
    Nonvariant,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TypeCharacteristic {
    Equality,
    AutoInit,
    NonEmpty,
    NoReference,
}

/// The constructor `N<T>` in `new C.N<T>()`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CtorName {
    pub name: Ident,
    pub type_args: Vec<TypeExpr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeParam {
    pub variance: TypeVariance,
    /// Declared with `*`, `!` or `-`: the parameter can also be left of an arrow.
    pub is_permissive: bool,
    pub name: Ident,
    pub characteristics: Vec<TypeCharacteristic>,
    pub bounds: Vec<TypeExpr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Param {
    pub attrs: Vec<Attribute>,
    pub is_ghost: bool,
    pub is_new: bool,
    pub is_older: bool,
    pub name: Option<Ident>,
    pub ty: Option<TypeExpr>,
    pub default: Option<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DatatypeCtor {
    pub attrs: Vec<Attribute>,
    pub is_ghost: bool,
    pub name: Ident,
    pub params: Vec<Param>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DatatypeDecl {
    pub attrs: Vec<Attribute>,
    pub is_codatatype: bool,
    pub is_refining: bool,
    pub name: Ident,
    pub type_params: Vec<TypeParam>,
    pub extends: Vec<TypeExpr>,
    pub ctors: Vec<DatatypeCtor>,
    pub members: Vec<TopDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClassDecl {
    pub attrs: Vec<Attribute>,
    pub is_refining: bool,
    pub name: Ident,
    pub type_params: Vec<TypeParam>,
    pub extends: Vec<TypeExpr>,
    pub members: Vec<TopDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraitDecl {
    pub attrs: Vec<Attribute>,
    pub is_refining: bool,
    pub name: Ident,
    pub type_params: Vec<TypeParam>,
    pub extends: Vec<TypeExpr>,
    pub members: Vec<TopDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeDecl {
    pub attrs: Vec<Attribute>,
    pub is_opaque: bool,
    pub is_refining: bool,
    pub name: Ident,
    pub type_params: Vec<TypeParam>,
    pub characteristics: Vec<TypeCharacteristic>,
    pub extends: Vec<TypeExpr>,
    pub rhs: Option<TypeSynonymRhs>,
    pub members: Vec<TopDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeSynonymRhs {
    Synonym(TypeExpr),
    Subset {
        binder: Ident,
        base: Option<TypeExpr>,
        constraint: Box<Expr>,
        witness: Box<Option<Witness>>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Witness {
    Expr { is_ghost: bool, expr: Box<Expr> },
    Star,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NewtypeDecl {
    pub attrs: Vec<Attribute>,
    pub is_refining: bool,
    pub name: Ident,
    pub type_params: Vec<TypeParam>,
    pub base: Option<TypeExpr>,
    pub extends: Vec<TypeExpr>,
    pub constraint_binder: Option<Ident>,
    pub constraint: Option<Expr>,
    pub witness: Option<Witness>,
    pub members: Vec<TopDecl>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstDecl {
    pub attrs: Vec<Attribute>,
    pub is_static: bool,
    pub is_ghost: bool,
    pub is_opaque: bool,
    pub name: Ident,
    pub ty: Option<TypeExpr>,
    pub init: Option<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldDecl {
    pub attrs: Vec<Attribute>,
    pub is_ghost: bool,
    pub names: Vec<(Ident, Option<TypeExpr>)>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FunctionKind {
    Function,
    FunctionMethod,
    Predicate,
    PredicateMethod,
    LeastPredicate,
    GreatestPredicate,
    TwostateFunction,
    TwostatePredicate,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[allow(clippy::struct_excessive_bools)]
pub struct FunctionDecl {
    pub attrs: Vec<Attribute>,
    pub is_static: bool,
    pub is_ghost: bool,
    pub is_opaque: bool,
    pub is_refining: bool,
    pub kind: FunctionKind,
    pub name: Ident,
    pub type_params: Vec<TypeParam>,
    pub params: Vec<Param>,
    pub return_name: Option<Ident>,
    pub return_type: Option<TypeExpr>,
    pub k_type: Option<TypeExpr>,
    pub specs: Vec<SpecClause>,
    pub body: Option<Expr>,
    pub by_method: Option<BlockStmt>,
    /// The `by` keyword of a `by method` body.
    pub by_span: Option<Span>,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MethodKind {
    Method,
    Lemma,
    Constructor,
    LeastLemma,
    GreatestLemma,
    TwostateLemma,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[allow(clippy::struct_excessive_bools)]
pub struct MethodDecl {
    pub attrs: Vec<Attribute>,
    pub is_static: bool,
    pub is_ghost: bool,
    pub is_opaque: bool,
    pub is_refining: bool,
    pub kind: MethodKind,
    pub name: Option<Ident>,
    pub type_params: Vec<TypeParam>,
    pub params: Vec<Param>,
    pub returns: Vec<Param>,
    pub k_type: Option<TypeExpr>,
    pub specs: Vec<SpecClause>,
    pub body: Option<BlockStmt>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IteratorDecl {
    pub attrs: Vec<Attribute>,
    pub is_refining: bool,
    pub name: Ident,
    pub type_params: Vec<TypeParam>,
    pub params: Vec<Param>,
    pub yields: Vec<Param>,
    pub specs: Vec<SpecClause>,
    pub body: Option<BlockStmt>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeExpr {
    Primitive(String, Span),
    Named {
        path: Vec<Ident>,
        args: Vec<Self>,
        span: Span,
    },
    Tuple {
        elems: Vec<Self>,
        ghost_elems: Vec<bool>,
        span: Span,
    },
    Arrow {
        kind: ArrowKind,
        params: Vec<Self>,
        ret: Box<Self>,
        span: Span,
    },
    Infer(Span),
}

impl TypeExpr {
    #[must_use]
    pub const fn span(&self) -> Span {
        match self {
            Self::Primitive(_, span)
            | Self::Infer(span)
            | Self::Named { span, .. }
            | Self::Tuple { span, .. }
            | Self::Arrow { span, .. } => *span,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ArrowKind {
    Total,   // `~>`
    Partial, // `-->`
    Pure,    // `->`
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SpecClause {
    Requires {
        attrs: Vec<Attribute>,
        is_free: bool,
        is_yield: bool,
        label: Option<Ident>,
        expr: Expr,
        span: Span,
    },
    Ensures {
        attrs: Vec<Attribute>,
        is_free: bool,
        is_yield: bool,
        expr: Expr,
        /// The part of `expr` that has the position of the clause, such as its operator.
        origin: Span,
        span: Span,
    },
    Reads {
        attrs: Vec<Attribute>,
        is_yield: bool,
        frames: Vec<FrameExpr>,
        span: Span,
    },
    Modifies {
        attrs: Vec<Attribute>,
        frames: Vec<FrameExpr>,
        span: Span,
    },
    Decreases {
        attrs: Vec<Attribute>,
        items: Vec<DecreasesItem>,
        span: Span,
    },
    Invariant {
        attrs: Vec<Attribute>,
        expr: Expr,
        span: Span,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FrameExpr {
    Star(Span),
    StarStar(Span),
    Backtick(Ident),
    Expr(Expr),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DecreasesItem {
    Star(Span),
    Expr(Expr),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BlockStmt {
    pub stmts: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stmt {
    Block(BlockStmt),
    VarDecl {
        attrs: Vec<Attribute>,
        is_ghost: bool,
        vars: Vec<BoundVar>,
        init: Option<VarInit>,
        span: Span,
    },
    Assign {
        lhs: Vec<Expr>,
        /// The `:=` or `:-`, where Dafny reports errors of the assignment.
        op: Span,
        rhs: Vec<AssignRhs>,
        span: Span,
    },
    /// An assignment or a declaration with a proof of its checks: `x := e by { ... }`.
    ByProof {
        stmt: Box<Self>,
        proof: BlockStmt,
    },
    AssignSuchThat {
        lhs: Vec<Expr>,
        /// The `:|` token.
        op: Span,
        attrs: Vec<Attribute>,
        /// The location of `assume` after `:|`.
        assume: Option<Span>,
        predicate: Expr,
        /// The statement from `:|` to its end.
        op_span: Span,
        span: Span,
    },
    CallOrExpr {
        expr: Expr,
        by_block: Option<BlockStmt>,
        span: Span,
    },
    If {
        is_binding: bool,
        guard_vars: Vec<BoundVar>,
        cond: Option<Expr>,
        then_branch: BlockStmt,
        else_branch: Option<Box<Self>>,
        span: Span,
    },
    IfCase {
        cases: Vec<(Vec<BoundVar>, Expr, Vec<Self>, Span)>,
        span: Span,
    },
    While {
        cond: Option<Expr>,
        specs: Vec<SpecClause>,
        body: Option<BlockStmt>,
        span: Span,
    },
    For {
        var: Box<BoundVar>,
        start: Box<Expr>,
        dir: ForDir,
        end: Option<Box<Expr>>,
        specs: Vec<SpecClause>,
        body: Option<BlockStmt>,
        span: Span,
    },
    Match {
        scrutinee: Expr,
        cases: Vec<MatchCaseStmt>,
        span: Span,
    },
    Assert {
        attrs: Vec<Attribute>,
        label: Option<Ident>,
        expr: Expr,
        by_block: Option<BlockStmt>,
        span: Span,
    },
    Assume {
        attrs: Vec<Attribute>,
        expr: Expr,
        span: Span,
    },
    Expect {
        attrs: Vec<Attribute>,
        expr: Expr,
        msg: Option<Expr>,
        by_block: Option<BlockStmt>,
        span: Span,
    },
    Reveal {
        targets: Vec<Expr>,
        span: Span,
    },
    Hide {
        targets: Vec<Expr>,
        span: Span,
    },
    Calc {
        op: Option<String>,
        op_k: Option<Expr>,
        lines: Vec<CalcLine>,
        span: Span,
    },
    Forall {
        attrs: Vec<Attribute>,
        binders: Vec<BoundVar>,
        range: Option<Expr>,
        ensures: Vec<(Vec<Attribute>, Expr)>,
        body: Option<BlockStmt>,
        span: Span,
    },
    Return {
        values: Vec<Expr>,
        span: Span,
    },
    Yield {
        values: Vec<Expr>,
        span: Span,
    },
    Break {
        label: Option<Ident>,
        count: usize,
        span: Span,
    },
    Continue {
        label: Option<Ident>,
        count: usize,
        span: Span,
    },
    Label {
        label: Ident,
        stmt: Box<Self>,
        span: Span,
    },
    Modify {
        attrs: Vec<Attribute>,
        frames: Vec<FrameExpr>,
        body: Option<BlockStmt>,
        span: Span,
    },
    Print {
        args: Vec<Expr>,
        span: Span,
    },
    Opaque {
        specs: Vec<SpecClause>,
        body: BlockStmt,
        span: Span,
    },
    New(Span),
    Skeleton(Span),
}

impl Stmt {
    #[must_use]
    pub const fn span(&self) -> Span {
        match self {
            Self::ByProof { stmt, .. } => stmt.span(),
            Self::Block(b) => b.span,
            Self::VarDecl { span, .. }
            | Self::Assign { span, .. }
            | Self::AssignSuchThat { span, .. }
            | Self::CallOrExpr { span, .. }
            | Self::If { span, .. }
            | Self::IfCase { span, .. }
            | Self::While { span, .. }
            | Self::For { span, .. }
            | Self::Match { span, .. }
            | Self::Assert { span, .. }
            | Self::Assume { span, .. }
            | Self::Expect { span, .. }
            | Self::Reveal { span, .. }
            | Self::Hide { span, .. }
            | Self::Calc { span, .. }
            | Self::Forall { span, .. }
            | Self::Return { span, .. }
            | Self::Yield { span, .. }
            | Self::Break { span, .. }
            | Self::Continue { span, .. }
            | Self::Label { span, .. }
            | Self::Modify { span, .. }
            | Self::Print { span, .. }
            | Self::Opaque { span, .. }
            | Self::New(span)
            | Self::Skeleton(span) => *span,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ForDir {
    To,
    Downto,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VarInit {
    Assign(Vec<AssignRhs>),
    SuchThat {
        /// The `:|` token.
        op: Span,
        attrs: Vec<Attribute>,
        /// The location of `assume` after `:|`.
        assume: Option<Span>,
        pred: Box<Expr>,
        /// The statement from `:|` to its end.
        op_span: Span,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExpectKind {
    Expect,
    Assert,
    Assume,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AssignRhs {
    Expr(Expr),
    Havoc(Span),
    New {
        attrs: Vec<Attribute>,
        ty: Option<TypeExpr>,
        ctor: Option<CtorName>,
        dims: Vec<Expr>,
        /// Without dimensions, a tuple of the arguments, or the only argument. `None` if there are
        /// no parentheses.
        init: Option<Expr>,
        span: Span,
        /// The `:=`, `return` or `yield` before the keyword.
        assign_span: Span,
    },
    Expect {
        attrs: Vec<Attribute>,
        kind: ExpectKind,
        expr: Expr,
        msg: Option<Expr>,
        /// The statement from `:-` to its end.
        op_span: Span,
        span: Span,
    },
    /// The value after `:-`, and the statement from `:-` to its end.
    BindOrReturn(Expr, Span),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatchCaseStmt {
    pub attrs: Vec<Attribute>,
    pub pattern: Pattern,
    pub body: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CalcLine {
    pub expr: Expr,
    pub op: Option<String>,
    pub op_k: Option<Expr>,
    pub hints: Vec<BlockStmt>,
}

pub type DestructStep = (Option<String>, usize);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundVar {
    pub attrs: Vec<Attribute>,
    pub name: Ident,
    pub ty: Option<TypeExpr>,
    pub domain: Option<Expr>,
    pub range: Option<Expr>,
    pub destruct_path: Option<(usize, Vec<DestructStep>)>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Pattern {
    Wildcard(Span),
    Ident(Ident),
    Lit(Expr),
    Ctor {
        path: Vec<Ident>,
        args: Vec<Self>,
        has_parens: bool,
        span: Span,
    },
    Tuple {
        elems: Vec<Self>,
        span: Span,
    },
    Or {
        left: Box<Self>,
        right: Box<Self>,
        span: Span,
    },
    Typed {
        inner: Box<Self>,
        ty: TypeExpr,
        span: Span,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Equiv,
    Implies,
    Explies,
    And,
    Or,
    Eq,
    Neq,
    Lt,
    Le,
    Gt,
    Ge,
    In,
    NotIn,
    Disjoint,
    ShiftLeft,
    ShiftRight,
    BvRotateLeft,
    BvRotateRight,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    BitAnd,
    BitOr,
    BitXor,
    DecreasesTo,
    NonincreasesTo,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnOp {
    Not,
    Neg,
    BitNot,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum QuantKind {
    Forall,
    Exists,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompKind {
    Set,
    Iset,
    Map,
    Imap,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    BoolLit(bool, Span),
    IntLit(String, Span),
    RealLit(String, Span),
    Approximate(Box<Self>, Span),
    StringLit(String, Option<Vec<u16>>, Span),
    CharLit(String, Option<u16>, Span),
    Null(Span),
    This(Span),
    Ident(Ident),
    Wildcard(Span),
    Tuple(Vec<Self>, Span),
    Ghost(Box<Self>, Span),
    Paren(Box<Self>, Span),
    SeqDisplay(Vec<Self>, Span),
    SeqComprehension {
        len: Box<Self>,
        init: Box<Self>,
        span: Span,
    },
    SetDisplay {
        is_iset: bool,
        elems: Vec<Self>,
        span: Span,
    },
    MultisetDisplay {
        elems: Vec<Self>,
        span: Span,
    },
    MapDisplay {
        is_imap: bool,
        entries: Vec<(Self, Self)>,
        span: Span,
    },
    SetComprehension {
        kind: CompKind,
        attrs: Vec<Attribute>,
        binders: Vec<BoundVar>,
        range: Option<Box<Self>>,
        term: Option<Box<Self>>,
        map_val: Option<Box<Self>>,
        span: Span,
    },
    Cardinality(Box<Self>, Span),
    Unary {
        op: UnOp,
        expr: Box<Self>,
        span: Span,
    },
    Binary {
        op: BinOp,
        left: Box<Self>,
        right: Box<Self>,
        span: Span,
    },
    ChainedRel {
        first: Box<Self>,
        ops: Vec<(BinOp, Self)>,
        span: Span,
    },
    As {
        expr: Box<Self>,
        ty: TypeExpr,
        /// The keyword, which is where Dafny reports errors.
        op_span: Span,
        span: Span,
    },
    Is {
        expr: Box<Self>,
        ty: TypeExpr,
        /// The keyword, which is where Dafny reports errors.
        op_span: Span,
        span: Span,
    },
    Member {
        receiver: Box<Self>,
        member: Ident,
        type_args: Vec<TypeExpr>,
        span: Span,
    },
    MemLoc {
        receiver: Option<Box<Self>>,
        field: Option<Ident>,
        indices: Vec<Self>,
        span: Span,
    },
    TupleIndex {
        receiver: Box<Self>,
        index: String,
        span: Span,
    },
    Call {
        /// The label `L` of a two-state call `f@L(...)`.
        at_label: Option<Ident>,
        callee: Box<Self>,
        type_args: Vec<TypeExpr>,
        args: Vec<Self>,
        /// The `(` before the arguments, where Dafny reports errors of the call.
        open: Span,
        span: Span,
    },
    Apply {
        callee: Box<Self>,
        args: Vec<Self>,
        /// The `(` before the arguments, where Dafny reports errors of the call.
        open: Span,
        span: Span,
    },
    Index {
        receiver: Box<Self>,
        indices: Vec<Self>,
        span: Span,
    },
    IndexUpdate {
        receiver: Box<Self>,
        index: Box<Self>,
        value: Box<Self>,
        span: Span,
    },
    MultiIndexUpdate {
        receiver: Box<Self>,
        indices: Vec<Self>,
        value: Box<Self>,
        span: Span,
    },
    Slice {
        receiver: Box<Self>,
        start: Option<Box<Self>>,
        end: Option<Box<Self>>,
        span: Span,
    },
    SubseqLengths {
        receiver: Box<Self>,
        lengths: Vec<Self>,
        has_tail: bool,
        span: Span,
    },
    DatatypeUpdate {
        receiver: Box<Self>,
        updates: Vec<(Ident, Self)>,
        span: Span,
    },
    If {
        guard_vars: Vec<BoundVar>,
        cond: Box<Self>,
        then_branch: Box<Self>,
        else_branch: Box<Self>,
        span: Span,
    },
    Let {
        attrs: Vec<Attribute>,
        is_ghost: bool,
        vars: Vec<BoundVar>,
        is_such_that: bool,
        is_bind: bool,
        rhs: Vec<Self>,
        body: Box<Self>,
        span: Span,
    },
    Match {
        scrutinee: Box<Self>,
        cases: Vec<MatchCaseExpr>,
        span: Span,
    },
    Quantifier {
        kind: QuantKind,
        attrs: Vec<Attribute>,
        binders: Vec<BoundVar>,
        range: Option<Box<Self>>,
        body: Box<Self>,
        span: Span,
    },
    Lambda {
        params: Vec<BoundVar>,
        specs: Vec<SpecClause>,
        body: Box<Self>,
        span: Span,
    },
    Old {
        at_label: Option<Ident>,
        expr: Box<Self>,
        span: Span,
    },
    Fresh {
        at_label: Option<Ident>,
        expr: Box<Self>,
        span: Span,
    },
    Allocated(Box<Self>, Span),
    Unchanged {
        at_label: Option<Ident>,
        frames: Vec<FrameExpr>,
        span: Span,
    },
    StmtExpr {
        stmt: Box<Stmt>,
        expr: Box<Self>,
        span: Span,
    },
    NamedArg {
        name: Ident,
        value: Box<Self>,
        span: Span,
    },
    TypeAppliedIdent {
        ident: Ident,
        type_args: Vec<TypeExpr>,
        span: Span,
    },
    PrefixEq {
        is_neq: bool,
        k: Box<Self>,
        left: Box<Self>,
        right: Box<Self>,
        span: Span,
    },
    PrefixCall {
        callee: Box<Self>,
        type_args: Vec<TypeExpr>,
        k: Box<Self>,
        args: Vec<Self>,
        /// The `(` before the arguments, where Dafny reports errors of the call.
        open: Span,
        span: Span,
    },
    New {
        attrs: Vec<Attribute>,
        ty: Option<TypeExpr>,
        ctor: Option<CtorName>,
        dims: Vec<Self>,
        /// Without dimensions, a tuple of the arguments, or the only argument. `None` if there are
        /// no parentheses.
        init: Option<Box<Self>>,
        span: Span,
        /// The `:=`, `return` or `yield` before the keyword.
        assign_span: Span,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatchCaseExpr {
    pub attrs: Vec<Attribute>,
    pub pattern: Pattern,
    pub body: Expr,
    pub span: Span,
}
