use bayleaf_core::{FileId, Span};
use bayleaf_syntax::{BinOp, CompKind, ForDir, FunctionKind, MethodKind, QuantKind, UnOp};

use crate::model::types::{DefId, LocalId, Ty};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeParamHir {
    pub id: u32,
    pub name: String,
    pub is_no_ref: bool,
    pub is_auto_init: bool,
    /// Declared with `(00)`.
    pub is_nonempty: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[allow(clippy::struct_excessive_bools)]
pub struct VarDeclHir {
    pub id: LocalId,
    pub name: String,
    pub ty: Ty,
    pub is_ghost: bool,
    pub is_assumption: bool,
    pub is_new: bool,
    pub is_older: bool,
    pub default: Option<Box<TypedExpr>>,
    pub span: Span,
}

impl DatatypeFieldHir {
    /// Whether the argument `arg` of the constructor is the default value of this field.
    #[must_use]
    pub fn is_default_argument(&self, arg: &TypedExpr) -> bool {
        self.default.as_ref().is_some_and(|d| d.span == arg.span)
    }
}

impl VarDeclHir {
    /// Whether the argument `arg` of a call is the default value of this parameter.
    #[must_use]
    pub fn is_default_argument(&self, arg: &TypedExpr) -> bool {
        self.default.as_ref().is_some_and(|d| d.span == arg.span)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldHir {
    pub name: String,
    pub ty: Ty,
    pub is_ghost: bool,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClassHir {
    pub id: DefId,
    pub module_path: Vec<String>,
    pub name: String,
    pub boogie_name: String,
    pub type_params: Vec<TypeParamHir>,
    pub extends: Vec<Ty>,
    pub fields: Vec<FieldHir>,
    pub consts: Vec<DefId>,
    pub functions: Vec<DefId>,
    pub methods: Vec<DefId>,
    pub immutable_fields: Vec<String>,
    pub is_iterator: bool,
    pub iterator_body: Option<Vec<TypedStmt>>,
    pub iterator_body_span: Option<Span>,
    pub iterator_yields: Vec<String>,
    pub yield_ensures: Vec<SpecClauseHir>,
    /// The frame clauses of an iterator, over the parameters of its constructor.
    pub iterator_reads: Vec<TypedExpr>,
    pub iterator_modifies: Vec<TypedExpr>,
    pub iterator_decreases: Vec<TypedExpr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraitHir {
    pub id: DefId,
    pub module_path: Vec<String>,
    pub name: String,
    pub boogie_name: String,
    pub type_params: Vec<TypeParamHir>,
    pub extends: Vec<Ty>,
    pub fields: Vec<FieldHir>,
    pub consts: Vec<DefId>,
    pub functions: Vec<DefId>,
    pub methods: Vec<DefId>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum TypedWitness {
    #[default]
    Default,
    Star,
    Expr(TypedExpr),
    /// `ghost witness`: the type is not empty, but compiled code cannot use the value.
    Ghost(TypedExpr),
}

impl TypedWitness {
    #[must_use]
    pub const fn expr(&self) -> Option<&TypedExpr> {
        match self {
            Self::Expr(e) | Self::Ghost(e) => Some(e),
            Self::Default | Self::Star => None,
        }
    }

    pub const fn expr_mut(&mut self) -> Option<&mut TypedExpr> {
        match self {
            Self::Expr(e) | Self::Ghost(e) => Some(e),
            Self::Default | Self::Star => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NewtypeHir {
    pub id: DefId,
    pub module_path: Vec<String>,
    pub name: String,
    pub boogie_name: String,
    pub type_params: Vec<TypeParamHir>,
    pub extends: Vec<Ty>,
    pub base: Ty,
    pub binder: Option<VarDeclHir>,
    pub constraint: Option<TypedExpr>,
    pub witness: TypedWitness,
    pub file_id: FileId,
    pub consts: Vec<DefId>,
    pub functions: Vec<DefId>,
    pub methods: Vec<DefId>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DatatypeFieldHir {
    pub id: LocalId,
    pub name: String,
    pub ty: Ty,
    /// Declared `ghost`, or a field of a ghost constructor.
    pub is_ghost: bool,
    pub is_declared_ghost: bool,
    pub default: Option<Box<TypedExpr>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DatatypeCtorHir {
    pub is_ghost: bool,
    pub name: String,
    pub params: Vec<DatatypeFieldHir>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DatatypeHir {
    pub id: DefId,
    pub module_path: Vec<String>,
    pub name: String,
    pub boogie_name: String,
    pub is_codatatype: bool,
    pub type_params: Vec<TypeParamHir>,
    pub extends: Vec<Ty>,
    pub ctors: Vec<DatatypeCtorHir>,
    pub consts: Vec<DefId>,
    pub methods: Vec<DefId>,
    pub functions: Vec<DefId>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SubsetTypeHir {
    pub id: DefId,
    pub module_path: Vec<String>,
    pub name: String,
    pub boogie_name: String,
    pub type_params: Vec<TypeParamHir>,
    pub binder: VarDeclHir,
    pub base: Ty,
    pub constraint: TypedExpr,
    pub witness: TypedWitness,
    pub file_id: FileId,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TypeCharacteristics {
    pub is_no_ref: bool,
    pub is_auto_init: bool,
    /// Declared with `(00)`.
    pub is_nonempty: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpaqueTypeHir {
    pub id: DefId,
    pub module_path: Vec<String>,
    pub name: String,
    pub boogie_name: String,
    pub type_params: Vec<TypeParamHir>,
    pub is_no_ref: bool,
    pub is_auto_init: bool,
    /// Declared with `(00)`.
    pub is_nonempty: bool,
    pub extends: Vec<Ty>,
    pub consts: Vec<DefId>,
    pub functions: Vec<DefId>,
    pub methods: Vec<DefId>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[allow(clippy::struct_excessive_bools)]
pub struct ConstHir {
    pub id: DefId,
    pub module_path: Vec<String>,
    pub name: String,
    pub boogie_name: String,
    pub enclosing_type: Option<DefId>,
    pub is_static: bool,
    pub ty: Ty,
    pub is_ghost: bool,
    pub is_opaque: bool,
    pub is_axiom: bool,
    pub init: Option<TypedExpr>,
    pub file_id: FileId,
    pub is_included: bool,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpecClauseHir {
    pub error_message: Option<String>,
    pub kind: SpecKind,
    pub is_free: bool,
    pub label: Option<String>,
    pub expr: TypedExpr,
    /// The clause. For an invariant: the expression, with the parentheses around it.
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SpecKind {
    Requires,
    Ensures,
    Invariant,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[allow(clippy::struct_excessive_bools)]
pub struct FunctionHir {
    pub id: DefId,
    pub module_path: Vec<String>,
    pub name: String,
    pub full_name: String,
    pub boogie_name: String,
    pub enclosing_datatype: Option<DefId>,
    pub is_static: bool,
    pub kind: FunctionKind,
    pub is_ghost: bool,
    pub is_opaque: bool,
    pub is_abstemious: bool,
    pub is_axiom: bool,
    pub is_concurrent: bool,
    pub verify_disabled: bool,
    pub is_recursive: bool,
    pub scc_id: Option<usize>,
    pub fuel: Option<usize>,
    pub resource_limit: Option<u64>,
    /// `{:isolate_assertions}`: each assertion is a verification condition of its own.
    pub isolate_assertions: bool,
    pub time_limit: Option<u64>,
    pub auto_reveal_depth: Option<usize>,
    pub type_params: Vec<TypeParamHir>,
    pub k_param: Option<LocalId>,
    pub this_param: Option<VarDeclHir>,
    pub params: Vec<VarDeclHir>,
    pub return_var: Option<VarDeclHir>,
    pub return_ty: Ty,
    pub requires: Vec<SpecClauseHir>,
    pub ensures: Vec<SpecClauseHir>,
    pub reads: Vec<TypedExpr>,
    pub reads_star: bool,
    pub reads_star_star: bool,
    pub decreases: Vec<TypedDecreases>,
    pub has_explicit_decreases: bool,
    pub body: Option<TypedExpr>,
    pub by_method: Option<Vec<TypedStmt>>,
    /// The component of the `by method` body in the call graph.
    pub by_method_scc_id: Option<usize>,
    /// The `by` keyword of a `by method` body.
    pub by_span: Option<Span>,
    pub file_id: FileId,
    pub is_included: bool,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[allow(clippy::struct_excessive_bools)]
pub struct MethodHir {
    pub id: DefId,
    pub module_path: Vec<String>,
    pub name: String,
    pub full_name: String,
    pub boogie_name: String,
    pub enclosing_datatype: Option<DefId>,
    pub is_static: bool,
    pub kind: MethodKind,
    pub is_ghost: bool,
    pub is_test: bool,
    pub is_opaque: bool,
    pub is_axiom: bool,
    pub is_concurrent: bool,
    pub verify_disabled: bool,
    pub is_recursive: bool,
    pub scc_id: Option<usize>,
    pub induction_disabled: bool,
    pub induction_vars: Vec<LocalId>,
    pub resource_limit: Option<u64>,
    /// `{:isolate_assertions}`: each assertion is a verification condition of its own.
    pub isolate_assertions: bool,
    pub time_limit: Option<u64>,
    pub auto_reveal_depth: Option<usize>,
    pub type_params: Vec<TypeParamHir>,
    pub k_param: Option<LocalId>,
    /// True when the least/greatest lemma explicitly declares `[nat]`.
    pub k_is_nat: bool,
    pub this_param: Option<VarDeclHir>,
    pub params: Vec<VarDeclHir>,
    pub returns: Vec<VarDeclHir>,
    pub requires: Vec<SpecClauseHir>,
    pub ensures: Vec<SpecClauseHir>,
    pub reads: Vec<TypedExpr>,
    pub has_explicit_reads: bool,
    pub reads_star: bool,
    pub reads_star_star: bool,
    pub modifies: Vec<TypedExpr>,
    pub decreases: Vec<TypedDecreases>,
    pub has_explicit_decreases: bool,
    pub body: Option<Vec<TypedStmt>>,
    /// The opening brace of the body. Dafny reports there what is wrong at the end of the body.
    pub body_start: Option<Span>,
    pub file_id: FileId,
    pub is_included: bool,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypedDecreases {
    Star(Span),
    Expr(TypedExpr),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypedExpr {
    pub kind: TypedExprKind,
    pub ty: Ty,
    pub span: Span,
}

impl TypedExpr {
    /// Whether this argument of the call at `call` is the default value of the parameter: its text
    /// is outside the call.
    #[must_use]
    pub fn is_default_argument(&self, call: Span) -> bool {
        self.span.file != call.file || self.span.start < call.start || call.end < self.span.end
    }

    /// True for a display in which each element is `null`, such as `[null]`. Under legacy
    /// `--type-system-refresh=false`, Dafny takes its element type from the context only, so it is
    /// accepted as a `seq<C>`.
    #[must_use]
    pub fn is_null_display(&self) -> bool {
        let has_only_nulls =
            |value: &Self| matches!(value.kind, TypedExprKind::Null) || value.is_null_display();
        match &self.kind {
            TypedExprKind::SeqDisplay(elems)
            | TypedExprKind::SetDisplay { elems, .. }
            | TypedExprKind::MultiSetDisplay(elems) => {
                !elems.is_empty() && elems.iter().all(has_only_nulls)
            }
            TypedExprKind::MapDisplay { entries, .. } => {
                !entries.is_empty() && entries.iter().all(|(_, value)| has_only_nulls(value))
            }
            _ => false,
        }
    }

    /// The position of an error about the value of an argument or result of a function. Dafny
    /// reports a constructor with arguments at its name, and other calls at the parenthesis.
    #[must_use]
    pub fn value_span(&self) -> Span {
        let span = self.span;
        if let TypedExprKind::Lambda { params, .. } = &self.kind {
            // A parenthesized lambda starts at its opening parenthesis.
            // A bare parameter starts at the identifier itself.
            if let Some(first) = params.first()
                && first.span.start == span.start
            {
                return first.span;
            }
            return Span::new(span.file, span.start, span.end.min(span.start + 1));
        }
        if let TypedExprKind::DatatypeCtor { args, .. } = &self.kind
            && !args.is_empty()
        {
            return Span::new(span.file, span.start, span.end.min(span.start + 1));
        }
        self.display_span()
    }

    /// The first token of a collection display. Preserve other spans for
    /// the caller, which may need the opening parenthesis of a method call.
    #[must_use]
    pub fn display_span(&self) -> Span {
        let span = self.span;
        let length = match &self.kind {
            TypedExprKind::SeqDisplay(_) | TypedExprKind::SetDisplay { is_iset: false, .. } => 1,
            TypedExprKind::MapDisplay { is_imap: false, .. } => 3,
            TypedExprKind::MapDisplay { is_imap: true, .. }
            | TypedExprKind::SetDisplay { is_iset: true, .. } => 4,
            TypedExprKind::MultiSetDisplay(_) => 8,
            _ => return span,
        };
        Span::new(span.file, span.start, span.end.min(span.start + length))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FpKind {
    Fp32,
    Fp64,
}

impl FpKind {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Fp32 => "fp32",
            Self::Fp64 => "fp64",
        }
    }

    #[must_use]
    pub const fn ty(self) -> Ty {
        match self {
            Self::Fp32 => Ty::Fp32,
            Self::Fp64 => Ty::Fp64,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FpConst {
    NaN,
    PositiveInfinity,
    NegativeInfinity,
    MaxValue,
    MinValue,
    MinNormal,
    MinSubnormal,
    Epsilon,
    Pi,
    E,
}

impl FpConst {
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "NaN" => Some(Self::NaN),
            "PositiveInfinity" => Some(Self::PositiveInfinity),
            "NegativeInfinity" => Some(Self::NegativeInfinity),
            "MaxValue" => Some(Self::MaxValue),
            "MinValue" => Some(Self::MinValue),
            "MinNormal" => Some(Self::MinNormal),
            "MinSubnormal" => Some(Self::MinSubnormal),
            "Epsilon" => Some(Self::Epsilon),
            "Pi" => Some(Self::Pi),
            "E" => Some(Self::E),
            _ => None,
        }
    }

    /// Exact IEEE-754 `f32` bits for this named constant.
    #[must_use]
    pub const fn bits32(self) -> u32 {
        match self {
            Self::NaN => 0x7fc0_0000,
            Self::PositiveInfinity => f32::INFINITY.to_bits(),
            Self::NegativeInfinity => f32::NEG_INFINITY.to_bits(),
            Self::MaxValue => f32::MAX.to_bits(),
            Self::MinValue => f32::MIN.to_bits(),
            Self::MinNormal => f32::MIN_POSITIVE.to_bits(),
            Self::MinSubnormal => 1,
            Self::Epsilon => f32::EPSILON.to_bits(),
            Self::Pi => std::f32::consts::PI.to_bits(),
            Self::E => std::f32::consts::E.to_bits(),
        }
    }

    /// Exact IEEE-754 `f64` bits for this named constant.
    #[must_use]
    pub const fn bits64(self) -> u64 {
        match self {
            Self::NaN => 0x7ff8_0000_0000_0000,
            Self::PositiveInfinity => f64::INFINITY.to_bits(),
            Self::NegativeInfinity => f64::NEG_INFINITY.to_bits(),
            Self::MaxValue => f64::MAX.to_bits(),
            Self::MinValue => f64::MIN.to_bits(),
            Self::MinNormal => f64::MIN_POSITIVE.to_bits(),
            Self::MinSubnormal => 1,
            Self::Epsilon => f64::EPSILON.to_bits(),
            Self::Pi => std::f64::consts::PI.to_bits(),
            Self::E => std::f64::consts::E.to_bits(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FpOp {
    // Instance classification predicates: (fp) -> bool
    IsNaN,
    IsFinite,
    IsInfinite,
    IsNormal,
    IsSubnormal,
    IsZero,
    IsNegative,
    IsPositive,
    // Static comparisons: (fp, fp) -> bool
    Equal,
    Less,
    LessOrEqual,
    Greater,
    GreaterOrEqual,
    // Static binary arithmetic / min-max: (fp, fp) -> fp
    Add,
    Sub,
    Mul,
    Div,
    Min,
    Max,
    // Static unary math: (fp) -> fp
    Neg,
    Abs,
    Sqrt,
    Floor,
    Ceiling,
    Round,
    Truncate,
    // Static conversion: (fp) -> int
    ToInt,
}

impl FpOp {
    #[must_use]
    pub fn from_instance_name(name: &str) -> Option<Self> {
        match name {
            "IsNaN" => Some(Self::IsNaN),
            "IsFinite" => Some(Self::IsFinite),
            "IsInfinite" => Some(Self::IsInfinite),
            "IsNormal" => Some(Self::IsNormal),
            "IsSubnormal" => Some(Self::IsSubnormal),
            "IsZero" => Some(Self::IsZero),
            "IsNegative" => Some(Self::IsNegative),
            "IsPositive" => Some(Self::IsPositive),
            _ => None,
        }
    }

    #[must_use]
    pub fn from_static_name(name: &str) -> Option<Self> {
        match name {
            "Equal" => Some(Self::Equal),
            "Less" => Some(Self::Less),
            "LessOrEqual" => Some(Self::LessOrEqual),
            "Greater" => Some(Self::Greater),
            "GreaterOrEqual" => Some(Self::GreaterOrEqual),
            "Add" => Some(Self::Add),
            "Sub" => Some(Self::Sub),
            "Mul" => Some(Self::Mul),
            "Div" => Some(Self::Div),
            "Min" => Some(Self::Min),
            "Max" => Some(Self::Max),
            "Neg" => Some(Self::Neg),
            "Abs" => Some(Self::Abs),
            "Sqrt" => Some(Self::Sqrt),
            "Floor" => Some(Self::Floor),
            "Ceiling" => Some(Self::Ceiling),
            "Round" => Some(Self::Round),
            "Truncate" => Some(Self::Truncate),
            "ToInt" => Some(Self::ToInt),
            _ => None,
        }
    }

    #[must_use]
    pub const fn arity(self) -> usize {
        match self {
            Self::Equal
            | Self::Less
            | Self::LessOrEqual
            | Self::Greater
            | Self::GreaterOrEqual
            | Self::Add
            | Self::Sub
            | Self::Mul
            | Self::Div
            | Self::Min
            | Self::Max => 2,
            _ => 1,
        }
    }

    #[must_use]
    pub const fn return_ty(self, kind: FpKind) -> Ty {
        match self {
            Self::IsNaN
            | Self::IsFinite
            | Self::IsInfinite
            | Self::IsNormal
            | Self::IsSubnormal
            | Self::IsZero
            | Self::IsNegative
            | Self::IsPositive
            | Self::Equal
            | Self::Less
            | Self::LessOrEqual
            | Self::Greater
            | Self::GreaterOrEqual => Ty::Bool,
            Self::ToInt => Ty::Int,
            _ => kind.ty(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypedExprKind {
    BoolLit(bool),
    IntLit(String),
    RealLit(String),
    /// An approximate floating-point literal written with `~` (e.g. `~0.1`, `~-1.23e10`).
    /// The string holds the unsigned decimal literal text; `is_neg` records whether `-` preceded it.
    ApproxLit {
        text: String,
        is_neg: bool,
    },
    FpConst(FpKind, FpConst),
    FpBuiltin(FpKind, FpOp, Vec<TypedExpr>),
    CharLit(String, Option<u16>),
    StringLit(String, Option<Vec<u16>>),
    Local(LocalId, String),
    /// A const with its name, its receiver (for an instance const), and the arguments of the type
    /// parameters of the type that declares it.
    ConstRef(DefId, String, Option<Box<TypedExpr>>, Vec<Ty>),
    This,
    Null,
    Tuple(Vec<TypedExpr>),
    TupleIndex {
        receiver: Box<TypedExpr>,
        index: usize,
    },
    SeqDisplay(Vec<TypedExpr>),
    SeqComprehension {
        len: Box<TypedExpr>,
        init: Box<TypedExpr>,
    },
    SetDisplay {
        is_iset: bool,
        elems: Vec<TypedExpr>,
    },
    MultiSetDisplay(Vec<TypedExpr>),
    MultiSetFrom(Box<TypedExpr>),
    MapDisplay {
        is_imap: bool,
        entries: Vec<(TypedExpr, TypedExpr)>,
    },
    SetComprehension {
        kind: CompKind,
        binders: Vec<VarDeclHir>,
        range: Option<Box<TypedExpr>>,
        term: Option<Box<TypedExpr>>,
        map_val: Option<Box<TypedExpr>>,
        triggers: Vec<Vec<TypedExpr>>,
    },
    Cardinality(Box<TypedExpr>),
    Unary {
        op: UnOp,
        expr: Box<TypedExpr>,
    },
    Binary {
        op: BinOp,
        left: Box<TypedExpr>,
        right: Box<TypedExpr>,
    },
    ChainedRel {
        first: Box<TypedExpr>,
        ops: Vec<(BinOp, TypedExpr)>,
    },
    Cast {
        expr: Box<TypedExpr>,
        to: Ty,
    },
    IsType {
        expr: Box<TypedExpr>,
        target: Ty,
    },
    DatatypeCtor {
        datatype: DefId,
        ctor_idx: usize,
        type_args: Vec<Ty>,
        args: Vec<TypedExpr>,
    },
    DatatypeDiscriminator {
        receiver: Box<TypedExpr>,
        datatype: DefId,
        ctor_idx: usize,
    },
    DatatypeDestructor {
        receiver: Box<TypedExpr>,
        datatype: DefId,
        field_name: String,
    },
    DatatypeUpdate {
        receiver: Box<TypedExpr>,
        datatype: DefId,
        updates: Vec<(String, TypedExpr)>,
    },
    FunctionCall {
        /// The label of the previous state of a two-state function.
        at_label: Option<Box<str>>,
        func: DefId,
        /// Arguments of the type parameters of the type that declares `func`.
        owner_args: Vec<Ty>,
        type_args: Vec<Ty>,
        receiver: Option<Box<TypedExpr>>,
        prefix_k: Option<Box<TypedExpr>>,
        args: Vec<TypedExpr>,
    },
    PrefixEq {
        k: Box<TypedExpr>,
        left: Box<TypedExpr>,
        right: Box<TypedExpr>,
        is_neq: bool,
    },
    Apply {
        callee: Box<TypedExpr>,
        args: Vec<TypedExpr>,
    },
    ArrowRequires {
        callee: Box<TypedExpr>,
        args: Vec<TypedExpr>,
    },
    ArrowReads {
        callee: Box<TypedExpr>,
        args: Vec<TypedExpr>,
    },
    Index {
        receiver: Box<TypedExpr>,
        indices: Vec<TypedExpr>,
    },
    IndexUpdate {
        receiver: Box<TypedExpr>,
        index: Box<TypedExpr>,
        value: Box<TypedExpr>,
    },
    Slice {
        receiver: Box<TypedExpr>,
        start: Option<Box<TypedExpr>>,
        end: Option<Box<TypedExpr>>,
    },
    MapMember {
        receiver: Box<TypedExpr>,
        member: MapMemberKind,
    },
    RealFloor(Box<TypedExpr>),
    If {
        cond: Box<TypedExpr>,
        then_branch: Box<TypedExpr>,
        else_branch: Box<TypedExpr>,
    },
    Let {
        is_ghost: bool,
        vars: Vec<VarDeclHir>,
        is_such_that: bool,
        rhs: Vec<TypedExpr>,
        body: Box<TypedExpr>,
    },
    Match {
        scrutinee: Box<TypedExpr>,
        cases: Vec<TypedMatchCaseExpr>,
    },
    Quantifier {
        kind: QuantKind,
        binders: Vec<VarDeclHir>,
        range: Option<Box<TypedExpr>>,
        body: Box<TypedExpr>,
        triggers: Vec<Vec<TypedExpr>>,
        has_induction: bool,
        induction_disabled: bool,
        no_split: bool,
        allow_matching_loop: bool,
        no_matching_loop_rewrite: bool,
        /// `{:autotriggers false}`: the solver chooses the triggers.
        no_auto_triggers: bool,
    },
    Lambda {
        params: Vec<VarDeclHir>,
        requires: Vec<TypedExpr>,
        reads: Vec<TypedExpr>,
        reads_star: bool,
        body: Box<TypedExpr>,
    },
    Old {
        at_label: Option<String>,
        expr: Box<TypedExpr>,
    },
    Fresh {
        at_label: Option<String>,
        expr: Box<TypedExpr>,
    },
    Allocated(Box<TypedExpr>),
    /// `assigned(x)`. For a local, the operand is the local [`LocalId::tracker`]; for a member it
    /// is the member.
    Assigned(Box<TypedExpr>),
    StmtExpr {
        stmt: Box<TypedStmt>,
        expr: Box<TypedExpr>,
    },
    FieldRead {
        receiver: Box<TypedExpr>,
        owner: Option<DefId>,
        field: String,
    },
    MemLoc {
        receiver: Option<Box<TypedExpr>>,
        field: Option<String>,
        indices: Vec<TypedExpr>,
    },
    ArrayLength {
        receiver: Box<TypedExpr>,
        dim: usize,
    },
    NewObject {
        class_id: Option<DefId>,
        ctor_id: Option<DefId>,
        /// The arguments of the class, and then those of the constructor.
        type_args: Vec<Ty>,
        args: Vec<TypedExpr>,
    },
    NewArray {
        elem_ty: Ty,
        dims: Vec<TypedExpr>,
        init: Option<Box<TypedExpr>>,
    },
    Unchanged {
        at_label: Option<String>,
        exprs: Vec<TypedExpr>,
    },
    Unreachable,
    Error,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MapMemberKind {
    Keys,
    Values,
    Items,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypedMatchCaseExpr {
    pub pattern: TypedPattern,
    pub body: TypedExpr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypedPattern {
    Wildcard(Ty, Span),
    Var(VarDeclHir),
    Lit(TypedExpr),
    Ctor {
        datatype: DefId,
        ctor_idx: usize,
        type_args: Vec<Ty>,
        args: Vec<Self>,
        ty: Ty,
        span: Span,
    },
    Tuple {
        elems: Vec<Self>,
        ty: Ty,
        span: Span,
    },
    Or {
        left: Box<Self>,
        right: Box<Self>,
        ty: Ty,
        span: Span,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypedStmt {
    pub kind: TypedStmtKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypedAssignLhs {
    Local(LocalId, String, Ty, Span),
    Field {
        receiver: Box<TypedExpr>,
        owner: Option<DefId>,
        /// The const that `field` names, if it is an instance const and not a mutable field.
        const_id: Option<DefId>,
        field: String,
        ty: Ty,
        span: Span,
    },
    Index {
        receiver: Box<TypedExpr>,
        indices: Vec<TypedExpr>,
        ty: Ty,
        span: Span,
    },
}

impl TypedAssignLhs {
    #[must_use]
    pub const fn ty(&self) -> &Ty {
        match self {
            Self::Local(_, _, ty, _) | Self::Field { ty, .. } | Self::Index { ty, .. } => ty,
        }
    }

    #[must_use]
    pub const fn span(&self) -> Span {
        match self {
            Self::Local(_, _, _, span) | Self::Field { span, .. } | Self::Index { span, .. } => {
                *span
            }
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypedAssignRhs {
    Expr(TypedExpr),
    Havoc(Span),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypedCalcLine {
    pub expr: TypedExpr,
    /// The text of the line, with the parentheses around the expression.
    pub span: Span,
    pub op: Option<BinOp>,
    pub op_k: Option<TypedExpr>,
    pub hints: Vec<Vec<TypedStmt>>,
}

/// The label of an assertion whose proof is for the next statement: `x := e by { ... }`.
pub const NEXT_STMT_PROOF: &str = "$next";

/// The label of a `reveal` statement that is not in the source: the next statements are in a scope
/// of their own for `hide` and `reveal`, up to [`REVEAL_SCOPE_END`].
pub const REVEAL_SCOPE_START: &str = "$push";
pub const REVEAL_SCOPE_END: &str = "$pop";
/// The label of `reveal *`.
pub const REVEAL_ALL: &str = "$all";

/// Where an `assume` statement in HIR originated (for unsat-core warnings).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum AssumeOrigin {
    User,
    AssumedAssert,
    /// The overall relation of a calculation after checking its steps.
    CalcConclusion,
    /// The quantified result of the well-formedness and proof branch of a forall statement.
    ForallConclusion,
    Synthetic,
    /// A recursive lemma call. Lowering must restrict this quantifier to smaller calls.
    NamedInduction,
}

#[derive(Debug, Clone, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)]
pub enum TypedStmtKind {
    Block(Vec<TypedStmt>),
    VarDecl {
        vars: Vec<VarDeclHir>,
        init: Option<TypedVarInit>,
    },
    Assign {
        lhs: Vec<TypedAssignLhs>,
        rhs: Vec<TypedAssignRhs>,
    },
    AssignSuchThat {
        lhs: Vec<TypedAssignLhs>,
        predicate: TypedExpr,
    },
    MethodCall {
        /// The label of the previous state of a two-state lemma.
        at_label: Option<Box<str>>,
        method: DefId,
        /// Arguments of the type parameters of the type that declares `method`.
        owner_args: Vec<Ty>,
        type_args: Vec<Ty>,
        receiver: Option<TypedExpr>,
        prefix_k: Option<Box<TypedExpr>>,
        args: Vec<TypedExpr>,
        outs: Vec<TypedAssignLhs>,
        by_block: Option<Vec<TypedStmt>>,
    },
    ExprStmt(TypedExpr),
    If {
        cond: Option<TypedExpr>,
        then_branch: Vec<TypedStmt>,
        else_branch: Option<Box<TypedStmt>>,
    },
    IfCase {
        cases: Vec<(TypedExpr, Vec<TypedStmt>, Span)>,
    },
    /// `modify frames;`. With `is_block_start`, it is the head of `modify frames { .. }`: it is then
    /// the first statement of the block, and the frame is that of the rest of the block.
    Modify {
        frames: Vec<TypedExpr>,
        is_block_start: bool,
    },
    While {
        cond: Option<TypedExpr>,
        invariants: Vec<SpecClauseHir>,
        decreases: Vec<TypedDecreases>,
        modifies: Vec<TypedExpr>,
        body: Option<Vec<TypedStmt>>,
    },
    For {
        var: VarDeclHir,
        start: TypedExpr,
        dir: ForDir,
        end: Option<TypedExpr>,
        invariants: Vec<SpecClauseHir>,
        decreases: Vec<TypedDecreases>,
        modifies: Vec<TypedExpr>,
        body: Option<Vec<TypedStmt>>,
    },
    Match {
        scrutinee: TypedExpr,
        cases: Vec<TypedMatchCaseStmt>,
    },
    /// With the label [`NEXT_STMT_PROOF`], `by_block` proves the checks of the next statement.
    Assert {
        label: Option<String>,
        expr: TypedExpr,
        by_block: Option<Vec<TypedStmt>>,
        is_split_here: bool,
        is_focus: bool,
        /// A step of a `calc`. Dafny reports all its parts at the statement.
        is_calc_step: bool,
        /// `{:contradiction}`: suppresses vacuous-assertion warnings.
        is_contradiction: bool,
        /// The proof check emitted for an `assert ... by { ... }` statement.
        from_by_block: bool,
        error_message: Option<String>,
    },
    Assume {
        expr: TypedExpr,
        assume_wf: bool,
        origin: AssumeOrigin,
    },
    AssumeWf {
        expr: TypedExpr,
    },
    Expect {
        expr: TypedExpr,
        msg: Option<TypedExpr>,
    },
    Reveal {
        targets: Vec<DefId>,
        /// The `ConstRef` of each target that is a const; a const is revealed for one receiver.
        consts: Vec<TypedExpr>,
        labels: Vec<String>,
    },
    /// `new;` in the body of a constructor.
    ConstructorDivider,
    Calc {
        default_op: BinOp,
        default_op_k: Option<TypedExpr>,
        lines: Vec<TypedCalcLine>,
    },
    Forall {
        binders: Vec<VarDeclHir>,
        range: Option<TypedExpr>,
        ensures: Vec<TypedExpr>,
        body: Option<Vec<TypedStmt>>,
    },
    Return {
        values: Vec<TypedExpr>,
    },
    Break {
        label: Option<String>,
        count: usize,
    },
    Continue {
        label: Option<String>,
        count: usize,
    },
    Label {
        label: String,
        stmt: Box<TypedStmt>,
    },
    Print(Vec<TypedExpr>),
    Yield(Vec<TypedExpr>),
    Hide {
        targets: Vec<DefId>,
        hide_all: bool,
    },
    Opaque {
        modifies: Vec<TypedExpr>,
        ensures: Vec<SpecClauseHir>,
        body: Vec<TypedStmt>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypedVarInit {
    Assign(Vec<TypedAssignRhs>),
    SuchThat {
        predicate: TypedExpr,
        has_assume: bool,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypedMatchCaseStmt {
    pub pattern: TypedPattern,
    pub body: Vec<TypedStmt>,
    pub span: Span,
}

/// What an iteration of a loop without a body can change: the variables and the heap that its guard
/// and its specification read.
#[derive(Debug, Default, Clone)]
pub struct LoopFrame {
    pub locals: Vec<LocalId>,
    pub heap: bool,
}

/// The part of a member selected by an assertion with `{:only}`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AssertOnly {
    Single,
    Before,
    After,
}

#[derive(Debug, Default, Clone)]
pub struct ResolvedProgram {
    pub datatypes: Vec<DatatypeHir>,
    pub classes: Vec<ClassHir>,
    pub traits: Vec<TraitHir>,
    pub newtypes: Vec<NewtypeHir>,
    pub subsets: Vec<SubsetTypeHir>,
    pub opaques: Vec<OpaqueTypeHir>,
    pub consts: Vec<ConstHir>,
    pub functions: Vec<FunctionHir>,
    pub methods: Vec<MethodHir>,
    /// Predicates whose :| existence checks should report a failed trigger search.
    pub missing_choice_triggers: std::collections::HashSet<Span>,
    /// Overrides for lemma induction. An empty list means that the induction hypothesis
    /// must be emitted without patterns, even when normal quantifier rewriting could
    /// introduce new bound variables to obtain one.
    pub induction_triggers: std::collections::HashMap<DefId, Vec<Vec<TypedExpr>>>,
    /// Lemmas that request automatic selection with an empty or true induction attribute.
    pub requested_induction: std::collections::HashSet<DefId>,
    pub type_param_bounds: std::collections::HashMap<u32, Vec<Ty>>,
    pub type_param_variances: std::collections::HashMap<u32, bayleaf_syntax::TypeVariance>,
    /// The traits whose values are not all references. They are not subtypes of `object`.
    pub value_traits: std::collections::HashSet<DefId>,
    /// The type parameters that can be left of an arrow.
    pub lax_type_params: std::collections::HashSet<u32>,
    /// The names of the modules in the order in which Dafny resolves them.
    pub module_order: Vec<Span>,
    /// The whole text of each module declaration.
    pub module_spans: Vec<Span>,
    /// Explicit `{:z3ArithmeticSolver n}` settings by resolved module path.
    /// A nested module starts with its own default.
    pub module_arithmetic_solvers: std::collections::HashMap<Vec<String>, u32>,
    /// The names of the functions and methods with a parameter of a subset type.
    pub subset_inputs: std::collections::HashSet<Span>,
    /// The names of the functions and methods with a result of a subset type.
    pub subset_outputs: std::collections::HashSet<Span>,
    /// The name of the refining module that each copy of declarations is for. The copy 1 is the first.
    pub refining_modules: Vec<Span>,
    /// The path of the module of each copy.
    pub refining_module_paths: Vec<Vec<String>>,
    /// The declarations of each refining module after the merge with those of the refined module.
    pub refined_modules: std::collections::HashMap<Span, Vec<bayleaf_syntax::TopDecl>>,
    /// The modules that another module replaces.
    pub replaced_modules: std::collections::HashSet<Vec<String>>,
    /// The declaration that compiled code uses in place of one in a replaced module.
    pub replaced_defs: std::collections::HashMap<DefId, DefId>,
    /// The types that a replacement gives to the abstract types of a replaceable module.
    pub refined_opaque_tys: std::collections::HashMap<DefId, Ty>,
    pub synonym_tys: std::collections::HashMap<DefId, Ty>,
    /// The synonyms and subset types that declare a type characteristic. A module that sees such a
    /// type only by its name uses the characteristics.
    pub type_characteristics: std::collections::HashMap<DefId, TypeCharacteristics>,
    pub included_files: std::collections::HashSet<FileId>,
    /// Files containing at least one member (`method`, `function`, or `const`) with
    /// `@VerifyOnly` or `{:only}`.
    pub verify_only_files: std::collections::HashSet<FileId>,
    /// Members (`method`, `function`, or `const`) annotated with `@VerifyOnly` or `{:only}`.
    pub verify_only_defs: std::collections::HashSet<DefId>,
    /// Source assertions in lexical order, including the original span of an `assert … by`
    /// before its proof is rewritten into a separate branch.
    pub assert_only: std::collections::BTreeMap<(FileId, u32), (Span, AssertOnly)>,
    /// The ghost variables, also those that are ghost only because of the code around them.
    pub ghost_locals: std::collections::HashSet<LocalId>,
    /// The subset types and newtypes with `ghost witness`: compiled code has no default for them.
    pub ghost_witnesses: std::collections::HashSet<DefId>,
    /// Whether an expression has a type `~>`. A proof can then need that a function reads nothing.
    pub has_reading_functions: bool,
    /// Whether `--type-system-refresh` was enabled during resolution.
    pub type_system_refresh: bool,
    /// Integer expressions whose pre-type retained a transparent synonym of `nat`.
    pub nat_synonym_checks: std::collections::HashSet<Span>,
    /// Functions introduced by a rewriter with no source declaration of their own.
    pub generated_function_spans: std::collections::HashSet<Span>,
    /// From the declaration of a refining iterator to its inherited
    /// signature. Its generated Valid predicate belongs to the signature.
    pub refining_iterator_origins: std::collections::HashMap<Span, Span>,
    /// Opening brace of the then block. The typed body only retains its statements.
    pub then_blocks: std::collections::HashMap<Span, Span>,
    /// Domains reconstructed from printable pre-types of implicit binders.
    pub inferred_binder_types: std::collections::HashMap<LocalId, Ty>,
    /// Integer tokens that are part of a signed literal. In `-(1)`, the
    /// literal is instead the right operand of the subtraction `0 - 1`.
    pub signed_integers: std::collections::HashSet<Span>,
    /// A minus directly on a decimal is part of the floating-point literal.
    /// Parenthesized operands such as `-(1.0)` are ordinary negations.
    pub signed_decimals: std::collections::HashSet<Span>,
    /// The `modify` statements and loops in compiled methods that are ghost: they can change only
    /// ghost fields.
    pub ghost_frames: std::collections::HashSet<Span>,
    /// The positions of the patterns with a constructor. The fields that they read have the same
    /// position.
    pub ctor_patterns: std::collections::HashSet<Span>,
    /// The positions of the patterns with a literal or a const, for a value of a subset type or a
    /// newtype.
    pub constrained_literal_patterns: std::collections::HashSet<Span>,
    /// The loops without a body, by the position of the loop.
    pub bodyless_loops: std::collections::HashMap<Span, LoopFrame>,
    /// The calls in compiled code of functions with a `by method` body.
    pub by_method_calls: std::collections::HashSet<Span>,
    /// The token at which Dafny reports a call, for the span of each call statement and `new`.
    pub call_tokens: std::collections::HashMap<Span, Span>,
    /// The constructor identifier, without its qualifier or argument list.
    pub constructor_tokens: std::collections::HashMap<Span, Span>,
    /// The opening parenthesis of a grouped measure. The resolved inner
    /// expression keeps its own span for well-formedness checks.
    pub decreases_tokens: std::collections::HashMap<Span, Span>,
    /// The components with more than one node have the numbers below this one.
    pub mutual_scc_count: usize,
    /// The components with a node that is not a function. A call in them is not co-recursive.
    pub mixed_sccs: std::collections::HashSet<usize>,
    /// The components of the datatypes that are in a cycle.
    pub datatype_sccs: std::collections::HashMap<DefId, usize>,
    pub warnings: Vec<bayleaf_core::Diagnostic>,
    pub next_local_id: u32,
    pub next_def_id: u32,
    /// Lexical scopes carrying an explicit fuel setting, including local overrides.
    pub explicit_fuel_scopes: std::collections::HashSet<Span>,
}

impl ResolvedProgram {
    /// A declaration inherits fuel from its enclosing scope. A statement
    /// override also keeps its enclosing member on the ordinary fuel path.
    #[must_use]
    pub fn has_fuel_scope(&self, member: Span) -> bool {
        self.explicit_fuel_scopes.iter().any(|scope| {
            scope.file == member.file && scope.start.max(member.start) < scope.end.min(member.end)
        })
    }

    /// The `{:only}` statements of a member, in source order.
    pub fn assertion_selections(&self, member: Span) -> impl Iterator<Item = (Span, AssertOnly)> {
        self.assert_only
            .range((member.file, member.start)..(member.file, member.end))
            .map(|(_, &site)| site)
    }
}

/// The declaration with this ID. The program has most declarations in the order of their IDs.
macro_rules! find_declaration {
    ($($name:ident, $list:ident, $kind:ty;)*) => {
        impl ResolvedProgram {
            $(
                #[must_use]
                pub fn $name(&self, id: DefId) -> Option<&$kind> {
                    let items = &self.$list;
                    match items.binary_search_by_key(&id, |item| item.id) {
                        Ok(position) => items.get(position),
                        Err(_) => items.iter().find(|item| item.id == id),
                    }
                }
            )*
        }
    };
}

find_declaration! {
    find_class, classes, ClassHir;
    find_function, functions, FunctionHir;
    find_trait, traits, TraitHir;
    find_datatype, datatypes, DatatypeHir;
    find_newtype, newtypes, NewtypeHir;
    find_opaque, opaques, OpaqueTypeHir;
    find_const, consts, ConstHir;
}
