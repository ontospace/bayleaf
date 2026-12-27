use bayleaf_core::Span;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProofDepKind {
    ProofObligation {
        description: String,
        is_assert_stmt: bool,
        is_assert_false: bool,
        is_contradiction: bool,
        proved_outside_user_code: bool,
        is_definite_assignment: bool,
        has_by_block: bool,
    },
    AssumedProofObligation {
        description: String,
    },
    Requires,
    Ensures,
    CallRequires {
        call_span: Span,
        requires_span: Span,
        req_count: usize,
        has_by_block: bool,
    },
    CallEnsures {
        call_span: Span,
        ensures_span: Span,
    },
    Call {
        callee_name: String,
        req_count: usize,
    },
    Assumption {
        description: String,
        warn_when_unused: bool,
        is_assume_true: bool,
    },
    Invariant,
    Assignment,
    FunctionDefinition {
        name: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofDep {
    pub id: String,
    pub span: Span,
    pub kind: ProofDepKind,
}
