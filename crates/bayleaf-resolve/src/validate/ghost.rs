use std::collections::HashSet;
use std::slice::from_ref;

use bayleaf_core::{DafnyOptions, Span};
use bayleaf_syntax::{ArrowKind, BinOp, CompKind, FunctionKind, MethodKind, QuantKind};

use crate::model::hir::{
    MapMemberKind, TypedAssignLhs, TypedAssignRhs, TypedDecreases, TypedExpr, TypedExprKind,
    TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit, TypedWitness, VarDeclHir,
};
use crate::model::scope::ResolverCtx;
use crate::model::types::{DefId, LocalId, Ty};
use crate::passes::decl_resolve::PendingUnits;

use super::bounds::{not_enumerable_in_expr, not_enumerable_in_range};
use super::locality::heap_update_of_forall;
use super::meta::{ValidationMeta, has_attr, is_inc};
use super::types::{
    check_no_ordinal_args, check_no_ordinal_in_call, is_static_subset_of, ty_satisfies_trait,
};

/// What is ghost in the bodies of the program. The variables include each variable of a ghost
/// statement or method.
#[derive(Default)]
pub(super) struct GhostFacts {
    locals: HashSet<LocalId>,
    /// The statements in compiled code. The nodes do not move after the check.
    compiled_stmts: HashSet<*const TypedStmt>,
}

impl GhostFacts {
    pub(super) fn is_compiled_stmt(&self, stmt: &TypedStmt) -> bool {
        self.compiled_stmts.contains(&std::ptr::from_ref(stmt))
    }

    pub(super) fn into_locals(self) -> HashSet<LocalId> {
        self.locals
    }

    pub(super) fn is_ghost_local(&self, id: LocalId) -> bool {
        self.locals.contains(&id)
    }
}

impl std::ops::Deref for GhostFacts {
    type Target = HashSet<LocalId>;

    fn deref(&self) -> &Self::Target {
        &self.locals
    }
}

impl std::ops::DerefMut for GhostFacts {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.locals
    }
}

/// Whether Dafny finds this error of `validate_ghost_and_frames` while it resolves names and types,
/// which is before the ghost stage.
pub(super) fn is_resolution_error(message: &str) -> bool {
    [
        "'this' is not allowed in a 'static' context",
        "return statement is allowed only in method",
        "yield statement is allowed only in iterators",
        "fresh expressions are not allowed in this context",
        "old expressions are not allowed in this context",
        "unchanged expressions are not allowed in this context",
    ]
    .iter()
    .any(|start| message.starts_with(start))
}

/// Whether Dafny finds this error before it checks which fields and constants need a value. This
/// is so for all errors about ghost code, but not for the ones about print effects.
pub(super) fn precedes_initial_values(message: &str) -> bool {
    !message.starts_with("a function-by-method")
        && [
            "type parameter passed to",
            "argument type must support equality",
            "domain type must support equality",
            "in non-ghost contexts must be compilable",
            "allowed only in",
            "not allowed in",
            "is not allowed to",
            "only ghost methods can be called",
            "calls are allowed only to lemmas",
            "cannot assign to",
            "actual out-parameter",
            "new allocation not supported",
        ]
        .iter()
        .any(|part| message.contains(part))
}

/// Whether Dafny gives this error only for a module whose types and operators have no error.
pub(super) fn follows_type_args(message: &str) -> bool {
    message.starts_with("Cannot compute the set of")
}

/// Whether Dafny finds this error of `validate_ghost_and_frames` before it checks type arguments.
pub(super) fn precedes_type_args(message: &str) -> bool {
    !follows_type_args(message)
}

pub(super) fn validate_ghost_and_frames(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) -> GhostFacts {
    let mut facts = GhostFacts::default();
    check_bodies_semantic(ctx, pending, meta, &mut facts, diags);
    validate_print_effects(ctx, pending, opts, diags);
    facts
}

#[derive(Clone, Copy)]
#[allow(clippy::struct_excessive_bools)]
struct SemCtx {
    is_static: bool,
    in_ghost: bool,
    allow_old: bool,
    allow_fresh: bool,
    in_ghost_block: bool,
    in_non_ghost_method: bool,
    /// The method has `decreases *`.
    may_diverge: bool,
    owner: Owner,
}

struct ReturnMeta<'a> {
    ids: &'a HashSet<LocalId>,
    ghost_slots: &'a [bool],
}

/// In a proof, [`super::locality`] has a more exact message for the same call.
pub(super) const GHOST_CALL: &str = "only ghost methods can be called from this context";

/// What a statement is in.
#[derive(Clone, Copy)]
enum Owner {
    Iterator,
    Method(MethodKind),
    /// The statements of a constructor before `new;`, which give the fields their first values.
    Initialization,
    /// An expression that is not in a method, as in `const c := assert P; e`.
    Expr,
    /// The body of a ghost function, with Dafny's name for its kind.
    GhostFunction(&'static str),
}

const fn function_kind_name(kind: FunctionKind) -> &'static str {
    match kind {
        FunctionKind::Function | FunctionKind::FunctionMethod => "function",
        FunctionKind::Predicate | FunctionKind::PredicateMethod => "predicate",
        FunctionKind::LeastPredicate => "least predicate",
        FunctionKind::GreatestPredicate => "greatest predicate",
        FunctionKind::TwostateFunction => "twostate function",
        FunctionKind::TwostatePredicate => "twostate predicate",
    }
}

/// The error for a call of a ghost function in compiled code.
fn ghost_call(meta: &ValidationMeta, what: &str, is_prefix: bool) -> String {
    if is_prefix {
        return "a call to a prefix predicate is allowed only in specification contexts".to_owned();
    }
    if what.contains(' ') {
        return format!("a call to a {what} is allowed only in specification contexts");
    }
    let hint = match meta.function_syntax {
        bayleaf_core::FunctionSyntax::V4 => "without the 'ghost' keyword".to_owned(),
        _ => format!("with '{what} method'"),
    };
    format!(
        "a call to a ghost {what} is allowed only in specification contexts (consider declaring the {what} {hint})"
    )
}

/// The error for `x :| P` if `P` is ghost and `x` is not.
fn ghost_value(target: &str) -> String {
    format!("{target} cannot be assigned a value that depends on a ghost")
}

/// The error for a ghost field, or a field of ghost constructors only, in compiled code.
fn ghost_field(meta: &ValidationMeta, ty: &Ty, field: &str) -> String {
    if let Ty::Datatype { id, .. } = ty.unwrap_newtype_and_subset_base()
        && meta.ghost_ctor_fields.contains(&(*id, field.to_owned()))
    {
        return format!("field '{field}' can be used only in specification contexts");
    }
    "a ghost field is allowed only in specification contexts".to_owned()
}

/// The position of `name`, the last part of `expr`.
fn member_token(ctx: &ResolverCtx, expr: &TypedExpr, name: &str) -> Span {
    let token = ctx.member_tokens.get(&expr.span).copied();
    let length = u32::try_from(name.len()).unwrap_or_default();
    token.unwrap_or_else(|| Span {
        start: (expr.span.end.saturating_sub(length)).max(expr.span.start),
        ..expr.span
    })
}

/// Dafny's reason to reject the update of a target that is not ghost.
fn ghost_context_reason(sc: SemCtx) -> String {
    match sc.owner {
        Owner::Method(kind) if !sc.in_non_ghost_method => {
            let kind = match kind {
                MethodKind::Lemma => "lemma",
                MethodKind::LeastLemma => "least lemma",
                MethodKind::GreatestLemma => "greatest lemma",
                MethodKind::TwostateLemma => "twostate lemma",
                MethodKind::Constructor => "constructor",
                MethodKind::Method => "method",
            };
            format!("because this is a ghost {kind}")
        }
        Owner::GhostFunction(kind) => format!("because this is a ghost {kind}"),
        Owner::Initialization if !sc.in_non_ghost_method => {
            "because this is a ghost constructor".to_owned()
        }
        _ => "because the statement is in a ghost context; e.g., it may be guarded by a \
              specification-only expression"
            .to_owned(),
    }
}

pub use crate::passes::stmt_resolve::target_token;

/// Dafny's name for an assignment target that is not ghost.
const fn non_ghost_target(lhs: &TypedAssignLhs) -> &'static str {
    match lhs {
        TypedAssignLhs::Local(..) => "non-ghost variable",
        TypedAssignLhs::Field { .. } => "non-ghost field",
        TypedAssignLhs::Index { .. } => "array element",
    }
}

/// The errors for statements that have an effect when the program runs.
fn check_effect_stmt(sc: SemCtx, stmt: &TypedStmt, diags: &mut Vec<(Span, String)>) {
    let in_ghost = sc.in_ghost || sc.in_ghost_block;
    let message = match (&stmt.kind, sc.owner) {
        (TypedStmtKind::Print(_), _) if in_ghost => {
            "print statement is not allowed in this context (because this is a ghost method or \
             because the statement is guarded by a specification-only expression)"
        }
        (TypedStmtKind::Expect { .. }, _) if in_ghost => {
            "expect statement is not allowed in this context (because this is a ghost method or \
             because the statement is guarded by a specification-only expression)"
        }
        (TypedStmtKind::Return { .. }, Owner::Iterator | Owner::Expr | Owner::GhostFunction(_)) => {
            "return statement is allowed only in method"
        }
        (TypedStmtKind::Return { .. }, _) if in_ghost && sc.in_non_ghost_method => {
            "return statement is not allowed in this context (because it is guarded by a \
             specification-only expression)"
        }
        (TypedStmtKind::Yield(_), owner) if !matches!(owner, Owner::Iterator) => {
            "yield statement is allowed only in iterators"
        }
        (TypedStmtKind::Yield(_), _) if in_ghost => {
            "yield statement is not allowed in this context (because it is guarded by a \
             specification-only expression)"
        }
        _ => return,
    };
    let mut span = stmt.span;
    if matches!(stmt.kind, TypedStmtKind::Expect { .. }) {
        // Dafny underlines only the keyword.
        span.end = span.start + 6;
    }
    diags.push((span, message.to_owned()));
}

#[allow(clippy::too_many_lines)]
fn check_bodies_semantic(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
    ghosts: &mut GhostFacts,
    diags: &mut Vec<(Span, String)>,
) {
    for st in &ctx.program.subsets {
        if is_inc(pending, st.span) {
            continue;
        }
        let sc = SemCtx {
            is_static: true,
            in_ghost: true,
            allow_old: false,
            allow_fresh: false,
            in_ghost_block: false,
            in_non_ghost_method: false,
            may_diverge: false,
            owner: Owner::Expr,
        };
        check_expr_sem(ctx, meta, sc, ghosts, &st.constraint, diags);
    }
    for nt in &ctx.program.newtypes {
        if is_inc(pending, nt.span) {
            continue;
        }
        if let Some(c) = &nt.constraint {
            let sc = SemCtx {
                is_static: true,
                in_ghost: true,
                allow_old: false,
                allow_fresh: false,
                in_ghost_block: false,
                in_non_ghost_method: false,
                may_diverge: false,
                owner: Owner::Expr,
            };
            check_expr_sem(ctx, meta, sc, ghosts, c, diags);
        }
    }
    for c in &ctx.program.consts {
        if c.is_included || is_inc(pending, c.span) {
            continue;
        }
        let is_ghost = meta.ghost_consts.contains(&c.id);
        if let Some(init) = &c.init {
            let sc = SemCtx {
                is_static: c.is_static,
                in_ghost: is_ghost,
                allow_old: false,
                allow_fresh: false,
                in_ghost_block: false,
                in_non_ghost_method: false,
                may_diverge: false,
                owner: Owner::Expr,
            };
            check_expr_sem(ctx, meta, sc, ghosts, init, diags);
        }
    }
    // Dafny looks for cycles before it chooses the compiled bodies of the functions in a witness.
    let by_method_calls = meta.by_method_calls.borrow().clone();
    let subsets = (ctx.program.subsets.iter()).map(|s| (s.span, &s.witness));
    let newtypes = (ctx.program.newtypes.iter()).map(|n| (n.span, &n.witness));
    for (span, witness) in subsets.chain(newtypes) {
        let (witness, is_ghost) = match witness {
            TypedWitness::Expr(w) => (w, false),
            TypedWitness::Ghost(w) => (w, true),
            TypedWitness::Default | TypedWitness::Star => continue,
        };
        if !is_inc(pending, span) {
            let sc = SemCtx {
                is_static: true,
                in_ghost: is_ghost,
                allow_old: false,
                allow_fresh: false,
                in_ghost_block: false,
                in_non_ghost_method: false,
                may_diverge: false,
                owner: Owner::Expr,
            };
            check_expr_sem(ctx, meta, sc, ghosts, witness, diags);
        }
    }
    for dt in &ctx.program.datatypes {
        if is_inc(pending, dt.span) {
            continue;
        }
        for ctor in &dt.ctors {
            for p in &ctor.params {
                if let Some(default) = &p.default {
                    let sc = SemCtx {
                        is_static: true,
                        in_ghost: p.is_ghost || ctor.is_ghost,
                        allow_old: false,
                        allow_fresh: false,
                        in_ghost_block: false,
                        in_non_ghost_method: false,
                        may_diverge: false,
                        owner: Owner::Expr,
                    };
                    check_expr_sem(ctx, meta, sc, ghosts, default, diags);
                }
            }
        }
    }
    meta.by_method_calls.replace(by_method_calls);
    for it in &pending.iterators {
        if is_inc(pending, it.decl.span) {
            continue;
        }
        let Some(cls) = ctx.class_decl(it.class_id) else {
            continue;
        };
        let body_sc = SemCtx {
            is_static: false,
            in_ghost: false,
            allow_old: true,
            allow_fresh: true,
            in_ghost_block: false,
            in_non_ghost_method: true,
            may_diverge: it.decl.specs.iter().any(|spec| matches!(spec, bayleaf_syntax::SpecClause::Decreases { items, .. } if items.iter().any(|item| matches!(item, bayleaf_syntax::DecreasesItem::Star(_))))),
            owner: Owner::Iterator,
        };
        let yield_ghost_slots: Vec<bool> = it.decl.yields.iter().map(|p| p.is_ghost).collect();
        let ret_meta = ReturnMeta {
            ids: &HashSet::new(),
            ghost_slots: &yield_ghost_slots,
        };
        for s in cls.iterator_body.iter().flatten() {
            check_stmt_sem(ctx, meta, body_sc, &ret_meta, ghosts, s, diags);
        }
    }
    // The call graph needs the compiled calls of `by method` bodies in included files too.
    let has_by_method = (ctx.program.functions.iter()).any(|f| f.by_method.is_some());
    let mut included_diags = Vec::new();
    for f in &ctx.program.functions {
        let is_included = f.is_included || is_inc(pending, f.span);
        if is_included && !has_by_method {
            continue;
        }
        let diags = if is_included {
            &mut included_diags
        } else {
            &mut *diags
        };
        let f_ghost = meta.is_fn_ghost(f.id);
        let is_twostate = matches!(
            f.kind,
            FunctionKind::TwostateFunction | FunctionKind::TwostatePredicate
        );
        ghosts.extend(f.params.iter().filter(|p| p.is_ghost).map(|p| p.id));

        let req_sc = SemCtx {
            is_static: f.is_static,
            in_ghost: true,
            allow_old: is_twostate,
            allow_fresh: false,
            in_ghost_block: false,
            in_non_ghost_method: false,
            may_diverge: false,
            owner: Owner::Expr,
        };
        for p in &f.params {
            if let Some(default) = &p.default {
                let def_sc = SemCtx {
                    is_static: f.is_static,
                    in_ghost: f_ghost || p.is_ghost,
                    allow_old: false,
                    allow_fresh: false,
                    in_ghost_block: false,
                    in_non_ghost_method: false,
                    may_diverge: false,
                    owner: Owner::Expr,
                };
                check_expr_sem(ctx, meta, def_sc, ghosts, default, diags);
            }
        }
        for r in &f.requires {
            check_expr_sem(ctx, meta, req_sc, ghosts, &r.expr, diags);
        }
        let ens_sc = SemCtx {
            is_static: f.is_static,
            in_ghost: true,
            allow_old: is_twostate,
            allow_fresh: is_twostate,
            in_ghost_block: false,
            in_non_ghost_method: false,
            may_diverge: false,
            owner: Owner::Expr,
        };
        for e in &f.ensures {
            check_expr_sem(ctx, meta, ens_sc, ghosts, &e.expr, diags);
        }
        for d in &f.decreases {
            if let TypedDecreases::Expr(e) = d {
                check_expr_sem(ctx, meta, req_sc, ghosts, e, diags);
            }
        }
        if let Some(body) = &f.body {
            let body_sc = SemCtx {
                is_static: f.is_static,
                in_ghost: f_ghost || f.by_method.is_some(),
                allow_old: is_twostate,
                allow_fresh: is_twostate,
                in_ghost_block: false,
                in_non_ghost_method: false,
                may_diverge: false,
                owner: if f_ghost {
                    Owner::GhostFunction(function_kind_name(f.kind))
                } else {
                    Owner::Expr
                },
            };
            check_expr_sem(ctx, meta, body_sc, ghosts, body, diags);
        }
        if let Some(stmts) = &f.by_method {
            let mut bm_returns: HashSet<LocalId> = HashSet::new();
            let mut bm_ghost_slots = Vec::new();
            if let Some(rv) = &f.return_var {
                bm_returns.insert(rv.id);
                bm_ghost_slots.push(rv.is_ghost);
            }
            let ret_meta = ReturnMeta {
                ids: &bm_returns,
                ghost_slots: &bm_ghost_slots,
            };
            let bm_sc = SemCtx {
                is_static: f.is_static,
                in_ghost: false,
                allow_old: true,
                allow_fresh: true,
                in_ghost_block: false,
                in_non_ghost_method: true,
                may_diverge: false,
                owner: Owner::Method(MethodKind::Method),
            };
            for s in stmts {
                check_stmt_sem(ctx, meta, bm_sc, &ret_meta, ghosts, s, diags);
            }
        }
    }
    for m in &ctx.program.methods {
        let is_included = m.is_included || is_inc(pending, m.span);
        if is_included && !has_by_method {
            continue;
        }
        let diags = if is_included {
            &mut included_diags
        } else {
            &mut *diags
        };
        let m_ghost = meta.is_method_ghost(m);
        let is_twostate = m.kind == MethodKind::TwostateLemma;
        let return_ids: HashSet<LocalId> = m.returns.iter().map(|r| r.id).collect();
        let return_ghost_slots: Vec<bool> =
            m.returns.iter().map(|r| m_ghost || r.is_ghost).collect();
        let ret_meta = ReturnMeta {
            ids: &return_ids,
            ghost_slots: &return_ghost_slots,
        };
        let vars = m.params.iter().chain(&m.returns);
        ghosts.extend(vars.filter(|v| m_ghost || v.is_ghost).map(|v| v.id));
        let req_sc = SemCtx {
            is_static: m.is_static,
            in_ghost: true,
            allow_old: is_twostate,
            allow_fresh: false,
            in_ghost_block: false,
            in_non_ghost_method: false,
            may_diverge: false,
            owner: Owner::Expr,
        };
        for r in &m.requires {
            check_expr_sem(ctx, meta, req_sc, ghosts, &r.expr, diags);
        }
        let ens_sc = SemCtx {
            is_static: m.is_static,
            in_ghost: true,
            allow_old: true,
            allow_fresh: true,
            in_ghost_block: false,
            in_non_ghost_method: false,
            may_diverge: false,
            owner: Owner::Expr,
        };
        for e in &m.ensures {
            check_expr_sem(ctx, meta, ens_sc, ghosts, &e.expr, diags);
        }
        for d in &m.decreases {
            if let TypedDecreases::Expr(e) = d {
                check_expr_sem(ctx, meta, req_sc, ghosts, e, diags);
            }
        }
        if let Some(stmts) = &m.body {
            let body_sc = SemCtx {
                is_static: m.is_static,
                in_ghost: m_ghost,
                allow_old: true,
                allow_fresh: true,
                in_ghost_block: false,
                in_non_ghost_method: !m_ghost,
                may_diverge: m
                    .decreases
                    .iter()
                    .any(|d| matches!(d, TypedDecreases::Star(_))),
                owner: Owner::Method(m.kind),
            };
            let first_phase = (stmts.iter())
                .position(|s| ctx.new_phase_spans.contains(&s.span))
                .unwrap_or(stmts.len());
            for (idx, s) in stmts.iter().enumerate() {
                let is_first = m.kind == MethodKind::Constructor && idx < first_phase;
                let stmt_sc = SemCtx {
                    owner: if is_first {
                        Owner::Initialization
                    } else {
                        Owner::Method(m.kind)
                    },
                    ..body_sc
                };
                check_stmt_sem(ctx, meta, stmt_sc, &ret_meta, ghosts, s, diags);
            }
        }
    }
}

/// Dafny reports a ghost loop with `decreases *` only in a method that can have such a loop.
fn check_ghost_loop_ends(
    sc: SemCtx,
    decreases: &[TypedDecreases],
    span: Span,
    diags: &mut Vec<(Span, String)>,
) {
    let has_star = decreases
        .iter()
        .any(|d| matches!(d, TypedDecreases::Star(_)));
    if has_star && sc.in_ghost && sc.may_diverge {
        diags.push((
            span,
            "'decreases *' is not allowed on ghost loops".to_owned(),
        ));
    }
}

#[allow(clippy::too_many_lines)]
fn check_expr_sem(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    sc: SemCtx,
    ghosts: &mut GhostFacts,
    expr: &TypedExpr,
    diags: &mut Vec<(Span, String)>,
) {
    match &expr.kind {
        TypedExprKind::This => {
            if sc.is_static {
                diags.push((
                    expr.span,
                    "'this' is not allowed in a 'static' context".to_owned(),
                ));
            }
        }
        TypedExprKind::Old { expr: inner, .. } => {
            if !sc.allow_old {
                diags.push((
                    expr.span,
                    "old expressions are not allowed in this context".to_owned(),
                ));
            }
            let inner_sc = SemCtx {
                in_ghost: true,
                ..sc
            };
            check_expr_sem(ctx, meta, inner_sc, ghosts, inner, diags);
        }
        TypedExprKind::Fresh { expr: inner, .. } => {
            if !sc.allow_fresh {
                diags.push((
                    expr.span,
                    "fresh expressions are not allowed in this context".to_owned(),
                ));
            }
            let inner_sc = SemCtx {
                in_ghost: true,
                ..sc
            };
            check_expr_sem(ctx, meta, inner_sc, ghosts, inner, diags);
        }
        TypedExprKind::Allocated(inner) | TypedExprKind::Assigned(inner) => {
            let inner_sc = SemCtx {
                in_ghost: true,
                ..sc
            };
            check_expr_sem(ctx, meta, inner_sc, ghosts, inner, diags);
        }
        TypedExprKind::Local(id, name) => {
            if !sc.in_ghost && ghosts.contains(id) {
                diags.push((
                    expr.span,
                    format!(
                        "ghost variables such as {name} are allowed only in specification contexts. {name} was inferred to be ghost based on its declaration or initialization."
                    ),
                ));
            }
        }
        TypedExprKind::ConstRef(cid, name, r, _) => {
            if let Some(rec) = r {
                check_expr_sem(ctx, meta, sc, ghosts, rec, diags);
            }
            if !sc.in_ghost && meta.ghost_consts.contains(cid) {
                let message = "a ghost const field is allowed only in specification contexts";
                diags.push((member_token(ctx, expr, name), message.to_owned()));
            }
        }
        TypedExprKind::FunctionCall {
            at_label: _,
            func,
            type_args,
            receiver,
            prefix_k,
            args,
            ..
        } => {
            if let Some(f) = ctx.function(*func) {
                let callee = format!("function call '{}'", f.name);
                check_no_ordinal_in_call(&f.type_params, type_args, &callee, expr.span, diags);
                let f_is_ghost = meta.is_fn_ghost(*func);
                if !sc.in_ghost {
                    if f.by_method.is_some() {
                        meta.by_method_calls.borrow_mut().insert(expr.span);
                    }
                    let token = ctx.call_tokens.get(&expr.span).copied();
                    let what = function_kind_name(f.kind);
                    if f_is_ghost {
                        diags.push(token.map_or_else(
                            || {
                                let ghost = if what.contains(' ') { "" } else { "ghost " };
                                let message = format!(
                                    "a {ghost}{what} is allowed only in specification contexts"
                                );
                                (member_token(ctx, expr, &f.name), message)
                            },
                            |open| (open, ghost_call(meta, what, prefix_k.is_some())),
                        ));
                    } else if token.is_none() && meta.fn_has_ghost_param.contains(func) {
                        diags.push((
                            member_token(ctx, expr, &f.name),
                            format!(
                                "a {what} with ghost parameters can be used as a value only in specification contexts"
                            ),
                        ));
                    }
                }
                if let Some(k) = prefix_k {
                    let k_sc = SemCtx {
                        in_ghost: true,
                        ..sc
                    };
                    check_expr_sem(ctx, meta, k_sc, ghosts, k, diags);
                }
                if let Some(rec) = receiver {
                    let rec_sc = if f_is_ghost {
                        SemCtx {
                            in_ghost: true,
                            ..sc
                        }
                    } else {
                        sc
                    };
                    check_expr_sem(ctx, meta, rec_sc, ghosts, rec, diags);
                }
                for (idx, a) in args.iter().enumerate() {
                    let param_ghost = f.params.get(idx).is_some_and(|p| p.is_ghost);
                    let arg_sc = if param_ghost {
                        SemCtx {
                            in_ghost: true,
                            ..sc
                        }
                    } else {
                        sc
                    };
                    check_expr_sem(ctx, meta, arg_sc, ghosts, a, diags);
                }
            }
        }
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let ctor_is_ghost = meta.ghost_ctors.contains(&(*datatype, *ctor_idx));
            if !sc.in_ghost && ctor_is_ghost {
                let name = ctx
                    .datatype(*datatype)
                    .and_then(|dt| dt.ctors.get(*ctor_idx));
                let name = name.map_or("", |ctor| &ctor.name);
                let message = "ghost constructor is allowed only in specification contexts";
                diags.push((member_token(ctx, expr, name), message.to_owned()));
            }
            let p_ghosts = meta.ghost_ctor_params.get(&(*datatype, *ctor_idx));
            for (idx, a) in args.iter().enumerate() {
                let param_ghost = ctor_is_ghost
                    || p_ghosts.is_some_and(|pg| pg.get(idx).copied().unwrap_or(false));
                let arg_sc = if param_ghost {
                    SemCtx {
                        in_ghost: true,
                        ..sc
                    }
                } else {
                    sc
                };
                check_expr_sem(ctx, meta, arg_sc, ghosts, a, diags);
            }
        }
        TypedExprKind::DatatypeDiscriminator {
            receiver,
            datatype,
            ctor_idx,
        } => {
            if !sc.in_ghost && meta.ghost_ctors.contains(&(*datatype, *ctor_idx)) {
                let name = ctx
                    .datatype(*datatype)
                    .and_then(|dt| dt.ctors.get(*ctor_idx));
                let name = format!("{}?", name.map_or("", |ctor| &ctor.name));
                let message = "a ghost discriminator is allowed only in specification contexts";
                diags.push((member_token(ctx, expr, &name), message.to_owned()));
            }
            check_expr_sem(ctx, meta, sc, ghosts, receiver, diags);
        }
        TypedExprKind::Binary { op, left, right } => {
            if matches!(op, BinOp::DecreasesTo | BinOp::NonincreasesTo) && !sc.in_ghost {
                diags.push((
                    expr.span,
                    "a `decreases to` expression is allowed only in specification and ghost contexts"
                        .to_owned(),
                ));
            }
            check_expr_sem(ctx, meta, sc, ghosts, left, diags);
            check_expr_sem(ctx, meta, sc, ghosts, right, diags);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            let g_sc = SemCtx {
                in_ghost: true,
                ..sc
            };
            check_expr_sem(ctx, meta, g_sc, ghosts, k, diags);
            check_expr_sem(ctx, meta, sc, ghosts, left, diags);
            check_expr_sem(ctx, meta, sc, ghosts, right, diags);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            check_expr_sem(ctx, meta, sc, ghosts, first, diags);
            for (_, rhs) in ops {
                check_expr_sem(ctx, meta, sc, ghosts, rhs, diags);
            }
        }
        TypedExprKind::SetDisplay { elems, .. } => {
            for e in elems {
                check_expr_sem(ctx, meta, sc, ghosts, e, diags);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                check_expr_sem(ctx, meta, sc, ghosts, k, diags);
                check_expr_sem(ctx, meta, sc, ghosts, v, diags);
            }
        }
        TypedExprKind::MapMember { receiver, member } => {
            if !sc.in_ghost
                && matches!(member, MapMemberKind::Values | MapMemberKind::Items)
                && let Ty::Map(_, val_ty) = receiver.ty.unwrap_subset_base()
                && !super::types::supports_equality(meta, val_ty)
            {
                diags.push((
                    expr.span,
                    format!(
                        "Cannot compute the set of Values because the type of the range of the map ({val_ty}) does not support equality"
                    ),
                ));
            }
            check_expr_sem(ctx, meta, sc, ghosts, receiver, diags);
        }
        TypedExprKind::SetComprehension {
            kind,
            binders,
            range,
            term,
            map_val,
            triggers,
        } => {
            if !sc.in_ghost {
                let what = match kind {
                    CompKind::Set => "set comprehensions",
                    CompKind::Iset => "iset comprehensions",
                    CompKind::Map => "map comprehensions",
                    CompKind::Imap => "imap comprehensions",
                };
                for b in uncompilable_vars(ctx, meta, expr) {
                    report_uncompilable(diags, expr.span, what, &b.name);
                }
            }
            for b in binders {
                if sc.in_ghost && b.is_ghost {
                    ghosts.insert(b.id);
                }
            }
            if let Some(r) = range {
                check_expr_sem(ctx, meta, sc, ghosts, r, diags);
            }
            if let Some(t) = term {
                check_expr_sem(ctx, meta, sc, ghosts, t, diags);
            }
            if let Some(mv) = map_val {
                check_expr_sem(ctx, meta, sc, ghosts, mv, diags);
            }
            for tr in triggers {
                for e in tr {
                    check_expr_sem(ctx, meta, sc, ghosts, e, diags);
                }
            }
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            triggers,
            ..
        } => {
            if !sc.in_ghost {
                for b in uncompilable_vars(ctx, meta, expr) {
                    report_uncompilable(diags, expr.span, "quantifiers", &b.name);
                }
            }
            for b in binders {
                if sc.in_ghost && b.is_ghost {
                    ghosts.insert(b.id);
                }
            }
            if let Some(r) = range {
                check_expr_sem(ctx, meta, sc, ghosts, r, diags);
            }
            check_expr_sem(ctx, meta, sc, ghosts, body, diags);
            for tr in triggers {
                for e in tr {
                    check_expr_sem(ctx, meta, sc, ghosts, e, diags);
                }
            }
        }
        TypedExprKind::Let {
            is_ghost,
            vars,
            is_such_that,
            rhs,
            body,
        } => {
            for (idx, r) in rhs.iter().enumerate() {
                let var_ghost = if *is_such_that || (rhs.len() == 1 && vars.len() > 1) {
                    !vars.is_empty() && vars.iter().all(|v| v.is_ghost)
                } else {
                    vars.get(idx).is_some_and(|v| v.is_ghost)
                };
                // A variable with a ghost value is ghost.
                let var_ghost = var_ghost
                    || (*is_such_that && meta.spec_lets.borrow().contains(&expr.span))
                    || (!*is_such_that && expr_references_ghost(ctx, meta, ghosts, r));
                let rhs_sc = if *is_ghost || var_ghost {
                    SemCtx {
                        in_ghost: true,
                        ..sc
                    }
                } else {
                    sc
                };
                check_expr_sem(ctx, meta, rhs_sc, ghosts, r, diags);
            }
            for (idx, v) in vars.iter().enumerate() {
                check_no_ordinal_args(&v.ty, v.span, diags);
                let inferred = *is_ghost
                    || v.is_ghost
                    || (*is_such_that
                        && rhs
                            .first()
                            .is_some_and(|p| expr_references_ghost(ctx, meta, ghosts, p)))
                    || rhs
                        .get(idx)
                        .is_some_and(|r| expr_references_ghost(ctx, meta, ghosts, r));
                if inferred {
                    ghosts.insert(v.id);
                }
            }
            check_expr_sem(ctx, meta, sc, ghosts, body, diags);
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            datatype,
            field_name,
        } => {
            let is_ghost = meta
                .ghost_dt_fields
                .get(&(*datatype, field_name.clone()))
                .copied()
                .unwrap_or(false)
                || is_field_ghost_on_ty(ctx, meta, &receiver.ty, field_name);
            if !sc.in_ghost && is_ghost {
                diags.push((
                    member_token(ctx, expr, field_name),
                    ghost_field(meta, &receiver.ty, field_name),
                ));
            }
            check_expr_sem(ctx, meta, sc, ghosts, receiver, diags);
        }
        TypedExprKind::FieldRead {
            receiver,
            owner,
            field,
        } => {
            let is_ghost = is_field_ghost_on_ty(ctx, meta, &receiver.ty, field)
                || owner.is_some_and(|oid| is_field_ghost_on_owner(ctx, meta, oid, field));
            if !sc.in_ghost && is_ghost {
                diags.push((
                    member_token(ctx, expr, field),
                    ghost_field(meta, &receiver.ty, field),
                ));
            }
            check_expr_sem(ctx, meta, sc, ghosts, receiver, diags);
        }
        TypedExprKind::Tuple(es) => {
            for (index, e) in es.iter().enumerate() {
                let in_ghost = sc.in_ghost || is_ghost_component(&expr.ty, index);
                check_expr_sem(ctx, meta, SemCtx { in_ghost, ..sc }, ghosts, e, diags);
            }
        }
        TypedExprKind::SeqDisplay(es) | TypedExprKind::MultiSetDisplay(es) => {
            for e in es {
                check_expr_sem(ctx, meta, sc, ghosts, e, diags);
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            check_expr_sem(ctx, meta, sc, ghosts, len, diags);
            check_expr_sem(ctx, meta, sc, ghosts, init, diags);
        }
        TypedExprKind::TupleIndex { receiver, index } => {
            if !sc.in_ghost && is_ghost_component(&receiver.ty, *index) {
                let message = "a ghost field is allowed only in specification contexts";
                let name = member_token(ctx, expr, &index.to_string());
                diags.push((name, message.to_owned()));
            }
            check_expr_sem(ctx, meta, sc, ghosts, receiver, diags);
        }
        TypedExprKind::Cardinality(e)
        | TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::ArrayLength { receiver: e, .. } => {
            check_expr_sem(ctx, meta, sc, ghosts, e, diags);
        }
        TypedExprKind::IsType { expr: e, target } => {
            if !sc.in_ghost && !type_test_is_compilable(ctx, meta, &e.ty, target) {
                diags.push((
                    expr.span,
                    format!(
                        "an expression of type '{}' is not run-time checkable to be a '{target}'",
                        e.ty
                    ),
                ));
            }
            check_expr_sem(ctx, meta, sc, ghosts, e, diags);
        }
        TypedExprKind::DatatypeUpdate {
            receiver,
            datatype,
            updates,
        } => {
            check_expr_sem(ctx, meta, sc, ghosts, receiver, diags);
            for (fname, v) in updates {
                let f_ghost = meta
                    .ghost_dt_fields
                    .get(&(*datatype, fname.clone()))
                    .copied()
                    .unwrap_or(false);
                let v_sc = if f_ghost {
                    SemCtx {
                        in_ghost: true,
                        ..sc
                    }
                } else {
                    sc
                };
                check_expr_sem(ctx, meta, v_sc, ghosts, v, diags);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            // `requires` and `reads` of a function value are ghost functions.
            if !sc.in_ghost && !matches!(expr.kind, TypedExprKind::Apply { .. }) {
                diags.push((
                    expr.span,
                    "a call to a ghost function is allowed only in specification contexts (consider declaring the function without the 'ghost' keyword)".to_owned(),
                ));
            }
            check_expr_sem(ctx, meta, sc, ghosts, callee, diags);
            for a in args {
                check_expr_sem(ctx, meta, sc, ghosts, a, diags);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            check_expr_sem(ctx, meta, sc, ghosts, receiver, diags);
            for i in indices {
                check_expr_sem(ctx, meta, sc, ghosts, i, diags);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            check_expr_sem(ctx, meta, sc, ghosts, receiver, diags);
            check_expr_sem(ctx, meta, sc, ghosts, index, diags);
            check_expr_sem(ctx, meta, sc, ghosts, value, diags);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            check_expr_sem(ctx, meta, sc, ghosts, receiver, diags);
            if let Some(s) = start {
                check_expr_sem(ctx, meta, sc, ghosts, s, diags);
            }
            if let Some(e) = end {
                check_expr_sem(ctx, meta, sc, ghosts, e, diags);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(&(erase_then, erase_else)) = meta.ghost_ite_ifs.get(&expr.span) {
                let g_sc = SemCtx {
                    in_ghost: true,
                    ..sc
                };
                check_expr_sem(ctx, meta, g_sc, ghosts, cond, diags);
                let then_sc = if erase_then { g_sc } else { sc };
                let else_sc = if erase_else { g_sc } else { sc };
                check_expr_sem(ctx, meta, then_sc, ghosts, then_branch, diags);
                check_expr_sem(ctx, meta, else_sc, ghosts, else_branch, diags);
            } else {
                check_expr_sem(ctx, meta, sc, ghosts, cond, diags);
                check_expr_sem(ctx, meta, sc, ghosts, then_branch, diags);
                check_expr_sem(ctx, meta, sc, ghosts, else_branch, diags);
            }
        }
        TypedExprKind::Match { scrutinee, cases } => {
            check_expr_sem(ctx, meta, sc, ghosts, scrutinee, diags);
            for c in cases {
                check_pattern_sem(&c.pattern, ghosts);
                check_expr_sem(ctx, meta, sc, ghosts, &c.body, diags);
            }
        }
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            body,
            ..
        } => {
            let l_sc = SemCtx {
                allow_fresh: false,
                ..sc
            };
            for p in params {
                if p.is_ghost {
                    ghosts.insert(p.id);
                }
            }
            let r_sc = SemCtx {
                in_ghost: true,
                ..l_sc
            };
            for r in reads {
                check_expr_sem(ctx, meta, r_sc, ghosts, r, diags);
            }
            for r in requires {
                check_expr_sem(ctx, meta, r_sc, ghosts, r, diags);
            }
            check_expr_sem(ctx, meta, l_sc, ghosts, body, diags);
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            let empty_ids = HashSet::new();
            let empty = ReturnMeta {
                ids: &empty_ids,
                ghost_slots: &[],
            };
            let stmt_sc = SemCtx {
                in_ghost: true,
                in_ghost_block: true,
                ..sc
            };
            if ctx.let_or_fail_spans.contains(&stmt.span) {
                // The value of a failure is the value of the expression, so nothing is updated.
                if let TypedStmtKind::Block(stmts) = &stmt.kind {
                    for s in
                        (stmts.iter()).filter(|s| matches!(s.kind, TypedStmtKind::VarDecl { .. }))
                    {
                        check_stmt_sem(ctx, meta, sc, &empty, ghosts, s, diags);
                    }
                }
            } else {
                check_stmt_sem(ctx, meta, stmt_sc, &empty, ghosts, stmt, diags);
            }
            check_expr_sem(ctx, meta, sc, ghosts, inner, diags);
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            if let Some(r) = receiver {
                check_expr_sem(ctx, meta, sc, ghosts, r, diags);
            }
            for i in indices {
                check_expr_sem(ctx, meta, sc, ghosts, i, diags);
            }
        }
        TypedExprKind::NewObject { ctor_id, args, .. } => {
            let ctor_opt = ctor_id.and_then(|cid| ctx.method(cid));
            let m_ghost = ctor_opt.is_some_and(|m| meta.is_method_ghost(m));
            if sc.in_ghost && ctor_opt.is_some() && !m_ghost {
                let token = ctx.call_tokens.get(&expr.span);
                diags.push((token.copied().unwrap_or(expr.span), GHOST_CALL.to_owned()));
            }
            for (idx, a) in args.iter().enumerate() {
                let p_ghost = m_ghost
                    || ctor_opt.is_some_and(|m| m.params.get(idx).is_some_and(|p| p.is_ghost));
                let a_sc = if p_ghost {
                    SemCtx {
                        in_ghost: true,
                        ..sc
                    }
                } else {
                    sc
                };
                check_expr_sem(ctx, meta, a_sc, ghosts, a, diags);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                check_expr_sem(ctx, meta, sc, ghosts, d, diags);
            }
            if let Some(i) = init {
                check_expr_sem(ctx, meta, sc, ghosts, i, diags);
            }
        }
        TypedExprKind::Unchanged { exprs, .. } => {
            if !sc.allow_old {
                diags.push((
                    expr.span,
                    "unchanged expressions are not allowed in this context".to_owned(),
                ));
            }
            let u_sc = SemCtx {
                allow_old: true,
                ..sc
            };
            for e in exprs {
                check_expr_sem(ctx, meta, u_sc, ghosts, e, diags);
            }
        }
        TypedExprKind::FpBuiltin(_, _, args) => {
            for a in args {
                check_expr_sem(ctx, meta, sc, ghosts, a, diags);
            }
        }
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::ApproxLit { .. }
        | TypedExprKind::FpConst(..)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Null
        | TypedExprKind::Error
        | TypedExprKind::Unreachable => {}
    }
}

fn check_pattern_sem(pat: &TypedPattern, ghosts: &mut HashSet<LocalId>) {
    match pat {
        TypedPattern::Var(v) if v.is_ghost => {
            ghosts.insert(v.id);
        }
        TypedPattern::Ctor { args, .. } => {
            for a in args {
                check_pattern_sem(a, ghosts);
            }
        }
        TypedPattern::Tuple { elems, .. } => {
            for e in elems {
                check_pattern_sem(e, ghosts);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            check_pattern_sem(left, ghosts);
            check_pattern_sem(right, ghosts);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_lines)]
fn check_stmt_sem(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    sc: SemCtx,
    ret_meta: &ReturnMeta<'_>,
    ghosts: &mut GhostFacts,
    stmt: &TypedStmt,
    diags: &mut Vec<(Span, String)>,
) {
    let is_ghost_frame = match &stmt.kind {
        TypedStmtKind::Modify { .. } => sc.in_ghost || sc.in_ghost_block,
        TypedStmtKind::While { .. } | TypedStmtKind::For { .. } => {
            sc.in_ghost || sc.in_ghost_block || stmts_are_erased(ctx, meta, ghosts, from_ref(stmt))
        }
        _ => false,
    };
    if is_ghost_frame {
        meta.ghost_frames.borrow_mut().insert(stmt.span);
    }
    if !sc.in_ghost {
        ghosts.compiled_stmts.insert(stmt);
    }
    check_effect_stmt(sc, stmt, diags);
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => {
            for s in stmts {
                check_stmt_sem(ctx, meta, sc, ret_meta, ghosts, s, diags);
            }
        }
        TypedStmtKind::VarDecl { vars, init } => {
            for v in vars {
                check_no_ordinal_args(&v.ty, v.span, diags);
                if v.is_ghost || sc.in_ghost {
                    ghosts.insert(v.id);
                }
            }
            if let Some(init) = init {
                match init {
                    TypedVarInit::Assign(rhs) => {
                        if rhs.len() == 1
                            && vars.len() > 1
                            && let Some(TypedAssignRhs::Expr(e)) = rhs.first()
                        {
                            let rhs_ghost = vars.iter().any(|v| v.is_ghost)
                                || sc.in_ghost
                                || expr_references_ghost(ctx, meta, ghosts, e);
                            if rhs_ghost {
                                for v in vars {
                                    ghosts.insert(v.id);
                                }
                            }
                            let g_sc = if rhs_ghost {
                                SemCtx {
                                    in_ghost: true,
                                    ..sc
                                }
                            } else {
                                sc
                            };
                            check_expr_sem(ctx, meta, g_sc, ghosts, e, diags);
                        } else {
                            for (idx, v) in vars.iter().enumerate() {
                                let rhs_sc = if v.is_ghost || sc.in_ghost {
                                    SemCtx {
                                        in_ghost: true,
                                        ..sc
                                    }
                                } else {
                                    sc
                                };
                                if let Some(TypedAssignRhs::Expr(e)) = rhs.get(idx) {
                                    if !v.is_ghost
                                        && !sc.in_ghost
                                        && expr_references_ghost(ctx, meta, ghosts, e)
                                    {
                                        ghosts.insert(v.id);
                                        let g_sc = SemCtx {
                                            in_ghost: true,
                                            ..sc
                                        };
                                        check_expr_sem(ctx, meta, g_sc, ghosts, e, diags);
                                    } else {
                                        check_expr_sem(ctx, meta, rhs_sc, ghosts, e, diags);
                                    }
                                }
                            }
                        }
                        let lhs_ids: Vec<Option<LocalId>> =
                            vars.iter().map(|v| Some(v.id)).collect();
                        check_bind_or_return_ghost(
                            ctx,
                            meta,
                            sc,
                            ret_meta,
                            ghosts,
                            stmt.span,
                            &lhs_ids,
                            &[],
                            diags,
                        );
                    }
                    TypedVarInit::SuchThat {
                        predicate: pred, ..
                    } => {
                        let is_assume = ctx.assume_such_that_spans.contains(&stmt.span);
                        let any_ghost = vars.iter().any(|v| v.is_ghost);
                        let is_ghost_value = !sc.in_ghost
                            && !is_assume
                            && expr_references_ghost(ctx, meta, ghosts, pred);
                        if is_ghost_value {
                            for v in vars.iter().filter(|v| !v.is_ghost) {
                                diags.push((v.span, ghost_value("non-ghost variable")));
                            }
                        }
                        if any_ghost || sc.in_ghost {
                            for v in vars {
                                ghosts.insert(v.id);
                            }
                        }
                        let pred_sc = if any_ghost || is_ghost_value || sc.in_ghost || is_assume {
                            SemCtx {
                                in_ghost: true,
                                ..sc
                            }
                        } else {
                            sc
                        };
                        check_expr_sem(ctx, meta, pred_sc, ghosts, pred, diags);
                    }
                }
            }
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            for (idx, l) in lhs.iter().enumerate() {
                let lhs_ghost = assign_lhs_is_ghost(ctx, meta, ghosts, l);
                let is_local = matches!(l, TypedAssignLhs::Local(..));
                let is_first_value = matches!(sc.owner, Owner::Initialization)
                    && !sc.in_non_ghost_method
                    && matches!(l, TypedAssignLhs::Field { receiver, .. } if matches!(receiver.kind, TypedExprKind::This));
                if !is_first_value
                    && (sc.in_ghost || sc.in_ghost_block)
                    && !lhs_ghost
                    && (sc.in_non_ghost_method || !is_local)
                {
                    let token = (ctx.assign_tokens.get(&stmt.span)).and_then(|t| t.get(idx));
                    diags.push((
                        token.copied().unwrap_or(stmt.span),
                        format!(
                            "assignment to {} is not allowed in this context, {}",
                            non_ghost_target(l),
                            ghost_context_reason(sc)
                        ),
                    ));
                }
                if let Some(TypedAssignRhs::Expr(e)) = rhs.get(idx) {
                    let r_sc = if lhs_ghost {
                        SemCtx {
                            in_ghost: true,
                            ..sc
                        }
                    } else {
                        sc
                    };
                    let first = diags.len();
                    check_expr_sem(ctx, meta, r_sc, ghosts, e, diags);
                    // Dafny does not check the constructor for an out-parameter of a ghost method.
                    let is_result =
                        matches!(l, TypedAssignLhs::Local(id, ..) if ret_meta.ids.contains(id));
                    if is_result
                        && !sc.in_non_ghost_method
                        && matches!(e.kind, TypedExprKind::NewObject { .. })
                        && diags.get(first).is_some_and(|(_, m)| m == GHOST_CALL)
                    {
                        diags.remove(first);
                    }
                }
            }
            check_bind_or_return_ghost(ctx, meta, sc, ret_meta, ghosts, stmt.span, &[], lhs, diags);
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            let lhs_ghost = lhs
                .iter()
                .all(|l| assign_lhs_is_ghost(ctx, meta, ghosts, l));
            if (sc.in_ghost || sc.in_ghost_block) && sc.in_non_ghost_method {
                for l in lhs {
                    if assign_lhs_is_ghost(ctx, meta, ghosts, l) {
                        continue;
                    }
                    let target = non_ghost_target(l);
                    let message = format!("cannot assign to {target} in a ghost context");
                    diags.push((target_token(l), message));
                }
            }
            let is_assume = ctx.assume_such_that_spans.contains(&stmt.span);
            let is_ghost_value =
                !sc.in_ghost && !is_assume && expr_references_ghost(ctx, meta, ghosts, predicate);
            if is_ghost_value {
                for l in lhs
                    .iter()
                    .filter(|l| !assign_lhs_is_ghost(ctx, meta, ghosts, l))
                {
                    diags.push((target_token(l), ghost_value(non_ghost_target(l))));
                }
            }
            let p_sc = SemCtx {
                in_ghost: lhs_ghost || is_ghost_value || is_assume || sc.in_ghost,
                ..sc
            };
            check_expr_sem(ctx, meta, p_sc, ghosts, predicate, diags);
        }
        TypedStmtKind::MethodCall {
            at_label: _,
            method,
            owner_args: _,
            type_args,
            receiver,
            prefix_k,
            args,
            outs,
            by_block,
        } => {
            let proof_sc = SemCtx {
                in_ghost: true,
                in_ghost_block: true,
                ..sc
            };
            for s in by_block.iter().flatten() {
                check_stmt_sem(ctx, meta, proof_sc, ret_meta, ghosts, s, diags);
            }
            if let Some(m) = ctx.method(*method) {
                let callee = match m.kind {
                    MethodKind::Lemma => format!("the lemma '{}'", m.name),
                    MethodKind::LeastLemma => format!("the least lemma '{}'", m.name),
                    MethodKind::GreatestLemma => format!("the greatest lemma '{}'", m.name),
                    MethodKind::TwostateLemma => format!("the twostate lemma '{}'", m.name),
                    MethodKind::Constructor => "the constructor '_ctor'".to_owned(),
                    MethodKind::Method => format!("the method '{}'", m.name),
                };
                check_no_ordinal_in_call(&m.type_params, type_args, &callee, stmt.span, diags);
                let m_ghost = meta.is_method_ghost(m);
                if sc.in_ghost && !m_ghost {
                    let token = ctx.call_tokens.get(&stmt.span);
                    diags.push((token.copied().unwrap_or(stmt.span), GHOST_CALL.to_owned()));
                }
                if let Some(k) = prefix_k {
                    let k_sc = SemCtx {
                        in_ghost: true,
                        ..sc
                    };
                    check_expr_sem(ctx, meta, k_sc, ghosts, k, diags);
                }
                if let Some(rec) = receiver {
                    let rec_sc = if m_ghost {
                        SemCtx {
                            in_ghost: true,
                            ..sc
                        }
                    } else {
                        sc
                    };
                    check_expr_sem(ctx, meta, rec_sc, ghosts, rec, diags);
                }
                for (idx, a) in args.iter().enumerate() {
                    let p_ghost = m_ghost || m.params.get(idx).is_some_and(|p| p.is_ghost);
                    let a_sc = if p_ghost {
                        SemCtx {
                            in_ghost: true,
                            ..sc
                        }
                    } else {
                        sc
                    };
                    check_expr_sem(ctx, meta, a_sc, ghosts, a, diags);
                }
                for (idx, o) in outs.iter().enumerate() {
                    let r_ghost = m_ghost || m.returns.get(idx).is_some_and(|r| r.is_ghost);
                    let lhs_ghost = assign_lhs_is_ghost(ctx, meta, ghosts, o);
                    let in_ghost = sc.in_ghost || sc.in_ghost_block;
                    if !lhs_ghost && (r_ghost || in_ghost) {
                        if let TypedAssignLhs::Local(lid, _, _, _) = o
                            && !ret_meta.ids.contains(lid)
                            && !sc.in_ghost_block
                        {
                            ghosts.insert(*lid);
                        } else if !in_ghost {
                            let number = if outs.len() > 1 {
                                format!(" {idx}")
                            } else {
                                String::new()
                            };
                            let target = match o {
                                TypedAssignLhs::Field { .. } => "field",
                                _ => "variable",
                            };
                            let token = ctx.call_tokens.get(&stmt.span);
                            diags.push((
                                token.copied().unwrap_or(stmt.span),
                                format!("actual out-parameter{number} is required to be a ghost {target}"),
                            ));
                        }
                    }
                }
            }
            check_bind_or_return_ghost(
                ctx,
                meta,
                sc,
                ret_meta,
                ghosts,
                stmt.span,
                &[],
                outs,
                diags,
            );
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let cond_ghost = cond
                .as_ref()
                .is_some_and(|c| expr_references_ghost(ctx, meta, ghosts, c));
            let eff_sc = if cond_ghost {
                SemCtx {
                    in_ghost: true,
                    in_ghost_block: sc.in_ghost_block,
                    ..sc
                }
            } else {
                sc
            };
            if let Some(c) = cond {
                let is_erased = eff_sc.in_ghost
                    || (stmts_are_erased(ctx, meta, ghosts, then_branch)
                        && else_branch
                            .as_deref()
                            .is_none_or(|eb| stmts_are_erased(ctx, meta, ghosts, from_ref(eb))));
                check_expr_sem(ctx, meta, guard_sc(eff_sc, is_erased), ghosts, c, diags);
            }
            for s in then_branch {
                check_stmt_sem(ctx, meta, eff_sc, ret_meta, ghosts, s, diags);
            }
            if let Some(eb) = else_branch {
                check_stmt_sem(ctx, meta, eff_sc, ret_meta, ghosts, eb, diags);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            let is_erased = sc.in_ghost
                || cases
                    .iter()
                    .all(|(_, body, _)| stmts_are_erased(ctx, meta, ghosts, body));
            let has_ghost_guard = !sc.in_ghost
                && cases
                    .iter()
                    .any(|(g, ..)| expr_references_ghost(ctx, meta, ghosts, g));
            for (g, body, _) in cases {
                let eff_sc = if has_ghost_guard {
                    SemCtx {
                        in_ghost: true,
                        ..sc
                    }
                } else {
                    sc
                };
                check_expr_sem(ctx, meta, guard_sc(eff_sc, is_erased), ghosts, g, diags);
                for s in body {
                    check_stmt_sem(ctx, meta, eff_sc, ret_meta, ghosts, s, diags);
                }
            }
        }
        TypedStmtKind::While {
            cond,
            invariants,
            decreases,
            body,
            ..
        } => {
            let cond_ghost = cond
                .as_ref()
                .is_some_and(|c| expr_references_ghost(ctx, meta, ghosts, c));
            if cond_ghost {
                meta.ghost_frames.borrow_mut().insert(stmt.span);
            }
            let eff_sc = if cond_ghost {
                SemCtx {
                    in_ghost: true,
                    ..sc
                }
            } else {
                sc
            };
            let is_ghost = SemCtx {
                in_ghost: eff_sc.in_ghost || cond_ghost,
                ..sc
            };
            check_ghost_loop_ends(is_ghost, decreases, stmt.span, diags);
            if let Some(c) = cond {
                let is_erased = body
                    .as_ref()
                    .is_some_and(|b| stmts_are_erased(ctx, meta, ghosts, b))
                    && !decreases
                        .iter()
                        .any(|d| matches!(d, TypedDecreases::Star(_)));
                check_expr_sem(ctx, meta, guard_sc(eff_sc, is_erased), ghosts, c, diags);
            }
            let spec_sc = SemCtx {
                in_ghost: true,
                allow_old: sc.allow_old,
                allow_fresh: sc.allow_fresh,
                ..sc
            };
            for inv in invariants {
                check_expr_sem(ctx, meta, spec_sc, ghosts, &inv.expr, diags);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    check_expr_sem(ctx, meta, spec_sc, ghosts, e, diags);
                }
            }
            if let Some(b) = body {
                for s in b {
                    check_stmt_sem(ctx, meta, eff_sc, ret_meta, ghosts, s, diags);
                }
            }
        }
        TypedStmtKind::For {
            var,
            start,
            end,
            invariants,
            decreases,
            body,
            ..
        } => {
            if var.is_ghost {
                ghosts.insert(var.id);
            }
            // A loop is ghost if its bounds are.
            let ghost_bounds = std::iter::once(start)
                .chain(end)
                .any(|e| expr_references_ghost(ctx, meta, ghosts, e));
            let is_ghost_loop = ghost_bounds;
            let loop_sc = SemCtx {
                in_ghost: sc.in_ghost || is_ghost_loop,
                ..sc
            };
            let bounds_sc = SemCtx {
                in_ghost: loop_sc.in_ghost || body.is_none(),
                ..sc
            };
            for e in std::iter::once(start).chain(end) {
                check_expr_sem(ctx, meta, bounds_sc, ghosts, e, diags);
            }
            if end.is_none() {
                check_ghost_loop_ends(loop_sc, decreases, stmt.span, diags);
                if decreases.is_empty() && loop_sc.in_ghost && sc.may_diverge {
                    diags.push((
                        stmt.span,
                        "a ghost loop must be terminating; make the end-expression specific or add a 'decreases' clause".to_owned(),
                    ));
                }
            }
            let spec_sc = SemCtx {
                in_ghost: true,
                ..sc
            };
            for inv in invariants {
                check_expr_sem(ctx, meta, spec_sc, ghosts, &inv.expr, diags);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    check_expr_sem(ctx, meta, spec_sc, ghosts, e, diags);
                }
            }
            if let Some(b) = body {
                for s in b {
                    check_stmt_sem(ctx, meta, loop_sc, ret_meta, ghosts, s, diags);
                }
            }
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            let cond_ghost = expr_references_ghost(ctx, meta, ghosts, scrutinee);
            let eff_sc = if cond_ghost {
                SemCtx {
                    in_ghost: true,
                    in_ghost_block: sc.in_ghost_block,
                    ..sc
                }
            } else {
                sc
            };
            let is_erased = cases
                .iter()
                .all(|c| stmts_are_erased(ctx, meta, ghosts, &c.body));
            check_expr_sem(
                ctx,
                meta,
                guard_sc(eff_sc, is_erased),
                ghosts,
                scrutinee,
                diags,
            );
            for c in cases {
                check_pattern_sem(&c.pattern, ghosts);
                for s in &c.body {
                    check_stmt_sem(ctx, meta, eff_sc, ret_meta, ghosts, s, diags);
                }
            }
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            let g_sc = SemCtx {
                in_ghost: true,
                in_ghost_block: true,
                ..sc
            };
            check_expr_sem(ctx, meta, g_sc, ghosts, expr, diags);
            if let Some(b) = by_block {
                for s in b {
                    check_stmt_sem(ctx, meta, g_sc, ret_meta, ghosts, s, diags);
                }
            }
        }
        TypedStmtKind::Assume { expr, .. } | TypedStmtKind::AssumeWf { expr } => {
            let g_sc = SemCtx {
                in_ghost: true,
                in_ghost_block: true,
                ..sc
            };
            check_expr_sem(ctx, meta, g_sc, ghosts, expr, diags);
        }
        TypedStmtKind::Opaque {
            modifies,
            ensures,
            body,
        } => {
            let g_sc = SemCtx {
                in_ghost: true,
                in_ghost_block: true,
                ..sc
            };
            for m in modifies {
                check_expr_sem(ctx, meta, g_sc, ghosts, m, diags);
            }
            for e in ensures {
                check_expr_sem(ctx, meta, g_sc, ghosts, &e.expr, diags);
            }
            for s in body {
                check_stmt_sem(ctx, meta, sc, ret_meta, ghosts, s, diags);
            }
        }
        TypedStmtKind::Calc {
            default_op_k,
            lines,
            ..
        } => {
            let g_sc = SemCtx {
                in_ghost: true,
                in_ghost_block: true,
                ..sc
            };
            if let Some(k) = default_op_k {
                check_expr_sem(ctx, meta, g_sc, ghosts, k, diags);
            }
            for l in lines {
                check_expr_sem(ctx, meta, g_sc, ghosts, &l.expr, diags);
                if let Some(k) = &l.op_k {
                    check_expr_sem(ctx, meta, g_sc, ghosts, k, diags);
                }
                for h in &l.hints {
                    for s in h {
                        check_stmt_sem(ctx, meta, g_sc, ret_meta, ghosts, s, diags);
                    }
                }
            }
        }
        TypedStmtKind::Forall {
            binders,
            range,
            ensures,
            body,
        } => {
            let is_proof_forall = heap_update_of_forall(ensures, body.as_deref())
                .is_none_or(|lhs| assign_lhs_is_ghost(ctx, meta, ghosts, lhs));
            if is_proof_forall {
                ghosts.compiled_stmts.remove(&std::ptr::from_ref(stmt));
            }
            for b in binders {
                if (sc.in_ghost || is_proof_forall) && b.is_ghost {
                    ghosts.insert(b.id);
                }
            }
            if !sc.in_ghost && !is_proof_forall && body.is_some() {
                for b in not_enumerable_in_range(ctx, meta, binders, range.as_ref()) {
                    report_uncompilable(diags, stmt.span, "forall statements", &b.name);
                }
            }
            let r_sc = if is_proof_forall {
                SemCtx {
                    in_ghost: true,
                    ..sc
                }
            } else {
                sc
            };
            if let Some(r) = range {
                check_expr_sem(ctx, meta, r_sc, ghosts, r, diags);
            }
            let g_sc = SemCtx {
                in_ghost: true,
                ..sc
            };
            for e in ensures {
                check_expr_sem(ctx, meta, g_sc, ghosts, e, diags);
            }
            if let Some(b) = body {
                for s in b {
                    check_stmt_sem(ctx, meta, r_sc, ret_meta, ghosts, s, diags);
                }
            }
        }
        TypedStmtKind::ExprStmt(e) => check_expr_sem(ctx, meta, sc, ghosts, e, diags),
        // `check_effect_stmt` reports the statement itself.
        TypedStmtKind::Expect { .. } | TypedStmtKind::Print { .. }
            if sc.in_ghost || sc.in_ghost_block => {}
        TypedStmtKind::Expect { expr, msg } => {
            check_expr_sem(ctx, meta, sc, ghosts, expr, diags);
            if let Some(m) = msg {
                check_expr_sem(ctx, meta, sc, ghosts, m, diags);
            }
        }
        TypedStmtKind::Return { values } | TypedStmtKind::Yield(values) => {
            for (idx, v) in values.iter().enumerate() {
                let r_ghost = ret_meta.ghost_slots.get(idx).copied().unwrap_or(false);
                let v_sc = if r_ghost {
                    SemCtx {
                        in_ghost: true,
                        ..sc
                    }
                } else {
                    sc
                };
                check_expr_sem(ctx, meta, v_sc, ghosts, v, diags);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            check_stmt_sem(ctx, meta, sc, ret_meta, ghosts, inner, diags);
        }
        TypedStmtKind::Print(args) => {
            for a in args {
                check_expr_sem(ctx, meta, sc, ghosts, a, diags);
            }
        }
        TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Modify { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => {}
    }
}

fn is_outcome_member_ghost(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ty: &Ty,
    member: &str,
) -> bool {
    let check_fns_methods = |fns: &[DefId], methods: &[DefId]| -> Option<bool> {
        for &fid in fns {
            if let Some(f) = ctx.function(fid)
                && f.name == member
            {
                return Some(meta.is_fn_ghost(fid));
            }
        }
        for &mid in methods {
            if let Some(m) = ctx.method(mid)
                && m.name == member
            {
                return Some(meta.is_method_ghost(m));
            }
        }
        None
    };
    match ty.unwrap_subset_base() {
        Ty::Datatype { id, .. } => {
            let Some(dt) = ctx.datatype(*id) else {
                return false;
            };
            if let Some(g) = check_fns_methods(&dt.functions, &dt.methods) {
                return g;
            }
            meta.ghost_dt_fields
                .get(&(*id, member.to_owned()))
                .copied()
                .unwrap_or(false)
        }
        Ty::Class { id, .. } => {
            let Some(cl) = ctx.class_decl(*id) else {
                return false;
            };
            if let Some(g) = check_fns_methods(&cl.functions, &cl.methods) {
                return g;
            }
            if let Some(f) = cl.fields.iter().find(|f| f.name == member) {
                return f.is_ghost;
            }
            for &cid in &cl.consts {
                if let Some(c) = ctx.const_decl(cid)
                    && c.name == member
                {
                    return meta.ghost_consts.contains(&cid);
                }
            }
            false
        }
        Ty::Trait { id, .. } => {
            let Some(tr) = ctx.trait_decl(*id) else {
                return false;
            };
            if let Some(g) = check_fns_methods(&tr.functions, &tr.methods) {
                return g;
            }
            tr.fields.iter().any(|f| f.name == member && f.is_ghost)
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn check_bind_or_return_ghost(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    sc: SemCtx,
    ret_meta: &ReturnMeta<'_>,
    ghosts: &mut HashSet<LocalId>,
    span: Span,
    var_ids: &[Option<LocalId>],
    lhs: &[TypedAssignLhs],
    diags: &mut Vec<(Span, String)>,
) {
    let Some((rhs0_ty, is_var_decl)) = ctx.bind_or_return_info.get(&span) else {
        return;
    };
    if is_outcome_member_ghost(ctx, meta, rhs0_ty, "Extract") {
        if *is_var_decl {
            for id in var_ids.iter().flatten() {
                ghosts.insert(*id);
            }
            for l in lhs {
                if let TypedAssignLhs::Local(id, ..) = l {
                    ghosts.insert(*id);
                }
            }
        } else {
            let all_lhs_ghost = lhs
                .iter()
                .all(|l| assign_lhs_is_ghost(ctx, meta, ghosts, l));
            if !all_lhs_ghost && !sc.in_ghost {
                diags.push((
                    span,
                    "The Extract member may not be ghost unless the initial LHS is ghost"
                        .to_owned(),
                ));
            }
        }
    }
    if is_outcome_member_ghost(ctx, meta, rhs0_ty, "PropagateFailure")
        && !sc.in_ghost
        && !ret_meta.ghost_slots.is_empty()
        && ret_meta.ghost_slots.iter().any(|&g| !g)
    {
        diags.push((
            span,
            "The PropagateFailure member may not be ghost unless the enclosing method's result is ghost".to_owned(),
        ));
    }
    if is_outcome_member_ghost(ctx, meta, rhs0_ty, "IsFailure")
        && !sc.in_ghost
        && !sc.in_ghost_block
    {
        diags.push((
            span,
            "The IsFailure member may not be ghost in a non-ghost method".to_owned(),
        ));
    }
}

/// The context of a guard. If the compiler erases all that the guard controls, it erases the guard.
const fn guard_sc(sc: SemCtx, is_erased: bool) -> SemCtx {
    SemCtx {
        in_ghost: sc.in_ghost || is_erased,
        ..sc
    }
}

/// Whether the compiler erases `stmts`. Unlike [`stmts_are_ghost_only`], this is false for a jump
/// and for the declaration of a variable that is not ghost.
pub(super) fn stmts_are_erased(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ghosts: &HashSet<LocalId>,
    stmts: &[TypedStmt],
) -> bool {
    stmts_are_ghost_only(ctx, meta, ghosts, stmts) && !has_compiled_part(stmts)
}

fn has_compiled_part(stmts: &[TypedStmt]) -> bool {
    stmts.iter().enumerate().any(|(i, stmt)| match &stmt.kind {
        TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. }
        | TypedStmtKind::Expect { .. }
        | TypedStmtKind::Print { .. } => true,
        TypedStmtKind::Modify { is_block_start, .. } => !is_block_start,
        TypedStmtKind::VarDecl { vars, .. } => {
            // A variable that gets the result of a lemma is ghost.
            let is_result = |id: LocalId| {
                matches!(
                    stmts.get(i + 1).map(|next| &next.kind),
                    Some(TypedStmtKind::MethodCall { outs, .. })
                        if outs.iter().any(|o| matches!(o, TypedAssignLhs::Local(out, ..) if *out == id))
                )
            };
            vars.iter().any(|v| !v.is_ghost && !is_result(v.id))
        }
        TypedStmtKind::Opaque { body, .. } | TypedStmtKind::Block(body) => has_compiled_part(body),
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            has_compiled_part(then_branch)
                || else_branch
                    .as_deref()
                    .is_some_and(|eb| has_compiled_part(from_ref(eb)))
        }
        TypedStmtKind::IfCase { cases } => cases.iter().any(|(_, body, _)| has_compiled_part(body)),
        // A loop without a body, or one that may not end, is not ghost.
        TypedStmtKind::While {
            body, decreases, ..
        } => {
            decreases
                .iter()
                .any(|d| matches!(d, TypedDecreases::Star(_)))
                || body.as_deref().is_none_or(has_compiled_part)
        }
        TypedStmtKind::For { body, .. } => body.as_deref().is_none_or(has_compiled_part),
        TypedStmtKind::Match { cases, .. } => cases.iter().any(|c| has_compiled_part(&c.body)),
        TypedStmtKind::Label { stmt, .. } => has_compiled_part(from_ref(stmt)),
        _ => false,
    })
}

fn stmts_are_ghost_only(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ghosts: &HashSet<LocalId>,
    stmts: &[TypedStmt],
) -> bool {
    let mut local_vars = HashSet::new();
    stmts_are_ghost_only_with_locals(ctx, meta, ghosts, &mut local_vars, stmts)
}

fn stmts_are_ghost_only_with_locals(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ghosts: &HashSet<LocalId>,
    local_vars: &mut HashSet<LocalId>,
    stmts: &[TypedStmt],
) -> bool {
    stmts
        .iter()
        .all(|s| stmt_is_ghost_only_with_locals(ctx, meta, ghosts, local_vars, s))
}

fn stmt_is_ghost_only_with_locals(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ghosts: &HashSet<LocalId>,
    local_vars: &mut HashSet<LocalId>,
    stmt: &TypedStmt,
) -> bool {
    match &stmt.kind {
        TypedStmtKind::Assert { .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        // `check_stmt_sem` reports these two in a ghost statement.
        | TypedStmtKind::Expect { .. }
        | TypedStmtKind::Print { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Modify { .. }
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::While { body: None, .. }
        | TypedStmtKind::For { body: None, .. } => true,
        TypedStmtKind::Opaque { body, .. } | TypedStmtKind::Block(body) => {
            stmts_are_ghost_only_with_locals(ctx, meta, ghosts, local_vars, body)
        }
        TypedStmtKind::VarDecl { vars, .. } => {
            for v in vars {
                local_vars.insert(v.id);
            }
            true
        }
        TypedStmtKind::Assign { lhs, .. } | TypedStmtKind::AssignSuchThat { lhs, .. } => {
            lhs.iter().all(|l| match l {
                TypedAssignLhs::Local(id, ..) => ghosts.contains(id) || local_vars.contains(id),
                _ => assign_lhs_is_ghost(ctx, meta, ghosts, l),
            })
        }
        TypedStmtKind::MethodCall { method, outs, .. } => {
            ctx.method(*method).is_some_and(|m| meta.is_method_ghost(m))
                && outs.iter().all(|o| match o {
                    TypedAssignLhs::Local(id, ..) => ghosts.contains(id) || local_vars.contains(id),
                    _ => assign_lhs_is_ghost(ctx, meta, ghosts, o),
                })
        }
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            stmts_are_ghost_only_with_locals(ctx, meta, ghosts, local_vars, then_branch)
                && else_branch.as_deref().is_none_or(|eb| {
                    stmt_is_ghost_only_with_locals(ctx, meta, ghosts, local_vars, eb)
                })
        }
        TypedStmtKind::IfCase { cases } => cases.iter().all(|(_, body, _)| {
            stmts_are_ghost_only_with_locals(ctx, meta, ghosts, local_vars, body)
        }),
        TypedStmtKind::While { body: Some(b), .. } | TypedStmtKind::For { body: Some(b), .. } => {
            stmts_are_ghost_only_with_locals(ctx, meta, ghosts, local_vars, b)
        }
        TypedStmtKind::Match { cases, .. } => cases
            .iter()
            .all(|c| stmts_are_ghost_only_with_locals(ctx, meta, ghosts, local_vars, &c.body)),
        TypedStmtKind::Forall { body, .. } => body
            .as_ref()
            .is_none_or(|b| stmts_are_ghost_only_with_locals(ctx, meta, ghosts, local_vars, b)),
        TypedStmtKind::Label { stmt: inner, .. } => {
            stmt_is_ghost_only_with_locals(ctx, meta, ghosts, local_vars, inner)
        }
        _ => false,
    }
}

pub(super) fn assign_lhs_is_ghost(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ghosts: &HashSet<LocalId>,
    lhs: &TypedAssignLhs,
) -> bool {
    match lhs {
        TypedAssignLhs::Local(id, _, _, _) => ghosts.contains(id),
        TypedAssignLhs::Field {
            receiver,
            owner,
            field,
            ..
        } => {
            is_field_ghost_on_ty(ctx, meta, &receiver.ty, field)
                || owner.is_some_and(|oid| is_field_ghost_on_owner(ctx, meta, oid, field))
        }
        TypedAssignLhs::Index { .. } => false,
    }
}

fn is_field_ghost_on_owner(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    owner: DefId,
    field: &str,
) -> bool {
    if let Some(c) = ctx.class_decl(owner) {
        if let Some(f) = c.fields.iter().find(|f| f.name == field) {
            return f.is_ghost;
        }
        if c.consts.iter().any(|&cid| {
            ctx.const_decl(cid)
                .is_some_and(|cn| cn.name == field && meta.ghost_consts.contains(&cid))
        }) {
            return true;
        }
        let mut visited = HashSet::new();
        visited.insert(owner);
        return c
            .extends
            .iter()
            .any(|ext| is_field_ghost_on_ty_rec(ctx, meta, ext, field, &mut visited));
    }
    if let Some(t) = ctx.trait_decl(owner) {
        if let Some(f) = t.fields.iter().find(|f| f.name == field) {
            return f.is_ghost;
        }
        if t.consts.iter().any(|&cid| {
            ctx.const_decl(cid)
                .is_some_and(|cn| cn.name == field && meta.ghost_consts.contains(&cid))
        }) {
            return true;
        }
        let mut visited = HashSet::new();
        visited.insert(owner);
        return t
            .extends
            .iter()
            .any(|ext| is_field_ghost_on_ty_rec(ctx, meta, ext, field, &mut visited));
    }
    if let Some(dt) = ctx.datatype(owner) {
        return meta
            .ghost_dt_fields
            .get(&(dt.id, field.to_owned()))
            .copied()
            .unwrap_or(false)
            || dt.consts.iter().any(|&cid| {
                ctx.const_decl(cid)
                    .is_some_and(|cn| cn.name == field && meta.ghost_consts.contains(&cid))
            });
    }
    false
}

fn is_field_ghost_on_ty(ctx: &ResolverCtx, meta: &ValidationMeta, ty: &Ty, field: &str) -> bool {
    let mut visited = HashSet::new();
    is_field_ghost_on_ty_rec(ctx, meta, ty, field, &mut visited)
}

fn is_field_ghost_on_ty_rec(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ty: &Ty,
    field: &str,
    visited: &mut HashSet<DefId>,
) -> bool {
    match ty.unwrap_subset_base() {
        Ty::Class { id, .. } => {
            if !visited.insert(*id) {
                return false;
            }
            if let Some(c) = ctx.class_decl(*id) {
                if let Some(f) = c.fields.iter().find(|f| f.name == field) {
                    return f.is_ghost;
                }
                if c.consts.iter().any(|&cid| {
                    ctx.const_decl(cid)
                        .is_some_and(|cn| cn.name == field && meta.ghost_consts.contains(&cid))
                }) {
                    return true;
                }
                for ext in &c.extends {
                    if is_field_ghost_on_ty_rec(ctx, meta, ext, field, visited) {
                        return true;
                    }
                }
            }
            false
        }
        Ty::Trait { id, .. } => {
            if !visited.insert(*id) {
                return false;
            }
            if let Some(t) = ctx.trait_decl(*id) {
                if let Some(f) = t.fields.iter().find(|f| f.name == field) {
                    return f.is_ghost;
                }
                if t.consts.iter().any(|&cid| {
                    ctx.const_decl(cid)
                        .is_some_and(|cn| cn.name == field && meta.ghost_consts.contains(&cid))
                }) {
                    return true;
                }
                for ext in &t.extends {
                    if is_field_ghost_on_ty_rec(ctx, meta, ext, field, visited) {
                        return true;
                    }
                }
            }
            false
        }
        Ty::Datatype { id, .. } => {
            meta.ghost_dt_fields
                .get(&(*id, field.to_owned()))
                .copied()
                .unwrap_or(false)
                || ctx.datatype(*id).is_some_and(|dt| {
                    dt.consts.iter().any(|&cid| {
                        ctx.const_decl(cid)
                            .is_some_and(|cn| cn.name == field && meta.ghost_consts.contains(&cid))
                    })
                })
        }
        _ => false,
    }
}

fn is_ghost_component(tuple: &Ty, index: usize) -> bool {
    matches!(
        tuple.unwrap_subset_base(),
        Ty::Tuple(es) if matches!(es.get(index), Some(Ty::Ghost(_)))
    )
}

#[allow(clippy::too_many_lines)]
pub(super) fn expr_references_ghost(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    ghosts: &HashSet<LocalId>,
    expr: &TypedExpr,
) -> bool {
    match &expr.kind {
        TypedExprKind::Local(id, _) => ghosts.contains(id),
        TypedExprKind::ConstRef(cid, _, r, _) => {
            meta.ghost_consts.contains(cid)
                || r.as_ref()
                    .is_some_and(|rec| expr_references_ghost(ctx, meta, ghosts, rec))
        }
        TypedExprKind::Old { .. }
        | TypedExprKind::Fresh { .. }
        | TypedExprKind::Allocated(_)
        | TypedExprKind::Assigned(_)
        | TypedExprKind::Unchanged { .. } => true,
        TypedExprKind::Quantifier { range, body, .. } => {
            !uncompilable_vars(ctx, meta, expr).is_empty()
                || range
                    .as_deref()
                    .is_some_and(|r| expr_references_ghost(ctx, meta, ghosts, r))
                || expr_references_ghost(ctx, meta, ghosts, body)
        }
        TypedExprKind::SetComprehension {
            range,
            term,
            map_val,
            ..
        } => {
            !uncompilable_vars(ctx, meta, expr).is_empty()
                || range
                    .as_deref()
                    .is_some_and(|r| expr_references_ghost(ctx, meta, ghosts, r))
                || term
                    .as_deref()
                    .is_some_and(|t| expr_references_ghost(ctx, meta, ghosts, t))
                || map_val
                    .as_deref()
                    .is_some_and(|m| expr_references_ghost(ctx, meta, ghosts, m))
        }
        TypedExprKind::FunctionCall {
            func,
            args,
            receiver,
            ..
        } => {
            let fn_params = ctx.function(*func);
            meta.is_fn_ghost(*func)
                || receiver
                    .as_ref()
                    .is_some_and(|r| expr_references_ghost(ctx, meta, ghosts, r))
                || args.iter().enumerate().any(|(i, a)| {
                    !fn_params.is_some_and(|f| f.params.get(i).is_some_and(|p| p.is_ghost))
                        && expr_references_ghost(ctx, meta, ghosts, a)
                })
        }
        TypedExprKind::DatatypeCtor {
            datatype,
            ctor_idx,
            args,
            ..
        } => {
            let ctor_params = ctx
                .datatype(*datatype)
                .and_then(|dt| dt.ctors.get(*ctor_idx));
            meta.ghost_ctors.contains(&(*datatype, *ctor_idx))
                || args.iter().enumerate().any(|(i, a)| {
                    !ctor_params.is_some_and(|c| c.params.get(i).is_some_and(|p| p.is_ghost))
                        && expr_references_ghost(ctx, meta, ghosts, a)
                })
        }
        TypedExprKind::DatatypeDestructor {
            receiver,
            datatype,
            field_name,
        } => {
            meta.ghost_dt_fields
                .get(&(*datatype, field_name.clone()))
                .copied()
                .unwrap_or(false)
                || is_field_ghost_on_ty(ctx, meta, &receiver.ty, field_name)
                || expr_references_ghost(ctx, meta, ghosts, receiver)
        }
        TypedExprKind::FieldRead {
            receiver,
            owner,
            field,
        } => {
            is_field_ghost_on_ty(ctx, meta, &receiver.ty, field)
                || owner.is_some_and(|oid| is_field_ghost_on_owner(ctx, meta, oid, field))
                || expr_references_ghost(ctx, meta, ghosts, receiver)
        }
        TypedExprKind::Binary { op, left, right } => {
            matches!(op, BinOp::DecreasesTo | BinOp::NonincreasesTo)
                || expr_references_ghost(ctx, meta, ghosts, left)
                || expr_references_ghost(ctx, meta, ghosts, right)
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            expr_references_ghost(ctx, meta, ghosts, k)
                || expr_references_ghost(ctx, meta, ghosts, left)
                || expr_references_ghost(ctx, meta, ghosts, right)
        }
        TypedExprKind::ChainedRel { first, ops } => {
            expr_references_ghost(ctx, meta, ghosts, first)
                || ops
                    .iter()
                    .any(|(_, r)| expr_references_ghost(ctx, meta, ghosts, r))
        }
        TypedExprKind::Index { receiver, indices } => {
            expr_references_ghost(ctx, meta, ghosts, receiver)
                || indices
                    .iter()
                    .any(|i| expr_references_ghost(ctx, meta, ghosts, i))
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            expr_references_ghost(ctx, meta, ghosts, receiver)
                || start
                    .as_deref()
                    .is_some_and(|s| expr_references_ghost(ctx, meta, ghosts, s))
                || end
                    .as_deref()
                    .is_some_and(|e| expr_references_ghost(ctx, meta, ghosts, e))
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            !matches!(expr.kind, TypedExprKind::Apply { .. })
                || expr_references_ghost(ctx, meta, ghosts, callee)
                || args
                    .iter()
                    .any(|a| expr_references_ghost(ctx, meta, ghosts, a))
        }
        TypedExprKind::Tuple(es) => es.iter().enumerate().any(|(index, e)| {
            !is_ghost_component(&expr.ty, index) && expr_references_ghost(ctx, meta, ghosts, e)
        }),
        TypedExprKind::IsType { expr: e, target } => {
            !type_test_is_compilable(ctx, meta, &e.ty, target)
                || expr_references_ghost(ctx, meta, ghosts, e)
        }
        TypedExprKind::SeqDisplay(es) | TypedExprKind::MultiSetDisplay(es) => es
            .iter()
            .any(|e| expr_references_ghost(ctx, meta, ghosts, e)),
        TypedExprKind::SetDisplay { elems, .. } => elems
            .iter()
            .any(|e| expr_references_ghost(ctx, meta, ghosts, e)),
        TypedExprKind::MapDisplay { entries, .. } => entries.iter().any(|(k, v)| {
            expr_references_ghost(ctx, meta, ghosts, k)
                || expr_references_ghost(ctx, meta, ghosts, v)
        }),
        TypedExprKind::TupleIndex { receiver, index } => {
            is_ghost_component(&receiver.ty, *index)
                || expr_references_ghost(ctx, meta, ghosts, receiver)
        }
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::Cardinality(e)
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. } => {
            expr_references_ghost(ctx, meta, ghosts, e)
        }
        TypedExprKind::NewObject { ctor_id, args, .. } => {
            let ctor_opt = ctor_id.and_then(|cid| ctx.method(cid));
            ctor_opt.is_some_and(|m| meta.is_method_ghost(m))
                || args.iter().enumerate().any(|(idx, a)| {
                    let is_ghost_param =
                        ctor_opt.is_some_and(|m| m.params.get(idx).is_some_and(|p| p.is_ghost));
                    !is_ghost_param && expr_references_ghost(ctx, meta, ghosts, a)
                })
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            dims.iter()
                .any(|d| expr_references_ghost(ctx, meta, ghosts, d))
                || init
                    .as_deref()
                    .is_some_and(|i| expr_references_ghost(ctx, meta, ghosts, i))
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_references_ghost(ctx, meta, ghosts, cond)
                || expr_references_ghost(ctx, meta, ghosts, then_branch)
                || expr_references_ghost(ctx, meta, ghosts, else_branch)
        }
        TypedExprKind::Let {
            is_such_that,
            vars,
            rhs,
            body,
            ..
        } => {
            // This question makes the variables of `var x :| P; e` ghost, as in Dafny.
            let is_ghost_choice =
                *is_such_that && (rhs.iter()).any(|p| expr_references_ghost(ctx, meta, ghosts, p));
            if is_ghost_choice {
                meta.spec_lets.borrow_mut().insert(expr.span);
            }
            if is_ghost_choice || vars.iter().any(|v| v.is_ghost) {
                let mut inner_ghosts = ghosts.clone();
                for v in vars {
                    if is_ghost_choice || v.is_ghost {
                        inner_ghosts.insert(v.id);
                    }
                }
                expr_references_ghost(ctx, meta, &inner_ghosts, body)
            } else {
                expr_references_ghost(ctx, meta, ghosts, body)
            }
        }
        TypedExprKind::Lambda { body, .. } => expr_references_ghost(ctx, meta, ghosts, body),
        _ => false,
    }
}

/// The variables of a quantifier or a comprehension that compiled code cannot enumerate or test.
fn uncompilable_vars<'a>(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    expr: &'a TypedExpr,
) -> Vec<&'a VarDeclHir> {
    let (vars, guard) = match &expr.kind {
        TypedExprKind::SetComprehension { binders, range, .. } => (binders, range.as_deref()),
        TypedExprKind::Quantifier {
            kind,
            binders,
            range,
            body,
            ..
        } => {
            let guard = range.as_deref().unwrap_or(match (&body.kind, kind) {
                (
                    TypedExprKind::Binary {
                        op: BinOp::Implies,
                        left,
                        ..
                    },
                    QuantKind::Forall,
                ) => left,
                _ => body,
            });
            (binders, Some(guard))
        }
        _ => return Vec::new(),
    };
    let not_enumerable = not_enumerable_in_expr(ctx, meta, expr);
    vars.iter()
        .filter(|v| {
            not_enumerable.iter().any(|n| n.id == v.id)
                || guard.is_some_and(|g| {
                    expr_has_uncompilable_type_test_bound(ctx, meta, v.id, &v.ty, g)
                })
                || binder_has_ghost_subset_test(meta, v.id, &v.ty, guard)
        })
        .collect()
}

fn report_uncompilable(diags: &mut Vec<(Span, String)>, span: Span, what: &str, name: &str) {
    diags.push((
        span,
        format!(
            "{what} in non-ghost contexts must be compilable, but Dafny's heuristics can't \
             figure out how to produce or compile a bounded set of values for '{name}'"
        ),
    ));
}

fn binder_has_ghost_subset_test(
    meta: &ValidationMeta,
    binder_id: LocalId,
    binder_ty: &Ty,
    guard_expr: Option<&TypedExpr>,
) -> bool {
    if !ty_uses_ghost_constraint(meta, binder_ty) {
        return false;
    }
    if let Some(g) = guard_expr
        && binder_drawn_from_exact_type(binder_id, binder_ty, g)
    {
        return false;
    }
    true
}

fn ty_uses_ghost_constraint(meta: &ValidationMeta, ty: &Ty) -> bool {
    match ty {
        Ty::Subset { id, base, .. } | Ty::Newtype { id, base, .. } => {
            meta.ghost_constraint_types.contains(id) || ty_uses_ghost_constraint(meta, base)
        }
        _ => false,
    }
}

fn binder_drawn_from_exact_type(binder_id: LocalId, binder_ty: &Ty, expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::In,
            left,
            right,
        } if super::meta::is_local(left, binder_id) => {
            let elem = match right.ty.unwrap_subset_base() {
                Ty::Set(e) | Ty::Seq(e) | Ty::MultiSet(e) | Ty::Map(e, _) => e.as_ref(),
                _ => return false,
            };
            elem == binder_ty
        }
        TypedExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            binder_drawn_from_exact_type(binder_id, binder_ty, left)
                || binder_drawn_from_exact_type(binder_id, binder_ty, right)
        }
        TypedExprKind::Binary {
            op: BinOp::Implies,
            left,
            ..
        } => binder_drawn_from_exact_type(binder_id, binder_ty, left),
        _ => false,
    }
}

fn ty_has_erased_subset_constraint(ty: &Ty) -> bool {
    match ty {
        Ty::Nat | Ty::Subset { .. } => true,
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Ghost(t) => {
            ty_has_erased_subset_constraint(t)
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            ty_has_erased_subset_constraint(k) || ty_has_erased_subset_constraint(v)
        }
        Ty::Tuple(ts) => ts.iter().any(ty_has_erased_subset_constraint),
        Ty::Datatype { args, .. }
        | Ty::Class { args, .. }
        | Ty::Trait { args, .. }
        | Ty::Opaque { args, .. } => args.iter().any(ty_has_erased_subset_constraint),
        Ty::Array { elem, .. } => ty_has_erased_subset_constraint(elem),
        _ => false,
    }
}

/// Whether compiled code can test if a value of type `from` has type `to`. A class value does not
/// have its type arguments at run time, so `from` must determine them.
fn type_test_is_compilable(ctx: &ResolverCtx, meta: &ValidationMeta, from: &Ty, to: &Ty) -> bool {
    if is_upcast(meta, from, to) {
        return true;
    }
    if ty_uses_ghost_constraint(meta, to) {
        return false;
    }
    let from = from.unwrap_newtype_and_subset_base();
    let (args, params, extends) = match to.unwrap_subset_base() {
        // The constraints of `->` and `-->` are ghost.
        Ty::TypeParam { .. }
        | Ty::Arrow {
            kind: ArrowKind::Pure | ArrowKind::Partial,
            ..
        } => return false,
        Ty::Array { .. } => return matches!(from, Ty::Array { .. }),
        Ty::Class { id, args, .. } => match ctx.class_decl(*id) {
            Some(c) => (args, &c.type_params, &c.extends),
            None => return true,
        },
        Ty::Trait { id, args, .. } => match ctx.trait_decl(*id) {
            Some(t) => (args, &t.type_params, &t.extends),
            None => return true,
        },
        Ty::Datatype { id, args, .. } => match ctx.datatype(*id) {
            Some(d) => (args, &d.type_params, &d.extends),
            None => return true,
        },
        _ => return true,
    };
    match from {
        _ if args.is_empty() => true,
        Ty::Object { .. } => false,
        Ty::Trait { id, .. } => parent_instance(ctx, extends, *id, &mut HashSet::new())
            .is_none_or(|parent| params.iter().all(|p| ty_mentions_type_param(&parent, p.id))),
        _ => true,
    }
}

/// Whether each value of type `from` has type `to`.
fn is_upcast(meta: &ValidationMeta, from: &Ty, to: &Ty) -> bool {
    from == to
        || is_static_subset_of(from, to)
        || match to.unwrap_subset_base() {
            Ty::Object { .. } => true,
            Ty::Int => *from == Ty::Nat,
            Ty::Trait { id, .. } => ty_satisfies_trait(meta, from, *id, true),
            Ty::Arrow { .. } => is_arrow_upcast(meta, from, to.unwrap_subset_base()),
            _ => false,
        }
}

fn is_arrow_upcast(meta: &ValidationMeta, from: &Ty, to: &Ty) -> bool {
    let (
        Ty::Arrow {
            kind: k1,
            params: p1,
            ret: r1,
        },
        Ty::Arrow {
            kind: k2,
            params: p2,
            ret: r2,
        },
    ) = (from.unwrap_subset_base(), to)
    else {
        return false;
    };
    let is_stronger = matches!(
        (k1, k2),
        (ArrowKind::Pure, _) | (_, ArrowKind::Total) | (ArrowKind::Partial, ArrowKind::Partial)
    );
    let mut params = p2.iter().zip(p1);
    is_stronger
        && p1.len() == p2.len()
        && params.all(|(x, y)| is_upcast(meta, x, y))
        && is_upcast(meta, r1, r2)
}

/// The type `target<..>` that a declaration with the parents `extends` has.
pub(super) fn parent_instance(
    ctx: &ResolverCtx,
    extends: &[Ty],
    target: DefId,
    seen: &mut HashSet<DefId>,
) -> Option<Ty> {
    extends.iter().find_map(|parent| {
        let Ty::Trait { id, args, .. } = parent.unwrap_subset_base() else {
            return None;
        };
        if *id == target {
            return Some(parent.clone());
        }
        if !seen.insert(*id) {
            return None;
        }
        let decl = ctx.trait_decl(*id)?;
        let mapping: Vec<_> = decl
            .type_params
            .iter()
            .map(|p| p.id)
            .zip(args.iter().cloned())
            .collect();
        parent_instance(ctx, &decl.extends, target, seen).map(|ty| ty.substitute_params(&mapping))
    })
}

fn ty_mentions_type_param(ty: &Ty, target: u32) -> bool {
    let mut found = matches!(ty, Ty::TypeParam { id, .. } if *id == target);
    ty.for_each_child(&mut |child| found |= ty_mentions_type_param(child, target));
    found
}

fn ty_needs_uncompilable_runtime_type_test(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    var_ty: &Ty,
    elem_ty: &Ty,
) -> bool {
    if var_ty == elem_ty {
        return false;
    }
    if !type_test_is_compilable(ctx, meta, elem_ty, var_ty) {
        return true;
    }
    match var_ty.unwrap_subset_base() {
        Ty::Class { args, .. } | Ty::Trait { args, .. } | Ty::Datatype { args, .. } => {
            args.iter().any(ty_has_erased_subset_constraint)
        }
        Ty::Array { elem, .. } => ty_has_erased_subset_constraint(elem),
        _ => false,
    }
}

fn expr_has_uncompilable_type_test_bound(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    var_id: LocalId,
    var_ty: &Ty,
    expr: &TypedExpr,
) -> bool {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            expr_has_uncompilable_type_test_bound(ctx, meta, var_id, var_ty, left)
                || expr_has_uncompilable_type_test_bound(ctx, meta, var_id, var_ty, right)
        }
        TypedExprKind::Binary {
            op: BinOp::In,
            left,
            right,
        } if super::meta::is_local(left, var_id) => {
            let elem = match right.ty.unwrap_subset_base() {
                Ty::Set(e) | Ty::Seq(e) | Ty::MultiSet(e) | Ty::Map(e, _) => e.as_ref(),
                _ => return false,
            };
            ty_needs_uncompilable_runtime_type_test(ctx, meta, var_ty, elem)
        }
        _ => false,
    }
}

fn validate_print_effects(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) {
    if !opts.track_print_effects {
        return;
    }
    let print_methods: HashSet<DefId> = pending
        .methods
        .iter()
        .filter(|pm| has_attr(&pm.decl.attrs, "print"))
        .map(|pm| pm.id)
        .collect();
    for f in &ctx.program.functions {
        if !is_inc(pending, f.span)
            && let Some(bm) = &f.by_method
        {
            check_stmts_print(bm, false, true, &print_methods, diags);
        }
    }
    for m in &ctx.program.methods {
        if !is_inc(pending, m.span)
            && let Some(body) = &m.body
        {
            let caller_has_print = print_methods.contains(&m.id);
            check_stmts_print(body, caller_has_print, false, &print_methods, diags);
        }
    }
}

#[allow(clippy::literal_string_with_formatting_args, clippy::too_many_lines)]
fn check_stmts_print(
    stmts: &[TypedStmt],
    caller_has_print: bool,
    in_fn_by_method: bool,
    print_methods: &HashSet<DefId>,
    diags: &mut Vec<(Span, String)>,
) {
    for s in stmts {
        match &s.kind {
            TypedStmtKind::Print(_) => {
                if in_fn_by_method {
                    diags.push((
                        s.span,
                        "a function-by-method is not allowed to use print statements".to_owned(),
                    ));
                } else if !caller_has_print {
                    diags.push((
                        s.span,
                        "to use a print statement, the enclosing method must be marked with {:print}".to_owned(),
                    ));
                }
            }
            TypedStmtKind::MethodCall { method, args, .. } => {
                if !caller_has_print && print_methods.contains(method) {
                    diags.push((
                        s.span,
                        "to call a method with print effects, the enclosing method must be marked with {:print}".to_owned(),
                    ));
                }
                for a in args {
                    check_expr_print(a, caller_has_print, print_methods, diags);
                }
            }
            TypedStmtKind::VarDecl {
                init: Some(TypedVarInit::Assign(rhs)),
                ..
            }
            | TypedStmtKind::Assign { rhs, .. } => {
                for r in rhs {
                    check_rhs_print(r, caller_has_print, print_methods, diags);
                }
            }
            TypedStmtKind::Block(b)
            | TypedStmtKind::Opaque { body: b, .. }
            | TypedStmtKind::While { body: Some(b), .. }
            | TypedStmtKind::For { body: Some(b), .. }
            | TypedStmtKind::Forall { body: Some(b), .. } => {
                check_stmts_print(b, caller_has_print, in_fn_by_method, print_methods, diags);
            }
            TypedStmtKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                check_stmts_print(
                    then_branch,
                    caller_has_print,
                    in_fn_by_method,
                    print_methods,
                    diags,
                );
                if let Some(eb) = else_branch {
                    check_stmts_print(
                        from_ref(eb.as_ref()),
                        caller_has_print,
                        in_fn_by_method,
                        print_methods,
                        diags,
                    );
                }
            }
            TypedStmtKind::IfCase { cases } => {
                for (_, b, _) in cases {
                    check_stmts_print(b, caller_has_print, in_fn_by_method, print_methods, diags);
                }
            }
            TypedStmtKind::Match { cases, .. } => {
                for c in cases {
                    check_stmts_print(
                        &c.body,
                        caller_has_print,
                        in_fn_by_method,
                        print_methods,
                        diags,
                    );
                }
            }
            TypedStmtKind::Label { stmt, .. } => {
                check_stmts_print(
                    from_ref(stmt.as_ref()),
                    caller_has_print,
                    in_fn_by_method,
                    print_methods,
                    diags,
                );
            }
            _ => {}
        }
    }
}

fn check_rhs_print(
    rhs: &TypedAssignRhs,
    caller_has_print: bool,
    print_methods: &HashSet<DefId>,
    diags: &mut Vec<(Span, String)>,
) {
    if let TypedAssignRhs::Expr(e) = rhs {
        check_expr_print(e, caller_has_print, print_methods, diags);
    }
}

#[allow(clippy::literal_string_with_formatting_args)]
fn check_expr_print(
    expr: &TypedExpr,
    caller_has_print: bool,
    print_methods: &HashSet<DefId>,
    diags: &mut Vec<(Span, String)>,
) {
    if let TypedExprKind::NewObject {
        ctor_id: Some(cid), ..
    } = &expr.kind
        && !caller_has_print
        && print_methods.contains(cid)
    {
        diags.push((
            expr.span,
            "to call a method with print effects, the enclosing method must be marked with {:print}".to_owned(),
        ));
    }
}
