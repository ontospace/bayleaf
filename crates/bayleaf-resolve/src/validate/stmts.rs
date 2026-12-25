use std::cell::Cell;
use std::collections::HashSet;

use bayleaf_core::{DafnyOptions, Span};
use bayleaf_syntax::{ArrowKind, AssignRhs, Expr, MethodKind, SpecClause, Stmt, VarInit};

use crate::model::hir::{
    TypedAssignLhs, TypedAssignRhs, TypedDecreases, TypedExpr, TypedExprKind, TypedStmt,
    TypedStmtKind, TypedVarInit,
};
use crate::model::scope::{RefinedMethodInfo, ResolverCtx};
use crate::model::types::{DefId, LocalId, Ty};
use crate::passes::decl_resolve::PendingUnits;

use super::meta::{ValidationMeta, attr_is_true_flag, has_attr, is_inc};
use super::visitor::{HirVisitor, walk_stmt};

pub(super) fn validate_statements(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) {
    check_resolved_stmts(ctx, pending, meta, diags);
    check_ast_extract_counts(pending, diags);
    check_enforce_determinism_classes(ctx, pending, opts, diags);
    check_ast_flow_and_tests(pending, opts, diags);
    check_tail_recursion(ctx, pending, diags);
    validate_skeleton_and_loop_decreases(ctx, pending, diags);
    validate_refinement_modifications(ctx, diags);
}

struct BodyContext {
    /// Whether the visited statements are in the first division of a constructor body, the part
    /// before `new;` that can assign to consts.
    in_first_division: Cell<bool>,
    pure_lambda_locals: HashSet<LocalId>,
}

struct StmtHirValidator<'a> {
    ctx: &'a ResolverCtx,
    meta: &'a ValidationMeta,
    bctx: &'a BodyContext,
    diags: &'a mut Vec<(Span, String)>,
}

impl HirVisitor for StmtHirValidator<'_> {
    fn visit_stmt(&mut self, stmt: &TypedStmt) {
        match &stmt.kind {
            TypedStmtKind::Assign { lhs, rhs } => {
                for (idx, l) in lhs.iter().enumerate() {
                    let rhs_expr = rhs.get(idx).and_then(|r| match r {
                        TypedAssignRhs::Expr(e) => Some(e),
                        TypedAssignRhs::Havoc(_) => None,
                    });
                    check_assign_lhs(self.ctx, self.meta, self.bctx, l, rhs_expr, self.diags);
                }
            }
            TypedStmtKind::AssignSuchThat { lhs, .. } => {
                for l in lhs {
                    check_assign_lhs(self.ctx, self.meta, self.bctx, l, None, self.diags);
                }
            }
            TypedStmtKind::MethodCall {
                method, args, outs, ..
            } => {
                if let Some(&(min, max)) = self.meta.method_arity.get(method)
                    && (args.len() < min || args.len() > max)
                {
                    let name = self
                        .ctx
                        .method(*method)
                        .map_or("method", |m| m.name.as_str());
                    self.diags.push((
                        stmt.span,
                        format!(
                            "wrong number of arguments (method '{name}' expects between {min} and {max}, got {})",
                            args.len()
                        ),
                    ));
                }
                if let Some(m) = self.ctx.method(*method)
                    && outs.len() > m.returns.len()
                {
                    self.diags.push((
                        stmt.span,
                        format!(
                            "too many out-arguments for method '{}' (expected at most {}, got {})",
                            m.name,
                            m.returns.len(),
                            outs.len()
                        ),
                    ));
                }
                for o in outs {
                    check_assign_lhs(self.ctx, self.meta, self.bctx, o, None, self.diags);
                }
            }
            TypedStmtKind::ConstructorDivider => self.bctx.in_first_division.set(false),
            _ => {}
        }
        walk_stmt(self, stmt);
    }
}

fn check_resolved_stmts(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    meta: &ValidationMeta,
    diags: &mut Vec<(Span, String)>,
) {
    let empty_bctx = BodyContext {
        in_first_division: Cell::new(false),
        pure_lambda_locals: HashSet::new(),
    };
    let mut empty_validator = StmtHirValidator {
        ctx,
        meta,
        bctx: &empty_bctx,
        diags,
    };
    for st in &ctx.program.subsets {
        if !is_inc(pending, st.span) {
            empty_validator.visit_expr(&st.constraint);
        }
    }
    for nt in &ctx.program.newtypes {
        if !is_inc(pending, nt.span)
            && let Some(c) = &nt.constraint
        {
            empty_validator.visit_expr(c);
        }
    }
    for c in &ctx.program.consts {
        if !c.is_included
            && !is_inc(pending, c.span)
            && let Some(init) = &c.init
        {
            empty_validator.visit_expr(init);
        }
    }
    for f in &ctx.program.functions {
        if f.is_included || is_inc(pending, f.span) {
            continue;
        }
        let pure_lambda_locals = f.by_method.as_deref().map_or_else(HashSet::new, |stmts| {
            collect_pure_lambda_locals(stmts, meta)
        });
        let bctx = BodyContext {
            in_first_division: Cell::new(false),
            pure_lambda_locals,
        };
        let mut validator = StmtHirValidator {
            ctx,
            meta,
            bctx: &bctx,
            diags,
        };
        for cl in f.requires.iter().chain(&f.ensures) {
            validator.visit_expr(&cl.expr);
        }
        for r in &f.reads {
            validator.visit_expr(r);
        }
        for dec in &f.decreases {
            validator.visit_decreases(dec);
        }
        if let Some(body) = &f.body {
            validator.visit_expr(body);
        }
        if let Some(stmts) = &f.by_method {
            for s in stmts {
                validator.visit_stmt(s);
            }
        }
    }
    for m in &ctx.program.methods {
        if m.is_included || is_inc(pending, m.span) {
            continue;
        }
        let pure_lambda_locals = m.body.as_deref().map_or_else(HashSet::new, |stmts| {
            collect_pure_lambda_locals(stmts, meta)
        });
        let bctx = BodyContext {
            in_first_division: Cell::new(m.kind == MethodKind::Constructor),
            pure_lambda_locals,
        };
        let mut validator = StmtHirValidator {
            ctx,
            meta,
            bctx: &bctx,
            diags,
        };
        for cl in m.requires.iter().chain(&m.ensures) {
            validator.visit_expr(&cl.expr);
        }
        for dec in &m.decreases {
            validator.visit_decreases(dec);
        }
        if let Some(stmts) = &m.body {
            for s in stmts {
                validator.visit_stmt(s);
            }
        }
    }
}

fn check_assign_lhs(
    ctx: &ResolverCtx,
    meta: &ValidationMeta,
    bctx: &BodyContext,
    lhs: &TypedAssignLhs,
    rhs_expr: Option<&TypedExpr>,
    diags: &mut Vec<(Span, String)>,
) {
    match lhs {
        TypedAssignLhs::Field {
            receiver,
            field,
            span,
            ..
        } => {
            if !is_mutable_member_on_ty(
                ctx,
                &receiver.ty,
                field,
                bctx.in_first_division.get() && matches!(receiver.kind, TypedExprKind::This),
            ) {
                diags.push((
                    *span,
                    "LHS of assignment must denote a mutable field".to_owned(),
                ));
                return;
            }
            let rhs_ty = rhs_expr.map_or_else(|| lhs.ty(), |e| &e.ty);
            if rhs_has_forbidden_general_arrow(rhs_expr, rhs_ty, meta, &bctx.pure_lambda_locals) {
                diags.push((
                    *span,
                    "To prevent the creation of non-terminating functions, storing functions with read effects into an object's fields is not allowed".to_owned(),
                ));
            } else if ty_contains_arrow_with_ref(rhs_ty) {
                diags.push((
                    *span,
                    "To prevent the creation of non-terminating functions, storing functions into an object's fields is not allowed".to_owned(),
                ));
            }
        }
        TypedAssignLhs::Index { receiver, span, .. } => {
            if matches!(receiver.ty.unwrap_subset_base(), Ty::Array { .. }) {
                let rhs_ty = rhs_expr.map_or_else(|| lhs.ty(), |e| &e.ty);
                if rhs_has_forbidden_general_arrow(rhs_expr, rhs_ty, meta, &bctx.pure_lambda_locals)
                {
                    diags.push((
                        *span,
                        "To prevent the creation of non-terminating functions, storing functions with read effects into heap memory locations is not allowed".to_owned(),
                    ));
                }
            }
        }
        TypedAssignLhs::Local(..) => {}
    }
}

#[allow(clippy::too_many_lines)]
fn collect_pure_lambda_locals(stmts: &[TypedStmt], meta: &ValidationMeta) -> HashSet<LocalId> {
    fn visit_stmts<'a>(
        stmts: &'a [TypedStmt],
        candidates: &mut Vec<(LocalId, &'a TypedExpr)>,
        poisoned: &mut HashSet<LocalId>,
    ) {
        for s in stmts {
            match &s.kind {
                TypedStmtKind::Block(inner) | TypedStmtKind::Opaque { body: inner, .. } => {
                    visit_stmts(inner, candidates, poisoned);
                }
                TypedStmtKind::Label { stmt: inner, .. } => {
                    visit_stmts(std::slice::from_ref(inner.as_ref()), candidates, poisoned);
                }
                TypedStmtKind::If {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    visit_stmts(then_branch, candidates, poisoned);
                    if let Some(eb) = else_branch {
                        visit_stmts(std::slice::from_ref(eb.as_ref()), candidates, poisoned);
                    }
                }
                TypedStmtKind::IfCase { cases } => {
                    for (_, b, _) in cases {
                        visit_stmts(b, candidates, poisoned);
                    }
                }
                TypedStmtKind::While { body: Some(b), .. }
                | TypedStmtKind::For { body: Some(b), .. }
                | TypedStmtKind::Forall { body: Some(b), .. } => {
                    visit_stmts(b, candidates, poisoned);
                }
                TypedStmtKind::Match { cases, .. } => {
                    for c in cases {
                        visit_stmts(&c.body, candidates, poisoned);
                    }
                }
                TypedStmtKind::VarDecl { vars, init } => {
                    if let Some(TypedVarInit::Assign(rhs)) = init {
                        for (idx, v) in vars.iter().enumerate() {
                            if let Some(TypedAssignRhs::Expr(e)) = rhs.get(idx) {
                                candidates.push((v.id, e));
                            } else {
                                poisoned.insert(v.id);
                            }
                        }
                    } else {
                        for v in vars {
                            poisoned.insert(v.id);
                        }
                    }
                }
                TypedStmtKind::Assign { lhs, rhs } => {
                    for (idx, l) in lhs.iter().enumerate() {
                        if let TypedAssignLhs::Local(id, _, _, _) = l {
                            if let Some(TypedAssignRhs::Expr(e)) = rhs.get(idx) {
                                candidates.push((*id, e));
                            } else {
                                poisoned.insert(*id);
                            }
                        }
                    }
                }
                TypedStmtKind::AssignSuchThat { lhs, .. } => {
                    for l in lhs {
                        if let TypedAssignLhs::Local(id, _, _, _) = l {
                            poisoned.insert(*id);
                        }
                    }
                }
                TypedStmtKind::MethodCall { outs, .. } => {
                    for o in outs {
                        if let TypedAssignLhs::Local(id, _, _, _) = o {
                            poisoned.insert(*id);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let mut candidates = Vec::new();
    let mut poisoned = HashSet::new();
    visit_stmts(stmts, &mut candidates, &mut poisoned);

    let mut pure = HashSet::new();
    loop {
        let mut changed = false;
        for &(id, expr) in &candidates {
            if !poisoned.contains(&id)
                && !pure.contains(&id)
                && is_pure_lambda_ctor_tree(expr, meta, &pure)
            {
                pure.insert(id);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for (id, expr) in &candidates {
        if !is_pure_lambda_ctor_tree(expr, meta, &pure) {
            pure.remove(id);
        }
    }
    pure
}

fn rhs_has_forbidden_general_arrow(
    rhs_expr: Option<&TypedExpr>,
    rhs_ty: &Ty,
    meta: &ValidationMeta,
    pure_lambda_locals: &HashSet<LocalId>,
) -> bool {
    if !ty_contains_general_arrow(rhs_ty) {
        return false;
    }
    if let Some(expr) = rhs_expr
        && is_pure_lambda_ctor_tree(expr, meta, pure_lambda_locals)
    {
        return false;
    }
    true
}

fn is_pure_lambda_ctor_tree(
    expr: &TypedExpr,
    meta: &ValidationMeta,
    pure_lambda_locals: &HashSet<LocalId>,
) -> bool {
    match &expr.kind {
        TypedExprKind::Lambda { .. } => !meta.lambdas_with_reads.contains(&expr.span),
        TypedExprKind::Local(id, _) => pure_lambda_locals.contains(id),
        TypedExprKind::DatatypeCtor { args, .. } | TypedExprKind::Tuple(args) => {
            args.iter().all(|a| {
                !ty_contains_general_arrow(&a.ty)
                    || is_pure_lambda_ctor_tree(a, meta, pure_lambda_locals)
            })
        }
        _ => false,
    }
}

fn is_mutable_member_on_ty(
    ctx: &ResolverCtx,
    rec_ty: &Ty,
    member: &str,
    allow_const: bool,
) -> bool {
    let base = rec_ty.unwrap_subset_base();
    match base {
        Ty::Class { id, .. } => {
            if let Some(c) = ctx.class_decl(*id) {
                if c.fields.iter().any(|f| f.name == member) {
                    return true;
                }
                if allow_const && has_unset_const_named(ctx, &c.consts, member) {
                    return true;
                }
                if c.functions
                    .iter()
                    .any(|&fid| ctx.function(fid).is_some_and(|f| f.name == member))
                    || c.methods
                        .iter()
                        .any(|&mid| ctx.method(mid).is_some_and(|m| m.name == member))
                    || has_const_named(ctx, &c.consts, member)
                {
                    return false;
                }
                let mut visited = HashSet::new();
                visited.insert(*id);
                return extends_has_mutable_field(
                    ctx,
                    &c.extends,
                    member,
                    allow_const,
                    &mut visited,
                );
            }
            true
        }
        Ty::Trait { id, .. } => {
            if let Some(t) = ctx.trait_decl(*id) {
                if t.fields.iter().any(|f| f.name == member) {
                    return true;
                }
                if allow_const && has_unset_const_named(ctx, &t.consts, member) {
                    return true;
                }
                let mut visited = HashSet::new();
                visited.insert(*id);
                return extends_has_mutable_field(
                    ctx,
                    &t.extends,
                    member,
                    allow_const,
                    &mut visited,
                );
            }
            true
        }
        _ => true,
    }
}

fn has_const_named(ctx: &ResolverCtx, consts: &[DefId], name: &str) -> bool {
    consts
        .iter()
        .any(|&cid| ctx.const_decl(cid).is_some_and(|c| c.name == name))
}

/// Whether `consts` has an instance const `name` without a definition, which a constructor sets.
fn has_unset_const_named(ctx: &ResolverCtx, consts: &[DefId], name: &str) -> bool {
    consts.iter().any(|&cid| {
        ctx.const_decl(cid)
            .is_some_and(|c| c.name == name && !c.is_static && c.init.is_none())
    })
}

fn extends_has_mutable_field(
    ctx: &ResolverCtx,
    extends: &[Ty],
    member: &str,
    allow_const: bool,
    visited: &mut HashSet<DefId>,
) -> bool {
    for ext in extends {
        if let Ty::Trait { id, .. } = ext.unwrap_subset_base() {
            if !visited.insert(*id) {
                continue;
            }
            if let Some(t) = ctx.trait_decl(*id)
                && (t.fields.iter().any(|f| f.name == member)
                    || (allow_const && has_unset_const_named(ctx, &t.consts, member))
                    || extends_has_mutable_field(ctx, &t.extends, member, allow_const, visited))
            {
                return true;
            }
        }
    }
    false
}

fn ty_contains_general_arrow(ty: &Ty) -> bool {
    match ty {
        Ty::Arrow { kind, params, ret } => {
            *kind == ArrowKind::Total
                || params.iter().any(ty_contains_general_arrow)
                || ty_contains_general_arrow(ret)
        }
        Ty::Seq(t)
        | Ty::Set(t)
        | Ty::ISet(t)
        | Ty::MultiSet(t)
        | Ty::Ghost(t)
        | Ty::Newtype { base: t, .. } => ty_contains_general_arrow(t),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            ty_contains_general_arrow(k) || ty_contains_general_arrow(v)
        }
        Ty::Tuple(elems) => elems.iter().any(ty_contains_general_arrow),
        Ty::Datatype { args, .. } | Ty::Opaque { args, .. } => {
            args.iter().any(ty_contains_general_arrow)
        }
        Ty::Subset { base, args, .. } => {
            ty_contains_general_arrow(base) || args.iter().any(ty_contains_general_arrow)
        }
        _ => false,
    }
}

fn ty_contains_arrow_with_ref(ty: &Ty) -> bool {
    match ty {
        Ty::Arrow { params, ret, .. } => {
            params.iter().any(ty_contains_ref_value) || ty_contains_arrow_with_ref(ret)
        }
        Ty::Seq(t)
        | Ty::Set(t)
        | Ty::ISet(t)
        | Ty::MultiSet(t)
        | Ty::Ghost(t)
        | Ty::Newtype { base: t, .. } => ty_contains_arrow_with_ref(t),
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            ty_contains_arrow_with_ref(k) || ty_contains_arrow_with_ref(v)
        }
        Ty::Tuple(elems) => elems.iter().any(ty_contains_arrow_with_ref),
        Ty::Datatype { args, .. } | Ty::Opaque { args, .. } => {
            args.iter().any(ty_contains_arrow_with_ref)
        }
        Ty::Subset { base, args, .. } => {
            ty_contains_arrow_with_ref(base) || args.iter().any(ty_contains_arrow_with_ref)
        }
        _ => false,
    }
}

fn ty_contains_ref_value(ty: &Ty) -> bool {
    match ty {
        Ty::Class { .. } | Ty::Trait { .. } | Ty::Object { .. } | Ty::Array { .. } => true,
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) | Ty::Newtype { base: t, .. } => {
            ty_contains_ref_value(t)
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => ty_contains_ref_value(k) || ty_contains_ref_value(v),
        Ty::Tuple(elems) => elems.iter().any(ty_contains_ref_value),
        Ty::Datatype { args, .. } | Ty::Opaque { args, .. } => {
            args.iter().any(ty_contains_ref_value)
        }
        Ty::Subset { base, args, .. } => {
            ty_contains_ref_value(base) || args.iter().any(ty_contains_ref_value)
        }
        Ty::Arrow { params, ret, .. } => {
            params.iter().any(ty_contains_ref_value) || ty_contains_ref_value(ret)
        }
        _ => false,
    }
}

fn check_ast_extract_counts(pending: &PendingUnits, diags: &mut Vec<(Span, String)>) {
    for pm in &pending.methods {
        if is_inc(pending, pm.decl.span) {
            continue;
        }
        if let Some(body) = &pm.decl.body {
            walk_ast_extract_stmts(&body.stmts, diags);
        }
    }
    for pf in &pending.functions {
        if is_inc(pending, pf.decl.span) {
            continue;
        }
        if let Some(body) = &pf.decl.by_method {
            walk_ast_extract_stmts(&body.stmts, diags);
        }
    }
}

fn check_expect_arity(
    lhs_len: usize,
    rhs: &[AssignRhs],
    span: Span,
    diags: &mut Vec<(Span, String)>,
) {
    let has_expect = rhs.iter().any(|r| matches!(r, AssignRhs::Expect { .. }));
    if has_expect && ((lhs_len == 0 && rhs.len() > 1) || (lhs_len > 1 && rhs.len() == 1)) {
        diags.push((
            span,
            format!(
                "number of lhs ({lhs_len}) must match number of rhs ({})",
                rhs.len()
            ),
        ));
    }
}

fn walk_ast_extract_stmts(stmts: &[Stmt], diags: &mut Vec<(Span, String)>) {
    for s in stmts {
        match s {
            Stmt::VarDecl {
                vars,
                init: Some(VarInit::Assign(rhs)),
                span,
                ..
            } => {
                check_expect_arity(vars.len(), rhs, *span, diags);
                for r in rhs {
                    if let AssignRhs::Expr(Expr::StmtExpr { stmt, .. }) = r {
                        walk_ast_extract_stmts(std::slice::from_ref(stmt.as_ref()), diags);
                    }
                }
            }
            Stmt::Assign { lhs, rhs, span } => {
                check_expect_arity(lhs.len(), rhs, *span, diags);
            }
            Stmt::Block(b)
            | Stmt::While { body: Some(b), .. }
            | Stmt::For { body: Some(b), .. }
            | Stmt::Forall { body: Some(b), .. }
            | Stmt::Opaque { body: b, .. }
            | Stmt::Assert {
                by_block: Some(b), ..
            } => walk_ast_extract_stmts(&b.stmts, diags),
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                walk_ast_extract_stmts(&then_branch.stmts, diags);
                if let Some(eb) = else_branch {
                    walk_ast_extract_stmts(std::slice::from_ref(eb.as_ref()), diags);
                }
            }
            Stmt::IfCase { cases, .. } => {
                for c in cases {
                    walk_ast_extract_stmts(&c.2, diags);
                }
            }
            Stmt::Match { cases, .. } => {
                for c in cases {
                    walk_ast_extract_stmts(&c.body, diags);
                }
            }
            Stmt::Label { stmt: inner, .. } => {
                walk_ast_extract_stmts(std::slice::from_ref(inner.as_ref()), diags);
            }
            _ => {}
        }
    }
}

fn check_enforce_determinism_classes(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) {
    if !opts.enforce_determinism {
        return;
    }
    for pc in &pending.classes {
        if is_inc(pending, pc.decl.span) || pc.fields.is_empty() {
            continue;
        }
        let has_ctor = ctx.class_decl(pc.id).is_some_and(|c| {
            c.methods.iter().any(|&mid| {
                ctx.method(mid)
                    .is_some_and(|m| m.kind == MethodKind::Constructor)
            })
        });
        if !has_ctor {
            diags.push((
                pc.decl.span,
                "since fields are initialized arbitrarily, constructor-less classes are forbidden by the --enforce-determinism option".to_owned(),
            ));
        }
    }
}

#[derive(Default)]
struct FlowLabels {
    all: HashSet<String>,
    breakable: HashSet<String>,
    loops: HashSet<String>,
}

fn stmt_is_loop(mut stmt: &Stmt) -> bool {
    while let Stmt::Label { stmt: inner, .. } = stmt {
        stmt = inner;
    }
    matches!(stmt, Stmt::While { .. } | Stmt::For { .. })
}

fn check_ast_flow_and_tests(
    pending: &PendingUnits,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) {
    for pm in &pending.methods {
        if is_inc(pending, pm.decl.span) {
            continue;
        }
        if has_attr(&pm.decl.attrs, "test") && !pm.decl.params.is_empty() {
            diags.push((
                pm.decl.span,
                "Methods with the :test attribute may not have input arguments".to_owned(),
            ));
        }
        if let Some(body) = &pm.decl.body {
            let mut labels = FlowLabels::default();
            check_ast_stmts_flow(
                &body.stmts,
                0,
                &mut labels,
                !pm.decl.returns.is_empty(),
                pm.decl.is_ghost,
                opts,
                diags,
            );
        }
    }
    for pf in &pending.functions {
        if is_inc(pending, pf.decl.span) {
            continue;
        }
        if let Some(body) = &pf.decl.body {
            let req_labels: HashSet<String> = pf
                .decl
                .specs
                .iter()
                .filter_map(|s| match s {
                    SpecClause::Requires { label: Some(l), .. } => Some(l.name.clone()),
                    _ => None,
                })
                .collect();
            let mut labels = FlowLabels {
                all: req_labels,
                ..FlowLabels::default()
            };
            check_ast_expr_assert_labels(body, &mut labels, opts, diags);
        }
        if let Some(bm) = &pf.decl.by_method {
            let mut labels = FlowLabels::default();
            check_ast_stmts_flow(&bm.stmts, 0, &mut labels, true, false, opts, diags);
        }
    }
}

fn check_assign_rhs_flow(
    rhs: &[AssignRhs],
    span: Span,
    in_ghost: bool,
    has_out_params: bool,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) {
    for r in rhs {
        match r {
            AssignRhs::Havoc(sp) if opts.enforce_determinism && !in_ghost => {
                diags.push((
                    *sp,
                    "nondeterministic assignment forbidden by the --enforce-determinism option"
                        .to_owned(),
                ));
            }
            AssignRhs::BindOrReturn(_) if !has_out_params => {
                diags.push((
                    span,
                    "A method containing a :- statement must have an out-parameter".to_owned(),
                ));
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_lines)]
fn check_ast_stmts_flow(
    stmts: &[Stmt],
    loop_depth: usize,
    labels: &mut FlowLabels,
    has_out_params: bool,
    in_ghost: bool,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) {
    let mut local_assert_labels = Vec::new();
    for s in stmts {
        match s {
            Stmt::Block(b) => check_ast_stmts_flow(
                &b.stmts,
                loop_depth,
                labels,
                has_out_params,
                in_ghost,
                opts,
                diags,
            ),
            Stmt::Break {
                label: None,
                count,
                span,
            } => {
                if loop_depth == 0 {
                    diags.push((
                        *span,
                        "a non-labeled 'break' statement is allowed only in loops".to_owned(),
                    ));
                } else if loop_depth < *count {
                    diags.push((
                        *span,
                        format!(
                            "a 'break' statement is allowed only in contexts with {count} enclosing loops, but the current context only has {loop_depth}"
                        ),
                    ));
                }
            }
            Stmt::Break {
                label: Some(lbl),
                span,
                ..
            } => {
                if !labels.breakable.contains(&lbl.name) {
                    diags.push((
                        *span,
                        format!("break label is undefined or not in scope: {}", lbl.name),
                    ));
                }
            }
            Stmt::Continue {
                label: None,
                count,
                span,
            } => {
                if loop_depth == 0 {
                    diags.push((
                        *span,
                        "a non-labeled 'continue' statement is allowed only in loops".to_owned(),
                    ));
                } else if loop_depth < *count {
                    diags.push((
                        *span,
                        format!(
                            "a 'continue' statement is allowed only in contexts with {count} enclosing loops, but the current context only has {loop_depth}"
                        ),
                    ));
                }
            }
            Stmt::Continue {
                label: Some(lbl),
                span,
                ..
            } => {
                if !labels.breakable.contains(&lbl.name) {
                    diags.push((
                        *span,
                        format!("continue label is undefined or not in scope: {}", lbl.name),
                    ));
                } else if !labels.loops.contains(&lbl.name) {
                    diags.push((
                        *span,
                        format!("continue label must designate a loop: {}", lbl.name),
                    ));
                }
            }
            Stmt::Label { label, stmt, span } => {
                let inserted_all = labels.all.insert(label.name.clone());
                if !inserted_all {
                    diags.push((
                        *span,
                        format!("label shadows a dominating label: {}", label.name),
                    ));
                }
                let inserted_break = labels.breakable.insert(label.name.clone());
                let is_loop = stmt_is_loop(stmt);
                let inserted_loop = is_loop && labels.loops.insert(label.name.clone());
                check_ast_stmts_flow(
                    std::slice::from_ref(stmt.as_ref()),
                    loop_depth,
                    labels,
                    has_out_params,
                    in_ghost,
                    opts,
                    diags,
                );
                if inserted_loop {
                    labels.loops.remove(&label.name);
                }
                if inserted_break {
                    labels.breakable.remove(&label.name);
                }
                if inserted_all {
                    labels.all.remove(&label.name);
                }
            }
            Stmt::Assert {
                label,
                by_block,
                span,
                ..
            } => {
                if let Some(lbl) = label {
                    if labels.all.insert(lbl.name.clone()) {
                        local_assert_labels.push(lbl.name.clone());
                    } else {
                        diags.push((
                            *span,
                            format!("assert label shadows a dominating label: {}", lbl.name),
                        ));
                    }
                }
                if let Some(b) = by_block {
                    let mut inner_labels = FlowLabels {
                        all: labels.all.clone(),
                        ..FlowLabels::default()
                    };
                    check_ast_stmts_flow(
                        &b.stmts,
                        0,
                        &mut inner_labels,
                        has_out_params,
                        true,
                        opts,
                        diags,
                    );
                }
            }
            Stmt::While { body: Some(b), .. } | Stmt::For { body: Some(b), .. } => {
                check_ast_stmts_flow(
                    &b.stmts,
                    loop_depth + 1,
                    labels,
                    has_out_params,
                    in_ghost,
                    opts,
                    diags,
                );
            }
            Stmt::If {
                cond,
                then_branch,
                else_branch,
                span,
                ..
            } => {
                if opts.enforce_determinism && !in_ghost && cond.is_none() {
                    diags.push((
                        *span,
                        "nondeterministic if statement forbidden by the --enforce-determinism option"
                            .to_owned(),
                    ));
                }
                check_ast_stmts_flow(
                    &then_branch.stmts,
                    loop_depth,
                    labels,
                    has_out_params,
                    in_ghost,
                    opts,
                    diags,
                );
                if let Some(eb) = else_branch {
                    check_ast_stmts_flow(
                        std::slice::from_ref(eb.as_ref()),
                        loop_depth,
                        labels,
                        has_out_params,
                        in_ghost,
                        opts,
                        diags,
                    );
                }
            }
            Stmt::IfCase { cases, .. } => {
                for (_, _, body, _) in cases {
                    check_ast_stmts_flow(
                        body,
                        loop_depth,
                        labels,
                        has_out_params,
                        in_ghost,
                        opts,
                        diags,
                    );
                }
            }
            Stmt::CallOrExpr {
                by_block: Some(b), ..
            } => {
                let mut inner_labels = FlowLabels {
                    all: labels.all.clone(),
                    ..FlowLabels::default()
                };
                check_ast_stmts_flow(
                    &b.stmts,
                    0,
                    &mut inner_labels,
                    has_out_params,
                    true,
                    opts,
                    diags,
                );
            }
            Stmt::Match { cases, .. } => {
                for c in cases {
                    check_ast_stmts_flow(
                        &c.body,
                        loop_depth,
                        labels,
                        has_out_params,
                        in_ghost,
                        opts,
                        diags,
                    );
                }
            }
            Stmt::VarDecl {
                is_ghost,
                init,
                span,
                ..
            } => {
                let eff_ghost = in_ghost || *is_ghost;
                if let Some(init) = init {
                    match init {
                        VarInit::SuchThat { .. } => {
                            if opts.enforce_determinism && !eff_ghost {
                                diags.push((
                                    *span,
                                    "nondeterministic assignment forbidden by the --enforce-determinism option".to_owned(),
                                ));
                            }
                        }
                        VarInit::Assign(rhs) => {
                            check_assign_rhs_flow(
                                rhs,
                                *span,
                                eff_ghost,
                                has_out_params,
                                opts,
                                diags,
                            );
                        }
                    }
                }
            }
            Stmt::Assign { rhs, span, .. } => {
                check_assign_rhs_flow(rhs, *span, in_ghost, has_out_params, opts, diags);
            }
            Stmt::AssignSuchThat { span, .. } if opts.enforce_determinism && !in_ghost => {
                diags.push((
                    *span,
                    "nondeterministic assignment forbidden by the --enforce-determinism option"
                        .to_owned(),
                ));
            }
            _ => {}
        }
    }
    for l in local_assert_labels {
        labels.all.remove(&l);
    }
}

#[allow(clippy::too_many_lines)]
fn check_ast_expr_assert_labels(
    expr: &Expr,
    labels: &mut FlowLabels,
    opts: &DafnyOptions,
    diags: &mut Vec<(Span, String)>,
) {
    match expr {
        Expr::StmtExpr {
            stmt, expr: inner, ..
        } => {
            let mut added_lbl = None;
            if let Stmt::Assert {
                label,
                by_block,
                span,
                ..
            } = stmt.as_ref()
            {
                if let Some(lbl) = label {
                    if labels.all.insert(lbl.name.clone()) {
                        added_lbl = Some(lbl.name.clone());
                    } else {
                        diags.push((
                            *span,
                            format!("assert label shadows a dominating label: {}", lbl.name),
                        ));
                    }
                }
                if let Some(b) = by_block {
                    let mut inner_labels = FlowLabels {
                        all: labels.all.clone(),
                        ..FlowLabels::default()
                    };
                    check_ast_stmts_flow(&b.stmts, 0, &mut inner_labels, true, true, opts, diags);
                }
            } else {
                check_ast_stmts_flow(
                    std::slice::from_ref(stmt.as_ref()),
                    0,
                    labels,
                    true,
                    true,
                    opts,
                    diags,
                );
            }
            check_ast_expr_assert_labels(inner, labels, opts, diags);
            if let Some(l) = added_lbl {
                labels.all.remove(&l);
            }
        }
        Expr::Paren(e, _)
        | Expr::Ghost(e, _)
        | Expr::Cardinality(e, _)
        | Expr::Unary { expr: e, .. }
        | Expr::As { expr: e, .. }
        | Expr::Is { expr: e, .. }
        | Expr::Member { receiver: e, .. }
        | Expr::TupleIndex { receiver: e, .. }
        | Expr::Old { expr: e, .. }
        | Expr::Fresh { expr: e, .. }
        | Expr::Allocated(e, _)
        | Expr::NamedArg { value: e, .. } => {
            check_ast_expr_assert_labels(e, labels, opts, diags);
        }
        Expr::Binary { left, right, .. } => {
            check_ast_expr_assert_labels(left, labels, opts, diags);
            check_ast_expr_assert_labels(right, labels, opts, diags);
        }
        Expr::ChainedRel { first, ops, .. } => {
            check_ast_expr_assert_labels(first, labels, opts, diags);
            for (_, e) in ops {
                check_ast_expr_assert_labels(e, labels, opts, diags);
            }
        }
        Expr::Tuple(es, _)
        | Expr::SeqDisplay(es, _)
        | Expr::SetDisplay { elems: es, .. }
        | Expr::MultisetDisplay { elems: es, .. } => {
            for e in es {
                check_ast_expr_assert_labels(e, labels, opts, diags);
            }
        }
        Expr::SeqComprehension { len, init, .. } => {
            check_ast_expr_assert_labels(len, labels, opts, diags);
            check_ast_expr_assert_labels(init, labels, opts, diags);
        }
        Expr::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                check_ast_expr_assert_labels(k, labels, opts, diags);
                check_ast_expr_assert_labels(v, labels, opts, diags);
            }
        }
        Expr::SetComprehension {
            range,
            term,
            map_val,
            ..
        } => {
            if let Some(r) = range {
                check_ast_expr_assert_labels(r, labels, opts, diags);
            }
            if let Some(t) = term {
                check_ast_expr_assert_labels(t, labels, opts, diags);
            }
            if let Some(v) = map_val {
                check_ast_expr_assert_labels(v, labels, opts, diags);
            }
        }
        Expr::Call { callee, args, .. } | Expr::Apply { callee, args, .. } => {
            check_ast_expr_assert_labels(callee, labels, opts, diags);
            for a in args {
                check_ast_expr_assert_labels(a, labels, opts, diags);
            }
        }
        Expr::Index {
            receiver, indices, ..
        } => {
            check_ast_expr_assert_labels(receiver, labels, opts, diags);
            for idx in indices {
                check_ast_expr_assert_labels(idx, labels, opts, diags);
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
            ..
        } => {
            check_ast_expr_assert_labels(cond, labels, opts, diags);
            check_ast_expr_assert_labels(then_branch, labels, opts, diags);
            check_ast_expr_assert_labels(else_branch, labels, opts, diags);
        }
        Expr::Let { rhs, body, .. } => {
            for r in rhs {
                check_ast_expr_assert_labels(r, labels, opts, diags);
            }
            check_ast_expr_assert_labels(body, labels, opts, diags);
        }
        Expr::Match {
            scrutinee, cases, ..
        } => {
            check_ast_expr_assert_labels(scrutinee, labels, opts, diags);
            for c in cases {
                check_ast_expr_assert_labels(&c.body, labels, opts, diags);
            }
        }
        Expr::Quantifier { range, body, .. } => {
            if let Some(r) = range {
                check_ast_expr_assert_labels(r, labels, opts, diags);
            }
            check_ast_expr_assert_labels(body, labels, opts, diags);
        }
        Expr::Lambda { body, .. } => {
            check_ast_expr_assert_labels(body, labels, opts, diags);
        }
        _ => {}
    }
}

fn check_tail_recursion(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    diags: &mut Vec<(Span, String)>,
) {
    let mut ghost_methods = HashSet::new();
    for pm in &pending.methods {
        if pm.decl.is_ghost {
            ghost_methods.insert(pm.id);
        }
    }
    for pm in &pending.methods {
        if !is_inc(pending, pm.decl.span)
            && attr_is_true_flag(&pm.decl.attrs, "tailrecursion")
            && let Some(m) = ctx.method(pm.id)
            && let Some(body) = &m.body
        {
            let mut ghost_locals = HashSet::new();
            for p in &m.params {
                if p.is_ghost {
                    ghost_locals.insert(p.id);
                }
            }
            collect_ghost_locals(body, &mut ghost_locals);
            stmts_tail_call_ok(ctx, m.id, body, true, &ghost_methods, &ghost_locals, diags);
        }
    }
}

fn collect_ghost_locals(stmts: &[TypedStmt], out: &mut HashSet<LocalId>) {
    struct GhostLocalCollector<'a> {
        out: &'a mut HashSet<LocalId>,
    }
    impl HirVisitor for GhostLocalCollector<'_> {
        fn visit_stmt(&mut self, stmt: &TypedStmt) {
            if let TypedStmtKind::VarDecl { vars, .. } = &stmt.kind {
                for v in vars {
                    if v.is_ghost {
                        self.out.insert(v.id);
                    }
                }
            }
            walk_stmt(self, stmt);
        }
    }
    let mut collector = GhostLocalCollector { out };
    for s in stmts {
        collector.visit_stmt(s);
    }
}

fn stmts_tail_call_ok(
    ctx: &ResolverCtx,
    self_id: DefId,
    stmts: &[TypedStmt],
    in_tail: bool,
    ghost_methods: &HashSet<DefId>,
    ghost_locals: &HashSet<LocalId>,
    diags: &mut Vec<(Span, String)>,
) {
    for (idx, s) in stmts.iter().enumerate() {
        let rest_ghost = stmts
            .get(idx + 1..)
            .unwrap_or(&[])
            .iter()
            .all(|later| stmt_is_trivial_ghost(ctx, later, ghost_methods, ghost_locals));
        let cur_tail = in_tail && rest_ghost;
        match &s.kind {
            TypedStmtKind::Block(b) => {
                stmts_tail_call_ok(
                    ctx,
                    self_id,
                    b,
                    cur_tail,
                    ghost_methods,
                    ghost_locals,
                    diags,
                );
            }
            TypedStmtKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                stmts_tail_call_ok(
                    ctx,
                    self_id,
                    then_branch,
                    cur_tail,
                    ghost_methods,
                    ghost_locals,
                    diags,
                );
                if let Some(eb) = else_branch {
                    stmts_tail_call_ok(
                        ctx,
                        self_id,
                        std::slice::from_ref(eb.as_ref()),
                        cur_tail,
                        ghost_methods,
                        ghost_locals,
                        diags,
                    );
                }
            }
            TypedStmtKind::MethodCall { method, .. } if *method == self_id && !cur_tail => {
                diags.push((
                    s.span,
                    "this recursive call is not recognized as being tail recursive, because it is followed by non-ghost operations".to_owned(),
                ));
            }
            _ => {}
        }
    }
}

fn stmt_is_trivial_ghost(
    ctx: &ResolverCtx,
    s: &TypedStmt,
    ghost_methods: &HashSet<DefId>,
    ghost_locals: &HashSet<LocalId>,
) -> bool {
    match &s.kind {
        TypedStmtKind::Assert { .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Opaque { .. } => true,
        TypedStmtKind::Block(inner) => inner
            .iter()
            .all(|sub| stmt_is_trivial_ghost(ctx, sub, ghost_methods, ghost_locals)),
        TypedStmtKind::Label { stmt: inner, .. } => {
            stmt_is_trivial_ghost(ctx, inner, ghost_methods, ghost_locals)
        }
        TypedStmtKind::VarDecl { vars, .. } => vars.iter().all(|v| v.is_ghost),
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            then_branch
                .iter()
                .all(|sub| stmt_is_trivial_ghost(ctx, sub, ghost_methods, ghost_locals))
                && else_branch
                    .as_ref()
                    .is_none_or(|eb| stmt_is_trivial_ghost(ctx, eb, ghost_methods, ghost_locals))
        }
        TypedStmtKind::While { body, .. } => body.as_ref().is_none_or(|b| {
            b.iter()
                .all(|sub| stmt_is_trivial_ghost(ctx, sub, ghost_methods, ghost_locals))
        }),
        TypedStmtKind::MethodCall { method, .. } => {
            ghost_methods.contains(method)
                || ctx.method(*method).is_some_and(|m| {
                    matches!(
                        m.kind,
                        MethodKind::Lemma
                            | MethodKind::LeastLemma
                            | MethodKind::GreatestLemma
                            | MethodKind::TwostateLemma
                    )
                })
        }
        TypedStmtKind::Assign { lhs, .. } => lhs
            .iter()
            .all(|l| matches!(l, TypedAssignLhs::Local(id, ..) if ghost_locals.contains(id))),
        _ => false,
    }
}

fn validate_skeleton_and_loop_decreases(
    ctx: &ResolverCtx,
    pending: &PendingUnits,
    diags: &mut Vec<(Span, String)>,
) {
    for pm in &pending.methods {
        if !is_inc(pending, pm.decl.span)
            && !pm.decl.is_refining
            && let Some(body) = &pm.decl.body
        {
            check_unmerged_skeletons(&body.stmts, diags);
        }
    }
    for m in &ctx.program.methods {
        if is_inc(pending, m.span) {
            continue;
        }
        let method_has_star = m
            .decreases
            .iter()
            .any(|d| matches!(d, TypedDecreases::Star(_)));
        if let Some(body) = &m.body {
            check_loop_decreases(body, method_has_star, diags);
        }
    }
    for f in &ctx.program.functions {
        if !f.is_included
            && !is_inc(pending, f.span)
            && let Some(body) = &f.by_method
        {
            check_loop_decreases(body, false, diags);
        }
    }
    for c in &ctx.program.classes {
        if !is_inc(pending, c.span)
            && let Some(body) = &c.iterator_body
        {
            check_loop_decreases(body, false, diags);
        }
    }
}

fn check_unmerged_skeletons(stmts: &[Stmt], diags: &mut Vec<(Span, String)>) {
    for s in stmts {
        match s {
            Stmt::Skeleton(sp) => {
                diags.push((
                    *sp,
                    "skeleton statements are allowed only in refining methods".to_owned(),
                ));
            }
            Stmt::Block(b)
            | Stmt::While { body: Some(b), .. }
            | Stmt::For { body: Some(b), .. } => {
                check_unmerged_skeletons(&b.stmts, diags);
            }
            Stmt::If {
                then_branch,
                else_branch,
                ..
            } => {
                check_unmerged_skeletons(&then_branch.stmts, diags);
                if let Some(eb) = else_branch {
                    check_unmerged_skeletons(std::slice::from_ref(eb.as_ref()), diags);
                }
            }
            _ => {}
        }
    }
}

fn check_loop_decreases(stmts: &[TypedStmt], may_diverge: bool, diags: &mut Vec<(Span, String)>) {
    struct LoopDecreasesChecker<'a> {
        may_diverge: bool,
        diags: &'a mut Vec<(Span, String)>,
    }
    impl HirVisitor for LoopDecreasesChecker<'_> {
        fn visit_stmt(&mut self, stmt: &TypedStmt) {
            if let TypedStmtKind::While { decreases, .. } | TypedStmtKind::For { decreases, .. } =
                &stmt.kind
            {
                if let TypedStmtKind::For { end: Some(_), .. } = &stmt.kind
                    && let Some(first) = decreases.first()
                {
                    let sp = match first {
                        TypedDecreases::Star(sp) => *sp,
                        TypedDecreases::Expr(e) => e.origin(),
                    };
                    self.diags.push((
                        sp,
                        "a 'for' loop is allowed an explicit 'decreases' clause only if the end-expression is '*'".to_owned(),
                    ));
                }
                let endless_for = match &stmt.kind {
                    TypedStmtKind::For { end: None, .. } if decreases.is_empty() => Some(stmt.span),
                    _ => None,
                };
                let stars = decreases.iter().filter_map(|d| match d {
                    TypedDecreases::Star(sp) => Some(*sp),
                    TypedDecreases::Expr(_) => None,
                });
                if !self.may_diverge {
                    for sp in stars.chain(endless_for) {
                        self.diags.push((
                            sp,
                            "a possibly infinite loop is allowed only if the enclosing method is declared (with 'decreases *') to be possibly non-terminating".to_owned(),
                        ));
                    }
                }
            }
            walk_stmt(self, stmt);
        }
    }
    let mut checker = LoopDecreasesChecker { may_diverge, diags };
    for s in stmts {
        checker.visit_stmt(s);
    }
}

fn validate_refinement_modifications(ctx: &ResolverCtx, diags: &mut Vec<(Span, String)>) {
    if ctx.refined_method_info.is_empty() {
        return;
    }
    for m in &ctx.program.methods {
        let Some(info) = ctx.refined_method_info.get(&m.id) else {
            continue;
        };
        let Some(body) = &m.body else {
            continue;
        };
        check_refinement_stmts(ctx, info, body, diags);
    }
}

fn span_within(inner: Span, outer: Span) -> bool {
    inner.file == outer.file && inner.start >= outer.start && inner.end <= outer.end
}

fn check_refinement_lhs(
    info: &RefinedMethodInfo,
    lhs: &[TypedAssignLhs],
    diags: &mut Vec<(Span, String)>,
) {
    for l in lhs {
        match l {
            TypedAssignLhs::Local(_, name, _, sp) => {
                if info.parent_vars.contains(name) {
                    diags.push((
                        *sp,
                        format!(
                            "refinement method cannot assign to variable defined in parent module ('{name}')"
                        ),
                    ));
                }
            }
            TypedAssignLhs::Field {
                receiver,
                field,
                span,
                ..
            } => {
                if matches!(receiver.kind, TypedExprKind::This)
                    && info.parent_fields.contains(field)
                {
                    diags.push((
                        *span,
                        format!(
                            "refinement method cannot assign to a field defined in parent module ('{field}')"
                        ),
                    ));
                }
            }
            TypedAssignLhs::Index { span, .. } => {
                diags.push((
                    *span,
                    "new assignments in a refinement method can only assign to state that the module defines (which never includes array elements)".to_owned(),
                ));
            }
        }
    }
}

fn check_refinement_rhs_side_effects(
    ctx: &ResolverCtx,
    rhs: &[TypedAssignRhs],
    diags: &mut Vec<(Span, String)>,
) {
    for r in rhs {
        if let TypedAssignRhs::Expr(e) = r
            && let TypedExprKind::NewObject {
                ctor_id: Some(cid), ..
            } = &e.kind
            && let Some(ctor) = ctx.method(*cid)
            && ctor
                .modifies
                .iter()
                .any(|me| !matches!(me.kind, TypedExprKind::This))
        {
            diags.push((
                e.span,
                "assignment RHS in refinement method is not allowed to affect previously defined state"
                    .to_owned(),
            ));
        }
    }
}

fn check_refinement_stmts(
    ctx: &ResolverCtx,
    info: &RefinedMethodInfo,
    stmts: &[TypedStmt],
    diags: &mut Vec<(Span, String)>,
) {
    struct RefinementChecker<'a> {
        ctx: &'a ResolverCtx,
        info: &'a RefinedMethodInfo,
        diags: &'a mut Vec<(Span, String)>,
    }
    impl HirVisitor for RefinementChecker<'_> {
        fn visit_stmt(&mut self, stmt: &TypedStmt) {
            let in_child = span_within(stmt.span, self.info.child_own_body_span);
            if in_child {
                match &stmt.kind {
                    TypedStmtKind::Assign { lhs, rhs } => {
                        check_refinement_lhs(self.info, lhs, self.diags);
                        check_refinement_rhs_side_effects(self.ctx, rhs, self.diags);
                    }
                    TypedStmtKind::VarDecl {
                        init: Some(TypedVarInit::Assign(rhs)),
                        ..
                    } => {
                        check_refinement_rhs_side_effects(self.ctx, rhs, self.diags);
                    }
                    TypedStmtKind::MethodCall { outs, .. } => {
                        check_refinement_lhs(self.info, outs, self.diags);
                    }
                    _ => {}
                }
            }
            walk_stmt(self, stmt);
        }
    }
    let mut checker = RefinementChecker { ctx, info, diags };
    for s in stmts {
        checker.visit_stmt(s);
    }
}
