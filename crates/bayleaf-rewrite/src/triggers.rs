use std::collections::{HashMap, HashSet};

use bayleaf_core::Span;
use bayleaf_resolve::{
    LocalId, ResolvedProgram, Ty, TypedDecreases, TypedExpr, TypedExprKind, TypedStmt,
    TypedStmtKind, TypedVarInit, VarDeclHir,
};
use bayleaf_syntax::{BinOp, QuantKind, UnOp};

#[derive(Clone, Copy)]
struct QuantTriggerFlags {
    allow_matching_loop: bool,
    no_matching_loop_rewrite: bool,
}

struct TriggerCtx {
    manual_triggers: bool,
    next_local_id: u32,
}

/// Split quantified conjunctions/disjunctions and synthesize SMT-LIB2 triggers where explicit ones are absent.
pub fn rewrite_quantifiers_and_triggers(prog: &mut ResolvedProgram, manual_triggers: bool) {
    let mut ctx = TriggerCtx {
        manual_triggers,
        next_local_id: 3_000_000_u32.max(max_local_id_prog(prog).saturating_add(1)),
    };
    for sub in &mut prog.subsets {
        rewrite_expr_quantifiers(&mut sub.constraint, &mut ctx);
        if let bayleaf_resolve::TypedWitness::Expr(w) = &mut sub.witness {
            rewrite_expr_quantifiers(w, &mut ctx);
        }
    }
    for nt in &mut prog.newtypes {
        if let Some(constraint) = &mut nt.constraint {
            rewrite_expr_quantifiers(constraint, &mut ctx);
        }
        if let bayleaf_resolve::TypedWitness::Expr(w) = &mut nt.witness {
            rewrite_expr_quantifiers(w, &mut ctx);
        }
    }
    for c in &mut prog.consts {
        if let Some(init) = &mut c.init {
            rewrite_expr_quantifiers(init, &mut ctx);
        }
    }
    for f in &mut prog.functions {
        for req in &mut f.requires {
            rewrite_expr_quantifiers(&mut req.expr, &mut ctx);
        }
        for ens in &mut f.ensures {
            rewrite_expr_quantifiers(&mut ens.expr, &mut ctx);
        }
        for d in &mut f.decreases {
            if let TypedDecreases::Expr(e) = d {
                rewrite_expr_quantifiers(e, &mut ctx);
            }
        }
        if let Some(body) = &mut f.body {
            rewrite_expr_quantifiers(body, &mut ctx);
        }
        if let Some(stmts) = &mut f.by_method {
            rewrite_stmt_list(stmts, &mut ctx);
        }
    }
    for m in &mut prog.methods {
        for req in &mut m.requires {
            rewrite_expr_quantifiers(&mut req.expr, &mut ctx);
        }
        for ens in &mut m.ensures {
            rewrite_expr_quantifiers(&mut ens.expr, &mut ctx);
        }
        for d in &mut m.decreases {
            if let TypedDecreases::Expr(e) = d {
                rewrite_expr_quantifiers(e, &mut ctx);
            }
        }
        if let Some(body) = &mut m.body {
            rewrite_stmt_list(body, &mut ctx);
        }
    }
}

fn rewrite_stmt_list(stmts: &mut [TypedStmt], ctx: &mut TriggerCtx) {
    for s in stmts {
        rewrite_stmt(s, ctx);
    }
}

#[allow(clippy::too_many_lines)]
fn rewrite_stmt(stmt: &mut TypedStmt, ctx: &mut TriggerCtx) {
    match &mut stmt.kind {
        TypedStmtKind::Block(xs) | TypedStmtKind::Opaque { body: xs, .. } => {
            rewrite_stmt_list(xs, ctx);
        }
        TypedStmtKind::VarDecl {
            init: Some(TypedVarInit::Assign(rs)),
            ..
        } => {
            for r in rs {
                if let bayleaf_resolve::TypedAssignRhs::Expr(e) = r {
                    rewrite_expr_quantifiers(e, ctx);
                }
            }
        }
        TypedStmtKind::VarDecl {
            init: Some(TypedVarInit::SuchThat { predicate: e, .. }),
            ..
        }
        | TypedStmtKind::AssignSuchThat { predicate: e, .. }
        | TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e, .. }
        | TypedStmtKind::AssumeWf { expr: e }
        | TypedStmtKind::Assert { expr: e, .. } => rewrite_expr_quantifiers(e, ctx),
        TypedStmtKind::Assign { rhs, .. } => {
            for r in rhs {
                if let bayleaf_resolve::TypedAssignRhs::Expr(e) = r {
                    rewrite_expr_quantifiers(e, ctx);
                }
            }
        }
        TypedStmtKind::MethodCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                rewrite_expr_quantifiers(k, ctx);
            }
            if let Some(r) = receiver {
                rewrite_expr_quantifiers(r, ctx);
            }
            for a in args {
                rewrite_expr_quantifiers(a, ctx);
            }
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                rewrite_expr_quantifiers(c, ctx);
            }
            rewrite_stmt_list(then_branch, ctx);
            if let Some(el) = else_branch {
                rewrite_stmt(el, ctx);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                rewrite_expr_quantifiers(g, ctx);
                rewrite_stmt_list(b, ctx);
            }
        }
        TypedStmtKind::While {
            cond,
            invariants,
            decreases,
            modifies,
            body,
        } => {
            if let Some(c) = cond {
                rewrite_expr_quantifiers(c, ctx);
            }
            for i in invariants {
                rewrite_expr_quantifiers(&mut i.expr, ctx);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    rewrite_expr_quantifiers(e, ctx);
                }
            }
            for m in modifies {
                rewrite_expr_quantifiers(m, ctx);
            }
            if let Some(b) = body {
                rewrite_stmt_list(b, ctx);
            }
        }
        TypedStmtKind::Expect { expr, msg } => {
            rewrite_expr_quantifiers(expr, ctx);
            if let Some(m) = msg {
                rewrite_expr_quantifiers(m, ctx);
            }
        }
        TypedStmtKind::Return { values } => {
            for v in values {
                rewrite_expr_quantifiers(v, ctx);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => rewrite_stmt(inner, ctx),
        TypedStmtKind::Print(args) => {
            for a in args {
                rewrite_expr_quantifiers(a, ctx);
            }
        }
        TypedStmtKind::Forall {
            range,
            ensures,
            body,
            ..
        } => {
            if let Some(r) = range {
                rewrite_expr_quantifiers(r, ctx);
            }
            for e in ensures {
                rewrite_expr_quantifiers(e, ctx);
            }
            if let Some(b) = body {
                rewrite_stmt_list(b, ctx);
            }
        }
        TypedStmtKind::VarDecl { init: None, .. }
        | TypedStmtKind::For { .. }
        | TypedStmtKind::Match { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => {}
    }
}

#[allow(clippy::too_many_lines)]
fn rewrite_expr_quantifiers(expr: &mut TypedExpr, ctx: &mut TriggerCtx) {
    match &mut expr.kind {
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cardinality(e)
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::IsType { expr: e, .. }
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e) => rewrite_expr_quantifiers(e, ctx),
        TypedExprKind::Binary { left, right, .. } => {
            rewrite_expr_quantifiers(left, ctx);
            rewrite_expr_quantifiers(right, ctx);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            rewrite_expr_quantifiers(k, ctx);
            rewrite_expr_quantifiers(left, ctx);
            rewrite_expr_quantifiers(right, ctx);
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. } => {
            for x in xs {
                rewrite_expr_quantifiers(x, ctx);
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            rewrite_expr_quantifiers(len, ctx);
            rewrite_expr_quantifiers(init, ctx);
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                rewrite_expr_quantifiers(k, ctx);
                rewrite_expr_quantifiers(v, ctx);
            }
        }
        TypedExprKind::SetComprehension {
            range,
            term,
            map_val,
            binders,
            triggers,
            ..
        } => {
            if let Some(r) = range {
                rewrite_expr_quantifiers(r, ctx);
            }
            if let Some(t) = term {
                rewrite_expr_quantifiers(t, ctx);
            }
            if let Some(v) = map_val {
                rewrite_expr_quantifiers(v, ctx);
            }
            if triggers.is_empty() {
                let bound: HashSet<LocalId> = binders.iter().map(|b| b.id).collect();
                let mut candidates = Vec::new();
                if let Some(r) = range {
                    collect_trigger_candidates(r, &bound, &mut candidates);
                }
                if let Some(t) = term {
                    collect_trigger_candidates(t, &bound, &mut candidates);
                }
                triggers.extend(select_trigger_groups(
                    &bound,
                    &candidates,
                    false,
                    &HashSet::new(),
                    false,
                    false,
                ));
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            rewrite_expr_quantifiers(receiver, ctx);
            for (_, v) in updates {
                rewrite_expr_quantifiers(v, ctx);
            }
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                rewrite_expr_quantifiers(k, ctx);
            }
            if let Some(r) = receiver {
                rewrite_expr_quantifiers(r, ctx);
            }
            for a in args {
                rewrite_expr_quantifiers(a, ctx);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            rewrite_expr_quantifiers(callee, ctx);
            for a in args {
                rewrite_expr_quantifiers(a, ctx);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            rewrite_expr_quantifiers(receiver, ctx);
            for i in indices {
                rewrite_expr_quantifiers(i, ctx);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            rewrite_expr_quantifiers(receiver, ctx);
            rewrite_expr_quantifiers(index, ctx);
            rewrite_expr_quantifiers(value, ctx);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            rewrite_expr_quantifiers(receiver, ctx);
            if let Some(s) = start {
                rewrite_expr_quantifiers(s, ctx);
            }
            if let Some(e) = end {
                rewrite_expr_quantifiers(e, ctx);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            rewrite_expr_quantifiers(cond, ctx);
            rewrite_expr_quantifiers(then_branch, ctx);
            rewrite_expr_quantifiers(else_branch, ctx);
        }
        TypedExprKind::Let { rhs, body, .. } => {
            for r in rhs {
                rewrite_expr_quantifiers(r, ctx);
            }
            rewrite_expr_quantifiers(body, ctx);
        }
        TypedExprKind::Quantifier {
            kind,
            binders,
            range,
            body,
            triggers,
            has_induction,
            induction_disabled,
            no_split,
            allow_matching_loop,
            no_matching_loop_rewrite,
        } => {
            if let Some(r) = range {
                rewrite_expr_quantifiers(r, ctx);
            }
            rewrite_expr_quantifiers(body, ctx);

            // Normalize range into body: `forall x | R :: B` -> `forall x :: R ==> B`,
            // `exists x | R :: B` -> `exists x :: R && B`.
            if let Some(r) = range.take() {
                let op = match kind {
                    QuantKind::Forall => BinOp::Implies,
                    QuantKind::Exists => BinOp::And,
                };
                let old_body = (**body).clone();
                **body = TypedExpr {
                    kind: TypedExprKind::Binary {
                        op,
                        left: r,
                        right: Box::new(old_body),
                    },
                    ty: Ty::Bool,
                    span: expr.span,
                };
            }

            // Split quantified conjunctions (`forall`) and disjunctions (`exists`) when `{:split false}` is absent.
            if !*no_split && triggers.is_empty() {
                let mut split_bodies = Vec::new();
                let join_op = match kind {
                    QuantKind::Forall => {
                        collect_forall_conjuncts(body, &mut split_bodies);
                        BinOp::And
                    }
                    QuantKind::Exists => {
                        collect_exists_disjuncts(body, &mut split_bodies);
                        BinOp::Or
                    }
                };
                if split_bodies.len() > 1 {
                    let mut parts = Vec::with_capacity(split_bodies.len());
                    for mut part_body in split_bodies {
                        let mut part_binders = binders.clone();
                        let mut part_triggers = Vec::new();
                        finalize_quantifier_triggers(
                            ctx,
                            *kind,
                            &mut part_binders,
                            &mut part_body,
                            &mut part_triggers,
                            QuantTriggerFlags {
                                allow_matching_loop: *allow_matching_loop,
                                no_matching_loop_rewrite: *no_matching_loop_rewrite,
                            },
                            expr.span,
                        );
                        parts.push(TypedExpr {
                            kind: TypedExprKind::Quantifier {
                                kind: *kind,
                                binders: part_binders,
                                range: None,
                                body: Box::new(part_body),
                                triggers: part_triggers,
                                has_induction: *has_induction,
                                induction_disabled: *induction_disabled,
                                no_split: *no_split,
                                allow_matching_loop: *allow_matching_loop,
                                no_matching_loop_rewrite: *no_matching_loop_rewrite,
                            },
                            ty: Ty::Bool,
                            span: expr.span,
                        });
                    }
                    if let Some(mut acc) = parts.into_iter().reduce(|l, r| TypedExpr {
                        kind: TypedExprKind::Binary {
                            op: join_op,
                            left: Box::new(l),
                            right: Box::new(r),
                        },
                        ty: Ty::Bool,
                        span: expr.span,
                    }) {
                        acc.span = expr.span;
                        *expr = acc;
                        return;
                    }
                }
            }

            finalize_quantifier_triggers(
                ctx,
                *kind,
                binders,
                body,
                triggers,
                QuantTriggerFlags {
                    allow_matching_loop: *allow_matching_loop,
                    no_matching_loop_rewrite: *no_matching_loop_rewrite,
                },
                expr.span,
            );
        }
        TypedExprKind::Lambda {
            requires,
            reads,
            body,
            ..
        } => {
            for r in requires {
                rewrite_expr_quantifiers(r, ctx);
            }
            for r in reads {
                rewrite_expr_quantifiers(r, ctx);
            }
            rewrite_expr_quantifiers(body, ctx);
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            rewrite_stmt(stmt, ctx);
            rewrite_expr_quantifiers(inner, ctx);
        }
        TypedExprKind::FieldRead { receiver, .. } | TypedExprKind::ArrayLength { receiver, .. } => {
            rewrite_expr_quantifiers(receiver, ctx);
        }
        TypedExprKind::NewObject { args, .. } => {
            for a in args {
                rewrite_expr_quantifiers(a, ctx);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                rewrite_expr_quantifiers(d, ctx);
            }
            if let Some(i) = init {
                rewrite_expr_quantifiers(i, ctx);
            }
        }
        TypedExprKind::Unchanged { exprs, .. } => {
            for e in exprs {
                rewrite_expr_quantifiers(e, ctx);
            }
        }
        TypedExprKind::ChainedRel { .. }
        | TypedExprKind::Match { .. }
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Local(_, _)
        | TypedExprKind::ConstRef(_, _)
        | TypedExprKind::This
        | TypedExprKind::MemLoc { .. }
        | TypedExprKind::Null
        | TypedExprKind::Error
        | TypedExprKind::Unreachable => {}
    }
}

fn collect_exists_disjuncts(expr: &TypedExpr, out: &mut Vec<TypedExpr>) {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::Or,
            left,
            right,
        } => {
            collect_exists_disjuncts(left, out);
            collect_exists_disjuncts(right, out);
        }
        TypedExprKind::Binary {
            op: BinOp::Implies,
            left,
            right,
        } => {
            out.push(TypedExpr {
                kind: TypedExprKind::Unary {
                    op: UnOp::Not,
                    expr: left.clone(),
                },
                ty: Ty::Bool,
                span: left.span,
            });
            collect_exists_disjuncts(right, out);
        }
        TypedExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            let mut r_disjs = Vec::new();
            collect_exists_disjuncts(right, &mut r_disjs);
            if r_disjs.len() > 1 {
                for r in r_disjs {
                    out.push(TypedExpr {
                        kind: TypedExprKind::Binary {
                            op: BinOp::And,
                            left: left.clone(),
                            right: Box::new(r),
                        },
                        ty: Ty::Bool,
                        span: expr.span,
                    });
                }
                return;
            }
            let mut l_disjs = Vec::new();
            collect_exists_disjuncts(left, &mut l_disjs);
            if l_disjs.len() > 1 {
                for l in l_disjs {
                    out.push(TypedExpr {
                        kind: TypedExprKind::Binary {
                            op: BinOp::And,
                            left: Box::new(l),
                            right: right.clone(),
                        },
                        ty: Ty::Bool,
                        span: expr.span,
                    });
                }
                return;
            }
            out.push(expr.clone());
        }
        _ => out.push(expr.clone()),
    }
}

fn finalize_quantifier_triggers(
    ctx: &mut TriggerCtx,
    kind: QuantKind,
    binders: &mut Vec<VarDeclHir>,
    body: &mut TypedExpr,
    triggers: &mut Vec<Vec<TypedExpr>>,
    flags: QuantTriggerFlags,
    span: Span,
) {
    let is_synth_induction = binders.iter().any(|b| b.id.0 >= 2_000_000);
    if (ctx.manual_triggers && !is_synth_induction) || !triggers.is_empty() || binders.is_empty() {
        return;
    }
    let mut bound: HashSet<LocalId> = binders.iter().map(|b| b.id).collect();
    let mut cands = Vec::new();
    collect_trigger_candidates(body, &bound, &mut cands);
    let mut lifted_vars = HashSet::new();
    if !flags.no_matching_loop_rewrite && !flags.allow_matching_loop {
        rewrite_matching_loop_arith(
            ctx,
            kind,
            binders,
            &mut bound,
            body,
            &cands,
            &mut lifted_vars,
            span,
        );
        if !lifted_vars.is_empty() {
            cands.clear();
            collect_trigger_candidates(body, &bound, &mut cands);
        }
    }
    triggers.extend(select_trigger_groups(
        &bound,
        &cands,
        flags.allow_matching_loop,
        &lifted_vars,
        has_disjunctive_eq_guard(body, &bound),
        flags.no_matching_loop_rewrite,
    ));
}

#[allow(clippy::too_many_arguments)]
fn rewrite_matching_loop_arith(
    ctx: &mut TriggerCtx,
    kind: QuantKind,
    binders: &mut Vec<VarDeclHir>,
    bound: &mut HashSet<LocalId>,
    body: &mut TypedExpr,
    cands: &[(TypedExpr, HashSet<LocalId>)],
    lifted_vars: &mut HashSet<LocalId>,
    span: Span,
) {
    let mut seen_keys = HashSet::new();
    let mut sub_map: HashMap<String, TypedExpr> = HashMap::new();
    let mut eq_guards: Vec<TypedExpr> = Vec::new();

    for (cand, _) in cands {
        let Some(cand_args) = call_or_apply_args(cand) else {
            continue;
        };
        for (other, _) in cands {
            if !is_looping_pair(cand, other, bound, false) {
                continue;
            }
            let Some(other_args) = call_or_apply_args(other) else {
                continue;
            };
            for (c_arg, o_arg) in cand_args.iter().zip(other_args.iter()) {
                if let TypedExprKind::Local(v, _) = &c_arg.kind
                    && bound.contains(v)
                    && uses_arith_on_bound(o_arg, bound)
                {
                    let mut arith_roots = Vec::new();
                    collect_arith_roots(o_arg, bound, &mut arith_roots);
                    for arith in arith_roots {
                        let key = expr_key(&arith);
                        if !seen_keys.insert(key.clone()) {
                            continue;
                        }
                        let id = LocalId(ctx.next_local_id);
                        ctx.next_local_id = ctx.next_local_id.saturating_add(1);
                        let name = format!("_t#{}", id.0);
                        let ty = match &arith.ty {
                            Ty::Real => Ty::Real,
                            Ty::BitVec(w) => Ty::BitVec(*w),
                            Ty::Int | Ty::Nat | Ty::Ordinal => Ty::Int,
                            _ => arith.ty.clone(),
                        };
                        binders.push(VarDeclHir {
                            id,
                            name: name.clone(),
                            ty: ty.clone(),
                            is_ghost: true,
                            is_assumption: false,
                            is_new: false,
                            is_older: false,
                            default: None,
                            span,
                        });
                        bound.insert(id);
                        lifted_vars.insert(id);
                        let var_expr = TypedExpr {
                            kind: TypedExprKind::Local(id, name),
                            ty,
                            span,
                        };
                        eq_guards.push(TypedExpr {
                            kind: TypedExprKind::Binary {
                                op: BinOp::Eq,
                                left: Box::new(var_expr.clone()),
                                right: Box::new(arith),
                            },
                            ty: Ty::Bool,
                            span,
                        });
                        sub_map.insert(key, var_expr);
                    }
                }
            }
        }
    }

    if eq_guards.is_empty() {
        return;
    }

    subst_expr_by_key_in_place(body, &sub_map);
    if let Some(guard) = eq_guards.into_iter().reduce(|l, r| TypedExpr {
        kind: TypedExprKind::Binary {
            op: BinOp::And,
            left: Box::new(l),
            right: Box::new(r),
        },
        ty: Ty::Bool,
        span,
    }) {
        let wrap_op = match kind {
            QuantKind::Forall => BinOp::Implies,
            QuantKind::Exists => BinOp::And,
        };
        let prev = body.clone();
        *body = TypedExpr {
            kind: TypedExprKind::Binary {
                op: wrap_op,
                left: Box::new(guard),
                right: Box::new(prev),
            },
            ty: Ty::Bool,
            span,
        };
    }
}

fn strip_old(mut expr: &TypedExpr) -> &TypedExpr {
    while let TypedExprKind::Old { expr: inner, .. } = &expr.kind {
        expr = inner;
    }
    expr
}

fn call_or_apply_args(expr: &TypedExpr) -> Option<&[TypedExpr]> {
    match &strip_old(expr).kind {
        TypedExprKind::FunctionCall { args, .. } | TypedExprKind::Apply { args, .. } => Some(args),
        _ => None,
    }
}

fn is_looping_candidate(
    cand: &TypedExpr,
    all_cands: &[(TypedExpr, HashSet<LocalId>)],
    bound: &HashSet<LocalId>,
    check_index_loops: bool,
) -> bool {
    all_cands
        .iter()
        .any(|(other, _)| is_looping_pair(cand, other, bound, check_index_loops))
}

fn is_looping_pair(
    cand: &TypedExpr,
    other: &TypedExpr,
    bound: &HashSet<LocalId>,
    check_index_loops: bool,
) -> bool {
    let cand = strip_old(cand);
    let other = strip_old(other);
    match (&cand.kind, &other.kind) {
        (
            TypedExprKind::FunctionCall {
                func,
                receiver,
                args,
                prefix_k,
                ..
            },
            TypedExprKind::FunctionCall {
                func: o_func,
                receiver: o_recv,
                args: o_args,
                prefix_k: o_pk,
                ..
            },
        ) => {
            func == o_func
                && args.len() == o_args.len()
                && receiver.as_deref().map(expr_key) == o_recv.as_deref().map(expr_key)
                && prefix_k.as_deref().map(expr_key) == o_pk.as_deref().map(expr_key)
                && expr_key(other) != expr_key(cand)
                && args_cause_loop(args, o_args, bound)
        }
        (
            TypedExprKind::Apply { callee, args },
            TypedExprKind::Apply {
                callee: o_callee,
                args: o_args,
            },
        ) => {
            args.len() == o_args.len()
                && expr_key(callee) == expr_key(o_callee)
                && expr_key(other) != expr_key(cand)
                && args_cause_loop(args, o_args, bound)
        }
        (
            TypedExprKind::Index { receiver, indices },
            TypedExprKind::Index {
                receiver: o_recv,
                indices: o_indices,
            },
        ) if check_index_loops => {
            indices.len() == o_indices.len()
                && expr_key(receiver) == expr_key(o_recv)
                && expr_key(other) != expr_key(cand)
                && args_cause_loop(indices, o_indices, bound)
        }
        _ => false,
    }
}

fn args_cause_loop(
    cand_args: &[TypedExpr],
    other_args: &[TypedExpr],
    bound: &HashSet<LocalId>,
) -> bool {
    let mut has_expanded_bare = false;
    for (c_arg, o_arg) in cand_args.iter().zip(other_args.iter()) {
        if let TypedExprKind::Local(v, _) = &c_arg.kind
            && bound.contains(v)
        {
            let target = HashSet::from([*v]);
            let mut fv = HashSet::new();
            collect_free_locals(o_arg, &target, &mut fv);
            if !fv.contains(v) {
                return false;
            }
            if !matches!(&o_arg.kind, TypedExprKind::Local(ov, _) if ov == v) {
                has_expanded_bare = true;
            }
        } else if expr_key(c_arg) != expr_key(o_arg) {
            return false;
        }
    }
    has_expanded_bare
}

fn is_numeric_arith_ty(ty: &Ty) -> bool {
    matches!(
        ty.unwrap_newtype_and_subset_base(),
        Ty::Int | Ty::Nat | Ty::Real | Ty::Ordinal | Ty::BitVec(_)
    )
}

fn is_arith_root(expr: &TypedExpr) -> bool {
    is_numeric_arith_ty(&expr.ty)
        && matches!(
            &expr.kind,
            TypedExprKind::Binary {
                op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod,
                ..
            } | TypedExprKind::Unary { op: UnOp::Neg, .. }
        )
}

fn collect_arith_roots(expr: &TypedExpr, bound: &HashSet<LocalId>, out: &mut Vec<TypedExpr>) {
    if is_arith_root(expr) && uses_arith_on_bound(expr, bound) {
        out.push(expr.clone());
        return;
    }
    match &expr.kind {
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cardinality(e)
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::IsType { expr: e, .. }
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::Old { expr: e, .. } => collect_arith_roots(e, bound, out),
        TypedExprKind::Binary { left, right, .. } => {
            collect_arith_roots(left, bound, out);
            collect_arith_roots(right, bound, out);
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                collect_arith_roots(k, bound, out);
            }
            if let Some(r) = receiver {
                collect_arith_roots(r, bound, out);
            }
            for a in args {
                collect_arith_roots(a, bound, out);
            }
        }
        TypedExprKind::Apply { callee, args } => {
            collect_arith_roots(callee, bound, out);
            for a in args {
                collect_arith_roots(a, bound, out);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            collect_arith_roots(receiver, bound, out);
            for i in indices {
                collect_arith_roots(i, bound, out);
            }
        }
        TypedExprKind::DatatypeCtor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::SeqDisplay(args) => {
            for a in args {
                collect_arith_roots(a, bound, out);
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_lines)]
fn subst_expr_by_key_in_place(expr: &mut TypedExpr, sub_map: &HashMap<String, TypedExpr>) {
    let key = expr_key(expr);
    if let Some(rep) = sub_map.get(&key) {
        let mut out = rep.clone();
        out.span = expr.span;
        *expr = out;
        return;
    }
    match &mut expr.kind {
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cardinality(e)
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::IsType { expr: e, .. }
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e)
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. } => {
            subst_expr_by_key_in_place(e, sub_map);
        }
        TypedExprKind::Binary { left, right, .. } => {
            subst_expr_by_key_in_place(left, sub_map);
            subst_expr_by_key_in_place(right, sub_map);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            subst_expr_by_key_in_place(k, sub_map);
            subst_expr_by_key_in_place(left, sub_map);
            subst_expr_by_key_in_place(right, sub_map);
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. } => {
            for x in xs {
                subst_expr_by_key_in_place(x, sub_map);
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            subst_expr_by_key_in_place(len, sub_map);
            subst_expr_by_key_in_place(init, sub_map);
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                subst_expr_by_key_in_place(k, sub_map);
                subst_expr_by_key_in_place(v, sub_map);
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            subst_expr_by_key_in_place(receiver, sub_map);
            for (_, v) in updates {
                subst_expr_by_key_in_place(v, sub_map);
            }
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                subst_expr_by_key_in_place(k, sub_map);
            }
            if let Some(r) = receiver {
                subst_expr_by_key_in_place(r, sub_map);
            }
            for a in args {
                subst_expr_by_key_in_place(a, sub_map);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            subst_expr_by_key_in_place(callee, sub_map);
            for a in args {
                subst_expr_by_key_in_place(a, sub_map);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            subst_expr_by_key_in_place(receiver, sub_map);
            for i in indices {
                subst_expr_by_key_in_place(i, sub_map);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            subst_expr_by_key_in_place(receiver, sub_map);
            subst_expr_by_key_in_place(index, sub_map);
            subst_expr_by_key_in_place(value, sub_map);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            subst_expr_by_key_in_place(receiver, sub_map);
            if let Some(s) = start {
                subst_expr_by_key_in_place(s, sub_map);
            }
            if let Some(e) = end {
                subst_expr_by_key_in_place(e, sub_map);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            subst_expr_by_key_in_place(cond, sub_map);
            subst_expr_by_key_in_place(then_branch, sub_map);
            subst_expr_by_key_in_place(else_branch, sub_map);
        }
        TypedExprKind::Let { rhs, body, .. } => {
            for r in rhs {
                subst_expr_by_key_in_place(r, sub_map);
            }
            subst_expr_by_key_in_place(body, sub_map);
        }
        _ => {}
    }
}

fn max_local_id_prog(prog: &ResolvedProgram) -> u32 {
    let mut max_id = 0_u32;
    for sub in &prog.subsets {
        max_id = max_id.max(max_local_id_expr(&sub.constraint));
        if let bayleaf_resolve::TypedWitness::Expr(w) = &sub.witness {
            max_id = max_id.max(max_local_id_expr(w));
        }
    }
    for nt in &prog.newtypes {
        if let Some(c) = &nt.constraint {
            max_id = max_id.max(max_local_id_expr(c));
        }
        if let bayleaf_resolve::TypedWitness::Expr(w) = &nt.witness {
            max_id = max_id.max(max_local_id_expr(w));
        }
    }
    for c in &prog.consts {
        if let Some(init) = &c.init {
            max_id = max_id.max(max_local_id_expr(init));
        }
    }
    for f in &prog.functions {
        for p in &f.params {
            max_id = max_id.max(p.id.0);
        }
        if let Some(tp) = &f.this_param {
            max_id = max_id.max(tp.id.0);
        }
        for req in &f.requires {
            max_id = max_id.max(max_local_id_expr(&req.expr));
        }
        for ens in &f.ensures {
            max_id = max_id.max(max_local_id_expr(&ens.expr));
        }
        if let Some(body) = &f.body {
            max_id = max_id.max(max_local_id_expr(body));
        }
        if let Some(bm) = &f.by_method {
            for s in bm {
                max_id = max_id.max(max_local_id_stmt(s));
            }
        }
    }
    for m in &prog.methods {
        for p in m.params.iter().chain(m.returns.iter()) {
            max_id = max_id.max(p.id.0);
        }
        if let Some(tp) = &m.this_param {
            max_id = max_id.max(tp.id.0);
        }
        for req in &m.requires {
            max_id = max_id.max(max_local_id_expr(&req.expr));
        }
        for ens in &m.ensures {
            max_id = max_id.max(max_local_id_expr(&ens.expr));
        }
        if let Some(body) = &m.body {
            for s in body {
                max_id = max_id.max(max_local_id_stmt(s));
            }
        }
    }
    max_id
}

#[allow(clippy::too_many_lines)]
fn max_local_id_stmt(stmt: &TypedStmt) -> u32 {
    let mut max_id = 0_u32;
    match &stmt.kind {
        TypedStmtKind::Block(xs) | TypedStmtKind::Opaque { body: xs, .. } => {
            for s in xs {
                max_id = max_id.max(max_local_id_stmt(s));
            }
        }
        TypedStmtKind::VarDecl { vars, init } => {
            for v in vars {
                max_id = max_id.max(v.id.0);
            }
            if let Some(TypedVarInit::Assign(rs)) = init {
                for r in rs {
                    if let bayleaf_resolve::TypedAssignRhs::Expr(e) = r {
                        max_id = max_id.max(max_local_id_expr(e));
                    }
                }
            } else if let Some(TypedVarInit::SuchThat { predicate: e, .. }) = init {
                max_id = max_id.max(max_local_id_expr(e));
            }
        }
        TypedStmtKind::AssignSuchThat { predicate: e, .. }
        | TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e, .. }
        | TypedStmtKind::AssumeWf { expr: e }
        | TypedStmtKind::Assert { expr: e, .. } => max_id = max_id.max(max_local_id_expr(e)),
        TypedStmtKind::Assign { rhs, .. } => {
            for r in rhs {
                if let bayleaf_resolve::TypedAssignRhs::Expr(e) = r {
                    max_id = max_id.max(max_local_id_expr(e));
                }
            }
        }
        TypedStmtKind::MethodCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                max_id = max_id.max(max_local_id_expr(k));
            }
            if let Some(r) = receiver {
                max_id = max_id.max(max_local_id_expr(r));
            }
            for a in args {
                max_id = max_id.max(max_local_id_expr(a));
            }
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                max_id = max_id.max(max_local_id_expr(c));
            }
            for s in then_branch {
                max_id = max_id.max(max_local_id_stmt(s));
            }
            if let Some(el) = else_branch {
                max_id = max_id.max(max_local_id_stmt(el));
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                max_id = max_id.max(max_local_id_expr(g));
                for s in b {
                    max_id = max_id.max(max_local_id_stmt(s));
                }
            }
        }
        TypedStmtKind::While {
            cond,
            invariants,
            body,
            ..
        } => {
            if let Some(c) = cond {
                max_id = max_id.max(max_local_id_expr(c));
            }
            for i in invariants {
                max_id = max_id.max(max_local_id_expr(&i.expr));
            }
            if let Some(b) = body {
                for s in b {
                    max_id = max_id.max(max_local_id_stmt(s));
                }
            }
        }
        TypedStmtKind::Forall {
            binders,
            range,
            ensures,
            body,
            ..
        } => {
            for b in binders {
                max_id = max_id.max(b.id.0);
            }
            if let Some(r) = range {
                max_id = max_id.max(max_local_id_expr(r));
            }
            for e in ensures {
                max_id = max_id.max(max_local_id_expr(e));
            }
            if let Some(b) = body {
                for s in b {
                    max_id = max_id.max(max_local_id_stmt(s));
                }
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => max_id = max_id.max(max_local_id_stmt(inner)),
        TypedStmtKind::Return { values } | TypedStmtKind::Print(values) => {
            for v in values {
                max_id = max_id.max(max_local_id_expr(v));
            }
        }
        TypedStmtKind::Expect { expr, msg } => {
            max_id = max_id.max(max_local_id_expr(expr));
            if let Some(m) = msg {
                max_id = max_id.max(max_local_id_expr(m));
            }
        }
        _ => {}
    }
    max_id
}

#[allow(clippy::too_many_lines)]
fn max_local_id_expr(expr: &TypedExpr) -> u32 {
    let mut max_id = 0_u32;
    match &expr.kind {
        TypedExprKind::Local(id, _) => max_id = id.0,
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cardinality(e)
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::IsType { expr: e, .. }
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e)
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. } => {
            max_id = max_local_id_expr(e);
        }
        TypedExprKind::Binary { left, right, .. } => {
            max_id = max_local_id_expr(left).max(max_local_id_expr(right));
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            max_id = max_local_id_expr(k)
                .max(max_local_id_expr(left))
                .max(max_local_id_expr(right));
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                max_id = max_id.max(max_local_id_expr(k));
            }
            if let Some(r) = receiver {
                max_id = max_id.max(max_local_id_expr(r));
            }
            for a in args {
                max_id = max_id.max(max_local_id_expr(a));
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            max_id = max_local_id_expr(callee);
            for a in args {
                max_id = max_id.max(max_local_id_expr(a));
            }
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            ..
        } => {
            for b in binders {
                max_id = max_id.max(b.id.0);
            }
            if let Some(r) = range {
                max_id = max_id.max(max_local_id_expr(r));
            }
            max_id = max_id.max(max_local_id_expr(body));
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for v in vars {
                max_id = max_id.max(v.id.0);
            }
            for r in rhs {
                max_id = max_id.max(max_local_id_expr(r));
            }
            max_id = max_id.max(max_local_id_expr(body));
        }
        TypedExprKind::SetComprehension {
            binders,
            range,
            term,
            map_val,
            ..
        } => {
            for b in binders {
                max_id = max_id.max(b.id.0);
            }
            if let Some(r) = range {
                max_id = max_id.max(max_local_id_expr(r));
            }
            if let Some(t) = term {
                max_id = max_id.max(max_local_id_expr(t));
            }
            if let Some(v) = map_val {
                max_id = max_id.max(max_local_id_expr(v));
            }
        }
        TypedExprKind::Lambda { params, body, .. } => {
            for p in params {
                max_id = max_id.max(p.id.0);
            }
            max_id = max_id.max(max_local_id_expr(body));
        }
        TypedExprKind::StmtExpr { stmt, expr } => {
            max_id = max_local_id_stmt(stmt).max(max_local_id_expr(expr));
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            max_id = max_local_id_expr(cond)
                .max(max_local_id_expr(then_branch))
                .max(max_local_id_expr(else_branch));
        }
        TypedExprKind::Index { receiver, indices } => {
            max_id = max_local_id_expr(receiver);
            for i in indices {
                max_id = max_id.max(max_local_id_expr(i));
            }
        }
        _ => {}
    }
    max_id
}

#[allow(clippy::too_many_lines)]
fn collect_forall_conjuncts(expr: &TypedExpr, out: &mut Vec<TypedExpr>) {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            collect_forall_conjuncts(left, out);
            collect_forall_conjuncts(right, out);
        }
        TypedExprKind::Binary {
            op: BinOp::Implies,
            left,
            right,
        } => {
            let mut inner = Vec::new();
            collect_forall_conjuncts(right, &mut inner);
            if inner.len() > 1 {
                for r in inner {
                    out.push(TypedExpr {
                        kind: TypedExprKind::Binary {
                            op: BinOp::Implies,
                            left: left.clone(),
                            right: Box::new(r),
                        },
                        ty: Ty::Bool,
                        span: expr.span,
                    });
                }
            } else {
                out.push(expr.clone());
            }
        }
        _ => out.push(expr.clone()),
    }
}

#[allow(clippy::too_many_lines)]
fn collect_trigger_candidates(
    expr: &TypedExpr,
    bound: &HashSet<LocalId>,
    out: &mut Vec<(TypedExpr, HashSet<LocalId>)>,
) {
    match &expr.kind {
        TypedExprKind::Index { receiver, indices } => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() {
                out.push((expr.clone(), vars));
            }
            collect_trigger_candidates(receiver, bound, out);
            for i in indices {
                collect_trigger_candidates(i, bound, out);
            }
        }
        TypedExprKind::FieldRead { receiver, .. } | TypedExprKind::ArrayLength { receiver, .. } => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() {
                out.push((expr.clone(), vars));
            }
            collect_trigger_candidates(receiver, bound, out);
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() {
                out.push((expr.clone(), vars));
            }
            if let Some(k) = prefix_k {
                collect_trigger_candidates(k, bound, out);
            }
            if let Some(r) = receiver {
                collect_trigger_candidates(r, bound, out);
            }
            for a in args {
                collect_trigger_candidates(a, bound, out);
            }
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() {
                out.push((expr.clone(), vars));
            }
            collect_trigger_candidates(k, bound, out);
            collect_trigger_candidates(left, bound, out);
            collect_trigger_candidates(right, bound, out);
        }
        TypedExprKind::DatatypeDestructor { receiver, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver, .. }
        | TypedExprKind::MapMember { receiver, .. }
        | TypedExprKind::Cardinality(receiver)
        | TypedExprKind::Cast { expr: receiver, .. } => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() && !matches!(expr.kind, TypedExprKind::Cast { .. }) {
                out.push((expr.clone(), vars));
            }
            collect_trigger_candidates(receiver, bound, out);
        }
        TypedExprKind::DatatypeCtor { args, .. }
        | TypedExprKind::SeqDisplay(args)
        | TypedExprKind::SetDisplay { elems: args, .. }
        | TypedExprKind::MultiSetDisplay(args)
        | TypedExprKind::Tuple(args) => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() && matches!(expr.kind, TypedExprKind::DatatypeCtor { .. }) {
                out.push((expr.clone(), vars));
            }
            for a in args {
                collect_trigger_candidates(a, bound, out);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() {
                out.push((expr.clone(), vars));
            }
            collect_trigger_candidates(callee, bound, out);
            for a in args {
                collect_trigger_candidates(a, bound, out);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() {
                out.push((expr.clone(), vars));
            }
            collect_trigger_candidates(receiver, bound, out);
            collect_trigger_candidates(index, bound, out);
            collect_trigger_candidates(value, bound, out);
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                collect_trigger_candidates(k, bound, out);
                collect_trigger_candidates(v, bound, out);
            }
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for r in rhs {
                collect_trigger_candidates(r, bound, out);
            }
            let let_ids: HashSet<LocalId> = vars.iter().map(|v| v.id).collect();
            let mut body_out = Vec::new();
            collect_trigger_candidates(body, bound, &mut body_out);
            for (cand, cvars) in body_out {
                let mut used_let = HashSet::new();
                collect_free_locals(&cand, &let_ids, &mut used_let);
                if used_let.is_empty() {
                    out.push((cand, cvars));
                }
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            collect_trigger_candidates(len, bound, out);
            collect_trigger_candidates(init, bound, out);
        }
        TypedExprKind::Binary {
            op: BinOp::In,
            left,
            right,
        } => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() {
                out.push((expr.clone(), vars));
            }
            collect_trigger_candidates(left, bound, out);
            collect_trigger_candidates(right, bound, out);
        }
        TypedExprKind::Binary { left, right, .. } => {
            collect_trigger_candidates(left, bound, out);
            collect_trigger_candidates(right, bound, out);
        }
        TypedExprKind::Unary { expr: inner, .. } | TypedExprKind::RealFloor(inner) => {
            collect_trigger_candidates(inner, bound, out);
        }
        TypedExprKind::Old {
            expr: inner,
            at_label,
        } => {
            let mut inner_cands = Vec::new();
            collect_trigger_candidates(inner, bound, &mut inner_cands);
            for (cand, vars) in inner_cands {
                if matches!(cand.kind, TypedExprKind::Old { .. }) {
                    out.push((cand, vars));
                } else {
                    let ty = cand.ty.clone();
                    let span = cand.span;
                    out.push((
                        TypedExpr {
                            kind: TypedExprKind::Old {
                                expr: Box::new(cand),
                                at_label: at_label.clone(),
                            },
                            ty,
                            span,
                        },
                        vars,
                    ));
                }
            }
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() {
                out.push((expr.clone(), vars));
            }
            collect_trigger_candidates(receiver, bound, out);
            if let Some(s) = start {
                collect_trigger_candidates(s, bound, out);
            }
            if let Some(e) = end {
                collect_trigger_candidates(e, bound, out);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_trigger_candidates(cond, bound, out);
            collect_trigger_candidates(then_branch, bound, out);
            collect_trigger_candidates(else_branch, bound, out);
        }
        // Do not descend into inner quantifiers or lambdas when finding triggers for outer quantifier.
        _ => {}
    }
}

#[allow(clippy::too_many_lines)]
fn collect_free_locals(expr: &TypedExpr, target: &HashSet<LocalId>, out: &mut HashSet<LocalId>) {
    match &expr.kind {
        TypedExprKind::Local(id, _) => {
            if target.contains(id) {
                out.insert(*id);
            }
        }
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cardinality(e)
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::IsType { expr: e, .. }
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. } => collect_free_locals(e, target, out),
        TypedExprKind::Binary { left, right, .. } => {
            collect_free_locals(left, target, out);
            collect_free_locals(right, target, out);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            collect_free_locals(k, target, out);
            collect_free_locals(left, target, out);
            collect_free_locals(right, target, out);
        }
        TypedExprKind::Index { receiver, indices } => {
            collect_free_locals(receiver, target, out);
            for i in indices {
                collect_free_locals(i, target, out);
            }
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            collect_free_locals(receiver, target, out);
            if let Some(s) = start {
                collect_free_locals(s, target, out);
            }
            if let Some(e) = end {
                collect_free_locals(e, target, out);
            }
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                collect_free_locals(k, target, out);
            }
            if let Some(r) = receiver {
                collect_free_locals(r, target, out);
            }
            for a in args {
                collect_free_locals(a, target, out);
            }
        }
        TypedExprKind::DatatypeCtor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::SeqDisplay(args)
        | TypedExprKind::SetDisplay { elems: args, .. }
        | TypedExprKind::MultiSetDisplay(args) => {
            for a in args {
                collect_free_locals(a, target, out);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            collect_free_locals(callee, target, out);
            for a in args {
                collect_free_locals(a, target, out);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            collect_free_locals(receiver, target, out);
            collect_free_locals(index, target, out);
            collect_free_locals(value, target, out);
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                collect_free_locals(k, target, out);
                collect_free_locals(v, target, out);
            }
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for r in rhs {
                collect_free_locals(r, target, out);
            }
            let bound_ids: HashSet<LocalId> = vars.iter().map(|v| v.id).collect();
            let mut inner_target = target.clone();
            inner_target.retain(|id| !bound_ids.contains(id));
            collect_free_locals(body, &inner_target, out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_free_locals(cond, target, out);
            collect_free_locals(then_branch, target, out);
            collect_free_locals(else_branch, target, out);
        }
        _ => {}
    }
}

fn expr_strictly_contains(outer: &TypedExpr, inner: &TypedExpr) -> bool {
    match (&outer.kind, &inner.kind) {
        (
            TypedExprKind::Old {
                expr: oe,
                at_label: ol,
            },
            TypedExprKind::Old {
                expr: ie,
                at_label: il,
            },
        ) => ol == il && expr_strictly_contains(oe, ie),
        (TypedExprKind::Old { .. }, _) | (_, TypedExprKind::Old { .. }) => false,
        _ => {
            let inner_key = expr_key(inner);
            contains_expr_key(outer, &inner_key, true)
        }
    }
}

fn contains_expr_key(expr: &TypedExpr, needle_key: &str, is_root: bool) -> bool {
    if !is_root && expr_key(expr) == needle_key {
        return true;
    }
    match &expr.kind {
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cardinality(e)
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::IsType { expr: e, .. }
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e)
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. } => contains_expr_key(e, needle_key, false),
        TypedExprKind::Binary { left, right, .. } => {
            contains_expr_key(left, needle_key, false)
                || contains_expr_key(right, needle_key, false)
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            contains_expr_key(k, needle_key, false)
                || contains_expr_key(left, needle_key, false)
                || contains_expr_key(right, needle_key, false)
        }
        TypedExprKind::Index { receiver, indices } => {
            contains_expr_key(receiver, needle_key, false)
                || indices
                    .iter()
                    .any(|i| contains_expr_key(i, needle_key, false))
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            contains_expr_key(receiver, needle_key, false)
                || contains_expr_key(index, needle_key, false)
                || contains_expr_key(value, needle_key, false)
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            contains_expr_key(receiver, needle_key, false)
                || start
                    .as_ref()
                    .is_some_and(|s| contains_expr_key(s, needle_key, false))
                || end
                    .as_ref()
                    .is_some_and(|e| contains_expr_key(e, needle_key, false))
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            prefix_k
                .as_ref()
                .is_some_and(|k| contains_expr_key(k, needle_key, false))
                || receiver
                    .as_ref()
                    .is_some_and(|r| contains_expr_key(r, needle_key, false))
                || args.iter().any(|a| contains_expr_key(a, needle_key, false))
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            contains_expr_key(callee, needle_key, false)
                || args.iter().any(|a| contains_expr_key(a, needle_key, false))
        }
        TypedExprKind::DatatypeCtor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::SeqDisplay(args)
        | TypedExprKind::SetDisplay { elems: args, .. }
        | TypedExprKind::MultiSetDisplay(args) => {
            args.iter().any(|a| contains_expr_key(a, needle_key, false))
        }
        TypedExprKind::MapDisplay { entries, .. } => entries.iter().any(|(k, v)| {
            contains_expr_key(k, needle_key, false) || contains_expr_key(v, needle_key, false)
        }),
        TypedExprKind::DatatypeUpdate { .. }
        | TypedExprKind::Let { .. }
        | TypedExprKind::SeqComprehension { .. }
        | TypedExprKind::If { .. } => contains_expr_key_compound(&expr.kind, needle_key),
        _ => false,
    }
}

fn contains_expr_key_compound(kind: &TypedExprKind, needle_key: &str) -> bool {
    match kind {
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            contains_expr_key(receiver, needle_key, false)
                || updates
                    .iter()
                    .any(|(_, v)| contains_expr_key(v, needle_key, false))
        }
        TypedExprKind::Let { rhs, body, .. } => {
            rhs.iter().any(|r| contains_expr_key(r, needle_key, false))
                || contains_expr_key(body, needle_key, false)
        }
        TypedExprKind::SeqComprehension { len, init } => {
            contains_expr_key(len, needle_key, false) || contains_expr_key(init, needle_key, false)
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            contains_expr_key(cond, needle_key, false)
                || contains_expr_key(then_branch, needle_key, false)
                || contains_expr_key(else_branch, needle_key, false)
        }
        _ => false,
    }
}

fn uses_arith_on_bound(expr: &TypedExpr, bound: &HashSet<LocalId>) -> bool {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod,
            left,
            right,
        } if is_numeric_arith_ty(&expr.ty) => {
            let mut vars = HashSet::new();
            collect_free_locals(left, bound, &mut vars);
            collect_free_locals(right, bound, &mut vars);
            !vars.is_empty()
                || uses_arith_on_bound(left, bound)
                || uses_arith_on_bound(right, bound)
        }
        TypedExprKind::Unary {
            op: bayleaf_syntax::UnOp::Neg,
            expr: inner,
        } => {
            let mut vars = HashSet::new();
            collect_free_locals(inner, bound, &mut vars);
            !vars.is_empty() || uses_arith_on_bound(inner, bound)
        }
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cardinality(e)
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::IsType { expr: e, .. }
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. } => uses_arith_on_bound(e, bound),
        TypedExprKind::Binary { left, right, .. } => {
            uses_arith_on_bound(left, bound) || uses_arith_on_bound(right, bound)
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            uses_arith_on_bound(k, bound)
                || uses_arith_on_bound(left, bound)
                || uses_arith_on_bound(right, bound)
        }
        TypedExprKind::Index { receiver, indices } => {
            uses_arith_on_bound(receiver, bound)
                || indices.iter().any(|i| uses_arith_on_bound(i, bound))
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            uses_arith_on_bound(receiver, bound)
                || uses_arith_on_bound(index, bound)
                || uses_arith_on_bound(value, bound)
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            uses_arith_on_bound(receiver, bound)
                || start
                    .as_ref()
                    .is_some_and(|s| uses_arith_on_bound(s, bound))
                || end.as_ref().is_some_and(|e| uses_arith_on_bound(e, bound))
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            prefix_k
                .as_ref()
                .is_some_and(|k| uses_arith_on_bound(k, bound))
                || receiver
                    .as_ref()
                    .is_some_and(|r| uses_arith_on_bound(r, bound))
                || args.iter().any(|a| uses_arith_on_bound(a, bound))
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            uses_arith_on_bound(callee, bound) || args.iter().any(|a| uses_arith_on_bound(a, bound))
        }
        TypedExprKind::DatatypeCtor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::SeqDisplay(args)
        | TypedExprKind::SetDisplay { elems: args, .. }
        | TypedExprKind::MultiSetDisplay(args) => {
            args.iter().any(|a| uses_arith_on_bound(a, bound))
        }
        _ => false,
    }
}

fn expr_key(expr: &TypedExpr) -> String {
    format!("{:?}", expr.kind)
}

fn has_disjunctive_eq_guard_in_lhs(
    expr: &TypedExpr,
    bound: &HashSet<LocalId>,
    under_or: bool,
) -> bool {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::Or,
            left,
            right,
        } => {
            has_disjunctive_eq_guard_in_lhs(left, bound, true)
                || has_disjunctive_eq_guard_in_lhs(right, bound, true)
        }
        TypedExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            has_disjunctive_eq_guard_in_lhs(left, bound, under_or)
                || has_disjunctive_eq_guard_in_lhs(right, bound, under_or)
        }
        TypedExprKind::Binary {
            op: BinOp::Eq,
            left,
            right,
        } if under_or => {
            matches!(&left.kind, TypedExprKind::Local(id, _) if bound.contains(id))
                || matches!(&right.kind, TypedExprKind::Local(id, _) if bound.contains(id))
        }
        _ => false,
    }
}

fn has_disjunctive_eq_guard(body: &TypedExpr, bound: &HashSet<LocalId>) -> bool {
    let TypedExprKind::Binary {
        op: BinOp::Implies,
        left,
        ..
    } = &body.kind
    else {
        return false;
    };
    has_disjunctive_eq_guard_in_lhs(left, bound, false)
}

fn is_field_trigger(expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::FieldRead { .. } | TypedExprKind::ArrayLength { .. } => true,
        TypedExprKind::Old { expr, .. } => is_field_trigger(expr),
        _ => false,
    }
}

#[allow(clippy::too_many_lines)]
fn select_trigger_groups(
    bound: &HashSet<LocalId>,
    candidates: &[(TypedExpr, HashSet<LocalId>)],
    allow_matching_loop: bool,
    lifted_vars: &HashSet<LocalId>,
    keep_field_triggers: bool,
    check_index_loops: bool,
) -> Vec<Vec<TypedExpr>> {
    if bound.is_empty() || candidates.is_empty() {
        return Vec::new();
    }
    let effective_index_loops = check_index_loops
        && !allow_matching_loop
        && candidates.iter().any(|(c, vars)| {
            bound.iter().all(|b| vars.contains(b))
                && !uses_arith_on_bound(c, bound)
                && !is_looping_candidate(c, candidates, bound, true)
        });
    let prefer_field_triggers = keep_field_triggers || effective_index_loops;
    let looping: Vec<bool> = candidates
        .iter()
        .map(|(c, _)| {
            !allow_matching_loop
                && is_looping_candidate(c, candidates, bound, effective_index_loops)
        })
        .collect();
    let indexed: Vec<(usize, &(TypedExpr, HashSet<LocalId>))> =
        candidates.iter().enumerate().collect();

    // Filter out outer expressions that strictly contain simpler non-arithmetic, non-looping
    // sub-candidates whose union covers the same bound variables (matching Dafny FilterMoreSpecificCandidates).
    let general_candidates: Vec<(usize, &(TypedExpr, HashSet<LocalId>))> = indexed
        .iter()
        .copied()
        .filter(|(i, (t, vars))| {
            let mut sub_cov = HashSet::new();
            for (j, (sub, sv)) in &indexed {
                if (looping[*i] || !looping[*j])
                    && (prefer_field_triggers || is_field_trigger(t) || !is_field_trigger(sub))
                    && expr_strictly_contains(t, sub)
                    && !uses_arith_on_bound(sub, bound)
                {
                    sub_cov.extend(sv.iter().copied());
                }
            }
            !vars.iter().all(|v| sub_cov.contains(v))
        })
        .collect();
    let cand_pool = if general_candidates.is_empty() {
        indexed
    } else {
        general_candidates
    };
    let full: Vec<(usize, &(TypedExpr, HashSet<LocalId>))> = cand_pool
        .iter()
        .copied()
        .filter(|(i, (_, vars))| !looping[*i] && bound.iter().all(|b| vars.contains(b)))
        .collect();
    let non_card: Vec<(usize, &(TypedExpr, HashSet<LocalId>))> = full
        .iter()
        .copied()
        .filter(|(_, (t, _))| !matches!(t.kind, TypedExprKind::Cardinality(_)))
        .collect();
    let pool = if non_card.is_empty() { full } else { non_card };

    if !pool.is_empty() {
        let all_terms: Vec<&TypedExpr> = pool.iter().map(|(_, (t, _))| t).collect();
        let no_arith: Vec<&TypedExpr> = all_terms
            .iter()
            .copied()
            .filter(|t| !uses_arith_on_bound(t, bound))
            .collect();
        let no_arith = if no_arith.is_empty() {
            all_terms
        } else {
            no_arith
        };
        let filtered = if prefer_field_triggers {
            no_arith
        } else {
            let non_field: Vec<&TypedExpr> = no_arith
                .iter()
                .copied()
                .filter(|t| !is_field_trigger(t))
                .collect();
            if non_field.is_empty() {
                no_arith
            } else {
                non_field
            }
        };
        let chosen: Vec<&TypedExpr> = filtered
            .iter()
            .copied()
            .filter(|t| {
                !filtered
                    .iter()
                    .any(|other| expr_strictly_contains(t, other))
            })
            .collect();

        let mut seen = HashSet::new();
        let mut groups = Vec::new();
        for term in chosen {
            if seen.insert(expr_key(term)) {
                groups.push(vec![term.clone()]);
                if groups.len() >= 4 {
                    break;
                }
            }
        }
        if !groups.is_empty() {
            return groups;
        }
    }

    // Greedy set cover for multi-variable triggers, filtering out non-minimal outer wrappers.
    let minimal_cands: Vec<(usize, &(TypedExpr, HashSet<LocalId>))> = cand_pool
        .iter()
        .copied()
        .filter(|(i, (t, vars))| {
            !cand_pool.iter().any(|(j, (other, ov))| {
                (looping[*i] || !looping[*j]) && ov == vars && expr_strictly_contains(t, other)
            })
        })
        .collect();
    let active = if minimal_cands.is_empty() {
        cand_pool
    } else {
        minimal_cands
    };
    let non_looping: Vec<(usize, &(TypedExpr, HashSet<LocalId>))> = active
        .iter()
        .copied()
        .filter(|(i, _)| !looping[*i])
        .collect();

    if let Some(groups) = greedy_trigger_cover(bound, &non_looping, lifted_vars) {
        return groups;
    }
    if !lifted_vars.is_empty()
        && let Some(groups) = greedy_trigger_cover(bound, &active, lifted_vars)
    {
        return groups;
    }
    Vec::new()
}

fn greedy_trigger_cover(
    bound: &HashSet<LocalId>,
    active: &[(usize, &(TypedExpr, HashSet<LocalId>))],
    lifted_vars: &HashSet<LocalId>,
) -> Option<Vec<Vec<TypedExpr>>> {
    let mut covered = HashSet::new();
    let mut selected = Vec::new();
    while covered.len() < bound.len() {
        let best = active
            .iter()
            .filter(|(_, (_, vars))| vars.iter().any(|v| !covered.contains(v)))
            .max_by_key(|(_, (t, vars))| {
                (
                    vars.iter().filter(|v| !covered.contains(*v)).count(),
                    !uses_arith_on_bound(t, bound),
                    vars.iter().any(|v| lifted_vars.contains(v)),
                )
            });
        let (_, (term, vars)) = best?;
        selected.push(term.clone());
        covered.extend(vars.iter().copied());
    }
    if selected.is_empty() {
        None
    } else {
        Some(vec![selected])
    }
}
