use std::collections::{HashMap, HashSet};

use bayleaf_core::Span;
use bayleaf_resolve::{
    DefId, FunctionHir, LocalId, MethodHir, ResolvedProgram, Ty, TypedAssignLhs, TypedAssignRhs,
    TypedDecreases, TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit,
    VarDeclHir, has_induction_trigger,
};
use bayleaf_syntax::{BinOp, MethodKind, QuantKind};

use crate::triggers::{canonical_expr_key, collect_pattern_bound_locals};

pub(crate) fn inject_lemma_induction_with_id(
    prog: &mut ResolvedProgram,
    manual_only: bool,
    induction_mode: Option<u8>,
    next_id: &mut u32,
) {
    if manual_only || induction_mode == Some(0) {
        return;
    }
    let force_all = induction_mode == Some(3);
    let recursive_fns: HashSet<DefId> = prog
        .functions
        .iter()
        .filter(|f| f.is_recursive)
        .map(|f| f.id)
        .collect();
    let rec_fn_dec_indices = collect_rec_fn_dec_indices(&prog.functions);
    let method_scc: HashMap<DefId, Option<usize>> =
        prog.methods.iter().map(|m| (m.id, m.scc_id)).collect();
    let codatatypes: HashSet<DefId> = prog
        .datatypes
        .iter()
        .filter(|d| d.is_codatatype)
        .map(|d| d.id)
        .collect();
    let mut hypotheses = Vec::new();
    for (index, m) in prog.methods.iter().enumerate() {
        if m.kind != MethodKind::Lemma
            || m.induction_disabled
            || m.ensures.is_empty()
            || m.body.is_none()
            || !m.returns.is_empty()
            || !m.modifies.is_empty()
            || m.decreases
                .iter()
                .any(|d| matches!(d, TypedDecreases::Star(_)))
        {
            continue;
        }
        if !m.induction_vars.is_empty() {
            let patterns = prog.induction_triggers.get(&m.id).map(Vec::as_slice);
            if let Some(ih) = named_induction(m, patterns, next_id) {
                hypotheses.push((index, ih));
            }
            continue;
        }
        let body_empty = m.body.as_ref().is_some_and(Vec::is_empty);
        if !body_empty
            && m.body.as_ref().is_some_and(|b| {
                stmts_call_self_or_scc(b, m.id, m.scc_id, &method_scc)
                    && !stmts_has_empty_if_branch(b)
            })
        {
            continue;
        }
        let mut rec_arg_locals = HashSet::new();
        let mut prefix_k_locals = HashSet::new();
        let mut has_rec_call = m.is_recursive;
        for req in &m.requires {
            collect_prefix_k_locals(&req.expr, &mut prefix_k_locals);
            has_rec_call |= collect_rec_call_locals(
                &req.expr,
                &recursive_fns,
                &rec_fn_dec_indices,
                &mut rec_arg_locals,
            );
        }
        for ens in &m.ensures {
            collect_prefix_k_locals(&ens.expr, &mut prefix_k_locals);
            has_rec_call |= collect_rec_call_locals(
                &ens.expr,
                &recursive_fns,
                &rec_fn_dec_indices,
                &mut rec_arg_locals,
            );
        }
        if !force_all && !has_rec_call {
            continue;
        }
        // Implicit induction requires a trigger over the actual induction variables.
        // Patterns that need a fresh matching-loop variable cannot instantiate the hypothesis.
        let may_infer = |binders: &[LocalId]| {
            prog.requested_induction.contains(&m.id)
                || has_induction_trigger(prog, binders, &m.requires, &m.ensures)
        };
        if let Some(ih) = build_induction_assumption(
            m,
            &recursive_fns,
            &codatatypes,
            &InductionLocals {
                prefix: &prefix_k_locals,
                recursive_args: &rec_arg_locals,
            },
            force_all,
            next_id,
            may_infer,
        ) {
            hypotheses.push((index, ih));
        }
    }
    for (index, hypothesis) in hypotheses {
        if let Some(body) = &mut prog.methods[index].body {
            body.insert(0, hypothesis);
        }
    }
}

fn collect_rec_fn_dec_indices(functions: &[FunctionHir]) -> HashMap<DefId, Vec<usize>> {
    let mut rec_fn_dec_indices = HashMap::new();
    for f in functions {
        if !f.is_recursive {
            continue;
        }
        if !f.decreases.is_empty() {
            let mut dec_locals = HashSet::new();
            for d in &f.decreases {
                if let TypedDecreases::Expr(e) = d {
                    collect_all_locals(e, &mut dec_locals);
                }
            }
            let indices: Vec<usize> = f
                .params
                .iter()
                .enumerate()
                .filter_map(|(i, p)| dec_locals.contains(&p.id).then_some(i))
                .collect();
            if !indices.is_empty() {
                rec_fn_dec_indices.insert(f.id, indices);
            }
        } else if let Some(body) = &f.body {
            let mut changed = Vec::new();
            collect_changed_self_call_param_indices(body, f.id, &f.params, &mut changed);
            if !changed.is_empty() {
                changed.sort_unstable();
                changed.dedup();
                rec_fn_dec_indices.insert(f.id, changed);
            }
        }
    }
    rec_fn_dec_indices
}

fn collect_changed_self_call_param_indices(
    expr: &TypedExpr,
    target_fn: DefId,
    fn_params: &[VarDeclHir],
    out: &mut Vec<usize>,
) {
    if let TypedExprKind::FunctionCall { func, args, .. } = &expr.kind
        && *func == target_fn
    {
        for (i, (p, a)) in fn_params.iter().zip(args.iter()).enumerate() {
            if !matches!(&a.kind, TypedExprKind::Local(id, _) if *id == p.id) {
                out.push(i);
            }
        }
    }
    let mut go =
        |e: &TypedExpr| collect_changed_self_call_param_indices(e, target_fn, fn_params, out);
    match &expr.kind {
        // These are not searched for self calls.
        TypedExprKind::FieldRead { .. }
        | TypedExprKind::ArrayLength { .. }
        | TypedExprKind::NewObject { .. }
        | TypedExprKind::Unchanged { .. }
        | TypedExprKind::MemLoc { .. }
        | TypedExprKind::NewArray { .. }
        | TypedExprKind::ConstRef(..) => {}
        TypedExprKind::StmtExpr { expr: e, .. } => go(e),
        TypedExprKind::SetComprehension {
            range,
            term,
            map_val,
            ..
        } => {
            range
                .as_deref()
                .into_iter()
                .chain(term.as_deref())
                .chain(map_val.as_deref())
                .for_each(go);
        }
        TypedExprKind::Let { rhs, body, .. } => {
            rhs.iter()
                .chain(std::iter::once(body.as_ref()))
                .for_each(go);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            go(scrutinee);
            for c in cases {
                go(&c.body);
            }
        }
        TypedExprKind::Quantifier { range, body, .. } => {
            range
                .as_deref()
                .into_iter()
                .chain(std::iter::once(body.as_ref()))
                .for_each(go);
        }
        TypedExprKind::Lambda {
            requires,
            reads,
            body,
            ..
        } => {
            requires
                .iter()
                .chain(reads)
                .chain(std::iter::once(body.as_ref()))
                .for_each(go);
        }
        _ => for_each_child(expr, &mut go),
    }
}

/// Visits the direct subexpressions of `expr`, in source order. Binding forms
/// (`Let`, `Match`, `Quantifier`, `SetComprehension`, `Lambda`) and `StmtExpr`
/// are not visited; callers handle them.
#[allow(clippy::too_many_lines)]
fn for_each_child(expr: &TypedExpr, f: &mut impl FnMut(&TypedExpr)) {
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
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e)
        | TypedExprKind::Assigned(e)
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. }
        | TypedExprKind::ConstRef(_, _, Some(e), _) => f(e),
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => {
            f(left);
            f(right);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            f(k);
            f(left);
            f(right);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            f(first);
            for (_, r) in ops {
                f(r);
            }
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. }
        | TypedExprKind::NewObject { args: xs, .. }
        | TypedExprKind::Unchanged { exprs: xs, .. }
        | TypedExprKind::FpBuiltin(_, _, xs) => {
            for x in xs {
                f(x);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                f(k);
                f(v);
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            f(receiver);
            for (_, v) in updates {
                f(v);
            }
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                f(k);
            }
            if let Some(r) = receiver {
                f(r);
            }
            for a in args {
                f(a);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args }
        | TypedExprKind::Index {
            receiver: callee,
            indices: args,
        } => {
            f(callee);
            for a in args {
                f(a);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            f(receiver);
            f(index);
            f(value);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            f(receiver);
            if let Some(s) = start {
                f(s);
            }
            if let Some(e) = end {
                f(e);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            f(cond);
            f(then_branch);
            f(else_branch);
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            if let Some(r) = receiver {
                f(r);
            }
            for i in indices {
                f(i);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                f(d);
            }
            if let Some(i) = init {
                f(i);
            }
        }
        TypedExprKind::Let { .. }
        | TypedExprKind::Match { .. }
        | TypedExprKind::Quantifier { .. }
        | TypedExprKind::SetComprehension { .. }
        | TypedExprKind::Lambda { .. }
        | TypedExprKind::StmtExpr { .. }
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::ApproxLit { .. }
        | TypedExprKind::FpConst(_, _)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Local(..)
        | TypedExprKind::ConstRef(_, _, None, _)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => {}
    }
}

/// Mutable form of [`for_each_child`], over the same children in the same order.
#[allow(clippy::too_many_lines)]
pub(crate) fn for_each_child_mut(expr: &mut TypedExpr, f: &mut impl FnMut(&mut TypedExpr)) {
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
        | TypedExprKind::Assigned(e)
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. }
        | TypedExprKind::ConstRef(_, _, Some(e), _) => f(e),
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => {
            f(left);
            f(right);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            f(k);
            f(left);
            f(right);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            f(first);
            for (_, r) in ops {
                f(r);
            }
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. }
        | TypedExprKind::NewObject { args: xs, .. }
        | TypedExprKind::Unchanged { exprs: xs, .. }
        | TypedExprKind::FpBuiltin(_, _, xs) => {
            for x in xs {
                f(x);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                f(k);
                f(v);
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            f(receiver);
            for (_, v) in updates {
                f(v);
            }
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                f(k);
            }
            if let Some(r) = receiver {
                f(r);
            }
            for a in args {
                f(a);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args }
        | TypedExprKind::Index {
            receiver: callee,
            indices: args,
        } => {
            f(callee);
            for a in args {
                f(a);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            f(receiver);
            f(index);
            f(value);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            f(receiver);
            if let Some(s) = start {
                f(s);
            }
            if let Some(e) = end {
                f(e);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            f(cond);
            f(then_branch);
            f(else_branch);
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            if let Some(r) = receiver {
                f(r);
            }
            for i in indices {
                f(i);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                f(d);
            }
            if let Some(i) = init {
                f(i);
            }
        }
        TypedExprKind::Let { .. }
        | TypedExprKind::Match { .. }
        | TypedExprKind::Quantifier { .. }
        | TypedExprKind::SetComprehension { .. }
        | TypedExprKind::Lambda { .. }
        | TypedExprKind::StmtExpr { .. }
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::ApproxLit { .. }
        | TypedExprKind::FpConst(_, _)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Local(..)
        | TypedExprKind::ConstRef(_, _, None, _)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => {}
    }
}

fn visit_pattern_exprs(pat: &TypedPattern, f: &mut impl FnMut(&TypedExpr)) {
    match pat {
        TypedPattern::Wildcard(..) => {}
        TypedPattern::Var(v) => {
            if let Some(def) = &v.default {
                f(def);
            }
        }
        TypedPattern::Lit(e) => f(e),
        TypedPattern::Ctor { args, .. } | TypedPattern::Tuple { elems: args, .. } => {
            for a in args {
                visit_pattern_exprs(a, f);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            visit_pattern_exprs(left, f);
            visit_pattern_exprs(right, f);
        }
    }
}

enum StmtPart<'a> {
    Expr(&'a TypedExpr),
    AssignedLocal(LocalId),
}

fn visit_lhs_parts(lhs: &TypedAssignLhs, f: &mut impl FnMut(StmtPart<'_>)) {
    match lhs {
        TypedAssignLhs::Local(id, _, _, _) => f(StmtPart::AssignedLocal(*id)),
        TypedAssignLhs::Field { receiver, .. } => f(StmtPart::Expr(receiver)),
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            f(StmtPart::Expr(receiver));
            for i in indices {
                f(StmtPart::Expr(i));
            }
        }
    }
}

fn visit_stmts_parts(stmts: &[TypedStmt], f: &mut impl FnMut(StmtPart<'_>)) {
    for s in stmts {
        visit_stmt_parts(s, f);
    }
}

/// Visits every expression and assigned local of `stmt` and its nested statements.
#[allow(clippy::too_many_lines)]
fn visit_stmt_parts(stmt: &TypedStmt, f: &mut impl FnMut(StmtPart<'_>)) {
    match &stmt.kind {
        TypedStmtKind::Block(xs) => visit_stmts_parts(xs, f),
        TypedStmtKind::VarDecl { vars, init } => {
            for def in vars.iter().filter_map(|v| v.default.as_deref()) {
                f(StmtPart::Expr(def));
            }
            match init {
                Some(TypedVarInit::Assign(rs)) => {
                    for r in rs {
                        if let TypedAssignRhs::Expr(e) = r {
                            f(StmtPart::Expr(e));
                        }
                    }
                }
                Some(TypedVarInit::SuchThat { predicate: e, .. }) => f(StmtPart::Expr(e)),
                None => {}
            }
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            for l in lhs {
                visit_lhs_parts(l, f);
            }
            for r in rhs {
                if let TypedAssignRhs::Expr(e) = r {
                    f(StmtPart::Expr(e));
                }
            }
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            for l in lhs {
                visit_lhs_parts(l, f);
            }
            f(StmtPart::Expr(predicate));
        }
        TypedStmtKind::MethodCall {
            receiver,
            prefix_k,
            args,
            outs,
            by_block,
            ..
        } => {
            if let Some(k) = prefix_k {
                f(StmtPart::Expr(k));
            }
            if let Some(r) = receiver {
                f(StmtPart::Expr(r));
            }
            for a in args {
                f(StmtPart::Expr(a));
            }
            for o in outs {
                visit_lhs_parts(o, f);
            }
            if let Some(blk) = by_block {
                visit_stmts_parts(blk, f);
            }
        }
        TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e, .. }
        | TypedStmtKind::AssumeWf { expr: e } => f(StmtPart::Expr(e)),
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                f(StmtPart::Expr(c));
            }
            visit_stmts_parts(then_branch, f);
            if let Some(el) = else_branch {
                visit_stmt_parts(el, f);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                f(StmtPart::Expr(g));
                visit_stmts_parts(b, f);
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
                f(StmtPart::Expr(c));
            }
            for i in invariants {
                f(StmtPart::Expr(&i.expr));
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    f(StmtPart::Expr(e));
                }
            }
            for m in modifies {
                f(StmtPart::Expr(m));
            }
            if let Some(b) = body {
                visit_stmts_parts(b, f);
            }
        }
        TypedStmtKind::For {
            var,
            start,
            end,
            invariants,
            decreases,
            modifies,
            body,
            ..
        } => {
            if let Some(def) = &var.default {
                f(StmtPart::Expr(def));
            }
            f(StmtPart::Expr(start));
            if let Some(e) = end {
                f(StmtPart::Expr(e));
            }
            for i in invariants {
                f(StmtPart::Expr(&i.expr));
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    f(StmtPart::Expr(e));
                }
            }
            for m in modifies {
                f(StmtPart::Expr(m));
            }
            if let Some(b) = body {
                visit_stmts_parts(b, f);
            }
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            f(StmtPart::Expr(scrutinee));
            for c in cases {
                visit_pattern_exprs(&c.pattern, &mut |e| f(StmtPart::Expr(e)));
                visit_stmts_parts(&c.body, f);
            }
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            f(StmtPart::Expr(expr));
            if let Some(blk) = by_block {
                visit_stmts_parts(blk, f);
            }
        }
        TypedStmtKind::Expect { expr, msg } => {
            f(StmtPart::Expr(expr));
            if let Some(m) = msg {
                f(StmtPart::Expr(m));
            }
        }
        TypedStmtKind::Calc {
            default_op_k,
            lines,
            ..
        } => {
            if let Some(dk) = default_op_k {
                f(StmtPart::Expr(dk));
            }
            for l in lines {
                f(StmtPart::Expr(&l.expr));
                if let Some(lk) = &l.op_k {
                    f(StmtPart::Expr(lk));
                }
                for h in &l.hints {
                    visit_stmts_parts(h, f);
                }
            }
        }
        TypedStmtKind::Forall {
            binders,
            range,
            ensures,
            body,
        } => {
            for def in binders.iter().filter_map(|b| b.default.as_deref()) {
                f(StmtPart::Expr(def));
            }
            if let Some(r) = range {
                f(StmtPart::Expr(r));
            }
            for e in ensures {
                f(StmtPart::Expr(e));
            }
            if let Some(b) = body {
                visit_stmts_parts(b, f);
            }
        }
        TypedStmtKind::Return { values }
        | TypedStmtKind::Print(values)
        | TypedStmtKind::Modify { frames: values, .. }
        | TypedStmtKind::Yield(values) => {
            for v in values {
                f(StmtPart::Expr(v));
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => visit_stmt_parts(inner, f),
        TypedStmtKind::Opaque {
            modifies,
            ensures,
            body,
        } => {
            for m in modifies {
                f(StmtPart::Expr(m));
            }
            for e in ensures {
                f(StmtPart::Expr(&e.expr));
            }
            visit_stmts_parts(body, f);
        }
        TypedStmtKind::Reveal { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => {}
    }
}

fn collect_rec_call_locals(
    expr: &TypedExpr,
    rec_fns: &HashSet<DefId>,
    rec_fn_dec_indices: &HashMap<DefId, Vec<usize>>,
    out_locals: &mut HashSet<LocalId>,
) -> bool {
    let mut found = false;
    if let TypedExprKind::FunctionCall {
        func,
        receiver,
        args,
        ..
    } = &expr.kind
        && rec_fns.contains(func)
    {
        found = true;
        if let Some(indices) = rec_fn_dec_indices.get(func) {
            for &idx in indices {
                if let Some(arg) = args.get(idx) {
                    collect_all_locals(arg, out_locals);
                }
            }
        } else {
            for a in receiver.as_deref().into_iter().chain(args) {
                collect_all_locals(a, out_locals);
            }
        }
    }
    let mut visit = |e: &TypedExpr| {
        found |= collect_rec_call_locals(e, rec_fns, rec_fn_dec_indices, out_locals);
    };
    match &expr.kind {
        TypedExprKind::SetComprehension {
            binders,
            range,
            term,
            map_val,
            triggers,
            ..
        } => {
            binders
                .iter()
                .filter_map(|b| b.default.as_deref())
                .chain(range.as_deref())
                .chain(term.as_deref())
                .chain(map_val.as_deref())
                .chain(triggers.iter().flatten())
                .for_each(visit);
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            triggers,
            ..
        } => {
            binders
                .iter()
                .filter_map(|b| b.default.as_deref())
                .chain(range.as_deref())
                .chain(std::iter::once(body.as_ref()))
                .chain(triggers.iter().flatten())
                .for_each(visit);
        }
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            body,
            ..
        } => {
            params
                .iter()
                .filter_map(|p| p.default.as_deref())
                .chain(requires)
                .chain(reads)
                .chain(std::iter::once(body.as_ref()))
                .for_each(visit);
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            vars.iter()
                .filter_map(|v| v.default.as_deref())
                .chain(rhs)
                .chain(std::iter::once(body.as_ref()))
                .for_each(visit);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            visit(scrutinee);
            for c in cases {
                visit_pattern_exprs(&c.pattern, &mut visit);
                visit(&c.body);
            }
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            visit_stmt_parts(stmt, &mut |part| {
                if let StmtPart::Expr(e) = part {
                    visit(e);
                }
            });
            visit(inner);
        }
        _ => for_each_child(expr, &mut visit),
    }
    found
}

fn collect_all_locals(expr: &TypedExpr, out: &mut HashSet<LocalId>) {
    match &expr.kind {
        TypedExprKind::Local(id, _) => {
            out.insert(*id);
        }
        TypedExprKind::SetComprehension {
            binders,
            range,
            term,
            map_val,
            triggers,
            ..
        } => collect_binder_scope_locals(
            binders,
            range
                .as_deref()
                .into_iter()
                .chain(term.as_deref())
                .chain(map_val.as_deref())
                .chain(triggers.iter().flatten()),
            out,
        ),
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for r in rhs {
                collect_all_locals(r, out);
            }
            collect_binder_scope_locals(vars, std::iter::once(body.as_ref()), out);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            collect_all_locals(scrutinee, out);
            for c in cases {
                visit_pattern_exprs(&c.pattern, &mut |e| collect_all_locals(e, out));
                let mut pat_ids = HashSet::new();
                collect_pattern_bound_locals(&c.pattern, &mut pat_ids);
                let mut inner = HashSet::new();
                collect_all_locals(&c.body, &mut inner);
                for id in pat_ids {
                    inner.remove(&id);
                }
                out.extend(inner);
            }
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            triggers,
            ..
        } => collect_binder_scope_locals(
            binders,
            range
                .as_deref()
                .into_iter()
                .chain(std::iter::once(body.as_ref()))
                .chain(triggers.iter().flatten()),
            out,
        ),
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            body,
            ..
        } => collect_binder_scope_locals(
            params,
            requires
                .iter()
                .chain(reads)
                .chain(std::iter::once(body.as_ref())),
            out,
        ),
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            visit_stmt_parts(stmt, &mut |part| match part {
                StmtPart::Expr(e) => collect_all_locals(e, out),
                StmtPart::AssignedLocal(id) => {
                    out.insert(id);
                }
            });
            collect_all_locals(inner, out);
        }
        _ => for_each_child(expr, &mut |c| collect_all_locals(c, out)),
    }
}

/// Binder defaults are outside the binders' scope; `scoped` is inside it.
fn collect_binder_scope_locals<'a>(
    binders: &[VarDeclHir],
    scoped: impl Iterator<Item = &'a TypedExpr>,
    out: &mut HashSet<LocalId>,
) {
    for def in binders.iter().filter_map(|b| b.default.as_deref()) {
        collect_all_locals(def, out);
    }
    let mut inner = HashSet::new();
    for e in scoped {
        collect_all_locals(e, &mut inner);
    }
    for b in binders {
        inner.remove(&b.id);
    }
    out.extend(inner);
}

enum InductionMetric {
    Standard,
    NegatedInt,
    UpperMinusInt(TypedExpr),
    Expr(TypedExpr),
}

fn select_induction_param_and_lt(
    m: &MethodHir,
    prefix_k_locals: &HashSet<LocalId>,
    rec_arg_locals: &HashSet<LocalId>,
) -> Option<(usize, InductionMetric)> {
    let int_param_index = |pid: LocalId| {
        m.params
            .iter()
            .position(|p| p.id == pid && matches!(p.ty.unwrap_subset_base(), Ty::Int | Ty::Nat))
    };
    if m.has_explicit_decreases {
        let TypedDecreases::Expr(de) = m.decreases.first()? else {
            return None;
        };
        match &de.kind {
            TypedExprKind::Local(pid, _) => {
                let idx = m
                    .params
                    .iter()
                    .position(|p| p.id == *pid && is_inductive_ty(&p.ty))?;
                return Some((idx, InductionMetric::Standard));
            }
            TypedExprKind::Unary {
                op: bayleaf_syntax::UnOp::Neg,
                expr,
            } if m.decreases.len() == 1 => {
                if let TypedExprKind::Local(pid, _) = &expr.kind {
                    return Some((int_param_index(*pid)?, InductionMetric::NegatedInt));
                }
                return None;
            }
            TypedExprKind::Binary {
                op: BinOp::Sub,
                left,
                right,
            } if m.decreases.len() == 1 => {
                if let TypedExprKind::Local(pid, _) = &right.kind
                    && !mentions_local(left, *pid)
                {
                    let idx = int_param_index(*pid)?;
                    return Some((idx, InductionMetric::UpperMinusInt((**left).clone())));
                }
                return None;
            }
            _ if is_inductive_ty(&de.ty) => {
                let mut de_locals = HashSet::new();
                collect_all_locals(de, &mut de_locals);
                let mut matched = m
                    .params
                    .iter()
                    .enumerate()
                    .filter(|(_, p)| de_locals.contains(&p.id))
                    .map(|(i, _)| i);
                if let Some(idx) = matched.next()
                    && matched.next().is_none()
                {
                    return Some((idx, InductionMetric::Expr(de.clone())));
                }
                return None;
            }
            _ => return None,
        }
    }
    let idx = m
        .params
        .iter()
        .position(|p| is_inductive_ty(&p.ty) && prefix_k_locals.contains(&p.id))
        .or_else(|| {
            m.params
                .iter()
                .position(|p| is_inductive_ty(&p.ty) && rec_arg_locals.contains(&p.id))
        })
        .or_else(|| m.params.iter().position(|p| is_inductive_ty(&p.ty)))?;
    Some((idx, InductionMetric::Standard))
}

/// `smaller <= upper && larger < smaller`.
fn build_upper_sub_decreases_lt(
    upper: &TypedExpr,
    smaller: &TypedExpr,
    larger: &TypedExpr,
) -> TypedExpr {
    let sp = larger.span;
    let le_up = bin(BinOp::Le, smaller.clone(), upper.clone(), Ty::Bool, sp);
    let gt = bin(BinOp::Lt, larger.clone(), smaller.clone(), Ty::Bool, sp);
    and_expr(le_up, gt)
}

pub(crate) fn ghost_var(id: LocalId, name: String, ty: Ty, span: Span) -> VarDeclHir {
    VarDeclHir {
        id,
        name,
        ty,
        is_ghost: true,
        is_assumption: false,
        is_new: false,
        is_older: false,
        default: None,
        span,
    }
}

pub(crate) fn local_ref(var: &VarDeclHir, span: Span) -> TypedExpr {
    TypedExpr {
        kind: TypedExprKind::Local(var.id, var.name.clone()),
        ty: var.ty.clone(),
        span,
    }
}

pub(crate) fn bin(op: BinOp, left: TypedExpr, right: TypedExpr, ty: Ty, span: Span) -> TypedExpr {
    TypedExpr {
        kind: TypedExprKind::Binary {
            op,
            left: Box::new(left),
            right: Box::new(right),
        },
        ty,
        span,
    }
}

pub(crate) fn is_codatatype_ty(ty: &Ty, codatatypes: &HashSet<DefId>) -> bool {
    matches!(
        ty.unwrap_subset_base(),
        Ty::Datatype { id, .. } if codatatypes.contains(id)
    )
}

fn int_lit(value: &str, span: Span) -> TypedExpr {
    TypedExpr {
        kind: TypedExprKind::IntLit(value.to_owned()),
        ty: Ty::Int,
        span,
    }
}

fn expr_uses_prefix_or_codatatype(expr: &TypedExpr, codatatypes: &HashSet<DefId>) -> bool {
    if is_codatatype_ty(&expr.ty, codatatypes) {
        return true;
    }
    match &expr.kind {
        TypedExprKind::PrefixEq { .. } => true,
        TypedExprKind::FunctionCall {
            prefix_k,
            receiver,
            args,
            ..
        } => {
            prefix_k.is_some()
                || receiver
                    .as_deref()
                    .is_some_and(|r| expr_uses_prefix_or_codatatype(r, codatatypes))
                || args
                    .iter()
                    .any(|a| expr_uses_prefix_or_codatatype(a, codatatypes))
        }
        TypedExprKind::Binary { left, right, .. } => {
            expr_uses_prefix_or_codatatype(left, codatatypes)
                || expr_uses_prefix_or_codatatype(right, codatatypes)
        }
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. } => {
            expr_uses_prefix_or_codatatype(e, codatatypes)
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_uses_prefix_or_codatatype(cond, codatatypes)
                || expr_uses_prefix_or_codatatype(then_branch, codatatypes)
                || expr_uses_prefix_or_codatatype(else_branch, codatatypes)
        }
        _ => false,
    }
}

fn build_lex_decreases_lt(
    m: &MethodHir,
    indices: &[usize],
    sub_map: &HashMap<LocalId, TypedExpr>,
) -> Option<TypedExpr> {
    let sp = m.span;
    let mut disj: Option<TypedExpr> = None;
    for (k, &idx_k) in indices.iter().enumerate() {
        let pk = &m.params[idx_k];
        let orig_k = local_ref(pk, sp);
        let mut term = build_decreases_lt(&sub_map[&pk.id], &orig_k, &pk.ty)?;
        for &idx_j in &indices[..k] {
            let pj = &m.params[idx_j];
            let eq_j = bin(
                BinOp::Eq,
                sub_map[&pj.id].clone(),
                local_ref(pj, sp),
                Ty::Bool,
                sp,
            );
            term = and_expr(eq_j, term);
        }
        disj = Some(match disj {
            None => term,
            Some(prev) => or_expr(prev, term),
        });
    }
    disj
}

fn build_metric_decreases_lt(
    metric: &InductionMetric,
    prime_ref: &TypedExpr,
    orig_ref: &TypedExpr,
    param: &VarDeclHir,
    sub_map: &HashMap<LocalId, TypedExpr>,
) -> Option<TypedExpr> {
    match metric {
        InductionMetric::Standard => build_decreases_lt(prime_ref, orig_ref, &param.ty),
        InductionMetric::NegatedInt => Some(build_upper_sub_decreases_lt(
            &int_lit("0", orig_ref.span),
            prime_ref,
            orig_ref,
        )),
        InductionMetric::UpperMinusInt(upper) => {
            Some(build_upper_sub_decreases_lt(upper, prime_ref, orig_ref))
        }
        InductionMetric::Expr(de) => {
            let prime_de = subst_locals_with_this(de, sub_map, None);
            build_decreases_lt(&prime_de, de, &de.ty)
        }
    }
}

/// A named induction varies exactly the selected arguments. The decreases
/// clause orders those calls but does not choose which arguments can change.
fn named_induction(
    m: &MethodHir,
    patterns: Option<&[Vec<TypedExpr>]>,
    next_id: &mut u32,
) -> Option<TypedStmt> {
    let mut binders = Vec::new();
    let mut sub_map = HashMap::new();
    for id in &m.induction_vars {
        let p = m.params.iter().find(|p| p.id == *id)?;
        let var = ghost_var(
            LocalId(*next_id),
            format!("_ind_{}", p.name),
            p.ty.clone(),
            m.span,
        );
        *next_id = next_id.saturating_add(1);
        sub_map.insert(*id, local_ref(&var, m.span));
        binders.push(var);
    }
    let instantiate = |e: &TypedExpr| subst_locals_with_this(e, &sub_map, None);
    let range = m
        .requires
        .iter()
        .map(|req| instantiate(&req.expr))
        .reduce(and_expr)
        .map(Box::new);
    let goal = m
        .ensures
        .iter()
        .map(|ens| instantiate(&ens.expr))
        .reduce(and_expr)?;
    let triggers = patterns
        .unwrap_or_default()
        .iter()
        .map(|terms| terms.iter().map(instantiate).collect())
        .collect();
    // Keep the quantifier intact for trigger selection. Boogie adds the
    // recursive call's decreases guard and its conditional canCall facts.
    let expr = TypedExpr {
        kind: TypedExprKind::Quantifier {
            kind: QuantKind::Forall,
            binders,
            range,
            body: Box::new(goal),
            triggers,
            has_induction: false,
            induction_disabled: false,
            no_split: true,
            allow_matching_loop: false,
            no_matching_loop_rewrite: true,
            no_auto_triggers: patterns.is_some(),
        },
        ty: Ty::Bool,
        span: m.span,
    };
    Some(TypedStmt {
        kind: TypedStmtKind::Assume {
            expr,
            assume_wf: false,
            origin: bayleaf_resolve::AssumeOrigin::NamedInduction,
        },
        span: m.span,
    })
}

fn build_multi_param_induction_assumption(
    m: &MethodHir,
    param: &VarDeclHir,
    metric: &InductionMetric,
    lex_indices: &[usize],
    next_id: &mut u32,
    may_infer: impl FnOnce(&[LocalId]) -> bool,
) -> Option<TypedStmt> {
    let sp = m.span;
    let quantify_only_lex = lex_indices.len() >= 2
        && lex_indices.iter().any(|&i| {
            matches!(
                m.params[i].ty.unwrap_subset_base(),
                Ty::Set(_) | Ty::MultiSet(_) | Ty::Bool | Ty::Map(..)
            )
        });
    let params: Vec<_> = m
        .params
        .iter()
        .enumerate()
        .filter(|(i, p)| {
            let in_measure = lex_indices.contains(i);
            in_measure
                || (!quantify_only_lex
                    && (p.id == param.id || !matches!(p.ty.unwrap_subset_base(), Ty::Arrow { .. })))
        })
        .map(|(_, p)| p)
        .collect();
    let selected: Vec<_> = params.iter().map(|p| p.id).collect();
    if !may_infer(&selected) {
        return None;
    }

    let mut binders = Vec::with_capacity(params.len());
    let mut sub_map = HashMap::new();
    for p in params {
        let pid = LocalId(*next_id);
        *next_id = next_id.saturating_add(1);
        let pvar = ghost_var(pid, format!("_ind_{}", p.name), p.ty.clone(), sp);
        sub_map.insert(p.id, local_ref(&pvar, sp));
        binders.push(pvar);
    }
    let orig_ref = local_ref(param, sp);
    let prime_ref = sub_map
        .get(&param.id)
        .cloned()
        .unwrap_or_else(|| orig_ref.clone());
    let dec_lt = if (2..=3).contains(&lex_indices.len()) {
        build_lex_decreases_lt(m, lex_indices, &sub_map)
    } else {
        None
    }
    .or_else(|| build_metric_decreases_lt(metric, &prime_ref, &orig_ref, param, &sub_map))?;
    let instantiate = |e: &TypedExpr| subst_locals_with_this(e, &sub_map, None);
    let conj = m
        .requires
        .iter()
        .fold(dec_lt, |acc, req| and_expr(acc, instantiate(&req.expr)));
    let goal = m
        .ensures
        .iter()
        .map(|ens| instantiate(&ens.expr))
        .reduce(and_expr)?;
    Some(assume_induction_hypothesis(
        binders,
        conj,
        goal,
        Vec::new(),
        sp,
    ))
}

/// `assume forall binders :: antecedent ==> goal`.
fn assume_induction_hypothesis(
    binders: Vec<VarDeclHir>,
    antecedent: TypedExpr,
    goal: TypedExpr,
    triggers: Vec<Vec<TypedExpr>>,
    sp: Span,
) -> TypedStmt {
    let body = bin(BinOp::Implies, antecedent, goal, Ty::Bool, sp);
    let quant = TypedExpr {
        kind: TypedExprKind::Quantifier {
            kind: QuantKind::Forall,
            binders,
            range: None,
            body: Box::new(body),
            triggers,
            has_induction: false,
            induction_disabled: false,
            no_split: false,
            allow_matching_loop: false,
            no_matching_loop_rewrite: false,
            no_auto_triggers: false,
        },
        ty: Ty::Bool,
        span: sp,
    };
    TypedStmt {
        kind: TypedStmtKind::Assume {
            expr: quant,
            assume_wf: false,
            origin: bayleaf_resolve::AssumeOrigin::Synthetic,
        },
        span: sp,
    }
}

fn should_use_multi_param_induction(
    m: &MethodHir,
    codatatypes: &HashSet<DefId>,
    rec_arg_locals: &HashSet<LocalId>,
    force_all: bool,
) -> bool {
    m.params.len() > 1
        && (m
            .requires
            .iter()
            .any(|r| expr_uses_prefix_or_codatatype(&r.expr, codatatypes))
            || m.ensures
                .iter()
                .any(|e| expr_uses_prefix_or_codatatype(&e.expr, codatatypes))
            || m.params
                .iter()
                .any(|p| is_codatatype_ty(&p.ty, codatatypes))
            || (m.params.len() <= 6
                && ((force_all
                    && m.params.iter().any(|p| {
                        is_inductive_ty(&p.ty)
                            && !matches!(p.ty.unwrap_subset_base(), Ty::Arrow { .. })
                    }))
                    || m.params
                        .iter()
                        .filter(|p| {
                            rec_arg_locals.contains(&p.id)
                                && !matches!(p.ty.unwrap_subset_base(), Ty::Arrow { .. })
                        })
                        .count()
                        > 1)))
}

fn collect_prefix_k_locals(expr: &TypedExpr, out: &mut HashSet<LocalId>) {
    if let TypedExprKind::PrefixEq { k, .. }
    | TypedExprKind::FunctionCall {
        prefix_k: Some(k), ..
    } = &expr.kind
        && let TypedExprKind::Local(pid, _) = &k.kind
    {
        out.insert(*pid);
    }
    match &expr.kind {
        TypedExprKind::PrefixEq { .. }
        | TypedExprKind::FunctionCall { .. }
        | TypedExprKind::Unary { .. }
        | TypedExprKind::Cardinality(_)
        | TypedExprKind::Cast { .. }
        | TypedExprKind::Old { .. }
        | TypedExprKind::Binary { .. }
        | TypedExprKind::If { .. } => {
            for_each_child(expr, &mut |c| collect_prefix_k_locals(c, out));
        }
        TypedExprKind::Let { rhs, body, .. } => {
            for r in rhs {
                collect_prefix_k_locals(r, out);
            }
            collect_prefix_k_locals(body, out);
        }
        TypedExprKind::Quantifier { range, body, .. } => {
            if let Some(r) = range {
                collect_prefix_k_locals(r, out);
            }
            collect_prefix_k_locals(body, out);
        }
        _ => {}
    }
}

fn lex_induction_indices(
    m: &MethodHir,
    prefix_k_locals: &HashSet<LocalId>,
    rec_arg_locals: &HashSet<LocalId>,
) -> Vec<usize> {
    if m.has_explicit_decreases {
        return Vec::new();
    }
    let mut indices = Vec::new();
    for (i, p) in m.params.iter().enumerate() {
        if is_inductive_ty(&p.ty) && prefix_k_locals.contains(&p.id) {
            indices.push(i);
        }
    }
    for (i, p) in m.params.iter().enumerate() {
        if is_inductive_ty(&p.ty) && rec_arg_locals.contains(&p.id) && !indices.contains(&i) {
            indices.push(i);
        }
    }
    if !prefix_k_locals.is_empty() && indices.len() > 3 {
        indices.truncate(3);
    }
    indices
}

fn collect_single_ind_triggers(
    prime_id: LocalId,
    prime_ref: &TypedExpr,
    conj: &TypedExpr,
    goal: &TypedExpr,
    rec_fns: &HashSet<DefId>,
) -> Vec<Vec<TypedExpr>> {
    let mut triggers = Vec::new();
    let mut seen_triggers = HashSet::new();
    let mut inner_bound = HashSet::new();
    collect_rec_call_triggers(
        conj,
        rec_fns,
        prime_id,
        &mut inner_bound,
        &mut seen_triggers,
        &mut triggers,
    );
    collect_rec_call_triggers(
        goal,
        rec_fns,
        prime_id,
        &mut inner_bound,
        &mut seen_triggers,
        &mut triggers,
    );
    if matches!(prime_ref.ty.unwrap_subset_base(), Ty::Seq(_)) {
        // Only use |s| if it occurs in the contract. If the same contract
        // mentions |f(s)|, the |s| pattern would also match that new term
        // and generate |f(f(s))|, and so on.
        let mut direct = false;
        let mut expanded = false;
        for expr in [conj, goal] {
            sequence_lengths(expr, prime_id, &mut direct, &mut expanded);
        }
        if direct && (!expanded || triggers.is_empty()) {
            triggers.push(vec![TypedExpr {
                kind: TypedExprKind::Cardinality(Box::new(prime_ref.clone())),
                ty: Ty::Nat,
                span: prime_ref.span,
            }]);
        }
    }
    triggers
}

fn sequence_lengths(expr: &TypedExpr, target: LocalId, direct: &mut bool, expanded: &mut bool) {
    if let TypedExprKind::Cardinality(receiver) = &expr.kind
        && matches!(receiver.ty.unwrap_subset_base(), Ty::Seq(_))
    {
        if matches!(receiver.kind, TypedExprKind::Local(id, _) if id == target) {
            *direct = true;
        } else if mentions_local(receiver, target) {
            *expanded = true;
        }
    }
    for_each_child(expr, &mut |child| {
        sequence_lengths(child, target, direct, expanded);
    });
}

struct InductionLocals<'a> {
    prefix: &'a HashSet<LocalId>,
    recursive_args: &'a HashSet<LocalId>,
}

fn build_induction_assumption(
    m: &MethodHir,
    rec_fns: &HashSet<DefId>,
    codatatypes: &HashSet<DefId>,
    locals: &InductionLocals<'_>,
    force_all: bool,
    next_id: &mut u32,
    may_infer: impl FnOnce(&[LocalId]) -> bool,
) -> Option<TypedStmt> {
    let InductionLocals {
        prefix: prefix_k_locals,
        recursive_args: rec_arg_locals,
    } = locals;
    let sp = m.span;
    let (idx, metric) = select_induction_param_and_lt(m, prefix_k_locals, rec_arg_locals)?;
    let param = &m.params[idx];
    if should_use_multi_param_induction(m, codatatypes, rec_arg_locals, force_all) {
        let lex_indices = lex_induction_indices(m, prefix_k_locals, rec_arg_locals);
        return build_multi_param_induction_assumption(
            m,
            param,
            &metric,
            &lex_indices,
            next_id,
            may_infer,
        );
    }
    if !may_infer(&[param.id]) {
        return None;
    }

    let prime_id = LocalId(*next_id);
    *next_id = next_id.saturating_add(1);
    let prime_var = ghost_var(
        prime_id,
        format!("$ind_{}", param.name),
        param.ty.clone(),
        sp,
    );
    let orig_ref = local_ref(param, sp);
    let prime_ref = local_ref(&prime_var, sp);

    let sub_map = HashMap::from([(param.id, prime_ref.clone())]);
    let dec_lt = build_metric_decreases_lt(&metric, &prime_ref, &orig_ref, param, &sub_map)?;

    let instantiate = |e: &TypedExpr| subst_local(e, param.id, &prime_ref);
    let conj = m
        .requires
        .iter()
        .fold(dec_lt, |acc, req| and_expr(acc, instantiate(&req.expr)));
    let goal = m
        .ensures
        .iter()
        .map(|ens| instantiate(&ens.expr))
        .reduce(and_expr)?;
    let triggers = collect_single_ind_triggers(prime_id, &prime_ref, &conj, &goal, rec_fns);

    Some(assume_induction_hypothesis(
        vec![prime_var],
        conj,
        goal,
        triggers,
        sp,
    ))
}

#[allow(clippy::too_many_lines)]
fn collect_rec_call_triggers(
    expr: &TypedExpr,
    rec_fns: &HashSet<DefId>,
    target: LocalId,
    inner_bound: &mut HashSet<LocalId>,
    seen: &mut HashSet<String>,
    out: &mut Vec<Vec<TypedExpr>>,
) {
    if out.len() >= 6 {
        return;
    }
    if let TypedExprKind::FunctionCall { func, .. } = &expr.kind
        && rec_fns.contains(func)
        && mentions_valid_target(expr, target, inner_bound)
        && seen.insert(canonical_expr_key(expr))
    {
        out.push(vec![expr.clone()]);
    }
    match &expr.kind {
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for r in rhs {
                collect_rec_call_triggers(r, rec_fns, target, inner_bound, seen, out);
            }
            collect_rec_call_triggers_under(
                vars.iter().map(|v| v.id),
                std::iter::once(body.as_ref()),
                rec_fns,
                target,
                inner_bound,
                seen,
                out,
            );
        }
        TypedExprKind::Match { scrutinee, cases } => {
            collect_rec_call_triggers(scrutinee, rec_fns, target, inner_bound, seen, out);
            for c in cases {
                let mut pat_ids = HashSet::new();
                collect_pattern_bound_locals(&c.pattern, &mut pat_ids);
                collect_rec_call_triggers_under(
                    pat_ids.into_iter(),
                    std::iter::once(&c.body),
                    rec_fns,
                    target,
                    inner_bound,
                    seen,
                    out,
                );
            }
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            triggers,
            ..
        } => collect_rec_call_triggers_under(
            binders.iter().map(|b| b.id),
            range
                .as_deref()
                .into_iter()
                .chain(std::iter::once(body.as_ref()))
                .chain(triggers.iter().flatten()),
            rec_fns,
            target,
            inner_bound,
            seen,
            out,
        ),
        TypedExprKind::SetComprehension {
            binders,
            range,
            term,
            map_val,
            triggers,
            ..
        } => collect_rec_call_triggers_under(
            binders.iter().map(|b| b.id),
            range
                .as_deref()
                .into_iter()
                .chain(term.as_deref())
                .chain(map_val.as_deref())
                .chain(triggers.iter().flatten()),
            rec_fns,
            target,
            inner_bound,
            seen,
            out,
        ),
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            body,
            ..
        } => collect_rec_call_triggers_under(
            params.iter().map(|p| p.id),
            requires
                .iter()
                .chain(reads)
                .chain(std::iter::once(body.as_ref())),
            rec_fns,
            target,
            inner_bound,
            seen,
            out,
        ),
        _ => for_each_child(expr, &mut |c| {
            collect_rec_call_triggers(c, rec_fns, target, inner_bound, seen, out);
        }),
    }
}

/// Searches `scoped` with `binders` marked as bound, unless they shadow `target`.
fn collect_rec_call_triggers_under<'a>(
    binders: impl Iterator<Item = LocalId>,
    scoped: impl Iterator<Item = &'a TypedExpr>,
    rec_fns: &HashSet<DefId>,
    target: LocalId,
    inner_bound: &mut HashSet<LocalId>,
    seen: &mut HashSet<String>,
    out: &mut Vec<Vec<TypedExpr>>,
) {
    let binders: Vec<LocalId> = binders.collect();
    if binders.contains(&target) {
        return;
    }
    let added: Vec<LocalId> = binders
        .into_iter()
        .filter(|id| inner_bound.insert(*id))
        .collect();
    for e in scoped {
        collect_rec_call_triggers(e, rec_fns, target, inner_bound, seen, out);
    }
    for id in added {
        inner_bound.remove(&id);
    }
}

fn stmts_call_self_or_scc(
    stmts: &[TypedStmt],
    self_id: DefId,
    self_scc: Option<usize>,
    method_scc: &HashMap<DefId, Option<usize>>,
) -> bool {
    stmts.iter().any(|s| match &s.kind {
        TypedStmtKind::MethodCall { method, .. } => {
            *method == self_id
                || (self_scc.is_some() && method_scc.get(method).copied().flatten() == self_scc)
        }
        TypedStmtKind::Block(inner) | TypedStmtKind::Opaque { body: inner, .. } => {
            stmts_call_self_or_scc(inner, self_id, self_scc, method_scc)
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            stmts_call_self_or_scc(std::slice::from_ref(inner), self_id, self_scc, method_scc)
        }
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            stmts_call_self_or_scc(then_branch, self_id, self_scc, method_scc)
                || else_branch.as_ref().is_some_and(|e| {
                    stmts_call_self_or_scc(std::slice::from_ref(e), self_id, self_scc, method_scc)
                })
        }
        TypedStmtKind::IfCase { cases } => cases
            .iter()
            .any(|(_, b, _)| stmts_call_self_or_scc(b, self_id, self_scc, method_scc)),
        TypedStmtKind::While { body, .. }
        | TypedStmtKind::For { body, .. }
        | TypedStmtKind::Forall { body, .. } => body
            .as_deref()
            .is_some_and(|b| stmts_call_self_or_scc(b, self_id, self_scc, method_scc)),
        TypedStmtKind::Match { cases, .. } => cases
            .iter()
            .any(|c| stmts_call_self_or_scc(&c.body, self_id, self_scc, method_scc)),
        _ => false,
    })
}

fn stmts_has_empty_if_branch(stmts: &[TypedStmt]) -> bool {
    stmts.iter().any(|s| match &s.kind {
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            then_branch.is_empty()
                || matches!(
                    else_branch.as_deref().map(|e| &e.kind),
                    Some(TypedStmtKind::Block(b)) if b.is_empty()
                )
                || stmts_has_empty_if_branch(then_branch)
                || else_branch
                    .as_ref()
                    .is_some_and(|e| stmts_has_empty_if_branch(std::slice::from_ref(e)))
        }
        TypedStmtKind::Block(inner) | TypedStmtKind::Opaque { body: inner, .. } => {
            stmts_has_empty_if_branch(inner)
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            stmts_has_empty_if_branch(std::slice::from_ref(inner))
        }
        TypedStmtKind::IfCase { cases } => {
            cases.iter().any(|(_, b, _)| stmts_has_empty_if_branch(b))
        }
        TypedStmtKind::While { body, .. }
        | TypedStmtKind::For { body, .. }
        | TypedStmtKind::Forall { body, .. } => {
            body.as_deref().is_some_and(stmts_has_empty_if_branch)
        }
        TypedStmtKind::Match { cases, .. } => {
            cases.iter().any(|c| stmts_has_empty_if_branch(&c.body))
        }
        _ => false,
    })
}

fn mentions_local(expr: &TypedExpr, target: LocalId) -> bool {
    let mut locals = HashSet::new();
    collect_all_locals(expr, &mut locals);
    locals.contains(&target)
}

fn mentions_valid_target(
    expr: &TypedExpr,
    target: LocalId,
    inner_bound: &HashSet<LocalId>,
) -> bool {
    let mut locals = HashSet::new();
    collect_all_locals(expr, &mut locals);
    locals.contains(&target) && inner_bound.is_disjoint(&locals)
}

fn is_inductive_ty(ty: &Ty) -> bool {
    matches!(
        ty.unwrap_subset_base(),
        Ty::Nat
            | Ty::Int
            | Ty::Ordinal
            | Ty::Seq(_)
            | Ty::Set(_)
            | Ty::MultiSet(_)
            | Ty::Bool
            | Ty::Map(..)
            | Ty::Datatype { .. }
    )
}

fn build_decreases_lt(smaller: &TypedExpr, larger: &TypedExpr, ty: &Ty) -> Option<TypedExpr> {
    let sp = larger.span;
    let compare = |op: BinOp, left: TypedExpr, right: TypedExpr| bin(op, left, right, Ty::Bool, sp);
    match ty.unwrap_subset_base() {
        Ty::Nat | Ty::Int | Ty::Ordinal => {
            let non_neg = compare(BinOp::Le, int_lit("0", sp), smaller.clone());
            let lt = compare(BinOp::Lt, smaller.clone(), larger.clone());
            Some(and_expr(non_neg, lt))
        }
        Ty::Set(_) | Ty::MultiSet(_) => Some(compare(BinOp::Lt, smaller.clone(), larger.clone())),
        Ty::Bool => Some(and_expr(
            TypedExpr {
                kind: TypedExprKind::Unary {
                    op: bayleaf_syntax::UnOp::Not,
                    expr: Box::new(smaller.clone()),
                },
                ty: Ty::Bool,
                span: sp,
            },
            larger.clone(),
        )),
        Ty::Map(k, _) => {
            let keys = |e: &TypedExpr| TypedExpr {
                kind: TypedExprKind::MapMember {
                    receiver: Box::new(e.clone()),
                    member: bayleaf_resolve::MapMemberKind::Keys,
                },
                ty: Ty::Set(k.clone()),
                span: sp,
            };
            Some(compare(BinOp::Lt, keys(smaller), keys(larger)))
        }
        // Structural induction follows the same rank relation as a recursive
        // call. An explicit decreases |s| is already an integer measure.
        Ty::Seq(_) | Ty::Datatype { .. } => {
            Some(compare(BinOp::DecreasesTo, larger.clone(), smaller.clone()))
        }
        _ => None,
    }
}

fn and_expr(left: TypedExpr, right: TypedExpr) -> TypedExpr {
    let sp = left.span;
    bin(BinOp::And, left, right, Ty::Bool, sp)
}

fn or_expr(left: TypedExpr, right: TypedExpr) -> TypedExpr {
    let sp = left.span;
    bin(BinOp::Or, left, right, Ty::Bool, sp)
}

fn subst_local_var_decl_default(v: &mut VarDeclHir, target: LocalId, rep: &TypedExpr) {
    if let Some(def) = &mut v.default {
        **def = subst_local(def, target, rep);
    }
}

fn subst_local_pattern(pat: &mut TypedPattern, target: LocalId, rep: &TypedExpr) {
    match pat {
        TypedPattern::Wildcard(..) => {}
        TypedPattern::Var(v) => subst_local_var_decl_default(v, target, rep),
        TypedPattern::Lit(e) => *e = subst_local(e, target, rep),
        TypedPattern::Ctor { args, .. } | TypedPattern::Tuple { elems: args, .. } => {
            for a in args {
                subst_local_pattern(a, target, rep);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            subst_local_pattern(left, target, rep);
            subst_local_pattern(right, target, rep);
        }
    }
}

fn subst_local_assign_lhs(lhs: &mut TypedAssignLhs, target: LocalId, rep: &TypedExpr) {
    match lhs {
        TypedAssignLhs::Local(id, name, _, _) => {
            if *id == target
                && let TypedExprKind::Local(rep_id, rep_name) = &rep.kind
            {
                *id = *rep_id;
                name.clone_from(rep_name);
            }
        }
        TypedAssignLhs::Field { receiver, .. } => {
            **receiver = subst_local(receiver, target, rep);
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            **receiver = subst_local(receiver, target, rep);
            for i in indices {
                *i = subst_local(i, target, rep);
            }
        }
    }
}

fn subst_local_stmts(stmts: &mut [TypedStmt], target: LocalId, rep: &TypedExpr) -> bool {
    let mut shadowed = false;
    for s in stmts {
        if shadowed {
            break;
        }
        shadowed = subst_local_stmt(s, target, rep);
    }
    shadowed
}

#[allow(clippy::too_many_lines)]
fn subst_local_stmt(stmt: &mut TypedStmt, target: LocalId, rep: &TypedExpr) -> bool {
    match &mut stmt.kind {
        TypedStmtKind::Block(xs) => {
            subst_local_stmts(xs, target, rep);
            false
        }
        TypedStmtKind::VarDecl { vars, init } => {
            for v in vars.iter_mut() {
                subst_local_var_decl_default(v, target, rep);
            }
            let binds_target = vars.iter().any(|v| v.id == target);
            match init {
                Some(TypedVarInit::Assign(rs)) => {
                    for r in rs {
                        if let TypedAssignRhs::Expr(e) = r {
                            *e = subst_local(e, target, rep);
                        }
                    }
                }
                Some(TypedVarInit::SuchThat { predicate: e, .. }) if !binds_target => {
                    *e = subst_local(e, target, rep);
                }
                Some(TypedVarInit::SuchThat { .. }) | None => {}
            }
            binds_target
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            for l in lhs {
                subst_local_assign_lhs(l, target, rep);
            }
            for r in rhs {
                if let TypedAssignRhs::Expr(e) = r {
                    *e = subst_local(e, target, rep);
                }
            }
            false
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            for l in lhs {
                subst_local_assign_lhs(l, target, rep);
            }
            *predicate = subst_local(predicate, target, rep);
            false
        }
        TypedStmtKind::MethodCall {
            receiver,
            prefix_k,
            args,
            outs,
            by_block,
            ..
        } => {
            if let Some(k) = prefix_k {
                **k = subst_local(k, target, rep);
            }
            if let Some(r) = receiver {
                *r = subst_local(r, target, rep);
            }
            for a in args {
                *a = subst_local(a, target, rep);
            }
            for o in outs {
                subst_local_assign_lhs(o, target, rep);
            }
            if let Some(blk) = by_block {
                subst_local_stmts(blk, target, rep);
            }
            false
        }
        TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e, .. }
        | TypedStmtKind::AssumeWf { expr: e } => {
            *e = subst_local(e, target, rep);
            false
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                *c = subst_local(c, target, rep);
            }
            subst_local_stmts(then_branch, target, rep);
            if let Some(el) = else_branch {
                subst_local_stmt(el, target, rep);
            }
            false
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                *g = subst_local(g, target, rep);
                subst_local_stmts(b, target, rep);
            }
            false
        }
        TypedStmtKind::While {
            cond,
            invariants,
            decreases,
            modifies,
            body,
        } => {
            if let Some(c) = cond {
                *c = subst_local(c, target, rep);
            }
            for i in invariants {
                i.expr = subst_local(&i.expr, target, rep);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    *e = subst_local(e, target, rep);
                }
            }
            for m in modifies {
                *m = subst_local(m, target, rep);
            }
            if let Some(b) = body {
                subst_local_stmts(b, target, rep);
            }
            false
        }
        TypedStmtKind::For {
            var,
            start,
            end,
            invariants,
            decreases,
            modifies,
            body,
            ..
        } => {
            subst_local_var_decl_default(var, target, rep);
            *start = subst_local(start, target, rep);
            if let Some(e) = end {
                *e = subst_local(e, target, rep);
            }
            if var.id != target {
                for i in invariants {
                    i.expr = subst_local(&i.expr, target, rep);
                }
                for d in decreases {
                    if let TypedDecreases::Expr(e) = d {
                        *e = subst_local(e, target, rep);
                    }
                }
                for m in modifies {
                    *m = subst_local(m, target, rep);
                }
                if let Some(b) = body {
                    subst_local_stmts(b, target, rep);
                }
            }
            false
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            *scrutinee = subst_local(scrutinee, target, rep);
            for c in cases {
                subst_local_pattern(&mut c.pattern, target, rep);
                let mut pat_ids = HashSet::new();
                collect_pattern_bound_locals(&c.pattern, &mut pat_ids);
                if !pat_ids.contains(&target) {
                    subst_local_stmts(&mut c.body, target, rep);
                }
            }
            false
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            *expr = subst_local(expr, target, rep);
            if let Some(blk) = by_block {
                subst_local_stmts(blk, target, rep);
            }
            false
        }
        TypedStmtKind::Expect { expr, msg } => {
            *expr = subst_local(expr, target, rep);
            if let Some(m) = msg {
                *m = subst_local(m, target, rep);
            }
            false
        }
        TypedStmtKind::Calc {
            default_op_k,
            lines,
            ..
        } => {
            if let Some(dk) = default_op_k {
                *dk = subst_local(dk, target, rep);
            }
            for l in lines {
                l.expr = subst_local(&l.expr, target, rep);
                if let Some(lk) = &mut l.op_k {
                    *lk = subst_local(lk, target, rep);
                }
                for h in &mut l.hints {
                    subst_local_stmts(h, target, rep);
                }
            }
            false
        }
        TypedStmtKind::Forall {
            binders,
            range,
            ensures,
            body,
        } => {
            for b in binders.iter_mut() {
                subst_local_var_decl_default(b, target, rep);
            }
            if binders.iter().all(|b| b.id != target) {
                if let Some(r) = range {
                    *r = subst_local(r, target, rep);
                }
                for e in ensures {
                    *e = subst_local(e, target, rep);
                }
                if let Some(b) = body {
                    subst_local_stmts(b, target, rep);
                }
            }
            false
        }
        TypedStmtKind::Return { values }
        | TypedStmtKind::Print(values)
        | TypedStmtKind::Modify { frames: values, .. }
        | TypedStmtKind::Yield(values) => {
            for v in values {
                *v = subst_local(v, target, rep);
            }
            false
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            subst_local_stmt(inner, target, rep);
            false
        }
        TypedStmtKind::Opaque {
            modifies,
            ensures,
            body,
        } => {
            for m in modifies {
                *m = subst_local(m, target, rep);
            }
            for e in ensures {
                e.expr = subst_local(&e.expr, target, rep);
            }
            subst_local_stmts(body, target, rep);
            false
        }
        TypedStmtKind::Reveal { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => false,
    }
}

#[allow(clippy::too_many_lines)]
fn subst_local(expr: &TypedExpr, target: LocalId, rep: &TypedExpr) -> TypedExpr {
    let mut out = expr.clone();
    match &mut out.kind {
        TypedExprKind::Local(id, _) => {
            if *id == target {
                return rep.clone();
            }
        }
        TypedExprKind::SetComprehension {
            binders,
            range,
            term,
            map_val,
            triggers,
            ..
        } => {
            for b in binders.iter_mut() {
                subst_local_var_decl_default(b, target, rep);
            }
            if binders.iter().all(|b| b.id != target) {
                if let Some(r) = range {
                    **r = subst_local(r, target, rep);
                }
                if let Some(t) = term {
                    **t = subst_local(t, target, rep);
                }
                if let Some(v) = map_val {
                    **v = subst_local(v, target, rep);
                }
                for tg in triggers {
                    for t in tg {
                        *t = subst_local(t, target, rep);
                    }
                }
            }
        }
        TypedExprKind::Let {
            vars,
            is_such_that,
            rhs,
            body,
            ..
        } => {
            for v in vars.iter_mut() {
                subst_local_var_decl_default(v, target, rep);
            }
            let binds_target = vars.iter().any(|v| v.id == target);
            if !*is_such_that || !binds_target {
                for r in rhs {
                    *r = subst_local(r, target, rep);
                }
            }
            if !binds_target {
                **body = subst_local(body, target, rep);
            }
        }
        TypedExprKind::Match { scrutinee, cases } => {
            **scrutinee = subst_local(scrutinee, target, rep);
            for c in cases {
                subst_local_pattern(&mut c.pattern, target, rep);
                let mut pat_ids = HashSet::new();
                collect_pattern_bound_locals(&c.pattern, &mut pat_ids);
                if !pat_ids.contains(&target) {
                    c.body = subst_local(&c.body, target, rep);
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
            for b in binders.iter_mut() {
                subst_local_var_decl_default(b, target, rep);
            }
            if binders.iter().all(|b| b.id != target) {
                if let Some(r) = range {
                    **r = subst_local(r, target, rep);
                }
                **body = subst_local(body, target, rep);
                for tg in triggers {
                    for t in tg {
                        *t = subst_local(t, target, rep);
                    }
                }
            }
        }
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            body,
            ..
        } => {
            for p in params.iter_mut() {
                subst_local_var_decl_default(p, target, rep);
            }
            if params.iter().all(|p| p.id != target) {
                for r in requires {
                    *r = subst_local(r, target, rep);
                }
                for r in reads {
                    *r = subst_local(r, target, rep);
                }
                **body = subst_local(body, target, rep);
            }
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            let shadowed = subst_local_stmt(stmt, target, rep);
            if !shadowed {
                **inner = subst_local(inner, target, rep);
            }
        }
        _ => for_each_child_mut(&mut out, &mut |c| *c = subst_local(c, target, rep)),
    }
    out
}

pub(crate) fn expr_mentions_any_local(expr: &TypedExpr, targets: &HashSet<LocalId>) -> bool {
    if targets.is_empty() {
        return false;
    }
    let mut locals = HashSet::new();
    collect_all_locals(expr, &mut locals);
    targets.iter().any(|t| locals.contains(t))
}

#[allow(clippy::too_many_lines)]
pub(crate) fn subst_locals_with_this(
    expr: &TypedExpr,
    map: &HashMap<LocalId, TypedExpr>,
    this_rep: Option<&TypedExpr>,
) -> TypedExpr {
    if map.is_empty() && this_rep.is_none() {
        return expr.clone();
    }
    let mut out = expr.clone();
    if matches!(&out.kind, TypedExprKind::This)
        && let Some(rep) = this_rep
    {
        return rep.clone();
    }
    if let TypedExprKind::Local(id, _) = &out.kind
        && let Some(rep) = map.get(id)
    {
        return rep.clone();
    }
    match &mut out.kind {
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for r in rhs {
                *r = subst_locals_with_this(r, map, this_rep);
            }
            let mut inner_map = map.clone();
            for v in vars {
                inner_map.remove(&v.id);
            }
            **body = subst_locals_with_this(body, &inner_map, this_rep);
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            triggers,
            ..
        } => {
            let mut inner_map = map.clone();
            for b in binders {
                inner_map.remove(&b.id);
            }
            if let Some(r) = range {
                **r = subst_locals_with_this(r, &inner_map, this_rep);
            }
            **body = subst_locals_with_this(body, &inner_map, this_rep);
            for tg in triggers {
                for t in tg {
                    *t = subst_locals_with_this(t, &inner_map, this_rep);
                }
            }
        }
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            body,
            ..
        } => {
            let mut inner_map = map.clone();
            for p in params {
                inner_map.remove(&p.id);
            }
            for r in requires {
                *r = subst_locals_with_this(r, &inner_map, this_rep);
            }
            for r in reads {
                *r = subst_locals_with_this(r, &inner_map, this_rep);
            }
            **body = subst_locals_with_this(body, &inner_map, this_rep);
        }
        TypedExprKind::SetComprehension {
            binders,
            range,
            term,
            map_val,
            triggers,
            ..
        } => {
            let mut inner_map = map.clone();
            for b in binders {
                inner_map.remove(&b.id);
            }
            if let Some(r) = range {
                **r = subst_locals_with_this(r, &inner_map, this_rep);
            }
            if let Some(t) = term {
                **t = subst_locals_with_this(t, &inner_map, this_rep);
            }
            if let Some(v) = map_val {
                **v = subst_locals_with_this(v, &inner_map, this_rep);
            }
            for tg in triggers {
                for t in tg {
                    *t = subst_locals_with_this(t, &inner_map, this_rep);
                }
            }
        }
        // These are not substituted into.
        TypedExprKind::Match { .. }
        | TypedExprKind::StmtExpr { .. }
        | TypedExprKind::NewObject { .. }
        | TypedExprKind::Unchanged { .. }
        | TypedExprKind::MemLoc { .. }
        | TypedExprKind::NewArray { .. } => {}
        _ => for_each_child_mut(&mut out, &mut |c| {
            *c = subst_locals_with_this(c, map, this_rep);
        }),
    }
    out
}
