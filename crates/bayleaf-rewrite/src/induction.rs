use std::collections::{HashMap, HashSet};

use bayleaf_resolve::{
    DefId, LocalId, MethodHir, ResolvedProgram, Ty, TypedDecreases, TypedExpr, TypedExprKind,
    TypedStmt, TypedStmtKind, VarDeclHir,
};
use bayleaf_syntax::{BinOp, MethodKind, QuantKind};

/// Inject automatic well-founded induction hypotheses into bodyless lemmas matching Dafny 4.11.0.
pub fn inject_lemma_induction(prog: &mut ResolvedProgram, manual_only: bool) {
    if manual_only {
        return;
    }
    let recursive_fns: HashSet<DefId> = prog
        .functions
        .iter()
        .filter(|f| f.is_recursive)
        .map(|f| f.id)
        .collect();
    let mut rec_fn_dec_indices: HashMap<DefId, Vec<usize>> = HashMap::new();
    for f in &prog.functions {
        if f.is_recursive && !f.decreases.is_empty() {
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
        }
    }
    let mut next_id = 2_000_000_u32;
    for m in &mut prog.methods {
        if m.kind != MethodKind::Lemma || m.induction_disabled || m.ensures.is_empty() {
            continue;
        }
        let body_empty = m.body.as_ref().is_some_and(Vec::is_empty);
        if !body_empty {
            continue;
        }
        let mut rec_arg_locals = HashSet::new();
        let mut has_rec_call = m.is_recursive;
        for req in &m.requires {
            has_rec_call |= collect_rec_call_locals(
                &req.expr,
                &recursive_fns,
                &rec_fn_dec_indices,
                &mut rec_arg_locals,
            );
        }
        for ens in &m.ensures {
            has_rec_call |= collect_rec_call_locals(
                &ens.expr,
                &recursive_fns,
                &rec_fn_dec_indices,
                &mut rec_arg_locals,
            );
        }
        if !has_rec_call {
            continue;
        }
        if let Some(ih) =
            build_induction_assumption(m, &recursive_fns, &rec_arg_locals, &mut next_id)
            && let Some(body) = &mut m.body
        {
            body.insert(0, ih);
        }
    }
}

#[allow(clippy::too_many_lines)]
fn collect_rec_call_locals(
    expr: &TypedExpr,
    rec_fns: &HashSet<DefId>,
    rec_fn_dec_indices: &HashMap<DefId, Vec<usize>>,
    out_locals: &mut HashSet<LocalId>,
) -> bool {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            ..
        } => {
            let mut found = rec_fns.contains(func);
            if found {
                if let Some(indices) = rec_fn_dec_indices.get(func) {
                    for &idx in indices {
                        if let Some(arg) = args.get(idx) {
                            collect_all_locals(arg, out_locals);
                        }
                    }
                } else {
                    if let Some(r) = receiver {
                        collect_all_locals(r, out_locals);
                    }
                    for a in args {
                        collect_all_locals(a, out_locals);
                    }
                }
            }
            if let Some(r) = receiver {
                found |= collect_rec_call_locals(r, rec_fns, rec_fn_dec_indices, out_locals);
            }
            for a in args {
                found |= collect_rec_call_locals(a, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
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
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e) => {
            collect_rec_call_locals(e, rec_fns, rec_fn_dec_indices, out_locals)
        }
        TypedExprKind::Binary { left, right, .. } => {
            let l = collect_rec_call_locals(left, rec_fns, rec_fn_dec_indices, out_locals);
            let r = collect_rec_call_locals(right, rec_fns, rec_fn_dec_indices, out_locals);
            l || r
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. } => {
            let mut found = false;
            for x in xs {
                found |= collect_rec_call_locals(x, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedExprKind::SeqComprehension { len, init } => {
            let a = collect_rec_call_locals(len, rec_fns, rec_fn_dec_indices, out_locals);
            let b = collect_rec_call_locals(init, rec_fns, rec_fn_dec_indices, out_locals);
            a || b
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            let mut found = false;
            for (k, v) in entries {
                found |= collect_rec_call_locals(k, rec_fns, rec_fn_dec_indices, out_locals);
                found |= collect_rec_call_locals(v, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            let mut found =
                collect_rec_call_locals(receiver, rec_fns, rec_fn_dec_indices, out_locals);
            for (_, v) in updates {
                found |= collect_rec_call_locals(v, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            let mut found =
                collect_rec_call_locals(callee, rec_fns, rec_fn_dec_indices, out_locals);
            for a in args {
                found |= collect_rec_call_locals(a, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedExprKind::Index { receiver, indices } => {
            let mut found =
                collect_rec_call_locals(receiver, rec_fns, rec_fn_dec_indices, out_locals);
            for i in indices {
                found |= collect_rec_call_locals(i, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            let a = collect_rec_call_locals(receiver, rec_fns, rec_fn_dec_indices, out_locals);
            let b = collect_rec_call_locals(index, rec_fns, rec_fn_dec_indices, out_locals);
            let c = collect_rec_call_locals(value, rec_fns, rec_fn_dec_indices, out_locals);
            a || b || c
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            let mut found =
                collect_rec_call_locals(receiver, rec_fns, rec_fn_dec_indices, out_locals);
            if let Some(s) = start {
                found |= collect_rec_call_locals(s, rec_fns, rec_fn_dec_indices, out_locals);
            }
            if let Some(e) = end {
                found |= collect_rec_call_locals(e, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let a = collect_rec_call_locals(cond, rec_fns, rec_fn_dec_indices, out_locals);
            let b = collect_rec_call_locals(then_branch, rec_fns, rec_fn_dec_indices, out_locals);
            let c = collect_rec_call_locals(else_branch, rec_fns, rec_fn_dec_indices, out_locals);
            a || b || c
        }
        TypedExprKind::Let { rhs, body, .. } => {
            let mut found = false;
            for r in rhs {
                found |= collect_rec_call_locals(r, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found | collect_rec_call_locals(body, rec_fns, rec_fn_dec_indices, out_locals)
        }
        TypedExprKind::Quantifier { range, body, .. } => {
            let mut found = false;
            if let Some(r) = range {
                found |= collect_rec_call_locals(r, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found | collect_rec_call_locals(body, rec_fns, rec_fn_dec_indices, out_locals)
        }
        TypedExprKind::Lambda {
            requires,
            reads,
            body,
            ..
        } => {
            let mut found = false;
            for r in requires {
                found |= collect_rec_call_locals(r, rec_fns, rec_fn_dec_indices, out_locals);
            }
            for r in reads {
                found |= collect_rec_call_locals(r, rec_fns, rec_fn_dec_indices, out_locals);
            }
            found | collect_rec_call_locals(body, rec_fns, rec_fn_dec_indices, out_locals)
        }
        _ => false,
    }
}

fn collect_all_locals(expr: &TypedExpr, out: &mut HashSet<LocalId>) {
    match &expr.kind {
        TypedExprKind::Local(id, _) => {
            out.insert(*id);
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
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e) => collect_all_locals(e, out),
        TypedExprKind::Binary { left, right, .. } => {
            collect_all_locals(left, out);
            collect_all_locals(right, out);
        }
        TypedExprKind::Index { receiver, indices } => {
            collect_all_locals(receiver, out);
            for i in indices {
                collect_all_locals(i, out);
            }
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            collect_all_locals(receiver, out);
            if let Some(s) = start {
                collect_all_locals(s, out);
            }
            if let Some(e) = end {
                collect_all_locals(e, out);
            }
        }
        TypedExprKind::FunctionCall { receiver, args, .. } => {
            if let Some(r) = receiver {
                collect_all_locals(r, out);
            }
            for a in args {
                collect_all_locals(a, out);
            }
        }
        TypedExprKind::DatatypeCtor { args, .. } | TypedExprKind::Tuple(args) => {
            for a in args {
                collect_all_locals(a, out);
            }
        }
        _ => {}
    }
}

fn build_induction_assumption(
    m: &MethodHir,
    rec_fns: &HashSet<DefId>,
    rec_arg_locals: &HashSet<LocalId>,
    next_id: &mut u32,
) -> Option<TypedStmt> {
    let sp = m.span;
    let idx = m
        .params
        .iter()
        .position(|p| is_inductive_ty(&p.ty) && rec_arg_locals.contains(&p.id))
        .or_else(|| m.params.iter().position(|p| is_inductive_ty(&p.ty)))?;
    let param = &m.params[idx];
    let prime_id = LocalId(*next_id);
    *next_id = next_id.saturating_add(1);
    let prime_var = VarDeclHir {
        id: prime_id,
        name: format!("_ind_{}", param.name),
        ty: param.ty.clone(),
        is_ghost: true,
        is_assumption: false,
        is_new: false,
        default: None,
        span: sp,
    };
    let orig_ref = TypedExpr {
        kind: TypedExprKind::Local(param.id, param.name.clone()),
        ty: param.ty.clone(),
        span: sp,
    };
    let prime_ref = TypedExpr {
        kind: TypedExprKind::Local(prime_id, prime_var.name.clone()),
        ty: param.ty.clone(),
        span: sp,
    };

    let dec_lt = build_decreases_lt(&prime_ref, &orig_ref, &param.ty)?;

    let mut conj = dec_lt;
    for req in &m.requires {
        let inst_req = subst_local(&req.expr, param.id, &prime_ref);
        conj = and_expr(conj, inst_req);
    }

    let mut ens_conj = None;
    for ens in &m.ensures {
        let inst_ens = subst_local(&ens.expr, param.id, &prime_ref);
        ens_conj = Some(match ens_conj {
            None => inst_ens,
            Some(prev) => and_expr(prev, inst_ens),
        });
    }
    let goal = ens_conj?;

    let mut triggers = Vec::new();
    let mut seen_triggers = HashSet::new();
    if matches!(param.ty.unwrap_subset_base(), Ty::Seq(_)) {
        let seq_len = TypedExpr {
            kind: TypedExprKind::Cardinality(Box::new(prime_ref)),
            ty: Ty::Nat,
            span: sp,
        };
        seen_triggers.insert(format!("{:?}", seq_len.kind));
        triggers.push(vec![seq_len]);
    }
    collect_rec_call_triggers(&conj, rec_fns, prime_id, &mut seen_triggers, &mut triggers);
    collect_rec_call_triggers(&goal, rec_fns, prime_id, &mut seen_triggers, &mut triggers);

    let body = TypedExpr {
        kind: TypedExprKind::Binary {
            op: BinOp::Implies,
            left: Box::new(conj),
            right: Box::new(goal),
        },
        ty: Ty::Bool,
        span: sp,
    };

    let quant = TypedExpr {
        kind: TypedExprKind::Quantifier {
            kind: QuantKind::Forall,
            binders: vec![prime_var],
            range: None,
            body: Box::new(body),
            triggers,
        },
        ty: Ty::Bool,
        span: sp,
    };

    Some(TypedStmt {
        kind: TypedStmtKind::Assume { expr: quant },
        span: sp,
    })
}

fn collect_rec_call_triggers(
    expr: &TypedExpr,
    rec_fns: &HashSet<DefId>,
    target: LocalId,
    seen: &mut HashSet<String>,
    out: &mut Vec<Vec<TypedExpr>>,
) {
    if out.len() >= 6 {
        return;
    }
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            ..
        } => {
            if rec_fns.contains(func) && mentions_local(expr, target) {
                let k = format!("{:?}", expr.kind);
                if seen.insert(k) {
                    out.push(vec![expr.clone()]);
                }
            }
            if let Some(r) = receiver {
                collect_rec_call_triggers(r, rec_fns, target, seen, out);
            }
            for a in args {
                collect_rec_call_triggers(a, rec_fns, target, seen, out);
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
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e) => {
            collect_rec_call_triggers(e, rec_fns, target, seen, out);
        }
        TypedExprKind::Binary { left, right, .. } => {
            collect_rec_call_triggers(left, rec_fns, target, seen, out);
            collect_rec_call_triggers(right, rec_fns, target, seen, out);
        }
        TypedExprKind::Index { receiver, indices } => {
            collect_rec_call_triggers(receiver, rec_fns, target, seen, out);
            for i in indices {
                collect_rec_call_triggers(i, rec_fns, target, seen, out);
            }
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            collect_rec_call_triggers(receiver, rec_fns, target, seen, out);
            if let Some(s) = start {
                collect_rec_call_triggers(s, rec_fns, target, seen, out);
            }
            if let Some(e) = end {
                collect_rec_call_triggers(e, rec_fns, target, seen, out);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_rec_call_triggers(cond, rec_fns, target, seen, out);
            collect_rec_call_triggers(then_branch, rec_fns, target, seen, out);
            collect_rec_call_triggers(else_branch, rec_fns, target, seen, out);
        }
        TypedExprKind::Let { rhs, body, .. } => {
            for r in rhs {
                collect_rec_call_triggers(r, rec_fns, target, seen, out);
            }
            collect_rec_call_triggers(body, rec_fns, target, seen, out);
        }
        TypedExprKind::Quantifier { range, body, .. } => {
            if let Some(r) = range {
                collect_rec_call_triggers(r, rec_fns, target, seen, out);
            }
            collect_rec_call_triggers(body, rec_fns, target, seen, out);
        }
        _ => {}
    }
}

fn mentions_local(expr: &TypedExpr, target: LocalId) -> bool {
    let mut locals = HashSet::new();
    collect_all_locals(expr, &mut locals);
    locals.contains(&target)
}

fn is_inductive_ty(ty: &Ty) -> bool {
    matches!(
        ty.unwrap_subset_base(),
        Ty::Nat | Ty::Int | Ty::Seq(_) | Ty::Datatype { .. }
    )
}

fn build_decreases_lt(smaller: &TypedExpr, larger: &TypedExpr, ty: &Ty) -> Option<TypedExpr> {
    let sp = larger.span;
    let zero = TypedExpr {
        kind: TypedExprKind::IntLit("0".to_owned()),
        ty: Ty::Int,
        span: sp,
    };
    match ty.unwrap_subset_base() {
        Ty::Nat | Ty::Int => {
            let non_neg = TypedExpr {
                kind: TypedExprKind::Binary {
                    op: BinOp::Le,
                    left: Box::new(zero),
                    right: Box::new(smaller.clone()),
                },
                ty: Ty::Bool,
                span: sp,
            };
            let lt = TypedExpr {
                kind: TypedExprKind::Binary {
                    op: BinOp::Lt,
                    left: Box::new(smaller.clone()),
                    right: Box::new(larger.clone()),
                },
                ty: Ty::Bool,
                span: sp,
            };
            Some(and_expr(non_neg, lt))
        }
        Ty::Seq(_) => {
            let s_len = TypedExpr {
                kind: TypedExprKind::Cardinality(Box::new(smaller.clone())),
                ty: Ty::Nat,
                span: sp,
            };
            let l_len = TypedExpr {
                kind: TypedExprKind::Cardinality(Box::new(larger.clone())),
                ty: Ty::Nat,
                span: sp,
            };
            Some(TypedExpr {
                kind: TypedExprKind::Binary {
                    op: BinOp::Lt,
                    left: Box::new(s_len),
                    right: Box::new(l_len),
                },
                ty: Ty::Bool,
                span: sp,
            })
        }
        Ty::Datatype { .. } => Some(TypedExpr {
            kind: TypedExprKind::Binary {
                op: BinOp::DecreasesTo,
                left: Box::new(smaller.clone()),
                right: Box::new(larger.clone()),
            },
            ty: Ty::Bool,
            span: sp,
        }),
        _ => None,
    }
}

fn and_expr(left: TypedExpr, right: TypedExpr) -> TypedExpr {
    let sp = left.span;
    TypedExpr {
        kind: TypedExprKind::Binary {
            op: BinOp::And,
            left: Box::new(left),
            right: Box::new(right),
        },
        ty: Ty::Bool,
        span: sp,
    }
}

#[allow(clippy::too_many_lines)]
fn subst_local(expr: &TypedExpr, target: LocalId, rep: &TypedExpr) -> TypedExpr {
    let mut out = expr.clone();
    match &mut out.kind {
        TypedExprKind::Local(id, _) if *id == target => return rep.clone(),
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
        | TypedExprKind::Allocated(e) => {
            **e = subst_local(e, target, rep);
        }
        TypedExprKind::Binary { left, right, .. } => {
            **left = subst_local(left, target, rep);
            **right = subst_local(right, target, rep);
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. } => {
            for x in xs {
                *x = subst_local(x, target, rep);
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            **len = subst_local(len, target, rep);
            **init = subst_local(init, target, rep);
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                *k = subst_local(k, target, rep);
                *v = subst_local(v, target, rep);
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            **receiver = subst_local(receiver, target, rep);
            for (_, v) in updates {
                *v = subst_local(v, target, rep);
            }
        }
        TypedExprKind::FunctionCall { receiver, args, .. } => {
            if let Some(r) = receiver {
                **r = subst_local(r, target, rep);
            }
            for a in args {
                *a = subst_local(a, target, rep);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            **callee = subst_local(callee, target, rep);
            for a in args {
                *a = subst_local(a, target, rep);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            **receiver = subst_local(receiver, target, rep);
            for i in indices {
                *i = subst_local(i, target, rep);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            **receiver = subst_local(receiver, target, rep);
            **index = subst_local(index, target, rep);
            **value = subst_local(value, target, rep);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            **receiver = subst_local(receiver, target, rep);
            if let Some(s) = start {
                **s = subst_local(s, target, rep);
            }
            if let Some(e) = end {
                **e = subst_local(e, target, rep);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            **cond = subst_local(cond, target, rep);
            **then_branch = subst_local(then_branch, target, rep);
            **else_branch = subst_local(else_branch, target, rep);
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for r in rhs {
                *r = subst_local(r, target, rep);
            }
            if vars.iter().all(|v| v.id != target) {
                **body = subst_local(body, target, rep);
            }
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            triggers,
            ..
        } if binders.iter().all(|b| b.id != target) => {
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
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            body,
            ..
        } if params.iter().all(|p| p.id != target) => {
            for r in requires {
                *r = subst_local(r, target, rep);
            }
            for r in reads {
                *r = subst_local(r, target, rep);
            }
            **body = subst_local(body, target, rep);
        }
        _ => {}
    }
    out
}
