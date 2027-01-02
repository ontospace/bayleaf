use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::hash::BuildHasher;
use std::rc::Rc;

use bayleaf_core::Span;
use bayleaf_resolve::visitor::{function_contains_hide, method_contains_hide};
use bayleaf_resolve::{
    AssertOnly, ClassHir, DefId, FunctionHir, LocalId, MethodHir, NEXT_STMT_PROOF, SpecClauseHir,
    SpecKind, Ty, TypeParamHir, TypedAssignLhs, TypedAssignRhs, TypedDecreases, TypedExpr,
    TypedExprKind, TypedStmt, TypedStmtKind, TypedVarInit, VarDeclHir,
};
use bayleaf_syntax::{BinOp, FunctionKind};

use crate::ir::ast::{
    AssertMeta, BBinOp, BoogieCmd, BoogieExpr, BoogieProc, BoogieSort, CALL_PRECONDITION,
    CapturedState, Check, InlineSite, RevealCmd, TRACKER_PREFIX,
};
use crate::ir::proof_dep::ProofDepKind;
use crate::lower::LowerCtx;
use crate::lower::expr::{
    TerminationSite, WfItem, array_dim_length_fn, array_index_error, array_index_field,
    close_wf_items, emit_wf_cmds, forget_reads_checks, lower_assert_expr, lower_expr,
    lower_fact_expr, lower_frame_expr, mark_branch, obj_in_lowered_frames, postpone_reads_checks,
    wf_expr, wf_expr_with_callee_decreases, wf_precondition,
};
use crate::lower::goals::{
    BodyResult, Goal, GoalError, GoalPart, body_results, push_goal, split_goal,
};
use crate::lower::loop_measure::{
    MeasureStep, call_checks, guess_loop_measure, measure_at_most, measure_bounds,
    measure_decreases, measure_of_call, measure_of_override, sequence_rank_fact,
};
use crate::lower::reads::{ReadsFrame, check_callee_frame};

#[path = "iterator.rs"]
mod iterator;

pub use iterator::lower_iterator;

fn requires_dep_span(expr: &TypedExpr) -> Span {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::Implies,
            right,
            ..
        } => requires_dep_span(right),
        _ => expr_full_span(expr),
    }
}

fn expr_full_span(expr: &TypedExpr) -> Span {
    let merge = |a: Span, b: Span| {
        if a.file == b.file {
            Span::new(a.file, a.start.min(b.start), a.end.max(b.end))
        } else {
            a
        }
    };
    match &expr.kind {
        TypedExprKind::Binary { left, right, .. } => {
            merge(expr_full_span(left), expr_full_span(right))
        }
        TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::Cast { expr: inner, .. }
        | TypedExprKind::IsType { expr: inner, .. } => merge(expr.span, expr_full_span(inner)),
        TypedExprKind::FieldRead { receiver, .. }
        | TypedExprKind::DatatypeDestructor { receiver, .. }
        | TypedExprKind::TupleIndex { receiver, .. }
        | TypedExprKind::Index { receiver, .. } => merge(expr_full_span(receiver), expr.span),
        _ => expr.span,
    }
}

pub(super) fn quantifier_fuel(ctx: &LowerCtx<'_>, fuel: Option<&BoogieExpr>) -> Option<BoogieExpr> {
    if ctx.def_rec_scc.is_none() && fuel.is_some() {
        Some(BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]))
    } else {
        fuel.cloned()
    }
}

fn emit_tautology_assert_seeds(
    pb: &mut ProcBuilder<'_, '_>,
    expr: &TypedExpr,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) {
    let seed_root = match &expr.kind {
        TypedExprKind::Binary {
            op: bayleaf_syntax::BinOp::Or,
            left,
            right,
        } => {
            if let TypedExprKind::Unary {
                op: bayleaf_syntax::UnOp::Not,
                expr: r,
            } = &right.kind
                && lower_expr(pb.ctx, left, &pb.env, fuel.cloned())
                    == lower_expr(pb.ctx, r, &pb.env, fuel.cloned())
            {
                Some(left.as_ref())
            } else if let TypedExprKind::Unary {
                op: bayleaf_syntax::UnOp::Not,
                expr: l,
            } = &left.kind
                && lower_expr(pb.ctx, l, &pb.env, fuel.cloned())
                    == lower_expr(pb.ctx, right, &pb.env, fuel.cloned())
            {
                Some(right.as_ref())
            } else if matches!(right.kind, TypedExprKind::BoolLit(true)) {
                Some(left.as_ref())
            } else {
                None
            }
        }
        TypedExprKind::Binary {
            op:
                bayleaf_syntax::BinOp::Eq
                | bayleaf_syntax::BinOp::Equiv
                | bayleaf_syntax::BinOp::Implies,
            left,
            right,
        } if lower_expr(pb.ctx, left, &pb.env, fuel.cloned())
            == lower_expr(pb.ctx, right, &pb.env, fuel.cloned()) =>
        {
            Some(left.as_ref())
        }
        _ => None,
    };
    if let Some(root) = seed_root {
        seed_assert_terms(pb, root, fuel, out);
    }
}

#[allow(clippy::too_many_lines)]
fn seed_assert_terms(
    pb: &mut ProcBuilder<'_, '_>,
    expr: &TypedExpr,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            let val = lower_expr(pb.ctx, expr, &pb.env, fuel.cloned());
            let sort = pb.ctx.sort_of_ty(&expr.ty);
            let seed_var = pb.ctx.fresh_var("assert_seed");
            pb.locals.push((seed_var.clone(), sort));
            out.push(BoogieCmd::Assume(BoogieExpr::eq(
                BoogieExpr::var(&seed_var),
                val,
            )));
            if let Some(k) = prefix_k {
                seed_assert_terms(pb, k, fuel, out);
            }
            if let Some(r) = receiver {
                seed_assert_terms(pb, r, fuel, out);
            }
            for a in args {
                seed_assert_terms(pb, a, fuel, out);
            }
        }
        TypedExprKind::Apply { callee, args } => {
            let val = lower_expr(pb.ctx, expr, &pb.env, fuel.cloned());
            let sort = pb.ctx.sort_of_ty(&expr.ty);
            let seed_var = pb.ctx.fresh_var("assert_seed");
            pb.locals.push((seed_var.clone(), sort));
            out.push(BoogieCmd::Assume(BoogieExpr::eq(
                BoogieExpr::var(&seed_var),
                val,
            )));
            seed_assert_terms(pb, callee, fuel, out);
            for a in args {
                seed_assert_terms(pb, a, fuel, out);
            }
        }
        TypedExprKind::Binary {
            op:
                bayleaf_syntax::BinOp::And | bayleaf_syntax::BinOp::Or | bayleaf_syntax::BinOp::Implies,
            left,
            ..
        } => seed_assert_terms(pb, left, fuel, out),
        TypedExprKind::Binary {
            op: bayleaf_syntax::BinOp::Explies,
            right,
            ..
        } => seed_assert_terms(pb, right, fuel, out),
        TypedExprKind::Binary { left, right, .. } => {
            seed_assert_terms(pb, left, fuel, out);
            seed_assert_terms(pb, right, fuel, out);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            seed_assert_terms(pb, k, fuel, out);
            seed_assert_terms(pb, left, fuel, out);
            seed_assert_terms(pb, right, fuel, out);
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
        | TypedExprKind::Allocated(e)
        | TypedExprKind::Assigned(e)
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ConstRef(_, _, Some(e), _)
        | TypedExprKind::ArrayLength { receiver: e, .. } => seed_assert_terms(pb, e, fuel, out),
        TypedExprKind::If { cond, .. } => seed_assert_terms(pb, cond, fuel, out),
        TypedExprKind::Index { receiver, indices } => {
            seed_assert_terms(pb, receiver, fuel, out);
            for i in indices {
                seed_assert_terms(pb, i, fuel, out);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            seed_assert_terms(pb, receiver, fuel, out);
            seed_assert_terms(pb, index, fuel, out);
            seed_assert_terms(pb, value, fuel, out);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            seed_assert_terms(pb, receiver, fuel, out);
            if let Some(s) = start {
                seed_assert_terms(pb, s, fuel, out);
            }
            if let Some(e) = end {
                seed_assert_terms(pb, e, fuel, out);
            }
        }
        TypedExprKind::DatatypeCtor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::SeqDisplay(args)
        | TypedExprKind::SetDisplay { elems: args, .. }
        | TypedExprKind::MultiSetDisplay(args)
        | TypedExprKind::NewObject { args, .. } => {
            for a in args {
                seed_assert_terms(pb, a, fuel, out);
            }
        }
        TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            seed_assert_terms(pb, callee, fuel, out);
            for a in args {
                seed_assert_terms(pb, a, fuel, out);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                seed_assert_terms(pb, k, fuel, out);
                seed_assert_terms(pb, v, fuel, out);
            }
        }
        _ => {}
    }
}

fn method_uses_heap(ctx: &LowerCtx<'_>, id: DefId) -> bool {
    ctx.heap_methods.contains(&id) || ctx.heap_funcs.contains(&id)
}

fn assume_var_constraints(
    ctx: &LowerCtx<'_>,
    var_expr: &BoogieExpr,
    ty: &Ty,
    cmds: &mut Vec<BoogieCmd>,
) {
    if let Some(tc) = ctx.type_constraint(var_expr, ty) {
        cmds.push(BoogieCmd::Assume(tc));
    }
    cmds.extend((ctx.arrow_facts(var_expr, ty).into_iter()).map(BoogieCmd::Assume));
    if let Some(ag) = ctx.assumption_only_type_guard(var_expr, ty) {
        cmds.push(BoogieCmd::Assume(ag));
    }
}

fn assume_var_and_alloc_constraints(
    ctx: &LowerCtx<'_>,
    uses_heap: bool,
    var_expr: &BoogieExpr,
    ty: &Ty,
    heap: &BoogieExpr,
    cmds: &mut Vec<BoogieCmd>,
) {
    assume_var_constraints(ctx, var_expr, ty, cmds);
    if uses_heap && let Some(ac) = ctx.alloc_constraint(var_expr, ty, heap) {
        cmds.push(BoogieCmd::Assume(ac));
    }
}

fn find_overridden_trait_method<'a>(ctx: &'a LowerCtx<'_>, m: &MethodHir) -> Option<&'a MethodHir> {
    if m.is_static {
        return None;
    }
    let owner = m.enclosing_datatype?;
    let extends = ctx
        .classes_by_id
        .get(&owner)
        .map(|c| &c.extends)
        .or_else(|| ctx.datatypes_by_id.get(&owner).map(|d| &d.extends))
        .or_else(|| ctx.traits_by_id.get(&owner).map(|t| &t.extends))?;
    for tid in ctx.collect_trait_ancestors(extends) {
        if let Some(tr) = ctx.traits_by_id.get(&tid) {
            for mid in &tr.methods {
                if let Some(pm) = ctx.methods_by_id.get(mid).copied()
                    && !pm.is_static
                    && pm.name == m.name
                {
                    return Some(pm);
                }
            }
        }
    }
    None
}

pub(crate) fn find_overridden_trait_function<'a>(
    ctx: &'a LowerCtx<'_>,
    f: &FunctionHir,
) -> Option<&'a FunctionHir> {
    if f.is_static {
        return None;
    }
    let owner = f.enclosing_datatype?;
    let extends = ctx
        .classes_by_id
        .get(&owner)
        .map(|c| &c.extends)
        .or_else(|| ctx.datatypes_by_id.get(&owner).map(|d| &d.extends))
        .or_else(|| ctx.traits_by_id.get(&owner).map(|t| &t.extends))?;
    for tid in ctx.collect_trait_ancestors(extends) {
        if let Some(tr) = ctx.traits_by_id.get(&tid) {
            for fid in &tr.functions {
                if let Some(pf) = ctx.functions_by_id.get(fid).copied()
                    && !pf.is_static
                    && pf.name == f.name
                {
                    return Some(pf);
                }
            }
        }
    }
    None
}

fn map_override_env<S: BuildHasher>(
    ctx: &LowerCtx<'_>,
    parent_this: Option<&VarDeclHir>,
    parent_params: &[VarDeclHir],
    child_this: Option<&VarDeclHir>,
    cur_this: Option<&BoogieExpr>,
    child_params: &[VarDeclHir],
    child_env: &HashMap<LocalId, BoogieExpr, S>,
) -> HashMap<LocalId, BoogieExpr> {
    let mut p_env = HashMap::new();
    if let (Some(pt), Some(ct)) = (parent_this, cur_this) {
        let coerced_this = child_this.map_or_else(
            || ct.clone(),
            |c_tp| ctx.coerce_to_expected_sort(ct.clone(), &c_tp.ty, &pt.ty),
        );
        p_env.insert(pt.id, coerced_this);
    }
    for (pp, cp) in parent_params.iter().zip(child_params.iter()) {
        if let Some(ce) = child_env.get(&cp.id) {
            p_env.insert(
                pp.id,
                ctx.coerce_to_expected_sort(ce.clone(), &cp.ty, &pp.ty),
            );
        }
    }
    p_env
}

pub(super) fn find_trait_type_args(
    ctx: &LowerCtx<'_>,
    owner: DefId,
    target_trait: DefId,
) -> Option<Vec<Ty>> {
    let direct = ctx
        .classes_by_id
        .get(&owner)
        .map(|c| c.extends.as_slice())
        .or_else(|| {
            ctx.datatypes_by_id
                .get(&owner)
                .map(|d| d.extends.as_slice())
        })
        .or_else(|| ctx.traits_by_id.get(&owner).map(|t| t.extends.as_slice()))?;
    let mut stack: Vec<Vec<Ty>> = vec![direct.to_vec()];
    let mut seen = HashSet::new();
    while let Some(cur_extends) = stack.pop() {
        for ty in cur_extends {
            if let Ty::Trait { id, args, .. } = ty.unwrap_subset_base() {
                if *id == target_trait {
                    return Some(args.clone());
                }
                if seen.insert(*id)
                    && let Some(tr) = ctx.traits_by_id.get(id)
                {
                    let mapping: Vec<(u32, Ty)> = tr
                        .type_params
                        .iter()
                        .zip(args.iter())
                        .map(|(tp, arg)| (tp.id, arg.clone()))
                        .collect();
                    let next = tr
                        .extends
                        .iter()
                        .map(|e| e.substitute_params(&mapping))
                        .collect();
                    stack.push(next);
                }
            }
        }
    }
    None
}

fn push_override_type_tags(
    ctx: &mut LowerCtx<'_>,
    child_owner: Option<DefId>,
    parent_owner: Option<DefId>,
    child_tps: &[bayleaf_resolve::TypeParamHir],
    parent_tps: &[bayleaf_resolve::TypeParamHir],
) -> (HashMap<u32, BoogieExpr>, HashMap<u32, Ty>) {
    let prev = (
        ctx.active_type_param_tags.clone(),
        ctx.active_type_param_tys.clone(),
    );
    let mut pairs: Vec<(u32, BoogieExpr, Ty)> = Vec::new();
    if let (Some(cid), Some(pid)) = (child_owner, parent_owner)
        && let Some(tr) = ctx.traits_by_id.get(&pid).copied()
        && let Some(args) = find_trait_type_args(ctx, cid, pid)
    {
        for (tp, arg) in tr.type_params.iter().zip(args.iter()) {
            pairs.push((tp.id, ctx.type_tag_expr(arg), arg.clone()));
        }
    }
    for (ptp, ctp) in parent_tps.iter().zip(child_tps.iter()) {
        let cty = Ty::TypeParam {
            id: ctp.id,
            name: ctp.name.clone(),
        };
        pairs.push((ptp.id, ctx.type_tag_expr(&cty), cty));
    }
    for (tp_id, tag, arg) in pairs {
        ctx.active_type_param_tags.insert(tp_id, tag);
        ctx.active_type_param_tys.insert(tp_id, arg);
    }
    prev
}

/// `$IsGoodHeap`-style assumption of the one-argument heap predicate `pred`.
fn assume_heap_pred(pred: &str, heap: &BoogieExpr) -> BoogieCmd {
    BoogieCmd::Assume(BoogieExpr::app(pred, vec![heap.clone()]))
}

fn is_allocated(heap: &BoogieExpr, obj: &BoogieExpr) -> BoogieExpr {
    BoogieExpr::app(
        "Unbox_Bool",
        vec![BoogieExpr::app(
            "read",
            vec![heap.clone(), obj.clone(), BoogieExpr::var("alloc")],
        )],
    )
}

fn forall_o(body: BoogieExpr) -> BoogieExpr {
    BoogieExpr::forall(
        vec![("$o".to_owned(), BoogieSort::Ref)],
        Vec::new(),
        None,
        body,
    )
}

fn guarded(guard: Option<&BoogieExpr>, cond: BoogieExpr) -> BoogieExpr {
    match guard {
        Some(g) => BoogieExpr::implies(g.clone(), cond),
        None => cond,
    }
}

fn lower_conjunction<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    clauses: &[SpecClauseHir],
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
) -> Option<BoogieExpr> {
    clauses
        .iter()
        .map(|c| lower_expr(ctx, &c.expr, env, fuel.cloned()))
        .reduce(BoogieExpr::and)
}

fn lower_decreases_exprs<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    decreases: &[TypedDecreases],
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
) -> (Vec<BoogieExpr>, Vec<Ty>) {
    decreases
        .iter()
        .filter_map(|d| {
            let TypedDecreases::Expr(e) = d else {
                return None;
            };
            Some((lower_expr(ctx, e, env, fuel.cloned()), e.ty.clone()))
        })
        .unzip()
}

/// Runs `lower` with `this` and the type-parameter tags rebound from the overriding member to the
/// trait member it overrides.
fn in_parent_scope<T>(
    ctx: &mut LowerCtx<'_>,
    (child_owner, child_tps): (Option<DefId>, &[bayleaf_resolve::TypeParamHir]),
    (parent_owner, parent_tps): (Option<DefId>, &[bayleaf_resolve::TypeParamHir]),
    parent_this: Option<&VarDeclHir>,
    parent_env: &HashMap<LocalId, BoogieExpr>,
    lower: impl FnOnce(&mut LowerCtx<'_>) -> T,
) -> T {
    let (prev_tp_tags, prev_tp_tys) =
        push_override_type_tags(ctx, child_owner, parent_owner, child_tps, parent_tps);
    let prev_this = ctx.cur_this.clone();
    let prev_this_sort = ctx.cur_this_sort.clone();
    if let Some(pt) = parent_this
        && let Some(pe) = parent_env.get(&pt.id).cloned()
    {
        ctx.cur_this = Some(pe);
        ctx.cur_this_sort = Some(ctx.sort_of_ty(&pt.ty));
    }
    let result = lower(ctx);
    ctx.cur_this = prev_this;
    ctx.cur_this_sort = prev_this_sort;
    ctx.active_type_param_tags = prev_tp_tags;
    ctx.active_type_param_tys = prev_tp_tys;
    result
}

fn check_trait_override_reads<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    f: &FunctionHir,
    env: &HashMap<LocalId, BoogieExpr, S>,
    body: &mut Vec<BoogieCmd>,
) {
    let Some(parent_f) = find_overridden_trait_function(ctx, f) else {
        return;
    };
    if parent_f.reads_star {
        return;
    }
    if f.reads_star {
        let meta = ctx.alloc_assert(
            f.span,
            None,
            "accessed object in function could not be proved to be in the parent trait's reads clause",
            "well-formedness",
        );
        body.push(BoogieCmd::Assert(meta, BoogieExpr::BoolLit(false)));
        return;
    }
    if f.reads.is_empty() {
        return;
    }
    let parent_f = parent_f.clone();
    let parent_env = map_override_env(
        ctx,
        parent_f.this_param.as_ref(),
        &parent_f.params,
        f.this_param.as_ref(),
        ctx.cur_this.as_ref(),
        &f.params,
        env,
    );
    let mut child_frames = Vec::with_capacity(f.reads.len());
    for r in &f.reads {
        child_frames.push(lower_frame_expr(ctx, r, env, None));
    }
    let (parent_frames, parent_req_conj) = in_parent_scope(
        ctx,
        (f.enclosing_datatype, &f.type_params),
        (parent_f.enclosing_datatype, &parent_f.type_params),
        parent_f.this_param.as_ref(),
        &parent_env,
        |ctx| {
            let mut frames = Vec::with_capacity(parent_f.reads.len());
            for r in &parent_f.reads {
                frames.push(lower_frame_expr(ctx, r, &parent_env, None));
            }
            let req = lower_conjunction(ctx, &parent_f.requires, &parent_env, None);
            (frames, req)
        },
    );
    let o_var = BoogieExpr::var("$o");
    let lhs = obj_in_lowered_frames(ctx, &o_var, &child_frames);
    let rhs = obj_in_lowered_frames(ctx, &o_var, &parent_frames);
    let subset_forall = forall_o(BoogieExpr::implies(lhs, rhs));
    let cond = guarded(parent_req_conj.as_ref(), subset_forall);
    let meta = ctx.alloc_assert(
        f.span,
        None,
        "accessed object in function could not be proved to be in the parent trait's reads clause",
        "well-formedness",
    );
    body.push(BoogieCmd::Assert(meta, cond));
}

fn check_trait_override_modifies<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    m: &MethodHir,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
    pre_cmds: &mut Vec<BoogieCmd>,
) {
    let Some(parent_m) = find_overridden_trait_method(ctx, m) else {
        return;
    };
    if m.modifies.is_empty() {
        return;
    }
    let parent_m = parent_m.clone();
    let parent_env = map_override_env(
        ctx,
        parent_m.this_param.as_ref(),
        &parent_m.params,
        m.this_param.as_ref(),
        ctx.cur_this.as_ref(),
        &m.params,
        env,
    );
    let o_var = BoogieExpr::var("$o");
    let heap = ctx.cur_heap.clone();
    let lhs = obj_in_frame_expr(ctx, &o_var, &m.modifies, env, heap.clone(), fuel);
    let (rhs, parent_req_conj) = in_parent_scope(
        ctx,
        (m.enclosing_datatype, &m.type_params),
        (parent_m.enclosing_datatype, &parent_m.type_params),
        parent_m.this_param.as_ref(),
        &parent_env,
        |ctx| {
            let rhs = obj_in_frame_expr(ctx, &o_var, &parent_m.modifies, &parent_env, heap, fuel);
            let req = lower_conjunction(ctx, &parent_m.requires, &parent_env, fuel);
            (rhs, req)
        },
    );
    let subset_forall = forall_o(BoogieExpr::implies(lhs, rhs));
    let cond = guarded(parent_req_conj.as_ref(), subset_forall);
    let meta = ctx.alloc_assert(
        m.span,
        None,
        "modified object in method could not be proved to be in the parent trait's modifies clause",
        "well-formedness",
    );
    pre_cmds.push(BoogieCmd::Assert(meta, cond));
}

fn check_concurrent_fn<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    f: &FunctionHir,
    env: &HashMap<LocalId, BoogieExpr, S>,
    body: &mut Vec<BoogieCmd>,
) {
    if !f.is_concurrent {
        return;
    }
    let msg = concat!(
        "reads clause could not be proved to be empty ({",
        ":concurrent} restriction)"
    );
    if f.reads_star {
        let meta = ctx.alloc_assert(f.span, None, msg, "well-formedness");
        body.push(BoogieCmd::Assert(meta, BoogieExpr::BoolLit(false)));
    } else if !f.reads.is_empty() {
        let frames: Vec<(BoogieExpr, Ty)> = f
            .reads
            .iter()
            .map(|r| lower_frame_expr(ctx, r, env, None))
            .collect();
        let o = BoogieExpr::var("$o");
        let not_in = BoogieExpr::not(obj_in_lowered_frames(ctx, &o, &frames));
        let meta = ctx.alloc_assert(f.span, None, msg, "well-formedness");
        body.push(BoogieCmd::Assert(meta, forall_o(not_in)));
    }
}

fn check_concurrent_method<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    m: &MethodHir,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
    pre_cmds: &mut Vec<BoogieCmd>,
) {
    if !m.is_concurrent {
        return;
    }
    let reads_msg = concat!(
        "reads clause could not be proved to be empty ({",
        ":concurrent} restriction)"
    );
    if !m.has_explicit_reads || m.reads_star {
        let meta = ctx.alloc_assert(m.span, None, reads_msg, "well-formedness");
        pre_cmds.push(BoogieCmd::Assert(meta, BoogieExpr::BoolLit(false)));
    } else if !m.reads.is_empty() {
        let o = BoogieExpr::var("$o");
        let heap = ctx.cur_heap.clone();
        let in_r = obj_in_frame_expr(ctx, &o, &m.reads, env, heap, fuel);
        let meta = ctx.alloc_assert(m.span, None, reads_msg, "well-formedness");
        pre_cmds.push(BoogieCmd::Assert(meta, forall_o(BoogieExpr::not(in_r))));
    }
    if !m.modifies.is_empty() {
        let mod_msg = concat!(
            "modifies clause could not be proved to be empty ({",
            ":concurrent} restriction)"
        );
        let o = BoogieExpr::var("$o");
        let heap = ctx.cur_heap.clone();
        let in_m = obj_in_frame_expr(ctx, &o, &m.modifies, env, heap, fuel);
        let meta = ctx.alloc_assert(m.span, None, mod_msg, "well-formedness");
        pre_cmds.push(BoogieCmd::Assert(meta, forall_o(BoogieExpr::not(in_m))));
    }
}

fn eval_parent_override_decreases<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    f: &FunctionHir,
    parent_f: &FunctionHir,
    env: &HashMap<LocalId, BoogieExpr, S>,
) -> (Vec<BoogieExpr>, Vec<Ty>, Option<BoogieExpr>) {
    let parent_env = map_override_env(
        ctx,
        parent_f.this_param.as_ref(),
        &parent_f.params,
        f.this_param.as_ref(),
        ctx.cur_this.as_ref(),
        &f.params,
        env,
    );
    in_parent_scope(
        ctx,
        (f.enclosing_datatype, &f.type_params),
        (parent_f.enclosing_datatype, &parent_f.type_params),
        parent_f.this_param.as_ref(),
        &parent_env,
        |ctx| {
            let (p_decs, p_tys) = if parent_f.decreases.is_empty() {
                default_decreases_for_member(
                    ctx,
                    &parent_f.reads,
                    parent_f.reads_star,
                    parent_f.this_param.as_ref(),
                    &parent_f.params,
                    &parent_env,
                )
            } else {
                lower_decreases_exprs(ctx, &parent_f.decreases, &parent_env, None)
            };
            let req = lower_conjunction(ctx, &parent_f.requires, &parent_env, None);
            (p_decs, p_tys, req)
        },
    )
}

#[allow(clippy::too_many_lines, clippy::similar_names)]
fn check_trait_override_function_contracts<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    f: &FunctionHir,
    env: &HashMap<LocalId, BoogieExpr, S>,
    body: &mut Vec<BoogieCmd>,
) {
    let Some(parent_f) = find_overridden_trait_function(ctx, f).cloned() else {
        return;
    };
    let parent_env = map_override_env(
        ctx,
        parent_f.this_param.as_ref(),
        &parent_f.params,
        f.this_param.as_ref(),
        ctx.cur_this.as_ref(),
        &f.params,
        env,
    );
    let (parent_req_conj, parent_ens) = in_parent_scope(
        ctx,
        (f.enclosing_datatype, &f.type_params),
        (parent_f.enclosing_datatype, &parent_f.type_params),
        parent_f.this_param.as_ref(),
        &parent_env,
        |ctx| {
            let req = lower_conjunction(ctx, &parent_f.requires, &parent_env, None);
            let ens: Vec<BoogieExpr> = parent_f
                .ensures
                .iter()
                .map(|ens| {
                    let res_e = f
                        .return_var
                        .as_ref()
                        .and_then(|fr| env.get(&fr.id).cloned())
                        .unwrap_or_else(|| BoogieExpr::var(format!("res_{}", f.id.0)));
                    let res_e =
                        ctx.coerce_to_expected_sort(res_e, &f.return_ty, &parent_f.return_ty);
                    let (clause, result_id) = ensures_of_result(&parent_f, &ens.expr);
                    let mut e_env = parent_env.clone();
                    e_env.insert(result_id, res_e);
                    lower_expr(ctx, &clause, &e_env, None)
                })
                .collect();
            (req, ens)
        },
    );

    if !parent_ens.is_empty() {
        let mut check_cmds = Vec::new();
        let child_res = f
            .return_var
            .as_ref()
            .and_then(|fr| env.get(&fr.id).cloned())
            .unwrap_or_else(|| BoogieExpr::var(format!("res_{}", f.id.0)));
        let mut child_ens_conj = f
            .ensures
            .iter()
            .map(|ens| {
                let (clause, result_id) = ensures_of_result(f, &ens.expr);
                let mut e_env = env.clone();
                e_env.insert(result_id, child_res.clone());
                lower_expr(ctx, &clause, &e_env, None)
            })
            .reduce(BoogieExpr::and);
        if let Some(pr) = &parent_req_conj {
            child_ens_conj = Some(
                child_ens_conj.map_or_else(|| pr.clone(), |ce| BoogieExpr::and(pr.clone(), ce)),
            );
        }
        for (pe, p_hir) in parent_ens.into_iter().zip(&parent_f.ensures) {
            let cond = guarded(child_ens_conj.as_ref(), pe);
            let meta = ctx.alloc_assert(
                f.span,
                Some(p_hir.span),
                "the function must provide an equal or more detailed postcondition than in its parent trait",
                "well-formedness",
            );
            check_cmds.push(BoogieCmd::Assert(meta, cond));
        }
        if !check_cmds.is_empty() {
            // Dafny looks only at the specification, but it reads the body of a predicate.
            if f.body.is_some() && f.return_ty == Ty::Bool {
                if let Some(tp) = &f.this_param
                    && ctx.is_ref_ty(&tp.ty)
                    && let Some(owner) = f.enclosing_datatype
                    && let Some(this_e) = env.get(&tp.id).cloned()
                {
                    body.push(BoogieCmd::Assume(BoogieExpr::eq(
                        BoogieExpr::app("dtype", vec![this_e]),
                        BoogieExpr::int(i64::from(owner.0)),
                    )));
                }
                body.extend(check_cmds);
            } else {
                let mut branch = vec![BoogieCmd::Havoc(vec![format!("res_{}", f.id.0)])];
                if let Some(owner) = f.enclosing_datatype
                    && let Some(tr) = ctx.traits_by_id.get(&owner)
                    && let Some(tp) = &f.this_param
                    && let Some(this_e) = env.get(&tp.id).cloned()
                {
                    let sibs: Vec<&FunctionHir> = tr
                        .functions
                        .iter()
                        .filter_map(|fid| ctx.functions_by_id.get(fid).copied())
                        .filter(|sf| {
                            sf.id != f.id
                                && !sf.is_static
                                && sf.params.is_empty()
                                && sf.type_params.is_empty()
                                && !sf.is_recursive
                                && !ctx.heap_funcs.contains(&sf.id)
                        })
                        .collect();
                    for sf in sibs {
                        if let Some(ps) = find_overridden_trait_function(ctx, sf)
                            && ps.params.is_empty()
                            && ps.type_params.is_empty()
                            && !ps.is_recursive
                            && !ctx.heap_funcs.contains(&ps.id)
                        {
                            let s_app = BoogieExpr::app(&sf.boogie_name, vec![this_e.clone()]);
                            let p_app = BoogieExpr::app(&ps.boogie_name, vec![this_e.clone()]);
                            let s_coerced =
                                ctx.coerce_to_expected_sort(s_app, &sf.return_ty, &ps.return_ty);
                            branch.push(BoogieCmd::Assume(BoogieExpr::eq(p_app, s_coerced)));
                        }
                    }
                }
                if let Some(tc) = ctx.type_constraint(&child_res, &f.return_ty) {
                    branch.push(BoogieCmd::Assume(tc));
                }
                branch.extend(check_cmds);
                branch.push(BoogieCmd::Assume(BoogieExpr::BoolLit(false)));
                body.push(BoogieCmd::If {
                    cond: None,
                    then_cmds: branch,
                    else_cmds: Vec::new(),
                });
            }
        }
    }
}

fn check_trait_override_function_requires<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    f: &FunctionHir,
    env: &HashMap<LocalId, BoogieExpr, S>,
    body: &mut Vec<BoogieCmd>,
) {
    let Some(parent_f) = find_overridden_trait_function(ctx, f).cloned() else {
        return;
    };
    let parent_env = map_override_env(
        ctx,
        parent_f.this_param.as_ref(),
        &parent_f.params,
        f.this_param.as_ref(),
        ctx.cur_this.as_ref(),
        &f.params,
        env,
    );
    let parent_req_conj = in_parent_scope(
        ctx,
        (f.enclosing_datatype, &f.type_params),
        (parent_f.enclosing_datatype, &parent_f.type_params),
        parent_f.this_param.as_ref(),
        &parent_env,
        |ctx| lower_conjunction(ctx, &parent_f.requires, &parent_env, None),
    );
    for req in &f.requires {
        let child_req = lower_expr(ctx, &req.expr, env, None);
        let cond = guarded(parent_req_conj.as_ref(), child_req);
        let meta = ctx.alloc_assert(
            f.span,
            None,
            "the function must provide an equal or more permissive precondition than in its parent trait",
            "well-formedness",
        );
        body.push(BoogieCmd::Assert(meta, cond));
    }
}

fn check_trait_override_method_requires<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    m: &MethodHir,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
    pre_cmds: &mut Vec<BoogieCmd>,
) {
    let Some(parent_m) = find_overridden_trait_method(ctx, m).cloned() else {
        return;
    };
    let parent_env = map_override_env(
        ctx,
        parent_m.this_param.as_ref(),
        &parent_m.params,
        m.this_param.as_ref(),
        ctx.cur_this.as_ref(),
        &m.params,
        env,
    );
    let parent_req_conj = in_parent_scope(
        ctx,
        (m.enclosing_datatype, &m.type_params),
        (parent_m.enclosing_datatype, &parent_m.type_params),
        parent_m.this_param.as_ref(),
        &parent_env,
        |ctx| lower_conjunction(ctx, &parent_m.requires, &parent_env, fuel),
    );
    for req in &m.requires {
        let child_req = lower_expr(ctx, &req.expr, env, fuel.cloned());
        let cond = guarded(parent_req_conj.as_ref(), child_req);
        let meta = ctx.alloc_assert(
            m.span,
            None,
            "the method must provide an equal or more permissive precondition than in its parent trait",
            "well-formedness",
        );
        pre_cmds.push(BoogieCmd::Assert(meta, cond));
    }
}

#[allow(clippy::too_many_lines, clippy::similar_names)]
fn check_trait_override_method_contracts<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    m: &MethodHir,
    env: &HashMap<LocalId, BoogieExpr, S>,
    fuel: Option<&BoogieExpr>,
    pre_cmds: &mut Vec<BoogieCmd>,
) {
    let Some(parent_m) = find_overridden_trait_method(ctx, m).cloned() else {
        return;
    };
    let mut parent_env = map_override_env(
        ctx,
        parent_m.this_param.as_ref(),
        &parent_m.params,
        m.this_param.as_ref(),
        ctx.cur_this.as_ref(),
        &m.params,
        env,
    );
    for (pr, cr) in parent_m.returns.iter().zip(&m.returns) {
        if let Some(ce) = env.get(&cr.id).cloned() {
            parent_env.insert(pr.id, ce);
        }
    }
    let (parent_req_conj, parent_ens, parent_decs) = in_parent_scope(
        ctx,
        (m.enclosing_datatype, &m.type_params),
        (parent_m.enclosing_datatype, &parent_m.type_params),
        parent_m.this_param.as_ref(),
        &parent_env,
        |ctx| {
            let req = lower_conjunction(ctx, &parent_m.requires, &parent_env, fuel);
            let ens: Vec<(BoogieExpr, Span)> = parent_m
                .ensures
                .iter()
                .map(|ens| {
                    (
                        lower_expr(ctx, &ens.expr, &parent_env, fuel.cloned()),
                        ens.span,
                    )
                })
                .collect();
            let skip_decs = parent_m.decreases.is_empty()
                || parent_m
                    .decreases
                    .iter()
                    .any(|d| matches!(d, TypedDecreases::Star(_)));
            let decs = (!skip_decs)
                .then(|| lower_decreases_exprs(ctx, &parent_m.decreases, &parent_env, fuel));
            (req, ens, decs)
        },
    );

    if let Some((p_decs, p_tys)) = parent_decs {
        let (c_decs, c_tys) = lower_decreases_exprs(ctx, &m.decreases, env, fuel);
        let acc = measure_of_override(ctx, (&c_decs, &c_tys), (&p_decs, &p_tys));
        let cond = guarded(parent_req_conj.as_ref(), acc);
        let meta = ctx.alloc_assert(
            m.span,
            None,
            "method's decreases clause must be below or equal to that in the trait",
            "well-formedness",
        );
        pre_cmds.push(BoogieCmd::Assert(meta, cond));
    }

    if !parent_ens.is_empty() {
        let mut branch = Vec::new();
        for r in &m.returns {
            let rvar = format!("v_{}", r.id.0);
            branch.push(BoogieCmd::Havoc(vec![rvar.clone()]));
            if let Some(tc) = ctx.type_constraint(&BoogieExpr::var(rvar), &r.ty) {
                branch.push(BoogieCmd::Assume(tc));
            }
        }
        let child_ens_conj = lower_conjunction(ctx, &m.ensures, env, fuel);
        if let Some(pr) = &parent_req_conj {
            branch.push(BoogieCmd::Assume(pr.clone()));
        }
        if let Some(ce) = child_ens_conj {
            branch.push(BoogieCmd::Assume(ce));
        }
        for (pe, psp) in parent_ens {
            let meta = ctx.alloc_assert(
                m.span,
                Some(psp),
                "the method must provide an equal or more detailed postcondition than in its parent trait",
                "well-formedness",
            );
            branch.push(BoogieCmd::Assert(meta, pe));
        }
        branch.push(BoogieCmd::Assume(BoogieExpr::BoolLit(false)));
        pre_cmds.push(BoogieCmd::If {
            cond: None,
            then_cmds: branch,
            else_cmds: Vec::new(),
        });
    }

    if !pre_cmds.iter().any(cmd_has_assert) {
        let meta = ctx.alloc_assert(m.span, None, "trait override check", "override check");
        pre_cmds.push(BoogieCmd::Assert(meta, BoogieExpr::BoolLit(true)));
    }
}

fn check_trait_override_decreases<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    f: &FunctionHir,
    env: &HashMap<LocalId, BoogieExpr, S>,
    dec_exprs: &[BoogieExpr],
    dec_tys: &[Ty],
    body: &mut Vec<BoogieCmd>,
) {
    let Some(parent_f) = find_overridden_trait_function(ctx, f).cloned() else {
        return;
    };
    if parent_f
        .decreases
        .iter()
        .any(|d| matches!(d, TypedDecreases::Star(_)))
    {
        return;
    }
    let (p_decs, p_tys, parent_req_conj) = eval_parent_override_decreases(ctx, f, &parent_f, env);

    let acc = measure_of_override(ctx, (dec_exprs, dec_tys), (&p_decs, &p_tys));
    let cond = guarded(parent_req_conj.as_ref(), acc);
    let meta = ctx.alloc_assert(
        f.span,
        None,
        "predicate's (possibly automatically generated) decreases clause must be below or equal to that in the trait",
        "well-formedness",
    );
    body.push(BoogieCmd::Assert(meta, cond));
}

fn default_fuel() -> BoogieExpr {
    BoogieExpr::app(
        "$LS",
        vec![BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")])],
    )
}

/// Whether a parameter of type `ty` is a part of the clause that Dafny uses for a member without
/// `decreases`.
fn is_default_decreases_ty(ctx: &LowerCtx<'_>, ty: &Ty) -> bool {
    match ty.unwrap_newtype_and_subset_base() {
        Ty::Int
        | Ty::Nat
        | Ty::Real
        | Ty::Bool
        | Ty::Char
        | Ty::Ordinal
        | Ty::BitVec(_)
        | Ty::Seq(_)
        | Ty::Set(_)
        | Ty::MultiSet(_)
        | Ty::Map(_, _)
        | Ty::Tuple(_)
        | Ty::Object { .. }
        | Ty::Class { .. }
        | Ty::Array { .. } => true,
        Ty::Trait { id, .. } => ctx.datatype_rules.is_reference_trait(*id),
        Ty::Datatype { id, .. } => !ctx.datatypes_by_id.get(id).is_some_and(|d| d.is_codatatype),
        _ => false,
    }
}

fn build_reads_frame_set<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    reads: &[TypedExpr],
    reads_star: bool,
    env: &HashMap<LocalId, BoogieExpr, S>,
) -> Option<BoogieExpr> {
    if reads_star || reads.is_empty() {
        return None;
    }
    let mut set_exprs = Vec::new();
    let mut ref_exprs = Vec::new();
    for r in reads {
        // A frame field selects the object, not the (object, field) pair, in
        // the default decreases tuple (InferDecreasesClause.FrameToObjectSet).
        let (lr, ty) = lower_frame_expr(ctx, r, env, None);
        let is_ref = match ty.unwrap_newtype_and_subset_base() {
            Ty::Set(_) | Ty::ISet(_) => {
                set_exprs.push(lr);
                continue;
            }
            _ => ctx.is_ref_ty(&ty),
        };
        if is_ref {
            ref_exprs.push(lr);
        } else {
            return None;
        }
    }
    let mut acc = set_exprs.first().map(|first| {
        let mut s = first.clone();
        for rest in set_exprs.iter().skip(1) {
            s = BoogieExpr::app("Set#Union", vec![s, rest.clone()]);
        }
        s
    });
    for rf in ref_exprs {
        let base = acc.unwrap_or_else(|| BoogieExpr::app("Set#Empty", Vec::new()));
        acc = Some(BoogieExpr::app(
            "Set#UnionOne",
            vec![base, BoogieExpr::app("Box_Ref", vec![rf])],
        ));
    }
    acc
}

#[must_use]
pub fn default_decreases_for_member<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    reads: &[TypedExpr],
    reads_star: bool,
    this_param: Option<&bayleaf_resolve::VarDeclHir>,
    params: &[bayleaf_resolve::VarDeclHir],
    env: &HashMap<LocalId, BoogieExpr, S>,
) -> (Vec<BoogieExpr>, Vec<Ty>) {
    let mut exprs = Vec::new();
    let mut tys = Vec::new();
    if let Some(reads_set) = build_reads_frame_set(ctx, reads, reads_star, env) {
        exprs.push(reads_set);
        tys.push(Ty::Set(Box::new(Ty::Object { nullable: true })));
    }
    if let Some(tp) = this_param
        && !matches!(tp.ty, Ty::Class { .. } | Ty::Trait { .. })
        && is_default_decreases_ty(ctx, &tp.ty)
    {
        exprs.push(
            env.get(&tp.id)
                .cloned()
                .unwrap_or_else(|| BoogieExpr::var(format!("v_{}", tp.id.0))),
        );
        tys.push(tp.ty.clone());
    }
    for p in params {
        if is_default_decreases_ty(ctx, &p.ty) {
            exprs.push(
                env.get(&p.id)
                    .cloned()
                    .unwrap_or_else(|| BoogieExpr::var(format!("v_{}", p.id.0))),
            );
            tys.push(p.ty.clone());
        }
    }
    (exprs, tys)
}

#[must_use]
pub fn eval_callee_decreases<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    callee: &FunctionHir,
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
    env: &HashMap<LocalId, BoogieExpr, S>,
) -> (Vec<BoogieExpr>, Vec<Ty>, HashMap<LocalId, BoogieExpr>) {
    let prev_this = ctx.cur_this.clone();
    let prev_this_sort = ctx.cur_this_sort.clone();

    let lowered_receiver = receiver.map(|r| (lower_expr(ctx, r, env, None), &r.ty));
    let lowered_args: Vec<(BoogieExpr, &Ty)> = args
        .iter()
        .map(|a| (lower_expr(ctx, a, env, None), &a.ty))
        .collect();

    let mut c_env = HashMap::new();
    if let Some(tp) = &callee.this_param {
        if let Some((lr, r_ty)) = lowered_receiver {
            let coerced = ctx.coerce_to_expected_sort(lr, r_ty, &tp.ty);
            c_env.insert(tp.id, coerced.clone());
            ctx.cur_this = Some(coerced);
            ctx.cur_this_sort = Some(ctx.sort_of_ty(&tp.ty));
        } else if let Some(t_e) = prev_this.clone() {
            c_env.insert(tp.id, t_e);
        }
    }
    for (p, (la, a_ty)) in callee.params.iter().zip(lowered_args) {
        c_env.insert(p.id, ctx.coerce_to_expected_sort(la, a_ty, &p.ty));
    }

    let (exprs, tys) = if callee.decreases.is_empty() {
        default_decreases_for_member(
            ctx,
            &callee.reads,
            callee.reads_star,
            callee.this_param.as_ref(),
            &callee.params,
            &c_env,
        )
    } else {
        lower_decreases_exprs(ctx, &callee.decreases, &c_env, None)
    };

    ctx.cur_this = prev_this;
    ctx.cur_this_sort = prev_this_sort;
    (exprs, tys, c_env)
}

#[must_use]
pub fn build_lex_decreases(
    ctx: &LowerCtx<'_>,
    new_decs: &[BoogieExpr],
    new_tys: &[Ty],
    old_decs: &[BoogieExpr],
    old_tys: &[Ty],
) -> BoogieExpr {
    measure_of_call(ctx, (new_decs, new_tys), (old_decs, old_tys))
}

/// An `ensures` clause of `f` in which a local variable, also returned, stands for the result.
fn ensures_of_result(f: &FunctionHir, clause: &TypedExpr) -> (TypedExpr, LocalId) {
    let result_id = f
        .return_var
        .as_ref()
        .map_or(LocalId(9_000_000 + f.id.0), |r| r.id);
    let params: Vec<LocalId> = f.this_param.iter().chain(&f.params).map(|p| p.id).collect();
    let mut clause = clause.clone();
    let has_this = f.this_param.is_some();
    replace_exact_self_calls(&mut clause, f.id, &params, has_this, result_id);
    (clause, result_id)
}

/// The `ensures` clauses of a function must be well-formed for each result, also for a result that
/// the body does not give.
fn check_ensures_for_each_result(
    ctx: &mut LowerCtx<'_>,
    f: &FunctionHir,
    env: &HashMap<LocalId, BoogieExpr>,
    (measure, types): (&[BoogieExpr], &[Ty]),
    result: &BoogieExpr,
    out: &mut Vec<BoogieCmd>,
) {
    assume_var_constraints(ctx, result, &f.return_ty, out);
    let mut env = env.clone();
    for ens in &f.ensures {
        let (clause, result_id) = ensures_of_result(f, &ens.expr);
        env.insert(result_id, result.clone());
        let mut obs = Vec::new();
        let current = Some((f.id, measure, types));
        // Walk the actual calls for preconditions, argument checks and termination.
        // Only their values are replaced by the result local. In particular, a
        // guard on the result cannot assume the function's own postcondition.
        let previous = ctx.checking_result.replace((f.id, result_id));
        wf_expr_with_callee_decreases(ctx, &ens.expr, &env, current, None, &mut obs);
        ctx.checking_result = previous;
        emit_wf_cmds(ctx, obs, out);
        out.push(BoogieCmd::Assume(lower_expr(ctx, &clause, &env, None)));
    }
}

#[allow(clippy::too_many_lines)]
fn neutralize_asserts(cmds: &mut [BoogieCmd]) {
    for cmd in cmds {
        match cmd {
            BoogieCmd::Assert(_, _) | BoogieCmd::Goal { .. } => {
                *cmd = BoogieCmd::Assume(BoogieExpr::BoolLit(true));
            }
            BoogieCmd::If {
                then_cmds,
                else_cmds,
                ..
            } => {
                neutralize_asserts(then_cmds);
                neutralize_asserts(else_cmds);
            }
            BoogieCmd::Block(inner) | BoogieCmd::LoopScope { body: inner, .. } => {
                neutralize_asserts(inner);
            }
            BoogieCmd::Label(_, inner) => {
                neutralize_asserts(std::slice::from_mut(inner.as_mut()));
            }
            BoogieCmd::Capture(_)
            | BoogieCmd::Inline(_)
            | BoogieCmd::Assume(_)
            | BoogieCmd::AssumeWhere(_)
            | BoogieCmd::TrackedAssume(_, _)
            | BoogieCmd::Reveal(_)
            | BoogieCmd::Assign(_)
            | BoogieCmd::Havoc(_)
            | BoogieCmd::Return
            | BoogieCmd::Break(_)
            | BoogieCmd::Continue(_)
            | BoogieCmd::ContinueTarget => {}
        }
    }
}

/// Whether `m.body` contains a method call or initializing `new` call. Dafny emits `free call`
/// inside suppressed methods, so Boogie still reports a `(correctness)` task for them.
fn method_body_has_call(m: &MethodHir) -> bool {
    struct CallFinder(bool);
    impl bayleaf_resolve::visitor::HirVisitor for CallFinder {
        fn visit_stmt(&mut self, stmt: &TypedStmt) {
            if self.0 {
                return;
            }
            if matches!(stmt.kind, TypedStmtKind::MethodCall { .. }) {
                self.0 = true;
                return;
            }
            bayleaf_resolve::visitor::walk_stmt(self, stmt);
        }
        fn visit_expr(&mut self, expr: &TypedExpr) {
            if self.0 {
                return;
            }
            if matches!(
                expr.kind,
                TypedExprKind::NewObject {
                    ctor_id: Some(_),
                    ..
                }
            ) {
                self.0 = true;
                return;
            }
            bayleaf_resolve::visitor::walk_expr(self, expr);
        }
    }
    let Some(body) = &m.body else {
        return false;
    };
    let mut finder = CallFinder(false);
    for stmt in body {
        bayleaf_resolve::visitor::HirVisitor::visit_stmt(&mut finder, stmt);
        if finder.0 {
            return true;
        }
    }
    false
}

#[allow(clippy::too_many_lines)]
pub fn emit_proc_wf(ctx: &mut LowerCtx<'_>, f: &FunctionHir) {
    let suppressed = ctx.is_suppressed_by_verify_only(f.file_id, f.id);
    // In Dafny, a suppressed function without `ensures` emits no proof obligations at all; a
    // suppressed function with `ensures` still emits its well-formedness procedure (and checks
    // non-`{:axiom}` postconditions, while body/reads/requires checks are skipped).
    if suppressed && f.ensures.is_empty() {
        return;
    }
    ctx.fix_type_params(f.enclosing_datatype, &[]);
    ctx.has_call = false;
    // Set only while the postcondition is lowered.
    let own_call = ctx.can_call.self_call.take();
    let uses_heap = ctx.heap_funcs.contains(&f.id)
        || default_values(&f.params).any(|(value, _)| {
            crate::lower::decls::expr_uses_heap(value, &ctx.heap_funcs, &ctx.heap_methods)
        });
    let is_twostate = crate::lower::decls::is_twostate_fn(f);
    let prev_old_heap = ctx.old_heap.clone();
    let prev_heap_in_scope = ctx.heap_in_scope;
    let prev_in_ghost_wf = ctx.in_ghost_wf;
    let prev_tp_tags = std::mem::take(&mut ctx.active_type_param_tags);
    let tag_params = ctx.fn_tag_params(f);
    ctx.heap_in_scope = uses_heap;
    ctx.in_ghost_wf = true;
    let mut params = Vec::new();
    let mut env = HashMap::new();
    let mut body = Vec::new();
    if uses_heap {
        if is_twostate {
            params.push(("$Heap_old".to_owned(), BoogieSort::Heap));
            params.push(("$Heap".to_owned(), BoogieSort::Heap));
            body.push(BoogieCmd::Assume(BoogieExpr::app(
                "$IsGoodHeap",
                vec![BoogieExpr::var("$Heap_old")],
            )));
            body.push(BoogieCmd::Assume(BoogieExpr::app(
                "$IsGoodHeap",
                vec![BoogieExpr::var("$Heap")],
            )));
            body.push(BoogieCmd::Assume(BoogieExpr::app(
                "$HeapSucc",
                vec![BoogieExpr::var("$Heap_old"), BoogieExpr::var("$Heap")],
            )));
            body.push(BoogieCmd::Assume(BoogieExpr::app(
                "$IsHeapAnchor",
                vec![BoogieExpr::var("$Heap")],
            )));
            ctx.old_heap = BoogieExpr::var("$Heap_old");
        } else {
            params.push(("$Heap".to_owned(), BoogieSort::Heap));
            body.push(BoogieCmd::Assume(BoogieExpr::app(
                "$IsGoodHeap",
                vec![BoogieExpr::var("$Heap")],
            )));
            body.push(BoogieCmd::Assume(BoogieExpr::app(
                "$IsHeapAnchor",
                vec![BoogieExpr::var("$Heap")],
            )));
        }
    }
    let has_older = f.body.is_some() && f.params.iter().any(|p| p.is_older);
    if has_older {
        params.push(("$OlderHeap".to_owned(), BoogieSort::Heap));
        body.push(BoogieCmd::Assume(BoogieExpr::app(
            "$IsGoodHeap",
            vec![BoogieExpr::var("$OlderHeap")],
        )));
        if uses_heap {
            body.push(BoogieCmd::Assume(BoogieExpr::app(
                "$HeapSucc",
                vec![BoogieExpr::var("$OlderHeap"), ctx.cur_heap.clone()],
            )));
        }
    }
    for (i, tp) in tag_params.iter().enumerate() {
        let tname = format!("$ty_{i}");
        params.push((tname.clone(), BoogieSort::Int));
        ctx.active_type_param_tags
            .insert(tp.id, BoogieExpr::var(tname));
    }
    if let Some(tp) = &f.this_param {
        let v = format!("v_{}", tp.id.0);
        let this_sort = ctx.sort_of_ty(&tp.ty);
        params.push((v.clone(), this_sort.clone()));
        env.insert(tp.id, BoogieExpr::var(&v));
        ctx.cur_this = Some(BoogieExpr::var(&v));
        ctx.cur_this_sort = Some(this_sort);
        assume_var_and_alloc_constraints(
            ctx,
            uses_heap,
            &BoogieExpr::var(&v),
            &tp.ty,
            &ctx.cur_heap,
            &mut body,
        );
        if uses_heap
            && is_twostate
            && let Some(ac) = ctx.alloc_constraint(&BoogieExpr::var(&v), &tp.ty, &ctx.old_heap)
        {
            body.push(BoogieCmd::Assume(ac));
        }
    }
    for p in &f.params {
        let v = format!("v_{}", p.id.0);
        params.push((v.clone(), ctx.sort_of_ty(&p.ty)));
        env.insert(p.id, BoogieExpr::var(v));
    }

    let mut locals = Vec::new();
    let mut seen_reveal_lbls = HashSet::new();
    for p in &f.params {
        let pvar = BoogieExpr::var(format!("v_{}", p.id.0));
        assume_var_and_alloc_constraints(ctx, uses_heap, &pvar, &p.ty, &ctx.cur_heap, &mut body);
        if uses_heap && is_twostate {
            if !p.is_new {
                if let Some(ac) = ctx.alloc_constraint(&pvar, &p.ty, &ctx.old_heap) {
                    body.push(BoogieCmd::Assume(ac));
                } else if !ctx.is_no_references_ty(&p.ty) {
                    let old_h = ctx.old_heap.clone();
                    let alloc_old =
                        crate::lower::expr::lower_allocated_val(ctx, pvar.clone(), &p.ty, &old_h);
                    body.push(BoogieCmd::Assume(alloc_old));
                }
            }
            if !ctx.is_no_references_ty(&p.ty)
                && ctx.alloc_constraint(&pvar, &p.ty, &ctx.cur_heap).is_none()
            {
                let cur_h = ctx.cur_heap.clone();
                let alloc_cur = crate::lower::expr::lower_allocated_val(ctx, pvar, &p.ty, &cur_h);
                body.push(BoogieCmd::Assume(alloc_cur));
            }
        }
    }
    if has_older {
        let older_h = BoogieExpr::var("$OlderHeap");
        if let Some(tp) = &f.this_param
            && !ctx.is_no_references_ty(&tp.ty)
        {
            let tv = BoogieExpr::var(format!("v_{}", tp.id.0));
            let alloc_old = crate::lower::expr::lower_allocated_val(ctx, tv, &tp.ty, &older_h);
            body.push(BoogieCmd::Assume(alloc_old));
        }
        for p in &f.params {
            if !p.is_older && !ctx.is_no_references_ty(&p.ty) {
                let pv = BoogieExpr::var(format!("v_{}", p.id.0));
                let alloc_old = crate::lower::expr::lower_allocated_val(ctx, pv, &p.ty, &older_h);
                body.push(BoogieCmd::Assume(alloc_old));
            }
        }
    }
    let frame = (!f.reads_star).then_some(f.reads.as_slice());
    ctx.contains_hide = function_contains_hide(f);
    ctx.caller = CallerMeasure::new(
        ctx,
        (f.id, f.scc_id),
        (&f.decreases, f.has_explicit_decreases),
        frame,
        f.this_param.as_ref(),
        &f.params,
        &env,
    )
    .map(std::rc::Rc::new);
    let reads_frame = ReadsFrame::of_function(ctx, f, &env);
    ctx.cur_reads_frames = Some(Rc::new(reads_frame));
    if uses_heap {
        ctx.cur_reads_star_star = f.reads_star_star;
    }
    if ctx.auto_reveal_opacity {
        let mut seeds = HashSet::new();
        for (value, _) in default_values(&f.params) {
            collect_direct_fn_callees_expr(value, &mut seeds);
        }
        if let Some(b) = &f.body {
            collect_direct_fn_callees_expr(b, &mut seeds);
        }
        for r in &f.requires {
            collect_direct_fn_callees_expr(&r.expr, &mut seeds);
        }
        for e in &f.ensures {
            collect_direct_fn_callees_expr(&e.expr, &mut seeds);
        }
        emit_auto_reveal_assumptions(
            ctx,
            &seeds,
            Some(f.id),
            f.auto_reveal_depth.unwrap_or(1),
            &mut body,
        );
    }
    check_default_values(ctx, default_values(&f.params), &env, None, &mut body);
    check_trait_override_function_requires(ctx, f, &env, &mut body);
    let mut reads_checks = Vec::new();
    let mut direct_requires = Vec::new();
    for req in &f.requires {
        let mut req_obs = Vec::new();
        wf_precondition(ctx, &req.expr, &env, None, &mut req_obs);
        let mut req_reads = Vec::new();
        postpone_reads_checks(&mut req_obs, &mut req_reads);
        if !req_reads.is_empty() {
            let has_quant = crate::lower::expr::expr_any(&req.expr, &mut |e| {
                matches!(e.kind, TypedExprKind::Quantifier { .. })
            });
            if has_quant {
                reads_checks.push(WfItem::Isolated(req_reads));
            } else {
                reads_checks.extend(req_reads);
            }
        }
        emit_wf_cmds(ctx, req_obs, &mut body);
        let req_expr = lower_expr(ctx, &req.expr, &env, None);
        if let Some(lbl) = &req.label {
            let rev_var = format!("$reveal_lbl_{lbl}");
            if seen_reveal_lbls.insert(lbl.clone()) {
                locals.push((rev_var.clone(), BoogieSort::Bool));
            }
            body.push(BoogieCmd::Assume(BoogieExpr::implies(
                BoogieExpr::var(rev_var),
                req_expr,
            )));
        } else {
            direct_requires.push(body.len());
            body.push(BoogieCmd::Assume(req_expr));
        }
    }
    super::sequence_instances::instantiate(&mut body, &direct_requires);
    emit_wf_cmds(ctx, reads_checks, &mut body);
    // The preconditions are known in the `reads` clause.
    if uses_heap && !f.reads_star {
        let mut r_obs = Vec::new();
        for r in &f.reads {
            wf_expr(ctx, r, &env, None, &mut r_obs);
        }
        let mut reads_checks = Vec::new();
        postpone_reads_checks(&mut r_obs, &mut reads_checks);
        r_obs.extend(reads_checks);
        emit_wf_cmds(ctx, r_obs, &mut body);
    }
    check_trait_override_reads(ctx, f, &env, &mut body);
    check_concurrent_fn(ctx, f, &env, &mut body);
    // Dafny does not check the `reads` clause for the `decreases` clause.
    let reads_frames = ctx.cur_reads_frames.take();
    if f.decreases.is_empty()
        && !f.reads_star
        && !matches!(
            f.kind,
            FunctionKind::GreatestPredicate | FunctionKind::LeastPredicate
        )
    {
        // The first inferred component is the union of the frame sets and
        // a display of the singleton receivers. Check the expressions that
        // compute those objects again, with no read-frame restriction. A
        // field designator itself is not part of this expression.
        let mut dec_obs = Vec::new();
        for frame in &f.reads {
            let component = match &frame.kind {
                TypedExprKind::MemLoc {
                    receiver,
                    field: Some(_),
                    ..
                } => receiver.as_deref(),
                _ => Some(frame),
            };
            if let Some(e) = component {
                wf_expr(ctx, e, &env, None, &mut dec_obs);
            }
        }
        emit_wf_cmds(ctx, dec_obs, &mut body);
    }
    for d in &f.decreases {
        if let TypedDecreases::Expr(e) = d {
            let mut dec_obs = Vec::new();
            wf_expr(ctx, e, &env, None, &mut dec_obs);
            emit_wf_cmds(ctx, dec_obs, &mut body);
        }
    }
    ctx.cur_reads_frames = reads_frames;

    // Determine effective decreases tuple for recursive calls
    let (dec_exprs, dec_tys): (Vec<BoogieExpr>, Vec<Ty>) = if f.decreases.is_empty() {
        default_decreases_for_member(
            ctx,
            &f.reads,
            f.reads_star,
            f.this_param.as_ref(),
            &f.params,
            &env,
        )
    } else {
        lower_decreases_exprs(ctx, &f.decreases, &env, None)
    };
    check_trait_override_decreases(ctx, f, &env, &dec_exprs, &dec_tys, &mut body);

    // The commands about the postcondition of `f`, where a call of `f` itself gives no fact.
    let mut own_contract = Vec::new();
    let ret_var = format!("res_{}", f.id.0);
    locals.push((ret_var.clone(), ctx.sort_of_ty(&f.return_ty)));
    if let Some(fbody) = &f.body {
        // Like Dafny, check `reads` here only for a function without a body.
        let reads_frames = ctx.cur_reads_frames.take();
        ctx.skips_reads_checks = true;
        let mut ensures_wf = Vec::new();
        ctx.set_caller_part(CallerPart::Postcondition);
        ctx.can_call.self_call.clone_from(&own_call);
        check_ensures_for_each_result(
            ctx,
            f,
            &env,
            (&dec_exprs, &dec_tys),
            &BoogieExpr::var(&ret_var),
            &mut ensures_wf,
        );
        ctx.can_call.self_call = None;
        let start = body.len();
        body.extend(separate_check(ensures_wf));
        own_contract.push(start..body.len());
        ctx.cur_reads_frames = reads_frames;
        ctx.skips_reads_checks = false;

        ctx.in_ghost_wf = f.is_ghost;
        // The body is checked at the ordinary assumption layer. Only the
        // definition axiom itself consumes a layer on recursive calls.
        let fuel = f
            .is_recursive
            .then(|| BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]));
        let mut obs = Vec::new();
        ctx.set_caller_part(CallerPart::FunctionBody);
        wf_expr_with_callee_decreases(
            ctx,
            fbody,
            &env,
            Some((f.id, &dec_exprs, &dec_tys)),
            fuel.as_ref(),
            &mut obs,
        );
        emit_wf_cmds(ctx, obs, &mut body);

        // Bind body result to check postconditions + return type constraint
        ctx.def_rec_scc = f.is_recursive.then_some((f.scc_id, f.id));
        let raw_lowered = lower_expr(ctx, fbody, &env, fuel);
        let results = body_results(ctx, fbody, &raw_lowered);
        let lowered_body = ctx.coerce_to_expected_sort(raw_lowered, &fbody.ty, &f.return_ty);
        ctx.def_rec_scc = None;
        body.push(BoogieCmd::Assign(vec![(ret_var.clone(), lowered_body)]));

        if has_older && matches!(f.return_ty.unwrap_subset_base(), Ty::Bool) {
            let older_h = BoogieExpr::var("$OlderHeap");
            for p in &f.params {
                if p.is_older && !ctx.is_no_references_ty(&p.ty) {
                    let pv = BoogieExpr::var(format!("v_{}", p.id.0));
                    let alloc_old =
                        crate::lower::expr::lower_allocated_val(ctx, pv, &p.ty, &older_h);
                    let meta = ctx.alloc_assert(
                        p.span,
                        None,
                        "predicate's 'older' parameter might not be allocated in an older state",
                        "well-formedness",
                    );
                    body.push(BoogieCmd::Assert(
                        meta,
                        BoogieExpr::implies(BoogieExpr::var(&ret_var), alloc_old),
                    ));
                }
            }
        }

        let result_expr = BoogieExpr::var(&ret_var);
        let fact = ctx.widened_arrow_fact(&result_expr, fbody, &f.return_ty);
        body.extend(fact.map(BoogieCmd::Assume));
        if let Some(tc) = ctx.result_constraint(&result_expr, fbody, &f.return_ty) {
            let message = ctx.type_check_message(&ctx.own_type(fbody), &f.return_ty);
            check_result_paths(
                ctx,
                &results,
                tc,
                &message,
                AssertMeta::TYPE_CHECK,
                &mut body,
            );
        }

        let self_var_id = f
            .return_var
            .as_ref()
            .map_or(LocalId(9_000_000 + f.id.0), |rv| rv.id);
        let mut ens_env = env.clone();
        ens_env.insert(self_var_id, BoogieExpr::var(&ret_var));
        let expected_param_ids: Vec<LocalId> = f
            .this_param
            .iter()
            .chain(f.params.iter())
            .map(|p| p.id)
            .collect();
        let ls_lz = f
            .is_recursive
            .then(|| BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]));
        ctx.set_caller_part(CallerPart::Postcondition);
        // Like Dafny, the postcondition can use that the call of `f` gives this result.
        if let Some(own_call) = &own_call {
            let fact = BoogieExpr::eq(own_call.app.clone(), BoogieExpr::var(&ret_var));
            ctx.can_call.plain_facts.push(fact.clone());
            body.push(BoogieCmd::Assume(fact));
        }
        if suppressed {
            neutralize_asserts(&mut body);
        }
        let start = body.len();
        ctx.can_call.self_call.clone_from(&own_call);
        for ens in &f.ensures {
            ctx.in_ghost_wf = true;
            let mut replaced = ens.expr.clone();
            replace_exact_self_calls(
                &mut replaced,
                f.id,
                &expected_param_ids,
                f.this_param.is_some(),
                self_var_id,
            );
            let e_assert = lower_assert_expr(ctx, &replaced, &ens_env, Some(default_fuel()));
            let e_assume = lower_expr(ctx, &replaced, &ens_env, ls_lz.clone());
            if !ens.span.is_copy() {
                let goal =
                    split_goal(ctx, &ens.expr, e_assert).with_error(ens.error_message.as_deref());
                let mut parts = Vec::with_capacity(results.len() * goal.parts.len());
                for result in &results {
                    let error = GoalError {
                        at: Some(result.at),
                        message: "a postcondition could not be proved on this return path",
                        kind: "postcondition violation",
                    };
                    for part in &goal.parts {
                        let part = GoalPart {
                            cond: result.when_reached(part.cond.clone()),
                            ..part.clone()
                        };
                        let ens_tid = ctx
                            .track_proof_deps
                            .then(|| ctx.alloc_proof_dep(ens.span, ProofDepKind::Ensures, true));
                        part.emit(ctx, &error, &mut parts, |meta| {
                            meta.is_forced = true;
                            meta.track_id.clone_from(&ens_tid);
                        });
                    }
                }
                push_goal(ctx, goal.whole, parts, &mut body);
            }
            body.push(BoogieCmd::Assume(e_assume));
        }
        ctx.can_call.self_call = None;
        if suppressed && f.is_axiom {
            neutralize_asserts(&mut body[start..]);
        }
        own_contract.push(start..body.len());
    }
    if f.body.is_none() {
        let start = body.len();
        ctx.can_call.self_call.clone_from(&own_call);
        ctx.set_caller_part(CallerPart::Postcondition);
        check_ensures_for_each_result(
            ctx,
            f,
            &env,
            (&dec_exprs, &dec_tys),
            &BoogieExpr::var(ret_var),
            &mut body,
        );
        ctx.can_call.self_call = None;
        if suppressed {
            if f.is_axiom {
                neutralize_asserts(&mut body);
            } else {
                neutralize_asserts(&mut body[..start]);
            }
        }
        own_contract.push(start..body.len());
        // Dafny checks bodyless function postconditions inside `if (*) { ... assume false; }`,
        // so Boogie always counts a `(well-formedness)` task when `ensures` is non-empty.
        if !f.ensures.is_empty() {
            ctx.has_call = true;
        }
    }
    ctx.caller = None;
    ctx.contains_hide = false;
    let trait_override_start = body.len();
    check_trait_override_function_contracts(ctx, f, &env, &mut body);
    if suppressed {
        neutralize_asserts(&mut body[trait_override_start..]);
        ctx.has_call = true;
    }

    if ctx.has_call || body.iter().any(cmd_has_assert) {
        ensure_reveal_lbl_locals(&body, &mut locals);
        ctx.can_call.own_contract = own_call.map(|call| (call, own_contract));
        ctx.push_member_proc(BoogieProc {
            name: format!("CheckWellformed$${}", f.boogie_name),
            verbose_name: format!("{} (well-formedness)", f.full_name),
            member_name: f.full_name.clone(),
            kind: "well-formedness",
            file_id: f.file_id,
            is_included: f.is_included,
            arithmetic_solver: ctx.arithmetic_solver(&f.module_path),
            resource_limit: f.resource_limit,
            isolate_assertions: f.isolate_assertions,
            time_limit: f.time_limit,
            span: f.span,
            params,
            locals,
            body,
            has_call: ctx.has_call,
            proof_deps: Vec::new(),
            is_method_or_ctor: false,
            body_start: f.span,
        });
    }
    ctx.cur_this = None;
    ctx.cur_this_sort = None;
    ctx.cur_reads_frames = None;
    ctx.cur_reads_star_star = false;
    ctx.old_heap = prev_old_heap;
    ctx.heap_in_scope = prev_heap_in_scope;
    ctx.in_ghost_wf = prev_in_ghost_wf;
    ctx.active_type_param_tags = prev_tp_tags;
    ctx.release_type_params();
}

fn collect_reveal_lbls_expr(expr: &BoogieExpr, locals: &mut Vec<(String, BoogieSort)>) {
    match expr {
        BoogieExpr::Var(name) if name.starts_with("$reveal_lbl_") => {
            if !locals.iter().any(|(n, _)| n == name) {
                locals.push((name.clone(), BoogieSort::Bool));
            }
        }
        BoogieExpr::Unary(_, inner)
        | BoogieExpr::BvZeroExtend(_, inner)
        | BoogieExpr::BvExtract(_, _, inner)
        | BoogieExpr::BvToInt(inner)
        | BoogieExpr::IntToBv(_, inner)
        | BoogieExpr::ConstArray(_, _, inner) => {
            collect_reveal_lbls_expr(inner, locals);
        }
        BoogieExpr::Binary(_, a, b) | BoogieExpr::Select(a, b) => {
            collect_reveal_lbls_expr(a, locals);
            collect_reveal_lbls_expr(b, locals);
        }
        BoogieExpr::Ite(c, t, e) | BoogieExpr::Store(c, t, e) => {
            collect_reveal_lbls_expr(c, locals);
            collect_reveal_lbls_expr(t, locals);
            collect_reveal_lbls_expr(e, locals);
        }
        BoogieExpr::Let(bindings, body) => {
            for (_, value) in bindings {
                collect_reveal_lbls_expr(value, locals);
            }
            collect_reveal_lbls_expr(body, locals);
        }
        BoogieExpr::App(_, args) => {
            for a in args {
                collect_reveal_lbls_expr(a, locals);
            }
        }
        BoogieExpr::Quant { triggers, body, .. } => {
            for tr in triggers {
                for t in tr {
                    collect_reveal_lbls_expr(t, locals);
                }
            }
            collect_reveal_lbls_expr(body, locals);
        }
        _ => {}
    }
}

fn ensure_reveal_lbl_locals(cmds: &[BoogieCmd], locals: &mut Vec<(String, BoogieSort)>) {
    for cmd in cmds {
        match cmd {
            BoogieCmd::Assume(expr) | BoogieCmd::Assert(_, expr) => {
                collect_reveal_lbls_expr(expr, locals);
            }
            BoogieCmd::Assign(pairs) => {
                for (_, expr) in pairs {
                    collect_reveal_lbls_expr(expr, locals);
                }
            }
            BoogieCmd::Block(cs) => ensure_reveal_lbl_locals(cs, locals),
            BoogieCmd::If {
                cond,
                then_cmds,
                else_cmds,
            } => {
                if let Some(c) = cond {
                    collect_reveal_lbls_expr(c, locals);
                }
                ensure_reveal_lbl_locals(then_cmds, locals);
                ensure_reveal_lbl_locals(else_cmds, locals);
            }
            BoogieCmd::LoopScope { body, .. } => ensure_reveal_lbl_locals(body, locals),
            BoogieCmd::Label(_, inner) => {
                ensure_reveal_lbl_locals(std::slice::from_ref(inner.as_ref()), locals);
            }
            _ => {}
        }
    }
}

fn ty_is_concrete(ty: &Ty) -> bool {
    match ty {
        Ty::Proxy(_) | Ty::Error => false,
        Ty::Seq(inner)
        | Ty::Set(inner)
        | Ty::ISet(inner)
        | Ty::MultiSet(inner)
        | Ty::Ghost(inner) => ty_is_concrete(inner),
        Ty::Array { elem, .. } => ty_is_concrete(elem),
        Ty::Map(k, v) | Ty::IMap(k, v) => ty_is_concrete(k) && ty_is_concrete(v),
        Ty::Tuple(es) => es.iter().all(ty_is_concrete),
        Ty::Arrow { params, ret, .. } => params.iter().all(ty_is_concrete) && ty_is_concrete(ret),
        Ty::Datatype { args, .. }
        | Ty::Opaque { args, .. }
        | Ty::Class { args, .. }
        | Ty::Trait { args, .. } => args.iter().all(ty_is_concrete),
        Ty::Subset { base, args, .. } => ty_is_concrete(base) && args.iter().all(ty_is_concrete),
        Ty::Newtype { base, .. } => ty_is_concrete(base),
        _ => true,
    }
}

fn same_invariant_ty(a: &Ty, b: &Ty) -> bool {
    match (a, b) {
        (
            Ty::Subset {
                id: id1, args: a1, ..
            },
            Ty::Subset {
                id: id2, args: a2, ..
            },
        )
        | (
            Ty::Datatype {
                id: id1, args: a1, ..
            },
            Ty::Datatype {
                id: id2, args: a2, ..
            },
        )
        | (
            Ty::Opaque {
                id: id1, args: a1, ..
            },
            Ty::Opaque {
                id: id2, args: a2, ..
            },
        ) => {
            id1 == id2
                && a1.len() == a2.len()
                && a1.iter().zip(a2).all(|(x, y)| same_invariant_ty(x, y))
        }
        (Ty::Newtype { id: id1, .. }, Ty::Newtype { id: id2, .. }) => id1 == id2,
        (
            Ty::Class {
                id: id1,
                args: a1,
                nullable: n1,
                ..
            },
            Ty::Class {
                id: id2,
                args: a2,
                nullable: n2,
                ..
            },
        )
        | (
            Ty::Trait {
                id: id1,
                args: a1,
                nullable: n1,
                ..
            },
            Ty::Trait {
                id: id2,
                args: a2,
                nullable: n2,
                ..
            },
        ) => {
            id1 == id2
                && n1 == n2
                && a1.len() == a2.len()
                && a1.iter().zip(a2).all(|(x, y)| same_invariant_ty(x, y))
        }
        (
            Ty::Array {
                dims: d1,
                elem: e1,
                nullable: n1,
            },
            Ty::Array {
                dims: d2,
                elem: e2,
                nullable: n2,
            },
        ) => d1 == d2 && n1 == n2 && same_invariant_ty(e1, e2),
        (Ty::Seq(e1), Ty::Seq(e2))
        | (Ty::Set(e1), Ty::Set(e2))
        | (Ty::ISet(e1), Ty::ISet(e2))
        | (Ty::MultiSet(e1), Ty::MultiSet(e2))
        | (Ty::Ghost(e1), Ty::Ghost(e2)) => same_invariant_ty(e1, e2),
        (Ty::Map(k1, v1), Ty::Map(k2, v2)) | (Ty::IMap(k1, v1), Ty::IMap(k2, v2)) => {
            same_invariant_ty(k1, k2) && same_invariant_ty(v1, v2)
        }
        (Ty::Tuple(ts1), Ty::Tuple(ts2)) => {
            ts1.len() == ts2.len() && ts1.iter().zip(ts2).all(|(x, y)| same_invariant_ty(x, y))
        }
        _ => a == b,
    }
}

/// Whether no object of the type `src` is an object of the type `dst`, because the type arguments
/// are different.
pub(super) fn invariant_ref_mismatch(src: &Ty, dst: &Ty) -> bool {
    match (src.unwrap_subset_base(), dst.unwrap_subset_base()) {
        (Ty::Array { elem: se, .. }, Ty::Array { elem: de, .. }) => {
            !same_invariant_ty(se, de) && ty_is_concrete(se) && ty_is_concrete(de)
        }
        (
            Ty::Class {
                id: sid,
                args: sargs,
                ..
            },
            Ty::Class {
                id: did,
                args: dargs,
                ..
            },
        )
        | (
            Ty::Trait {
                id: sid,
                args: sargs,
                ..
            },
            Ty::Trait {
                id: did,
                args: dargs,
                ..
            },
        ) => {
            sid == did
                && sargs.len() == dargs.len()
                && !sargs.is_empty()
                && !sargs
                    .iter()
                    .zip(dargs)
                    .all(|(x, y)| same_invariant_ty(x, y))
                && sargs.iter().all(ty_is_concrete)
                && dargs.iter().all(ty_is_concrete)
        }
        _ => false,
    }
}

/// The result variable of a `by method` body.
fn by_method_result(f: &FunctionHir) -> VarDeclHir {
    f.return_var.clone().unwrap_or_else(|| VarDeclHir {
        id: LocalId(9_000_000 + f.id.0),
        name: "#result".to_owned(),
        ty: f.return_ty.clone(),
        is_ghost: false,
        is_assumption: false,
        is_new: false,
        is_older: false,
        default: None,
        span: f.span,
    })
}

/// The postcondition `r == F(params)` of a `by method` body.
fn by_method_postcondition(
    ctx: &LowerCtx<'_>,
    f: &FunctionHir,
    result: &VarDeclHir,
) -> SpecClauseHir {
    let span = f.by_span.unwrap_or(f.span);
    let typed = |kind, ty: &Ty| TypedExpr {
        kind,
        ty: ty.clone(),
        span,
    };
    let own_args = |params: &[TypeParamHir]| -> Vec<Ty> {
        params
            .iter()
            .map(|tp| Ty::TypeParam {
                id: tp.id,
                name: tp.name.clone(),
            })
            .collect()
    };
    let call = typed(
        TypedExprKind::FunctionCall {
            at_label: None,
            func: f.id,
            owner_args: f
                .enclosing_datatype
                .map_or_else(Vec::new, |owner| own_args(ctx.type_params_of(owner))),
            type_args: own_args(&f.type_params),
            receiver: f
                .this_param
                .as_ref()
                .map(|tp| Box::new(typed(TypedExprKind::This, &tp.ty))),
            args: f
                .params
                .iter()
                .map(|p| typed(TypedExprKind::Local(p.id, p.name.clone()), &p.ty))
                .collect(),
            prefix_k: None,
        },
        &f.return_ty,
    );
    SpecClauseHir {
        error_message: None,
        kind: SpecKind::Ensures,
        is_free: false,
        label: None,
        expr: typed(
            TypedExprKind::Binary {
                op: BinOp::Eq,
                left: Box::new(typed(
                    TypedExprKind::Local(result.id, result.name.clone()),
                    &result.ty,
                )),
                right: Box::new(call),
            },
            &Ty::Bool,
        ),
        span,
    }
}

pub fn lower_function_by_method(ctx: &mut LowerCtx<'_>, f: &FunctionHir) {
    let Some(stmts) = &f.by_method else {
        return;
    };
    let result = by_method_result(f);
    // As in Dafny, this is the only postcondition: it implies the ones of the function.
    let postcondition = by_method_postcondition(ctx, f, &result);
    let synthetic = MethodHir {
        body_start: None,
        id: f.id,
        module_path: f.module_path.clone(),
        name: f.name.clone(),
        full_name: f.full_name.clone(),
        boogie_name: format!("{}_by_method", f.boogie_name),
        enclosing_datatype: f.enclosing_datatype,
        is_static: f.is_static,
        kind: bayleaf_syntax::MethodKind::Method,
        is_ghost: f.is_ghost,
        is_test: false,
        is_opaque: f.is_opaque,
        is_axiom: false,
        is_concurrent: f.is_concurrent,
        verify_disabled: f.verify_disabled,
        is_recursive: f.by_method_scc_id.is_some(),
        scc_id: f.by_method_scc_id,
        induction_disabled: true,
        induction_vars: Vec::new(),
        resource_limit: f.resource_limit,
        isolate_assertions: f.isolate_assertions,
        time_limit: f.time_limit,
        auto_reveal_depth: f.auto_reveal_depth,
        type_params: f.type_params.clone(),
        this_param: f.this_param.clone(),
        // The procedure of the function checks the default values.
        params: (f.params.iter().cloned())
            .map(|p| VarDeclHir { default: None, ..p })
            .collect(),
        returns: vec![result],
        requires: f.requires.clone(),
        ensures: vec![postcondition],
        reads: f.reads.clone(),
        has_explicit_reads: true,
        reads_star: f.reads_star,
        reads_star_star: f.reads_star_star,
        modifies: Vec::new(),
        decreases: f.decreases.clone(),
        // Dafny copies the clause of the function, also if it inferred it.
        has_explicit_decreases: f.has_explicit_decreases
            || !f.reads.is_empty()
            || (f.params.iter()).any(|p| is_default_decreases_ty(ctx, &p.ty)),
        k_param: None,
        k_is_nat: false,
        body: Some(stmts.clone()),
        file_id: f.file_id,
        is_included: f.is_included,
        span: f.span,
    };
    lower_method_impl_inner(ctx, &synthetic, true);
}

/// Does the invocation pass exactly the current function's receiver and parameters?
pub(super) fn passes_own_parameters(
    receiver: Option<&TypedExpr>,
    args: &[TypedExpr],
    mut params: impl Iterator<Item = LocalId>,
    has_this_param: bool,
) -> bool {
    for (idx, arg) in receiver.into_iter().chain(args).enumerate() {
        let Some(param) = params.next() else {
            return false;
        };
        if idx == 0 && has_this_param && matches!(arg.kind, TypedExprKind::This) {
            continue;
        }
        if !matches!(arg.kind, TypedExprKind::Local(id, _) if id == param) {
            return false;
        }
    }
    params.next().is_none()
}

#[allow(clippy::too_many_lines)]
fn replace_exact_self_calls(
    expr: &mut TypedExpr,
    fn_id: bayleaf_resolve::DefId,
    param_ids: &[LocalId],
    has_this_param: bool,
    rep_id: LocalId,
) {
    match &mut expr.kind {
        bayleaf_resolve::TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            ..
        } if *func == fn_id => {
            if passes_own_parameters(
                receiver.as_deref(),
                args,
                param_ids.iter().copied(),
                has_this_param,
            ) {
                expr.kind = bayleaf_resolve::TypedExprKind::Local(rep_id, "$res".to_owned());
                return;
            }
            if let Some(r) = receiver {
                replace_exact_self_calls(r, fn_id, param_ids, has_this_param, rep_id);
            }
            for a in args {
                replace_exact_self_calls(a, fn_id, param_ids, has_this_param, rep_id);
            }
        }
        bayleaf_resolve::TypedExprKind::Unary { expr: e, .. }
        | bayleaf_resolve::TypedExprKind::Cardinality(e)
        | bayleaf_resolve::TypedExprKind::Cast { expr: e, .. }
        | bayleaf_resolve::TypedExprKind::IsType { expr: e, .. }
        | bayleaf_resolve::TypedExprKind::TupleIndex { receiver: e, .. }
        | bayleaf_resolve::TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | bayleaf_resolve::TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | bayleaf_resolve::TypedExprKind::MultiSetFrom(e)
        | bayleaf_resolve::TypedExprKind::MapMember { receiver: e, .. }
        | bayleaf_resolve::TypedExprKind::RealFloor(e)
        | bayleaf_resolve::TypedExprKind::Old { expr: e, .. }
        | bayleaf_resolve::TypedExprKind::Fresh { expr: e, .. }
        | bayleaf_resolve::TypedExprKind::Allocated(e)
        | bayleaf_resolve::TypedExprKind::Assigned(e) => {
            replace_exact_self_calls(e, fn_id, param_ids, has_this_param, rep_id);
        }
        bayleaf_resolve::TypedExprKind::Binary { left, right, .. } => {
            replace_exact_self_calls(left, fn_id, param_ids, has_this_param, rep_id);
            replace_exact_self_calls(right, fn_id, param_ids, has_this_param, rep_id);
        }
        bayleaf_resolve::TypedExprKind::Index { receiver, indices } => {
            replace_exact_self_calls(receiver, fn_id, param_ids, has_this_param, rep_id);
            for i in indices {
                replace_exact_self_calls(i, fn_id, param_ids, has_this_param, rep_id);
            }
        }
        bayleaf_resolve::TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            replace_exact_self_calls(receiver, fn_id, param_ids, has_this_param, rep_id);
            if let Some(s) = start {
                replace_exact_self_calls(s, fn_id, param_ids, has_this_param, rep_id);
            }
            if let Some(e) = end {
                replace_exact_self_calls(e, fn_id, param_ids, has_this_param, rep_id);
            }
        }
        bayleaf_resolve::TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            replace_exact_self_calls(receiver, fn_id, param_ids, has_this_param, rep_id);
            for (_, v) in updates {
                replace_exact_self_calls(v, fn_id, param_ids, has_this_param, rep_id);
            }
        }
        bayleaf_resolve::TypedExprKind::FunctionCall { receiver, args, .. } => {
            if let Some(r) = receiver {
                replace_exact_self_calls(r, fn_id, param_ids, has_this_param, rep_id);
            }
            for a in args {
                replace_exact_self_calls(a, fn_id, param_ids, has_this_param, rep_id);
            }
        }
        bayleaf_resolve::TypedExprKind::Apply { callee, args }
        | bayleaf_resolve::TypedExprKind::ArrowRequires { callee, args }
        | bayleaf_resolve::TypedExprKind::ArrowReads { callee, args } => {
            replace_exact_self_calls(callee, fn_id, param_ids, has_this_param, rep_id);
            for a in args {
                replace_exact_self_calls(a, fn_id, param_ids, has_this_param, rep_id);
            }
        }
        bayleaf_resolve::TypedExprKind::Tuple(xs)
        | bayleaf_resolve::TypedExprKind::SeqDisplay(xs)
        | bayleaf_resolve::TypedExprKind::SetDisplay { elems: xs, .. }
        | bayleaf_resolve::TypedExprKind::MultiSetDisplay(xs)
        | bayleaf_resolve::TypedExprKind::DatatypeCtor { args: xs, .. } => {
            for x in xs {
                replace_exact_self_calls(x, fn_id, param_ids, has_this_param, rep_id);
            }
        }
        bayleaf_resolve::TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            replace_exact_self_calls(cond, fn_id, param_ids, has_this_param, rep_id);
            replace_exact_self_calls(then_branch, fn_id, param_ids, has_this_param, rep_id);
            replace_exact_self_calls(else_branch, fn_id, param_ids, has_this_param, rep_id);
        }
        bayleaf_resolve::TypedExprKind::Let { rhs, body, .. } => {
            for r in rhs {
                replace_exact_self_calls(r, fn_id, param_ids, has_this_param, rep_id);
            }
            replace_exact_self_calls(body, fn_id, param_ids, has_this_param, rep_id);
        }
        bayleaf_resolve::TypedExprKind::Quantifier {
            range,
            body,
            triggers,
            ..
        } => {
            if let Some(r) = range {
                replace_exact_self_calls(r, fn_id, param_ids, has_this_param, rep_id);
            }
            replace_exact_self_calls(body, fn_id, param_ids, has_this_param, rep_id);
            // Triggers must mention the same result term as the body. An
            // untouched recursive call there would use a different fuel layer.
            for term in triggers.iter_mut().flatten() {
                replace_exact_self_calls(term, fn_id, param_ids, has_this_param, rep_id);
            }
        }
        _ => {}
    }
}

/// A body-less const that a constructor assigns. The const itself has one value for ever, so the
/// first division works on a local; `new;` then equates the two.
struct CtorConst {
    id: DefId,
    local: LocalId,
    ty: Ty,
}

/// The `LocalId` of the local that stands for the const `id` in a constructor.
const fn ctor_const_local(id: DefId) -> LocalId {
    LocalId(9_800_000 + id.0)
}

/// The body-less instance consts of the class of the constructor `m`, its own and inherited.
fn ctor_consts(ctx: &LowerCtx<'_>, m: &MethodHir) -> Vec<CtorConst> {
    if !matches!(m.kind, bayleaf_syntax::MethodKind::Constructor) {
        return Vec::new();
    }
    let Some(cls) = m
        .enclosing_datatype
        .and_then(|owner| ctx.classes_by_id.get(&owner))
    else {
        return Vec::new();
    };
    let own = cls.consts.iter().map(|cid| (*cid, Vec::new()));
    let inherited = ctx
        .collect_trait_ancestors(&cls.extends)
        .into_iter()
        .filter_map(|tid| ctx.traits_by_id.get(&tid))
        .flat_map(|t| {
            let args = find_trait_type_args(ctx, cls.id, t.id).unwrap_or_default();
            let mapping = crate::lower::type_param_mapping(&t.type_params, &args);
            t.consts.iter().map(move |cid| (*cid, mapping.clone()))
        });
    own.chain(inherited)
        .filter_map(|(cid, mapping)| {
            let c = ctx.consts_by_id.get(&cid)?;
            (!c.is_static && c.init.is_none()).then(|| CtorConst {
                id: cid,
                local: ctor_const_local(cid),
                ty: c.ty.substitute_params(&mapping),
            })
        })
        .collect()
}

/// The const `c` of the object that the constructor `m` makes.
fn ctor_const_app(ctx: &LowerCtx<'_>, m: &MethodHir, c: &bayleaf_resolve::ConstHir) -> BoogieExpr {
    let this = m.this_param.as_ref().and_then(|tp| {
        let owner = ctx.owner_self_ty(c.enclosing_type?)?;
        let this = ctx.cur_this.clone()?;
        Some(ctx.coerce_to_expected_sort(this, &tp.ty, &owner))
    });
    ctx.const_app(c, &[], this)
}

/// The types of the fields and consts that the constructor `m` must assign. A type without a
/// default value can be empty, so these facts hold only after the definite-assignment checks. The
/// global axioms do not give them for [`crate::lower::CTOR_THIS`].
fn ctor_type_facts(ctx: &LowerCtx<'_>, m: &MethodHir) -> Vec<BoogieExpr> {
    let mut facts = Vec::new();
    for cc in ctor_consts(ctx, m) {
        if let Some(c) = ctx.consts_by_id.get(&cc.id).copied()
            && ctx.lacks_default(c.is_ghost, &c.ty)
        {
            let app = ctor_const_app(ctx, m, c);
            facts.extend(ctx.is_constraint(&app, &c.ty));
            facts.extend(LowerCtx::quant_binder_type_guard(&app, &c.ty));
        }
    }
    if matches!(m.kind, bayleaf_syntax::MethodKind::Constructor)
        && let Some(this) = &ctx.cur_this
        && let Some(cls) = m
            .enclosing_datatype
            .and_then(|owner| ctx.classes_by_id.get(&owner))
    {
        let traits = ctx.collect_trait_ancestors(&cls.extends);
        let inherited = traits
            .iter()
            .filter_map(|tid| ctx.traits_by_id.get(tid))
            .flat_map(|t| t.fields.iter().map(|f| (t.id, f)));
        let own = cls.fields.iter().map(|f| (cls.id, f));
        for (owner, f) in own.chain(inherited) {
            if ctx.lacks_default(f.is_ghost, &f.ty) {
                let name = ctx.resolve_field_boogie_name(Some(owner), &Ty::Int, &f.name);
                facts.extend(ctx.field_type_axiom(&name, &f.ty, None, this));
                let args = vec![ctx.cur_heap.clone(), this.clone(), BoogieExpr::var(name)];
                let value = ctx.unbox_expr(BoogieExpr::app("read", args), &f.ty);
                facts.extend(ctx.is_constraint(&value, &f.ty));
            }
        }
    }
    facts
}

/// Replaces each assignment to a const in a constructor body by one to the local of the const.
fn bind_ctor_consts(stmts: &mut [TypedStmt]) {
    fn bind_lhs(lhs: &mut [TypedAssignLhs]) {
        for l in lhs {
            if let TypedAssignLhs::Field {
                const_id: Some(id),
                field,
                ty,
                span,
                ..
            } = l
            {
                *l = TypedAssignLhs::Local(
                    ctor_const_local(*id),
                    std::mem::take(field),
                    ty.clone(),
                    *span,
                );
            }
        }
    }
    for s in stmts {
        match &mut s.kind {
            TypedStmtKind::Assign { lhs, .. } | TypedStmtKind::AssignSuchThat { lhs, .. } => {
                bind_lhs(lhs);
            }
            TypedStmtKind::MethodCall { outs, .. } => bind_lhs(outs),
            TypedStmtKind::Block(body)
            | TypedStmtKind::Opaque { body, .. }
            | TypedStmtKind::While {
                body: Some(body), ..
            }
            | TypedStmtKind::For {
                body: Some(body), ..
            } => bind_ctor_consts(body),
            TypedStmtKind::Label { stmt, .. } => bind_ctor_consts(std::slice::from_mut(stmt)),
            TypedStmtKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                bind_ctor_consts(then_branch);
                if let Some(e) = else_branch {
                    bind_ctor_consts(std::slice::from_mut(e));
                }
            }
            TypedStmtKind::IfCase { cases } => {
                for (_, body, _) in cases {
                    bind_ctor_consts(body);
                }
            }
            TypedStmtKind::Match { cases, .. } => {
                for c in cases {
                    bind_ctor_consts(&mut c.body);
                }
            }
            _ => {}
        }
    }
}

/// The Boolean variable that says whether a local has a value.
#[derive(Clone)]
struct DefassTracker {
    dvar: String,
    /// `x := *` does not give `x` a value, because its type can be empty.
    lacks_default: bool,
}

struct ProcBuilder<'a, 'b> {
    ctx: &'a mut LowerCtx<'b>,
    locals: Vec<(String, BoogieSort)>,
    local_tys: HashMap<LocalId, Ty>,
    env: HashMap<LocalId, BoogieExpr>,
    method: &'a MethodHir,
    ensures_list: Vec<(Goal, Option<TypedExpr>)>,
    return_vars: Vec<(String, Ty)>,
    tracked_defass: BTreeMap<LocalId, DefassTracker>,
    /// The trackers of the out-parameters that must have a value at each return point.
    return_trackers: BTreeMap<String, (String, String)>,
    /// The local that holds the value of each body-less const until `new;` in a constructor.
    ctor_consts: Vec<CtorConst>,
    /// The object of a constructor before `new;`. It has no fields yet, only values for them.
    new_object: Option<BoogieExpr>,
    k_param_ref: Option<(LocalId, String, TypedExpr)>,
    loop_labels: Vec<String>,
    /// The number of open scopes for `hide` and `reveal`, here and at each label.
    reveal_scopes: usize,
    label_scopes: HashMap<String, usize>,
    /// The frame of the innermost loop around this point that has a `modifies` clause.
    loop_modifies: Option<LoopModifies>,
    /// The proof for the checks of the next statement.
    next_proof: Option<Vec<TypedStmt>>,
    /// The state of an iterator whose body or specification is lowered.
    iterator: Option<iterator::IteratorState>,
}

impl ProcBuilder<'_, '_> {
    fn emit_reveal_cmds(&mut self, stmt: &TypedStmtKind, out: &mut Vec<BoogieCmd>) {
        for cmd in self.ctx.reveal_cmds(stmt) {
            match cmd {
                RevealCmd::Push => self.reveal_scopes += 1,
                RevealCmd::Pop => self.reveal_scopes = self.reveal_scopes.saturating_sub(1),
                _ => {}
            }
            out.push(BoogieCmd::Reveal(cmd));
        }
    }

    /// For a jump out of the scopes for `hide` and `reveal` that are inside the first `target` ones.
    fn leave_reveal_scopes(&self, target: usize, out: &mut Vec<BoogieCmd>) {
        for _ in target..self.reveal_scopes {
            out.push(BoogieCmd::Reveal(RevealCmd::Pop));
        }
    }

    fn leave_scopes_to_label(&self, label: Option<&str>, out: &mut Vec<BoogieCmd>) {
        let target = label.and_then(|label| self.label_scopes.get(label));
        self.leave_reveal_scopes(target.copied().unwrap_or(self.reveal_scopes), out);
    }

    fn register_local(&mut self, id: LocalId, ty: &Ty) -> String {
        self.local_tys.entry(id).or_insert_with(|| ty.clone());
        if let Some(BoogieExpr::Var(existing)) = self.env.get(&id) {
            return existing.clone();
        }
        let vname = format!("v_{}", id.0);
        let sort = self.ctx.sort_of_ty(ty);
        self.locals.push((vname.clone(), sort));
        self.env.insert(id, BoogieExpr::var(&vname));
        vname
    }

    /// Declares a fresh local named after `prefix` and assigns `value` to it.
    fn bind_local(
        &mut self,
        prefix: &str,
        sort: BoogieSort,
        value: BoogieExpr,
        out: &mut Vec<BoogieCmd>,
    ) -> String {
        let name = self.ctx.fresh_var(prefix);
        self.locals.push((name.clone(), sort));
        out.push(BoogieCmd::Assign(vec![(name.clone(), value)]));
        name
    }

    /// The definite-assignment tracker of the Boogie variable `name`.
    fn tracker_of(&self, name: &str) -> Option<&DefassTracker> {
        self.tracked_defass.iter().find_map(|(id, t)| {
            let is_same = matches!(self.env.get(id), Some(BoogieExpr::Var(v)) if v == name);
            is_same.then_some(t)
        })
    }

    /// Assumes the facts about the type of the variable `name`. As in Dafny, the facts about a
    /// variable with a definite-assignment tracker hold only while the tracker is set: the type
    /// can be empty.
    fn assume_type_if_assigned(&self, name: &str, ty: &Ty, out: &mut Vec<BoogieCmd>) {
        let mut facts = Vec::new();
        assume_var_and_alloc_constraints(
            self.ctx,
            method_uses_heap(self.ctx, self.method.id),
            &BoogieExpr::var(name),
            ty,
            &self.ctx.cur_heap,
            &mut facts,
        );
        let tracker = self.tracker_of(name).map(|t| &t.dvar);
        out.extend(facts.into_iter().map(|cmd| match (cmd, tracker) {
            (BoogieCmd::Assume(fact), Some(t)) => {
                BoogieCmd::Assume(BoogieExpr::implies(BoogieExpr::var(t), fact))
            }
            (cmd, _) => cmd,
        }));
    }

    fn havoc_locals(&self, vars: Vec<(String, Ty)>, out: &mut Vec<BoogieCmd>) {
        if vars.is_empty() {
            return;
        }
        let uses_heap = method_uses_heap(self.ctx, self.method.id);
        out.push(BoogieCmd::Havoc(
            vars.iter().map(|(n, _)| n.clone()).collect(),
        ));
        for (name, ty) in vars {
            assume_var_and_alloc_constraints(
                self.ctx,
                uses_heap,
                &BoogieExpr::var(name),
                &ty,
                &self.ctx.cur_heap,
                out,
            );
        }
    }

    /// Checks that the lowered argument `value` has the type of the parameter `p`.
    fn check_argument_type(
        &mut self,
        value: &BoogieExpr,
        arg: &TypedExpr,
        p: &VarDeclHir,
        type_args: &[(u32, Ty)],
        out: &mut Vec<BoogieCmd>,
    ) {
        if p.is_default_argument(arg) {
            return;
        }
        let param_ty = p.ty.substitute_params(type_args);
        let fact = self.ctx.widened_arrow_fact(value, arg, &param_ty);
        out.extend(fact.map(BoogieCmd::Assume));
        let Some(c) = self.ctx.argument_constraint(value, arg, &p.ty, type_args) else {
            return;
        };
        if c.is_known {
            out.push(BoogieCmd::Assume(c.constraint));
            return;
        }
        let meta = self.ctx.alloc_assert(
            arg.display_span(),
            Some(p.span),
            (self.ctx).type_check_message(&self.ctx.own_type(arg), &c.ty),
            AssertMeta::TYPE_CHECK,
        );
        out.push(BoogieCmd::Assert(meta, c.constraint));
    }

    /// Starts definite-assignment tracking for `v`. As in Dafny, the tracker has no known value
    /// at the start, so `!assigned(v)` cannot be proved.
    fn declare_defass(&mut self, v: &VarDeclHir, out: &mut Vec<BoogieCmd>) {
        let dvar = format!("{TRACKER_PREFIX}{}", v.id.0);
        self.locals.push((dvar.clone(), BoogieSort::Bool));
        out.push(BoogieCmd::Havoc(vec![dvar.clone()]));
        self.env.insert(v.id.tracker(), BoogieExpr::var(&dvar));
        self.tracked_defass.insert(
            v.id,
            DefassTracker {
                dvar,
                lacks_default: self.ctx.lacks_default(self.ctx.is_ghost_var(v), &v.ty),
            },
        );
    }

    /// The check of Dafny at `new;` and at the end of a constructor: each field has a value.
    /// The types of the fields hold from this point.
    fn assert_ctor_fields(&mut self, span: Span, out: &mut Vec<BoogieCmd>) {
        for (fname, dvar) in std::mem::take(&mut self.ctx.ctor_defass_fields) {
            let meta = self.ctx.alloc_assert(
                span,
                None,
                format!("field '{fname}', which is subject to definite-assignment rules, could not be proved to be initialized at this point in the constructor body"),
                "well-formedness",
            );
            out.push(BoogieCmd::Assert(meta, BoogieExpr::var(dvar)));
        }
        // At the explicit or implicit `new;`, the receiver is fresh relative
        // to all allocations in the initialization phase. Marking it earlier
        // would constrain uninitialized reference fields to the old heap.
        if let Some(this) = &self.new_object {
            out.push(BoogieCmd::Assume(BoogieExpr::not(is_allocated(
                &self.ctx.cur_heap,
                this,
            ))));
            mark_allocated(self.ctx, this, out);
        }
        let facts = std::mem::take(&mut self.ctx.ctor_type_facts);
        out.extend(facts.into_iter().map(BoogieCmd::Assume));
    }

    fn emit_wf(&mut self, expr: &TypedExpr, out: &mut Vec<BoogieCmd>) {
        let fuel = default_fuel();
        let mut obs = Vec::new();
        wf_expr(self.ctx, expr, &self.env, Some(&fuel), &mut obs);
        emit_wf_cmds(self.ctx, obs, out);
    }

    /// Like `emit_wf`, for a condition of a statement: its reads checks are not facts.
    fn emit_wf_condition(&mut self, expr: &TypedExpr, out: &mut Vec<BoogieCmd>) {
        let fuel = default_fuel();
        let mut obs = Vec::new();
        wf_expr(self.ctx, expr, &self.env, Some(&fuel), &mut obs);
        forget_reads_checks(&mut obs);
        emit_wf_cmds(self.ctx, obs, out);
    }

    fn emit_wf_assumed(&mut self, expr: &TypedExpr, out: &mut Vec<BoogieCmd>) {
        let fuel = default_fuel();
        let mut obs = Vec::new();
        wf_expr(self.ctx, expr, &self.env, Some(&fuel), &mut obs);
        out.extend(obs.iter().filter_map(assume_wf_item));
    }

    /// Capture a state for `find-dead-code`. Normal verification has no captured states.
    fn capture(&self, span: Span, at_end: bool, suffix: &'static str, out: &mut Vec<BoogieCmd>) {
        if self.ctx.reachability.is_some() {
            out.push(BoogieCmd::Capture(CapturedState {
                span,
                at_end,
                suffix,
                starts_block: !at_end,
                order: 0,
                name: String::new(),
            }));
        }
    }

    /// `K(this) == local` for each const that a constructor sets.
    fn assume_ctor_consts(&mut self, out: &mut Vec<BoogieCmd>) {
        for cc in &self.ctor_consts {
            let Some(c) = self.ctx.consts_by_id.get(&cc.id).copied() else {
                continue;
            };
            let Some(local) = self.env.get(&cc.local).cloned() else {
                continue;
            };
            let app = ctor_const_app(self.ctx, self.method, c);
            let value = self.ctx.coerce_to_expected_sort(local, &cc.ty, &c.ty);
            out.push(BoogieCmd::Assume(BoogieExpr::eq(app.clone(), value)));
            if self.ctx.heap_in_scope && !self.ctx.is_no_references_ty(&c.ty) {
                let heap = self.ctx.cur_heap.clone();
                let allocated =
                    crate::lower::expr::lower_allocated_val(self.ctx, app, &c.ty, &heap);
                out.push(BoogieCmd::Assume(allocated));
            }
        }
    }

    /// The `}` at the end of the body.
    #[allow(clippy::suspicious_operation_groupings)]
    fn body_end(&self) -> Span {
        let whole = self.method.span;
        match self.method.body_start {
            Some(open) if open.file == whole.file && open.start < whole.end => {
                Span::new(whole.file, whole.end - 1, whole.end)
            }
            _ => whole,
        }
    }

    /// A terminal branch falls through at the start of that branch. Check the
    /// same postconditions on each incoming path before joining their states,
    /// so that the solver identifies the failing return. An absent else arm
    /// falls through at the if token. Explicit returns already have checks.
    fn emit_fallthrough(
        &mut self,
        last: Option<&TypedStmt>,
        mut at: Span,
        out: &mut Vec<BoogieCmd>,
    ) {
        if matches!(out.last(), Some(BoogieCmd::Return)) {
            return;
        }
        if let Some(stmt) = last {
            match &stmt.kind {
                TypedStmtKind::If {
                    then_branch,
                    else_branch,
                    ..
                } if let Some(&open) = self.ctx.prog.program.then_blocks.get(&stmt.span)
                    && let Some(BoogieCmd::If {
                        then_cmds,
                        else_cmds,
                        ..
                    }) = out.last_mut() =>
                {
                    self.emit_fallthrough(then_branch.last(), open, then_cmds);
                    let mut other = else_branch.as_deref();
                    let mut start = other.map_or(stmt.span, |s| s.span);
                    if let Some(TypedStmt {
                        kind: TypedStmtKind::Block(body),
                        ..
                    }) = other
                    {
                        // Use the opening brace, as for the then branch.
                        start.end = start.start + 1;
                        other = body.last();
                    }
                    self.emit_fallthrough(other, start, else_cmds);
                    return;
                }
                TypedStmtKind::While { .. } => {
                    // Loop exit is reported on the while token.
                    at = stmt.span;
                    at.end = at.start + 5;
                }
                _ => {}
            }
        }
        self.emit_postconditions(at, true, out);
    }

    /// Checks the postconditions at a `return`, or at the end of the body with `is_end`.
    #[allow(clippy::too_many_lines)]
    fn emit_postconditions(&mut self, return_span: Span, is_end: bool, out: &mut Vec<BoogieCmd>) {
        // Each return point has this check, so the trackers stay.
        let fields = self.ctx.ctor_defass_fields.clone();
        let facts = self.ctx.ctor_type_facts.clone();
        let unassigned_at = if is_end { self.body_end() } else { return_span };
        self.assert_ctor_fields(unassigned_at, out);
        self.ctx.ctor_defass_fields = fields;
        self.ctx.ctor_type_facts = facts;
        for (dvar, name) in self.return_trackers.values() {
            let meta = self.ctx.alloc_assert(
                unassigned_at,
                None,
                format!("out-parameter '{name}', which is subject to definite-assignment rules, could not be proved to be initialized at this return point"),
                "definite-assignment",
            );
            out.push(BoogieCmd::Assert(meta, BoogieExpr::var(dvar)));
        }
        self.leave_reveal_scopes(0, out);
        self.assume_ctor_consts(out);
        let ensures_items = self.ensures_list.clone();
        for (goal, ind_quant) in ensures_items {
            let Some(ens_span) = goal.parts.first().map(|part| part.at) else {
                continue;
            };
            // The refined module proves its postconditions, except for a `return` that is new here.
            if ens_span.is_copy() && (is_end || return_span.is_copy()) {
                out.push(BoogieCmd::Assume(goal.whole));
                continue;
            }
            let start = out.len();
            // A new postcondition is checked, also at the end of an inherited body.
            let at = return_span.in_copy(0);
            if let Some(q_expr) = ind_quant
                && let bayleaf_resolve::TypedExprKind::Quantifier {
                    binders,
                    range,
                    body,
                    ..
                } = &q_expr.kind
                && let Some(ind_idx) = binders.iter().position(|b| is_quant_inductive_ty(&b.ty))
            {
                let ind_fuel = default_fuel();
                lower_assert_forall_induction(
                    self,
                    QuantInductionTarget {
                        full_expr: &q_expr,
                        binders,
                        range: range.as_deref(),
                        body,
                        ind_idx,
                        sp: at,
                        related: Some(ens_span),
                        error_message: goal
                            .parts
                            .first()
                            .and_then(|part| part.error_message.as_deref()),
                        msg: "a postcondition could not be proved on this return path",
                        kind: "postcondition violation",
                        emit_wf: false,
                        assume_after: false,
                        fuel: Some(&ind_fuel),
                    },
                    out,
                );
            } else {
                let error = GoalError {
                    at: Some(at),
                    message: "a postcondition could not be proved on this return path",
                    kind: "postcondition violation",
                };
                let ens_span = if self.ctx.track_proof_deps {
                    self.method
                        .ensures
                        .iter()
                        .find(|e| e.span.start <= ens_span.start && ens_span.end <= e.span.end)
                        .map_or(ens_span, |e| expr_full_span(&e.expr))
                } else {
                    ens_span
                };
                let ens_tid = self.ctx.track_proof_deps.then(|| {
                    self.ctx
                        .alloc_proof_dep(ens_span, ProofDepKind::Ensures, true)
                });
                goal.emit(self.ctx, &error, out, |meta| {
                    meta.track_id.clone_from(&ens_tid);
                });
            }
            for cmd in out.iter_mut().skip(start) {
                cmd.force_checks();
            }
        }
        for (rname, rty) in &self.return_vars {
            // Without a statement, the value is the one that the start of the body assumes.
            if self.method.body.as_ref().is_some_and(|b| !b.is_empty())
                && !self.return_trackers.contains_key(rname)
                && self.ctx.ty_has_refinement_constraint(rty)
                && let Some(tc) = self.ctx.type_constraint(&BoogieExpr::var(rname), rty)
            {
                // Each assignment of a reference was checked, and the heap cannot change its type.
                let tc = if self.ctx.mentions_reference(rty, 0) {
                    BoogieExpr::BoolLit(true)
                } else {
                    tc
                };
                let meta = self.ctx.alloc_assert(
                    return_span,
                    None,
                    self.ctx.type_check_message(rty, rty),
                    AssertMeta::TYPE_CHECK,
                );
                out.push(BoogieCmd::Assert(meta, tc));
            }
        }
    }
}

/// An empty branch, which starts a new basic block.
fn block_boundary() -> BoogieCmd {
    BoogieCmd::If {
        cond: None,
        then_cmds: Vec::new(),
        else_cmds: Vec::new(),
    }
}

fn init_ctor_defass_fields(
    ctx: &LowerCtx<'_>,
    m: &MethodHir,
    ctor_consts: &[CtorConst],
    locals: &mut Vec<(String, BoogieSort)>,
) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    if !matches!(m.kind, bayleaf_syntax::MethodKind::Constructor) {
        return out;
    }
    let Some(owner_id) = m.enclosing_datatype else {
        return out;
    };
    let Some(cls) = ctx.classes_by_id.get(&owner_id) else {
        return out;
    };
    let consts = ctor_consts.iter().filter_map(|cc| {
        let c = ctx.consts_by_id.get(&cc.id)?;
        Some((&c.name, cc.ty.clone(), c.is_ghost))
    });
    let inherited = ctx
        .collect_trait_ancestors(&cls.extends)
        .into_iter()
        .filter_map(|tid| ctx.traits_by_id.get(&tid))
        .flat_map(|t| {
            let args = find_trait_type_args(ctx, cls.id, t.id).unwrap_or_default();
            let mapping = crate::lower::type_param_mapping(&t.type_params, &args);
            t.fields
                .iter()
                .map(move |f| (&f.name, f.ty.substitute_params(&mapping), f.is_ghost))
        });
    let fields = cls
        .fields
        .iter()
        .map(|f| (&f.name, f.ty.clone(), f.is_ghost))
        .chain(inherited);
    for (name, ty, is_ghost_field) in fields.chain(consts) {
        let is_ghost = is_ghost_field || m.is_ghost;
        if (ctx.opts.enforce_determinism && !is_ghost) || ctx.lacks_default(is_ghost, &ty) {
            let dvar = format!("{TRACKER_PREFIX}fld_{name}");
            locals.push((dvar.clone(), BoogieSort::Bool));
            out.insert(name.clone(), dvar);
        }
    }
    out
}

fn is_this_expr(pb: &ProcBuilder<'_, '_>, e: &TypedExpr) -> bool {
    matches!(&e.kind, TypedExprKind::This)
        || matches!(
            &e.kind,
            TypedExprKind::Local(id, _)
                if pb.method.this_param.as_ref().is_some_and(|tp| tp.id == *id)
        )
}

fn mark_ctor_field_defass(
    pb: &ProcBuilder<'_, '_>,
    receiver: &TypedExpr,
    field: &str,
    out: &mut Vec<BoogieCmd>,
) {
    if !pb.ctx.ctor_defass_fields.is_empty()
        && is_this_expr(pb, receiver)
        && let Some(dvar) = pb.ctx.ctor_defass_fields.get(field)
    {
        out.push(BoogieCmd::Assign(vec![(
            dvar.clone(),
            BoogieExpr::BoolLit(true),
        )]));
    }
}

fn collect_modified_this_fields(
    pb: &ProcBuilder<'_, '_>,
    stmts: &[TypedStmt],
    out: &mut BTreeSet<String>,
) {
    for stmt in stmts {
        match &stmt.kind {
            TypedStmtKind::Block(xs) | TypedStmtKind::Opaque { body: xs, .. } => {
                collect_modified_this_fields(pb, xs, out);
            }
            TypedStmtKind::Assign { lhs, .. } | TypedStmtKind::AssignSuchThat { lhs, .. } => {
                for l in lhs {
                    if let TypedAssignLhs::Field {
                        receiver, field, ..
                    } = l
                        && is_this_expr(pb, receiver)
                    {
                        out.insert(field.clone());
                    }
                }
            }
            TypedStmtKind::MethodCall { outs, .. } => {
                for l in outs {
                    if let TypedAssignLhs::Field {
                        receiver, field, ..
                    } = l
                        && is_this_expr(pb, receiver)
                    {
                        out.insert(field.clone());
                    }
                }
            }
            TypedStmtKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                collect_modified_this_fields(pb, then_branch, out);
                if let Some(el) = else_branch {
                    collect_modified_this_fields(pb, std::slice::from_ref(el), out);
                }
            }
            TypedStmtKind::IfCase { cases } => {
                for (_, b, _) in cases {
                    collect_modified_this_fields(pb, b, out);
                }
            }
            TypedStmtKind::While { body: Some(b), .. }
            | TypedStmtKind::For { body: Some(b), .. }
            | TypedStmtKind::Forall { body: Some(b), .. }
            | TypedStmtKind::Assert {
                by_block: Some(b), ..
            } => {
                collect_modified_this_fields(pb, b, out);
            }
            TypedStmtKind::Match { cases, .. } => {
                for c in cases {
                    collect_modified_this_fields(pb, &c.body, out);
                }
            }
            TypedStmtKind::Calc { lines, .. } => {
                for l in lines {
                    for h in &l.hints {
                        collect_modified_this_fields(pb, h, out);
                    }
                }
            }
            TypedStmtKind::Label { stmt: inner, .. } => {
                collect_modified_this_fields(pb, std::slice::from_ref(inner), out);
            }
            TypedStmtKind::VarDecl { .. }
            | TypedStmtKind::ExprStmt(_)
            | TypedStmtKind::While { body: None, .. }
            | TypedStmtKind::For { body: None, .. }
            | TypedStmtKind::Forall { body: None, .. }
            | TypedStmtKind::Assert { by_block: None, .. }
            | TypedStmtKind::Assume { .. }
            | TypedStmtKind::AssumeWf { .. }
            | TypedStmtKind::Expect { .. }
            | TypedStmtKind::Reveal { .. }
            | TypedStmtKind::ConstructorDivider
            | TypedStmtKind::Hide { .. }
            | TypedStmtKind::Return { .. }
            | TypedStmtKind::Break { .. }
            | TypedStmtKind::Continue { .. }
            | TypedStmtKind::Print(_)
            | TypedStmtKind::Modify { .. }
            | TypedStmtKind::Yield(_) => {}
        }
    }
}

/// Records that the variables in `lhs` have a value. `rhs` is empty if each of them gets one.
fn mark_lhs_defass(
    pb: &ProcBuilder<'_, '_>,
    lhs: &[TypedAssignLhs],
    rhs: &[TypedAssignRhs],
    out: &mut Vec<BoogieCmd>,
) {
    if pb.tracked_defass.is_empty() && pb.ctx.ctor_defass_fields.is_empty() {
        return;
    }
    for (i, l) in lhs.iter().enumerate() {
        let is_havoc = matches!(rhs.get(i), Some(TypedAssignRhs::Havoc(_)));
        match l {
            TypedAssignLhs::Local(lid, ..) => {
                if let Some(DefassTracker {
                    dvar,
                    lacks_default,
                }) = pb.tracked_defass.get(lid)
                    && !(is_havoc && *lacks_default)
                {
                    out.push(BoogieCmd::Assign(vec![(
                        dvar.clone(),
                        BoogieExpr::BoolLit(true),
                    )]));
                }
            }
            TypedAssignLhs::Field {
                receiver, field, ..
            } => {
                if !is_havoc {
                    mark_ctor_field_defass(pb, receiver, field, out);
                }
            }
            TypedAssignLhs::Index { .. } => {}
        }
    }
}

#[allow(clippy::too_many_lines)]
pub fn lower_method_impl(ctx: &mut LowerCtx<'_>, m: &MethodHir) {
    lower_method_impl_inner(ctx, m, false);
}

fn lower_method_impl_inner(ctx: &mut LowerCtx<'_>, m: &MethodHir, skip_wf: bool) {
    ctx.fix_type_params(m.enclosing_datatype, &m.type_params);
    let previous = ctx.active_method.replace(m.id);
    lower_method_procs(ctx, m, skip_wf);
    ctx.active_method = previous;
    ctx.release_type_params();
    ctx.caller = None;
    ctx.cur_reads_frames = None;
    ctx.contains_hide = false;
}

#[allow(clippy::too_many_lines)]
fn lower_method_procs(ctx: &mut LowerCtx<'_>, m: &MethodHir, skip_wf: bool) {
    let suppressed = ctx.is_suppressed_by_verify_only(m.file_id, m.id);
    ctx.has_call = false;
    let uses_heap = method_uses_heap(ctx, m.id);
    let mut params = Vec::new();
    let mut locals = Vec::new();
    let mut local_tys = HashMap::new();
    let mut env = HashMap::new();

    ctx.cur_heap = BoogieExpr::var("$Heap");
    ctx.old_heap = BoogieExpr::var("$Heap_old");
    ctx.label_heaps.clear();
    ctx.cur_this = None;
    ctx.cur_this_sort = None;
    let prev_heap_in_scope = ctx.heap_in_scope;
    let prev_in_ghost_wf = ctx.in_ghost_wf;
    ctx.heap_in_scope = uses_heap;
    ctx.in_ghost_wf = true;

    if uses_heap {
        locals.push(("$Heap".to_owned(), BoogieSort::Heap));
        locals.push(("$Heap_old".to_owned(), BoogieSort::Heap));
    }

    if let Some(tp) = &m.this_param {
        let v = format!("v_{}", tp.id.0);
        let this_sort = ctx.sort_of_ty(&tp.ty);
        params.push((v.clone(), this_sort.clone()));
        local_tys.insert(tp.id, tp.ty.clone());
        env.insert(tp.id, BoogieExpr::var(&v));
        ctx.cur_this = Some(BoogieExpr::var(v));
        ctx.cur_this_sort = Some(this_sort);
    }
    for p in &m.params {
        let v = format!("v_{}", p.id.0);
        params.push((v.clone(), ctx.sort_of_ty(&p.ty)));
        local_tys.insert(p.id, p.ty.clone());
        env.insert(p.id, BoogieExpr::var(v));
    }
    let mut return_vars = Vec::new();
    for r in &m.returns {
        let v = format!("v_{}", r.id.0);
        locals.push((v.clone(), ctx.sort_of_ty(&r.ty)));
        local_tys.insert(r.id, r.ty.clone());
        env.insert(r.id, BoogieExpr::var(&v));
        return_vars.push((v, r.ty.clone()));
    }

    let fuel = Some(default_fuel());
    let is_twostate = matches!(m.kind, bayleaf_syntax::MethodKind::TwostateLemma);
    let is_greatest_lemma = matches!(m.kind, bayleaf_syntax::MethodKind::GreatestLemma);
    let is_least_lemma = matches!(m.kind, bayleaf_syntax::MethodKind::LeastLemma);
    let is_prefix_lemma = is_greatest_lemma || is_least_lemma;
    let mut pre_cmds = Vec::new();
    // Only (0) and (00) promise a value without an input or a premise.
    let owner = m
        .enclosing_datatype
        .map_or(&[][..], |id| ctx.type_params_of(id));
    for p in owner.iter().chain(&m.type_params) {
        if (p.is_auto_init || p.is_nonempty)
            && let Some(inhabited) = ctx.param_inhabited(&Ty::TypeParam {
                id: p.id,
                name: p.name.clone(),
            })
        {
            pre_cmds.push(BoogieCmd::Assume(inhabited));
        }
    }
    let k_param_ref = if is_prefix_lemma {
        let k_id = m.k_param.unwrap_or(LocalId(9_500_000 + m.id.0));
        let kv = format!("v_{}", k_id.0);
        params.push((kv.clone(), BoogieSort::Int));
        local_tys.insert(k_id, Ty::Nat);
        env.insert(k_id, BoogieExpr::var(&kv));
        pre_cmds.push(BoogieCmd::Assume(BoogieExpr::bin(
            BBinOp::Le,
            BoogieExpr::int(0),
            BoogieExpr::var(&kv),
        )));
        if m.k_is_nat || m.kind != bayleaf_syntax::MethodKind::GreatestLemma {
            pre_cmds.push(BoogieCmd::Assume(BoogieExpr::app(
                "ORD#IsNat",
                vec![BoogieExpr::var(&kv)],
            )));
        }
        let k_ref = TypedExpr {
            kind: TypedExprKind::Local(k_id, "_k".to_owned()),
            ty: Ty::Nat,
            span: m.span,
        };
        Some((k_id, kv, k_ref))
    } else {
        None
    };
    ctx.contains_hide = method_contains_hide(m);
    // Dafny copies the clause of a function to its by-method body, with the inferred frame.
    let by_method_frame = (ctx.functions_by_id.get(&m.id))
        .filter(|f| !f.reads_star)
        .map(|f| f.reads.as_slice());
    ctx.caller = CallerMeasure::new(
        ctx,
        (m.id, m.scc_id),
        (&m.decreases, m.has_explicit_decreases),
        by_method_frame,
        m.this_param.as_ref(),
        &m.params,
        &env,
    )
    .map(|mut caller| {
        caller.prefix_k = (k_param_ref.as_ref()).map(|(_, k, _)| BoogieExpr::var(k));
        std::rc::Rc::new(caller)
    });
    ctx.cur_reads_frames = ReadsFrame::of_method(ctx, m, &env);
    if uses_heap {
        if is_twostate {
            pre_cmds.push(assume_heap_pred("$IsGoodHeap", &ctx.old_heap));
            pre_cmds.push(assume_heap_pred("$IsGoodHeap", &ctx.cur_heap));
            pre_cmds.push(BoogieCmd::Assume(BoogieExpr::app(
                "$HeapSucc",
                vec![ctx.old_heap.clone(), ctx.cur_heap.clone()],
            )));
        } else {
            pre_cmds.push(assume_heap_pred("$IsGoodHeap", &ctx.cur_heap));
            pre_cmds.push(BoogieCmd::Assign(vec![(
                "$Heap_old".to_owned(),
                ctx.cur_heap.clone(),
            )]));
        }
        pre_cmds.push(assume_heap_pred("$IsHeapAnchor", &ctx.cur_heap));
    }
    let where_start = pre_cmds.len();
    if let Some(tp) = &m.this_param {
        let t_var = BoogieExpr::var(format!("v_{}", tp.id.0));
        if uses_heap
            && ctx.is_ref_ty(&tp.ty)
            && matches!(m.kind, bayleaf_syntax::MethodKind::Constructor)
        {
            assume_var_constraints(ctx, &t_var, &tp.ty, &mut pre_cmds);
            pre_cmds.push(BoogieCmd::Assume(BoogieExpr::and(
                BoogieExpr::neq(t_var.clone(), BoogieExpr::var("null")),
                BoogieExpr::not(BoogieExpr::app(
                    "Unbox_Bool",
                    vec![BoogieExpr::app(
                        "read",
                        vec![
                            ctx.cur_heap.clone(),
                            t_var.clone(),
                            BoogieExpr::var("alloc"),
                        ],
                    )],
                )),
            )));
        } else {
            assume_var_and_alloc_constraints(
                ctx,
                uses_heap,
                &t_var,
                &tp.ty,
                &ctx.cur_heap,
                &mut pre_cmds,
            );
            if uses_heap
                && is_twostate
                && let Some(ac) = ctx.alloc_constraint(&t_var, &tp.ty, &ctx.old_heap)
            {
                pre_cmds.push(BoogieCmd::Assume(ac));
            }
        }
    }
    for p in &m.params {
        let pvar = BoogieExpr::var(format!("v_{}", p.id.0));
        assume_var_and_alloc_constraints(
            ctx,
            uses_heap,
            &pvar,
            &p.ty,
            &ctx.cur_heap,
            &mut pre_cmds,
        );
        if uses_heap && is_twostate {
            if !p.is_new {
                if let Some(ac) = ctx.alloc_constraint(&pvar, &p.ty, &ctx.old_heap) {
                    pre_cmds.push(BoogieCmd::Assume(ac));
                } else if !ctx.is_no_references_ty(&p.ty) {
                    let old_h = ctx.old_heap.clone();
                    let alloc_old =
                        crate::lower::expr::lower_allocated_val(ctx, pvar.clone(), &p.ty, &old_h);
                    pre_cmds.push(BoogieCmd::Assume(alloc_old));
                }
            }
            if !ctx.is_no_references_ty(&p.ty)
                && ctx.alloc_constraint(&pvar, &p.ty, &ctx.cur_heap).is_none()
            {
                let cur_h = ctx.cur_heap.clone();
                let alloc_cur = crate::lower::expr::lower_allocated_val(ctx, pvar, &p.ty, &cur_h);
                pre_cmds.push(BoogieCmd::Assume(alloc_cur));
            }
        }
    }
    for (rname, rty) in &return_vars {
        if (ctx.opts.relax_definite_assignment || ctx.is_auto_init_ty(rty))
            && let Some(tc) = ctx.type_constraint(&BoogieExpr::var(rname), rty)
        {
            pre_cmds.push(BoogieCmd::Assume(tc));
        }
    }
    for cmd in &mut pre_cmds[where_start..] {
        if let BoogieCmd::Assume(expr) = cmd {
            let expr = std::mem::replace(expr, BoogieExpr::BoolLit(true));
            *cmd = BoogieCmd::AssumeWhere(expr);
        }
    }
    declare_implicit_k_locals(ctx, m, &mut locals, &mut local_tys, &mut env, &mut pre_cmds);
    if ctx.auto_reveal_opacity {
        let mut seeds = HashSet::new();
        for (value, _) in default_values(&m.params) {
            collect_direct_fn_callees_expr(value, &mut seeds);
        }
        for r in &m.requires {
            collect_direct_fn_callees_expr(&r.expr, &mut seeds);
        }
        for e in &m.ensures {
            collect_direct_fn_callees_expr(&e.expr, &mut seeds);
        }
        if let Some(b) = &m.body {
            for s in b {
                collect_direct_fn_callees_stmt(s, &mut seeds);
            }
        }
        emit_auto_reveal_assumptions(
            ctx,
            &seeds,
            None,
            m.auto_reveal_depth.unwrap_or(1),
            &mut pre_cmds,
        );
    }
    // As in Dafny, a method with a body has a separate procedure for the checks of its
    // specification. The procedure of the body assumes only the `requires` clauses.
    let mut wf_cmds = (!skip_wf && m.body.is_some()).then(|| pre_cmds.clone());
    let spec_cmds = wf_cmds.as_mut().unwrap_or(&mut pre_cmds);
    check_default_values(
        ctx,
        default_values(&m.params),
        &env,
        fuel.as_ref(),
        spec_cmds,
    );
    let mut override_cmds =
        (!suppressed && find_overridden_trait_method(ctx, m).is_some()).then(|| pre_cmds.clone());
    if let Some(ov) = override_cmds.as_mut() {
        check_trait_override_method_requires(ctx, m, &env, fuel.as_ref(), ov);
    }
    let mut seen_reveal_lbls = HashSet::new();
    let mut reads_checks = Vec::new();
    let mut direct_requires = Vec::new();
    for req in &m.requires {
        let eff_req = if is_least_lemma && let Some((_, _, k_ref)) = &k_param_ref {
            crate::lower::coinduction::rewrite_least_focal(ctx, &req.expr, k_ref)
        } else {
            req.expr.clone()
        };
        let mut req_obs = Vec::new();
        wf_precondition(ctx, &eff_req, &env, fuel.as_ref(), &mut req_obs);
        postpone_reads_checks(&mut req_obs, &mut reads_checks);
        emit_wf_cmds(ctx, req_obs, wf_cmds.as_mut().unwrap_or(&mut pre_cmds));
        let mut req_expr = lower_fact_expr(ctx, &eff_req, &env, fuel.clone());
        // A label hides the clause only from the body.
        let spec_cmds = wf_cmds.as_mut().unwrap_or(&mut pre_cmds);
        spec_cmds.push(BoogieCmd::Assume(req_expr.clone()));
        if let Some(lbl) = &req.label {
            let rev_var = format!("$reveal_lbl_{lbl}");
            if seen_reveal_lbls.insert(lbl.clone()) {
                locals.push((rev_var.clone(), BoogieSort::Bool));
            }
            req_expr = BoogieExpr::implies(BoogieExpr::var(rev_var), req_expr);
        }
        if req.label.is_none() {
            direct_requires.push(pre_cmds.len());
        }
        if wf_cmds.is_some() {
            let req_span = if ctx.track_proof_deps {
                requires_dep_span(&req.expr)
            } else {
                req.expr.span
            };
            pre_cmds.push(ctx.tracked_assume(req_span, ProofDepKind::Requires, req_expr));
        } else {
            pre_cmds.push(BoogieCmd::Assume(req_expr));
        }
    }
    super::sequence_instances::instantiate(&mut pre_cmds, &direct_requires);
    if uses_heap && ctx.opts.reads_clauses_on_methods {
        ctx.cur_reads_star_star = m.reads_star_star;
    }
    let measures = m.decreases.iter().filter_map(|d| match d {
        TypedDecreases::Expr(e) => Some(e),
        TypedDecreases::Star(_) => None,
    });
    let mut spec_obs = reads_checks;
    for frames in [&m.reads, &m.modifies] {
        let mut frame_obs = Vec::new();
        for frame in frames {
            wf_expr(ctx, frame, &env, fuel.as_ref(), &mut frame_obs);
        }
        let mut reads_checks = Vec::new();
        postpone_reads_checks(&mut frame_obs, &mut reads_checks);
        spec_obs.extend(frame_obs);
        spec_obs.extend(reads_checks);
    }
    // Dafny does not check the `reads` clause for the `decreases` and `ensures` clauses.
    let reads_frame = ctx.cur_reads_frames.take();
    for measure in measures {
        wf_expr(ctx, measure, &env, fuel.as_ref(), &mut spec_obs);
    }
    emit_wf_cmds(ctx, spec_obs, wf_cmds.as_mut().unwrap_or(&mut pre_cmds));
    if let Some(ov) = override_cmds.as_mut() {
        check_trait_override_modifies(ctx, m, &env, fuel.as_ref(), ov);
        check_trait_override_method_contracts(ctx, m, &env, fuel.as_ref(), ov);
    }
    if let Some(ov_cmds) = override_cmds
        && ov_cmds.iter().any(cmd_has_assert)
    {
        ctx.push_member_proc(BoogieProc {
            name: format!("OverrideCheck$${}", m.boogie_name),
            verbose_name: format!("{} (override check)", m.full_name),
            member_name: m.full_name.clone(),
            kind: "override check",
            file_id: m.file_id,
            is_included: m.is_included,
            arithmetic_solver: ctx.arithmetic_solver(&m.module_path),
            resource_limit: m.resource_limit,
            isolate_assertions: m.isolate_assertions,
            time_limit: m.time_limit,
            span: m.span,
            params: params.clone(),
            locals: locals.clone(),
            body: ov_cmds,
            has_call: ctx.has_call,
            proof_deps: Vec::new(),
            is_method_or_ctor: false,
            body_start: m.body_start.unwrap_or(m.span),
        });
    }
    check_concurrent_method(ctx, m, &env, fuel.as_ref(), &mut pre_cmds);

    ctx.ctor_type_facts = ctor_type_facts(ctx, m);
    let mut ensures_list = Vec::with_capacity(m.ensures.len());
    if !m.ensures.is_empty() {
        let mut wf_branch = Vec::new();
        if uses_heap {
            havoc_heap_for_ensures(ctx, m, &env, fuel.as_ref(), &mut wf_branch);
        }
        wf_branch.extend(ctx.ctor_type_facts.iter().cloned().map(BoogieCmd::Assume));
        for r in &m.returns {
            assume_var_and_alloc_constraints(
                ctx,
                uses_heap,
                &BoogieExpr::var(format!("v_{}", r.id.0)),
                &r.ty,
                &ctx.cur_heap,
                &mut wf_branch,
            );
        }
        for ens in &m.ensures {
            let eff_ens = if is_greatest_lemma && let Some((_, _, k_ref)) = &k_param_ref {
                crate::lower::coinduction::rewrite_greatest_focal(ctx, &ens.expr, k_ref, true)
            } else {
                ens.expr.clone()
            };
            let mut ens_obs = Vec::new();
            wf_expr(ctx, &eff_ens, &env, fuel.as_ref(), &mut ens_obs);
            emit_wf_cmds(ctx, ens_obs, &mut wf_branch);
            wf_branch.push(BoogieCmd::Assume(lower_expr(
                ctx,
                &eff_ens,
                &env,
                fuel.clone(),
            )));
        }
        if let Some(wf_cmds) = &mut wf_cmds {
            wf_cmds.append(&mut wf_branch);
        } else {
            wf_branch.push(BoogieCmd::Assume(BoogieExpr::BoolLit(false)));
            pre_cmds.push(BoogieCmd::If {
                cond: None,
                then_cmds: wf_branch,
                else_cmds: Vec::new(),
            });
        }
        for ens in &m.ensures {
            let eff_ens = if is_greatest_lemma && let Some((_, _, k_ref)) = &k_param_ref {
                crate::lower::coinduction::rewrite_greatest_focal(ctx, &ens.expr, k_ref, true)
            } else {
                ens.expr.clone()
            };
            let lowered = lower_assert_expr(ctx, &eff_ens, &env, fuel.clone());
            let ind_quant = match &eff_ens.kind {
                bayleaf_resolve::TypedExprKind::Quantifier {
                    kind: bayleaf_syntax::QuantKind::Forall,
                    binders,
                    has_induction,
                    induction_disabled,
                    ..
                } if (*has_induction
                    || (ctx.induction_mode == Some(3) && !*induction_disabled))
                    && binders.iter().any(|b| is_quant_inductive_ty(&b.ty)) =>
                {
                    Some(eff_ens)
                }
                _ => None,
            };
            ensures_list.push((
                split_goal(ctx, &ens.expr, lowered).with_error(ens.error_message.as_deref()),
                ind_quant,
            ));
        }
    }

    ctx.cur_reads_frames = reads_frame;
    let focal_preds = if is_greatest_lemma {
        crate::lower::coinduction::collect_focal_preds(ctx, &m.ensures, true)
    } else if is_least_lemma {
        crate::lower::coinduction::collect_focal_preds(ctx, &m.requires, false)
    } else {
        HashSet::new()
    };
    let ctor_consts = ctor_consts(ctx, m);
    let wf_locals = locals.clone();
    ctx.ctor_defass_fields = init_ctor_defass_fields(ctx, m, &ctor_consts, &mut locals);
    let mut tracked_defass = BTreeMap::new();
    let mut return_trackers = BTreeMap::new();
    if (!ctor_consts.is_empty() || !ctx.ctor_type_facts.is_empty())
        && let Some(this) = ctx.cur_this.clone()
    {
        for prefix in ["Impl", "CheckWellformed"] {
            let proc = format!("{prefix}$${}", m.boogie_name);
            ctx.ctor_this_procs.insert(proc);
        }
        let is_this = BoogieExpr::eq(BoogieExpr::var(crate::lower::CTOR_THIS), this);
        for cmds in [Some(&mut pre_cmds), wf_cmds.as_mut()]
            .into_iter()
            .flatten()
        {
            cmds.insert(0, BoogieCmd::Assume(is_this.clone()));
        }
    }
    if let Some(wf_cmds) = wf_cmds {
        if !suppressed && (ctx.has_call || wf_cmds.iter().any(cmd_has_assert)) {
            let proc = method_wf_proc(m, &params, &wf_locals, wf_cmds, ctx);
            ctx.push_member_proc(proc);
        }
        ctx.has_call = false;
    }
    for cc in &ctor_consts {
        let v = format!("v_{}", cc.local.0);
        let local = BoogieExpr::var(&v);
        locals.push((v, ctx.sort_of_ty(&cc.ty)));
        local_tys.insert(cc.local, cc.ty.clone());
        env.insert(cc.local, local.clone());
        if ctx.is_auto_init_ty(&cc.ty) || matches!(cc.ty, Ty::Array { .. }) {
            assume_var_and_alloc_constraints(
                ctx,
                uses_heap,
                &local,
                &cc.ty,
                &ctx.cur_heap,
                &mut pre_cmds,
            );
        }
        if let Some(c) = ctx.consts_by_id.get(&cc.id)
            && let Some(dvar) = ctx.ctor_defass_fields.get(&c.name)
        {
            let tracker = DefassTracker {
                dvar: dvar.clone(),
                lacks_default: true,
            };
            env.insert(cc.local.tracker(), BoogieExpr::var(dvar));
            tracked_defass.insert(cc.local, tracker);
        }
    }
    for r in &m.returns {
        if !ctx.has_defass_tracker(ctx.is_ghost_var(r), &r.ty) {
            continue;
        }
        let dvar = format!("{TRACKER_PREFIX}ret_{}", r.id.0);
        locals.push((dvar.clone(), BoogieSort::Bool));
        env.insert(r.id.tracker(), BoogieExpr::var(&dvar));
        if let Some(BoogieExpr::Var(rname)) = env.get(&r.id).cloned() {
            if let Some(tc) = ctx.type_constraint(&BoogieExpr::var(&rname), &r.ty) {
                pre_cmds.push(BoogieCmd::Assume(BoogieExpr::implies(
                    BoogieExpr::var(&dvar),
                    tc,
                )));
            }
            return_trackers.insert(rname, (dvar.clone(), r.name.clone()));
        }
        let tracker = DefassTracker {
            dvar,
            lacks_default: ctx.lacks_default(ctx.is_ghost_var(r), &r.ty),
        };
        tracked_defass.insert(r.id, tracker);
    }
    let new_object = (m.this_param.as_ref())
        .filter(|this| {
            uses_heap
                && matches!(m.kind, bayleaf_syntax::MethodKind::Constructor)
                && ctx.is_ref_ty(&this.ty)
        })
        .map(|this| BoogieExpr::var(format!("v_{}", this.id.0)));
    let mut pb = ProcBuilder {
        ctx,
        locals,
        local_tys,
        env,
        method: m,
        ensures_list,
        return_vars,
        tracked_defass,
        return_trackers,
        ctor_consts,
        new_object,
        k_param_ref,
        loop_labels: Vec::new(),
        reveal_scopes: 0,
        label_scopes: HashMap::new(),
        loop_modifies: None,
        next_proof: None,
        iterator: None,
    };

    pb.ctx.in_ghost_wf = m.is_ghost
        || matches!(
            m.kind,
            bayleaf_syntax::MethodKind::Lemma
                | bayleaf_syntax::MethodKind::TwostateLemma
                | bayleaf_syntax::MethodKind::LeastLemma
                | bayleaf_syntax::MethodKind::GreatestLemma
        );
    if let Some(stmts) = &m.body {
        if is_prefix_lemma && let Some((_, kv, k_ref)) = pb.k_param_ref.clone() {
            let mut step_cmds = Vec::new();
            crate::lower::coinduction::emit_coinduction_ih(
                pb.ctx,
                m,
                &k_ref,
                uses_heap,
                &pb.env,
                &mut step_cmds,
            );
            let prev_focal = if focal_preds.is_empty() {
                None
            } else {
                let km1 = BoogieExpr::bin(BBinOp::Sub, BoogieExpr::var(&kv), BoogieExpr::int(1));
                pb.ctx.focal_body_preds.replace((focal_preds, km1))
            };
            for s in stmts {
                lower_stmt(&mut pb, s, &mut step_cmds);
            }
            pb.ctx.focal_body_preds = prev_focal;
            let pos_k = BoogieExpr::bin(BBinOp::Lt, BoogieExpr::int(0), BoogieExpr::var(&kv));
            let (cond, else_cmds) = if is_greatest_lemma && !m.k_is_nat {
                // Non-`[nat]` greatest lemmas also range over limit ordinals, where
                // `0 < ORD#Offset(_k)` is false so the step body does not execute,
                // while the IH holds for all `0 <= $coind_k < _k`.
                let mut limit_branch = Vec::new();
                crate::lower::coinduction::emit_coinduction_limit_ih(
                    pb.ctx,
                    m,
                    &k_ref,
                    uses_heap,
                    &pb.env,
                    &mut limit_branch,
                );
                let is_limit = BoogieExpr::app("ORD#IsLimit", vec![BoogieExpr::var(&kv)]);
                (
                    BoogieExpr::bin(
                        BBinOp::And,
                        pos_k.clone(),
                        BoogieExpr::not(is_limit.clone()),
                    ),
                    vec![BoogieCmd::If {
                        cond: Some(BoogieExpr::bin(BBinOp::And, is_limit, pos_k)),
                        then_cmds: limit_branch,
                        else_cmds: Vec::new(),
                    }],
                )
            } else {
                (pos_k, Vec::new())
            };
            pre_cmds.push(BoogieCmd::If {
                cond: Some(cond),
                then_cmds: step_cmds,
                else_cmds,
            });
        } else {
            let mut bound = Vec::new();
            let stmts = if pb.ctor_consts.is_empty() {
                stmts
            } else {
                bound.clone_from(stmts);
                bind_ctor_consts(&mut bound);
                &bound
            };
            for s in stmts {
                lower_stmt(&mut pb, s, &mut pre_cmds);
            }
        }
        if !m.ensures.is_empty()
            || !m.returns.is_empty()
            || !pb.ctx.ctor_defass_fields.is_empty()
            || pb.new_object.is_some()
        {
            // Isolation counts the shared exit once. Keep its single check in
            // that mode and when the caller asks for proof dependencies.
            let at = m.body_start.unwrap_or(m.span);
            // Definite-assignment checks on out parameters run at the
            // shared exit before ensures. The last branch is then not
            // the return point. Explicit returns have their own checks.
            if !m.ensures.is_empty()
                && pb.return_trackers.is_empty()
                && !is_prefix_lemma
                && !m.isolate_assertions
                && !pb.ctx.opts.isolate_assertions
                && !pb.ctx.track_proof_deps
                && pb.ctx.reachability.is_none()
                && stmts.last().is_some_and(|s| {
                    matches!(
                        s.kind,
                        TypedStmtKind::If { .. } | TypedStmtKind::While { .. }
                    )
                })
            {
                pb.emit_fallthrough(stmts.last(), at, &mut pre_cmds);
            } else {
                pb.emit_postconditions(at, true, &mut pre_cmds);
            }
        }
        if suppressed {
            if method_body_has_call(m) {
                neutralize_asserts(&mut pre_cmds);
                pb.ctx.push_member_proc(BoogieProc {
                    name: format!("Impl$${}", m.boogie_name),
                    verbose_name: format!("{} (correctness)", m.full_name),
                    member_name: m.full_name.clone(),
                    kind: "correctness",
                    file_id: m.file_id,
                    is_included: m.is_included,
                    arithmetic_solver: pb.ctx.arithmetic_solver(&m.module_path),
                    resource_limit: m.resource_limit,
                    isolate_assertions: m.isolate_assertions,
                    time_limit: m.time_limit,
                    span: m.span,
                    params,
                    locals: pb.locals,
                    body: pre_cmds,
                    has_call: true,
                    proof_deps: Vec::new(),
                    is_method_or_ctor: true,
                    body_start: m.body_start.unwrap_or(m.span),
                });
            }
        } else {
            pb.ctx.push_member_proc(BoogieProc {
                name: format!("Impl$${}", m.boogie_name),
                verbose_name: format!("{} (correctness)", m.full_name),
                member_name: m.full_name.clone(),
                kind: "correctness",
                file_id: m.file_id,
                is_included: m.is_included,
                arithmetic_solver: pb.ctx.arithmetic_solver(&m.module_path),
                resource_limit: m.resource_limit,
                isolate_assertions: m.isolate_assertions,
                time_limit: m.time_limit,
                span: m.span,
                params,
                locals: pb.locals,
                body: pre_cmds,
                has_call: pb.ctx.has_call,
                proof_deps: Vec::new(),
                is_method_or_ctor: true,
                body_start: m.body_start.unwrap_or(m.span),
            });
        }
    } else if !suppressed && pre_cmds.iter().any(cmd_has_assert) {
        let proc = method_wf_proc(m, &params, &pb.locals, pre_cmds, pb.ctx);
        pb.ctx.push_member_proc(proc);
    }
    ctx.cur_this = None;
    ctx.cur_this_sort = None;
    ctx.cur_reads_frames = None;
    ctx.cur_reads_star_star = false;
    ctx.heap_in_scope = prev_heap_in_scope;
    ctx.in_ghost_wf = prev_in_ghost_wf;
}

/// The procedure that checks that the specification of `m` is well-formed.
fn method_wf_proc(
    m: &MethodHir,
    params: &[(String, BoogieSort)],
    locals: &[(String, BoogieSort)],
    body: Vec<BoogieCmd>,
    ctx: &LowerCtx<'_>,
) -> BoogieProc {
    BoogieProc {
        name: format!("CheckWellformed$${}", m.boogie_name),
        verbose_name: format!("{} (well-formedness)", m.full_name),
        member_name: m.full_name.clone(),
        kind: "well-formedness",
        file_id: m.file_id,
        is_included: m.is_included,
        arithmetic_solver: ctx.arithmetic_solver(&m.module_path),
        resource_limit: m.resource_limit,
        isolate_assertions: m.isolate_assertions,
        time_limit: m.time_limit,
        span: m.span,
        params: params.to_vec(),
        locals: locals.to_vec(),
        body,
        has_call: ctx.has_call,
        proof_deps: Vec::new(),
        is_method_or_ctor: false,
        body_start: m.body_start.unwrap_or(m.span),
    }
}

/// The fact of an item that another procedure checks.
fn assume_wf_item(item: &WfItem) -> Option<BoogieCmd> {
    match item {
        WfItem::Assert(_, _, fact)
        | WfItem::Assigned(_, _, fact)
        | WfItem::LambdaType(_, _, fact)
        | WfItem::AssertType(_, _, fact)
        | WfItem::Termination(_, fact)
        | WfItem::Forced(_, _, fact)
        | WfItem::Goal(Goal { whole: fact, .. }, ..)
        | WfItem::Assume(fact)
        | WfItem::TypeFact(fact) => Some(BoogieCmd::Assume(fact.clone())),
        WfItem::Reveal(cmd) => Some(BoogieCmd::Reveal(cmd.clone())),
        WfItem::AssertOnly(..)
        | WfItem::Reads(..)
        | WfItem::ReadsOnly(..)
        | WfItem::Isolated(_) => None,
        WfItem::Guarded(cond, inner) => {
            let then_cmds: Vec<_> = inner.iter().filter_map(assume_wf_item).collect();
            (!then_cmds.is_empty()).then(|| BoogieCmd::If {
                cond: Some(cond.clone()),
                then_cmds,
                else_cmds: Vec::new(),
            })
        }
    }
}

pub(crate) fn cmd_has_assert(cmd: &BoogieCmd) -> bool {
    match cmd {
        BoogieCmd::Assert(..) | BoogieCmd::Goal { .. } | BoogieCmd::Capture(_) => true,
        BoogieCmd::Block(cs) => cs.iter().any(cmd_has_assert),
        BoogieCmd::If {
            then_cmds,
            else_cmds,
            ..
        } => then_cmds.iter().any(cmd_has_assert) || else_cmds.iter().any(cmd_has_assert),
        BoogieCmd::LoopScope { body, .. } => body.iter().any(cmd_has_assert),
        BoogieCmd::Label(_, inner) => cmd_has_assert(inner),
        _ => false,
    }
}

pub(crate) fn obj_in_frame_expr<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    obj: &BoogieExpr,
    frame_exprs: &[TypedExpr],
    frame_env: &HashMap<LocalId, BoogieExpr, S>,
    frame_heap: BoogieExpr,
    fuel: Option<&BoogieExpr>,
) -> BoogieExpr {
    let prev_heap = std::mem::replace(&mut ctx.cur_heap, frame_heap);
    let lowered: Vec<(BoogieExpr, Ty)> = frame_exprs
        .iter()
        .map(|me| lower_frame_expr(ctx, me, frame_env, fuel.cloned()))
        .collect();
    ctx.cur_heap = prev_heap;
    crate::lower::expr::obj_in_lowered_frames(ctx, obj, &lowered)
}

/// The `modifies` clause of a loop, or the frame of a `modify` statement with a block, with its
/// values at the entry.
struct LoopModifies {
    entry_heap: BoogieExpr,
    objects: Vec<FrameItem>,
}

/// An expression of a frame: an object or a collection of objects, or only one field of them.
pub(super) struct FrameItem {
    pub(super) value: BoogieExpr,
    pub(super) ty: Ty,
    pub(super) field: Option<String>,
}

/// The part of an object that a question about a frame is about.
#[derive(Clone, Copy)]
pub(super) enum FrameTarget<'a> {
    SomeField,
    WholeObject,
    Field(&'a str),
}

impl FrameTarget<'_> {
    /// An item of a frame for `field`, or for the whole object without it, includes the target.
    fn is_in(self, field: Option<&str>) -> bool {
        match self {
            Self::SomeField => true,
            Self::WholeObject => field.is_none(),
            Self::Field(f) => field.is_none_or(|g| f == g),
        }
    }
}

/// The Boogie name of the field in the frame expression ``x`f``. `owner` is the type of `this`.
pub(super) fn frame_field(
    ctx: &LowerCtx<'_>,
    owner: Option<DefId>,
    frame: &TypedExpr,
) -> Option<String> {
    let TypedExprKind::MemLoc {
        receiver,
        field: Some(field),
        ..
    } = &frame.kind
    else {
        return None;
    };
    let Some(receiver) = receiver else {
        return Some(ctx.resolve_field_boogie_name(owner, &Ty::Int, field));
    };
    let ty = match receiver.ty.unwrap_subset_base() {
        Ty::Set(e) | Ty::ISet(e) | Ty::Seq(e) | Ty::MultiSet(e) => e,
        ty => ty,
    };
    Some(ctx.resolve_field_boogie_name(None, ty, field))
}

/// The frame expressions of `m` that include `target`.
fn frames_with<'a>(
    ctx: &LowerCtx<'_>,
    m: &'a MethodHir,
    target: FrameTarget<'_>,
) -> Cow<'a, [TypedExpr]> {
    let includes =
        |e: &TypedExpr| target.is_in(frame_field(ctx, m.enclosing_datatype, e).as_deref());
    if m.modifies.iter().all(includes) {
        return Cow::Borrowed(&m.modifies);
    }
    Cow::Owned(m.modifies.iter().filter(|e| includes(e)).cloned().collect())
}

pub(super) fn obj_in_items(
    ctx: &LowerCtx<'_>,
    obj: &BoogieExpr,
    items: &[FrameItem],
    target: FrameTarget<'_>,
) -> BoogieExpr {
    let items: Vec<(BoogieExpr, Ty)> = items
        .iter()
        .filter(|i| target.is_in(i.field.as_deref()))
        .map(|i| (i.value.clone(), i.ty.clone()))
        .collect();
    crate::lower::expr::obj_in_lowered_frames(ctx, obj, &items)
}

/// The current frame permits a change of `obj`. The frame is the `modifies` clause of the
/// innermost loop that has one, and otherwise that of the method. Objects that are newer than the
/// frame are always in it.
fn obj_modifiable(
    pb: &mut ProcBuilder<'_, '_>,
    obj: &BoogieExpr,
    target: FrameTarget<'_>,
    fuel: Option<&BoogieExpr>,
) -> BoogieExpr {
    if let Some(frame) = &pb.loop_modifies {
        return BoogieExpr::or(
            BoogieExpr::not(is_allocated(&frame.entry_heap, obj)),
            obj_in_items(pb.ctx, obj, &frame.objects, target),
        );
    }
    let mut cond = BoogieExpr::not(is_allocated(&pb.ctx.old_heap, obj));
    if matches!(pb.method.kind, bayleaf_syntax::MethodKind::Constructor)
        && let Some(this_e) = pb.ctx.cur_this.clone()
    {
        cond = BoogieExpr::or(cond, BoogieExpr::eq(obj.clone(), this_e));
    }
    if !pb.method.modifies.is_empty() {
        let frames = frames_with(pb.ctx, pb.method, target);
        let in_mod =
            obj_in_frame_expr(pb.ctx, obj, &frames, &pb.env, pb.ctx.old_heap.clone(), fuel);
        cond = BoogieExpr::or(cond, in_mod);
    }
    cond
}

/// Makes the final heap of `m`, in which its `ensures` clauses must be well-formed: the body can
/// change only the `modifies` clause. A lemma does not change the heap.
fn havoc_heap_for_ensures(
    ctx: &mut LowerCtx<'_>,
    m: &MethodHir,
    env: &HashMap<LocalId, BoogieExpr>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) {
    let is_ctor = matches!(m.kind, bayleaf_syntax::MethodKind::Constructor);
    if !is_ctor && !matches!(m.kind, bayleaf_syntax::MethodKind::Method) {
        return;
    }
    let pre_heap = ctx.old_heap.clone();
    havoc_heap(ctx, &pre_heap, out);
    if is_ctor && let Some(this) = &m.this_param {
        let this = BoogieExpr::var(format!("v_{}", this.id.0));
        out.push(BoogieCmd::Assume(is_allocated(&ctx.cur_heap, &this)));
    }
    let cur_heap = ctx.cur_heap.clone();
    let fields = fields_in_modifies(ctx, m);
    let o = BoogieExpr::var("$o");
    let is_in_frame = |target: FrameTarget<'_>| {
        let frames = frames_with(ctx, m, target);
        obj_in_frame_expr(ctx, &o, &frames, env, pre_heap.clone(), fuel)
    };
    assume_frame_preservation(&pre_heap, &cur_heap, &fields, is_in_frame, out);
    if m.is_ghost && !m.modifies.is_empty() {
        assume_only_ghost_fields_change(&pre_heap, &cur_heap, out);
    }
}

/// Gives the heap a new value that can follow `pre_heap`.
fn havoc_heap(ctx: &LowerCtx<'_>, pre_heap: &BoogieExpr, out: &mut Vec<BoogieCmd>) {
    let cur_heap = ctx.cur_heap.clone();
    out.push(BoogieCmd::Havoc(vec!["$Heap".to_owned()]));
    out.push(BoogieCmd::Assume(BoogieExpr::and(
        BoogieExpr::app("$IsGoodHeap", vec![cur_heap.clone()]),
        BoogieExpr::app("$HeapSucc", vec![pre_heap.clone(), cur_heap.clone()]),
    )));
    out.push(assume_heap_pred("$IsHeapAnchor", &cur_heap));
}

/// Ghost code changed the heap: the compiled fields have their old values. As in Dafny, this fact is
/// not there for the elements of arrays.
fn assume_only_ghost_fields_change(
    pre_heap: &BoogieExpr,
    cur_heap: &BoogieExpr,
    out: &mut Vec<BoogieCmd>,
) {
    let o = BoogieExpr::var("$o");
    let f = BoogieExpr::var("$f");
    let read = |h: &BoogieExpr| BoogieExpr::app("read", vec![h.clone(), o.clone(), f.clone()]);
    out.push(BoogieCmd::Assume(BoogieExpr::forall(
        vec![
            ("$o".to_owned(), BoogieSort::Ref),
            ("$f".to_owned(), BoogieSort::Field),
        ],
        vec![vec![read(cur_heap)]],
        None,
        BoogieExpr::implies(
            BoogieExpr::not(BoogieExpr::app("$IsGhostField", vec![f.clone()])),
            BoogieExpr::eq(read(cur_heap), read(pre_heap)),
        ),
    )));
}

fn is_ghost_frame(pb: &ProcBuilder<'_, '_>, span: Span) -> bool {
    pb.method.is_ghost || pb.ctx.prog.program.ghost_frames.contains(&span)
}

fn emit_heap_frame_preservation(
    pre_heap: &BoogieExpr,
    cur_heap: &BoogieExpr,
    skip_cond: BoogieExpr,
    out: &mut Vec<BoogieCmd>,
) {
    let o = BoogieExpr::var("$o");
    let cur_sel = BoogieExpr::Select(Box::new(cur_heap.clone()), Box::new(o.clone()));
    let pre_sel = BoogieExpr::Select(Box::new(pre_heap.clone()), Box::new(o.clone()));
    let was_alloc = BoogieExpr::app(
        "Unbox_Bool",
        vec![BoogieExpr::Select(
            Box::new(pre_sel.clone()),
            Box::new(BoogieExpr::var("alloc")),
        )],
    );
    let allocated = BoogieExpr::and(BoogieExpr::neq(o, BoogieExpr::var("null")), was_alloc);
    let guard = if matches!(skip_cond, BoogieExpr::BoolLit(false)) {
        // An empty modifies clause preserves every previously allocated object.
        allocated
    } else {
        BoogieExpr::and(allocated, BoogieExpr::not(skip_cond))
    };
    out.push(BoogieCmd::Assume(BoogieExpr::forall(
        vec![("$o".to_owned(), BoogieSort::Ref)],
        vec![vec![cur_sel.clone()]],
        None,
        BoogieExpr::implies(guard, BoogieExpr::eq(cur_sel, pre_sel)),
    )));
}

/// The fields in the current frame that are there without the rest of their object.
fn fields_in_frame(pb: &ProcBuilder<'_, '_>) -> BTreeSet<String> {
    if let Some(frame) = &pb.loop_modifies {
        return frame
            .objects
            .iter()
            .filter_map(|i| i.field.clone())
            .collect();
    }
    fields_in_modifies(pb.ctx, pb.method)
}

fn fields_in_modifies(ctx: &LowerCtx<'_>, m: &MethodHir) -> BTreeSet<String> {
    let owner = m.enclosing_datatype;
    m.modifies
        .iter()
        .filter_map(|e| frame_field(ctx, owner, e))
        .collect()
}

/// The heap can change only in a frame. `is_in_frame` says if the frame includes a target in `$o`;
/// `fields` has the fields that are in the frame without the rest of their object.
fn assume_frame_preservation(
    pre_heap: &BoogieExpr,
    cur_heap: &BoogieExpr,
    fields: &BTreeSet<String>,
    mut is_in_frame: impl FnMut(FrameTarget<'_>) -> BoogieExpr,
    out: &mut Vec<BoogieCmd>,
) {
    let some_field = is_in_frame(FrameTarget::SomeField);
    emit_heap_frame_preservation(pre_heap, cur_heap, some_field, out);
    if fields.is_empty() {
        return;
    }
    let o = BoogieExpr::var("$o");
    let f = BoogieExpr::var("$f");
    let read = |h: &BoogieExpr| BoogieExpr::app("read", vec![h.clone(), o.clone(), f.clone()]);
    let mut can_change = is_in_frame(FrameTarget::WholeObject);
    for field in fields {
        let is_field = BoogieExpr::eq(f.clone(), BoogieExpr::var(field));
        let in_frame = is_in_frame(FrameTarget::Field(field));
        can_change = BoogieExpr::or(can_change, BoogieExpr::and(is_field, in_frame));
    }
    let guards = [
        BoogieExpr::neq(o.clone(), BoogieExpr::var("null")),
        is_allocated(pre_heap, &o),
        BoogieExpr::not(can_change),
    ];
    let is_same = BoogieExpr::eq(read(cur_heap), read(pre_heap));
    out.push(BoogieCmd::Assume(BoogieExpr::forall(
        vec![
            ("$o".to_owned(), BoogieSort::Ref),
            ("$f".to_owned(), BoogieSort::Field),
        ],
        vec![vec![read(cur_heap)]],
        None,
        BoogieExpr::implies(crate::lower::conjunction(guards), is_same),
    )));
}

/// A call can change the public heap. Before the constructor's `new;`, the
/// receiver's unallocated row is private storage for its initial field values.
/// Carry it through the call just as Dafny carries its surrogate field locals.
/// Once the receiver is published, the normal modifies frame applies instead.
fn havoc_call_heap(pb: &ProcBuilder<'_, '_>, before: &BoogieExpr, out: &mut Vec<BoogieCmd>) {
    out.push(BoogieCmd::Havoc(vec!["$Heap".to_owned()]));
    if let Some(this) = &pb.new_object {
        let fields = BoogieExpr::Select(Box::new(before.clone()), Box::new(this.clone()));
        let heap = BoogieExpr::Store(
            Box::new(pb.ctx.cur_heap.clone()),
            Box::new(this.clone()),
            Box::new(fields),
        );
        out.push(BoogieCmd::Assign(vec![("$Heap".to_owned(), heap)]));
    }
}

fn fresh_unallocated_ref(
    pb: &mut ProcBuilder<'_, '_>,
    prefix: &str,
    out: &mut Vec<BoogieCmd>,
) -> BoogieExpr {
    let nw = pb.ctx.fresh_var(prefix);
    pb.locals.push((nw.clone(), BoogieSort::Ref));
    let nw_e = BoogieExpr::var(&nw);
    out.push(BoogieCmd::Havoc(vec![nw]));
    out.push(BoogieCmd::Assume(BoogieExpr::and(
        BoogieExpr::neq(nw_e.clone(), BoogieExpr::var("null")),
        BoogieExpr::not(is_allocated(&pb.ctx.cur_heap, &nw_e)),
    )));
    if let Some(this) = &pb.new_object {
        // The receiver must still be available for allocation at `new;`.
        out.push(BoogieCmd::Assume(BoogieExpr::neq(
            nw_e.clone(),
            this.clone(),
        )));
    }
    nw_e
}

fn assume_dynamic_type(
    ctx: &LowerCtx<'_>,
    obj: &BoogieExpr,
    dtype: i64,
    ty: &Ty,
    out: &mut Vec<BoogieCmd>,
) {
    let fact = ctx.type_constraint(obj, ty).unwrap_or_else(|| {
        BoogieExpr::eq(
            BoogieExpr::app("dtype", vec![obj.clone()]),
            BoogieExpr::int(dtype),
        )
    });
    out.push(BoogieCmd::Assume(fact));
}

fn assign_heap(
    heap: &BoogieExpr,
    obj: BoogieExpr,
    field: BoogieExpr,
    value: BoogieExpr,
) -> BoogieCmd {
    BoogieCmd::Assign(vec![(
        "$Heap".to_owned(),
        BoogieExpr::app("update", vec![heap.clone(), obj, field, value]),
    )])
}

fn mark_allocated(ctx: &LowerCtx<'_>, obj: &BoogieExpr, out: &mut Vec<BoogieCmd>) {
    let allocated = BoogieExpr::app("Box_Bool", vec![BoogieExpr::BoolLit(true)]);
    out.push(assign_heap(
        &ctx.cur_heap,
        obj.clone(),
        BoogieExpr::var("alloc"),
        allocated,
    ));
    out.push(assume_heap_pred("$IsGoodHeap", &ctx.cur_heap));
    // The frame axioms of functions apply only from such a heap to a later one.
    out.push(assume_heap_pred("$IsHeapAnchor", &ctx.cur_heap));
}

#[allow(clippy::too_many_lines)]
fn lower_rhs_with_alloc(
    pb: &mut ProcBuilder<'_, '_>,
    rhs_expr: &TypedExpr,
    fuel: Option<BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) -> BoogieExpr {
    match &rhs_expr.kind {
        TypedExprKind::NewObject {
            class_id,
            ctor_id,
            type_args,
            args,
        } => {
            let nw_e = fresh_unallocated_ref(pb, "nw", out);
            if let Some(cid) = class_id {
                assume_dynamic_type(pb.ctx, &nw_e, i64::from(cid.0), &rhs_expr.ty, out);
            }

            if let Some(cid) = ctor_id
                && let Some(callee) = pb.ctx.methods_by_id.get(cid).copied()
            {
                pb.ctx.has_call = true;
                let heap = pb.ctx.cur_heap.clone();
                let pre_h_e = BoogieExpr::var(pb.bind_local("ctor_h", BoogieSort::Heap, heap, out));
                for (i, a) in args.iter().enumerate() {
                    if !(callee.params.get(i)).is_some_and(|p| p.is_default_argument(a)) {
                        pb.emit_wf(a, out);
                    }
                }
                let mut c_env = HashMap::new();
                let mut arg_binds = Vec::new();
                if let Some(tp) = &callee.this_param {
                    c_env.insert(tp.id, nw_e.clone());
                }
                let own = type_args.len().saturating_sub(callee.type_params.len());
                let (owner_args, own_args) = type_args.split_at(own);
                let mapping = pb.ctx.call_type_args(
                    callee.enclosing_datatype,
                    owner_args,
                    &callee.type_params,
                    own_args,
                );
                for (p, a) in callee.params.iter().zip(args.iter()) {
                    let la = lower_expr(pb.ctx, a, &pb.env, fuel.clone());
                    pb.check_argument_type(&la, a, p, &mapping, out);
                    let coerced = pb.ctx.coerce_to_expected_sort(la, &a.ty, &p.ty);
                    let in_tmp = pb.ctx.fresh_var("ctor_arg");
                    pb.locals.push((in_tmp.clone(), pb.ctx.sort_of_ty(&p.ty)));
                    arg_binds.push((in_tmp.clone(), coerced));
                    c_env.insert(p.id, BoogieExpr::var(in_tmp));
                }
                if !arg_binds.is_empty() {
                    out.push(BoogieCmd::Assign(arg_binds));
                }
                let owner_tags = (pb.ctx).callee_owner_tags(callee.enclosing_datatype, type_args);
                let prev_tags = pb.ctx.active_type_param_tags.clone();
                pb.ctx
                    .bind_owner_tags(callee.enclosing_datatype, owner_tags);
                let prev_this = pb.ctx.cur_this.replace(nw_e.clone());
                let prev_this_sort = pb.ctx.cur_this_sort.replace(BoogieSort::Ref);
                let prev_focal_preds = pb.ctx.focal_body_preds.take();
                let prev_tp_tys = pb.ctx.active_type_param_tys.clone();
                let class_tags = (pb.ctx).class_tag_args(callee.enclosing_datatype, owner_args);
                let own_tags: Vec<BoogieExpr> = own_args
                    .iter()
                    .map(|arg| pb.ctx.type_tag_expr(arg))
                    .collect();
                pb.ctx.bind_class_tags(class_tags);
                for ((tp, arg), tag) in callee.type_params.iter().zip(own_args).zip(own_tags) {
                    pb.ctx.active_type_param_tags.insert(tp.id, tag);
                    pb.ctx.active_type_param_tys.insert(tp.id, arg.clone());
                }
                let call_span = pb.ctx.call_token(rhs_expr.span);
                assert_call_requires(pb.ctx, callee, &c_env, None, call_span, false, out);
                check_callee_reads(pb, callee, &c_env, rhs_expr.span, out);
                check_recursive_call_decreases(pb.ctx, callee, &c_env, None, rhs_expr.span, out);
                havoc_call_heap(pb, &pre_h_e, out);
                out.push(BoogieCmd::Assume(BoogieExpr::and(
                    BoogieExpr::app("$IsGoodHeap", vec![pb.ctx.cur_heap.clone()]),
                    BoogieExpr::app("$HeapSucc", vec![pre_h_e.clone(), pb.ctx.cur_heap.clone()]),
                )));
                out.push(assume_heap_pred("$IsHeapAnchor", &pb.ctx.cur_heap));
                out.push(BoogieCmd::Assume(is_allocated(&pb.ctx.cur_heap, &nw_e)));
                let o = BoogieExpr::var("$o");
                let mut skip = BoogieExpr::eq(o.clone(), nw_e.clone());
                if !callee.modifies.is_empty() {
                    let in_callee_mod = obj_in_frame_expr(
                        pb.ctx,
                        &o,
                        &callee.modifies,
                        &c_env,
                        pre_h_e.clone(),
                        fuel.as_ref(),
                    );
                    skip = BoogieExpr::or(skip, in_callee_mod);
                }
                let cur_heap = pb.ctx.cur_heap.clone();
                emit_heap_frame_preservation(&pre_h_e, &cur_heap, skip, out);
                let prev_old = std::mem::replace(&mut pb.ctx.old_heap, pre_h_e.clone());
                for ens in &callee.ensures {
                    let le = lower_expr(pb.ctx, &ens.expr, &c_env, fuel.clone());
                    out.push(BoogieCmd::Assume(le));
                }
                pb.ctx.old_heap = prev_old;
                pb.ctx.cur_this = prev_this;
                pb.ctx.cur_this_sort = prev_this_sort;
                pb.ctx.active_type_param_tags = prev_tags;
                pb.ctx.active_type_param_tys = prev_tp_tys;
                pb.ctx.focal_body_preds = prev_focal_preds;
                iterator::record_new_objects(pb, &pre_h_e, out);
            } else {
                mark_allocated(pb.ctx, &nw_e, out);
                iterator::record_new_object(pb, &nw_e, out);
            }
            nw_e
        }
        TypedExprKind::NewArray {
            elem_ty,
            dims,
            init,
        } => {
            // For new T[] [a, b], Dafny supplies a literal dimension of 2.
            // Run it through the same checks as an explicit dimension.
            let inferred = if dims.is_empty()
                && let Some(display) = init
                && let TypedExprKind::SeqDisplay(values) = &display.kind
            {
                Some(TypedExpr {
                    kind: TypedExprKind::IntLit(values.len().to_string()),
                    ty: Ty::Int,
                    span: display.span,
                })
            } else {
                None
            };
            let dims = inferred
                .as_ref()
                .map_or(dims.as_slice(), std::slice::from_ref);
            let mut dim_exprs = Vec::with_capacity(dims.len());
            for d in dims {
                pb.emit_wf(d, out);
                let ld = lower_expr(pb.ctx, d, &pb.env, fuel.clone());
                let meta = pb.ctx.alloc_assert(
                    d.span,
                    None,
                    "array size could not be proved to be non-negative",
                    "well-formedness",
                );
                out.push(BoogieCmd::Assert(
                    meta,
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), ld.clone()),
                ));
                dim_exprs.push(ld);
            }
            if let ([dim], [size], Some(display)) = (dims, dim_exprs.as_slice(), init)
                && let TypedExprKind::SeqDisplay(values) = &display.kind
            {
                let count = values.len();
                let meta = pb.ctx.alloc_assert(
                    dim.span,
                    None,
                    format!("given array size must agree with the number of expressions in the initializing display ({count})"),
                    "well-formedness",
                );
                out.push(BoogieCmd::Assert(
                    meta,
                    BoogieExpr::eq(size.clone(), BoogieExpr::IntLit(count.to_string())),
                ));
                for elem in values {
                    pb.emit_wf(elem, out);
                }
            }
            if init.is_none()
                && (pb.ctx.opts.enforce_determinism || !pb.ctx.is_auto_init_ty(elem_ty))
                && !dim_exprs.is_empty()
                && !pb.ctx.in_ghost_wf
            {
                let mut empty_cond = BoogieExpr::eq(dim_exprs[0].clone(), BoogieExpr::int(0));
                for ld in &dim_exprs[1..] {
                    empty_cond =
                        BoogieExpr::or(empty_cond, BoogieExpr::eq(ld.clone(), BoogieExpr::int(0)));
                }
                let meta = pb.ctx.alloc_assert(
                    rhs_expr.span,
                    None,
                    format!(
                        "unless an initializer is provided for the array elements, a new array of '{elem_ty}' must have empty size"
                    ),
                    "well-formedness",
                );
                out.push(BoogieCmd::Assert(meta, empty_cond));
            }
            let nw_e = fresh_unallocated_ref(pb, "nw_arr", out);
            let dtype = super::instance::array_dtype(dim_exprs.len());
            assume_dynamic_type(pb.ctx, &nw_e, dtype, &rhs_expr.ty, out);
            if dim_exprs.len() == 1 {
                out.push(BoogieCmd::Assume(BoogieExpr::eq(
                    BoogieExpr::app("_System.array.Length", vec![nw_e.clone()]),
                    dim_exprs[0].clone(),
                )));
            } else {
                let n = dim_exprs.len();
                for (k, ld) in dim_exprs.iter().enumerate() {
                    out.push(BoogieCmd::Assume(BoogieExpr::eq(
                        BoogieExpr::app(format!("_System.array{n}.Length{k}"), vec![nw_e.clone()]),
                        ld.clone(),
                    )));
                }
            }
            if let Some(init_e) = init {
                if dim_exprs.len() == 1
                    && let TypedExprKind::SeqDisplay(es) = &init_e.kind
                {
                    for (k, el) in es.iter().enumerate() {
                        let le = lower_expr(pb.ctx, el, &pb.env, fuel.clone());
                        assert_value_type(pb, el, &le, elem_ty, out);
                        out.push(BoogieCmd::Assume(BoogieExpr::eq(
                            BoogieExpr::app(
                                "read",
                                vec![
                                    pb.ctx.cur_heap.clone(),
                                    nw_e.clone(),
                                    BoogieExpr::app(
                                        "IndexField",
                                        vec![BoogieExpr::int(i64::try_from(k).unwrap_or(i64::MAX))],
                                    ),
                                ],
                            ),
                            pb.ctx.box_expr(le, elem_ty),
                        )));
                    }
                } else {
                    pb.emit_wf(init_e, out);
                    let handle = lower_expr(pb.ctx, init_e, &pb.env, fuel);
                    let mut checks = Vec::new();
                    super::expr::wf_element_init(
                        pb.ctx,
                        rhs_expr,
                        &dim_exprs,
                        init_e,
                        handle,
                        Some(&nw_e),
                        &mut checks,
                    );
                    emit_wf_cmds(pb.ctx, checks, out);
                }
            }
            mark_allocated(pb.ctx, &nw_e, out);
            iterator::record_new_object(pb, &nw_e, out);
            nw_e
        }
        _ => {
            pb.emit_wf(rhs_expr, out);
            lower_expr(pb.ctx, rhs_expr, &pb.env, fuel)
        }
    }
}

/// The frames of the loops without a body, by the position of the loop.
type LoopFrames = HashMap<Span, bayleaf_resolve::LoopFrame>;

fn stmts_mutate_heap(loops: &LoopFrames, stmts: &[TypedStmt]) -> bool {
    stmts.iter().any(|s| stmt_mutates_heap(loops, s))
}

fn expr_allocates_heap(expr: &TypedExpr) -> bool {
    matches!(
        expr.kind,
        TypedExprKind::NewObject { .. } | TypedExprKind::NewArray { .. }
    )
}

fn stmt_mutates_heap(loops: &LoopFrames, stmt: &TypedStmt) -> bool {
    match &stmt.kind {
        TypedStmtKind::Block(xs) | TypedStmtKind::Opaque { body: xs, .. } => {
            stmts_mutate_heap(loops, xs)
        }
        TypedStmtKind::Label { stmt: inner, .. } => stmt_mutates_heap(loops, inner),
        TypedStmtKind::VarDecl { init, .. } => {
            matches!(
                init,
                Some(TypedVarInit::Assign(rhs))
                    if rhs.iter().any(|r| matches!(r, TypedAssignRhs::Expr(e) if expr_allocates_heap(e)))
            )
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            lhs.iter().any(|l| {
                matches!(
                    l,
                    TypedAssignLhs::Field { .. } | TypedAssignLhs::Index { .. }
                )
            }) || rhs
                .iter()
                .any(|r| matches!(r, TypedAssignRhs::Expr(e) if expr_allocates_heap(e)))
        }
        TypedStmtKind::AssignSuchThat { lhs, .. } => lhs.iter().any(|l| {
            matches!(
                l,
                TypedAssignLhs::Field { .. } | TypedAssignLhs::Index { .. }
            )
        }),
        TypedStmtKind::MethodCall { .. } | TypedStmtKind::Yield(_) => true,
        TypedStmtKind::Modify { is_block_start, .. } => !is_block_start,
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            stmts_mutate_heap(loops, then_branch)
                || else_branch
                    .as_deref()
                    .is_some_and(|s| stmt_mutates_heap(loops, s))
        }
        TypedStmtKind::IfCase { cases } => {
            cases.iter().any(|(_, b, _)| stmts_mutate_heap(loops, b))
        }
        TypedStmtKind::While { modifies, body, .. } | TypedStmtKind::For { modifies, body, .. } => {
            !modifies.is_empty()
                || body.is_none() && loops.get(&stmt.span).is_some_and(|f| f.heap)
                || body.as_deref().is_some_and(|b| stmts_mutate_heap(loops, b))
        }
        TypedStmtKind::Forall { body, .. } => {
            body.as_deref().is_some_and(|b| stmts_mutate_heap(loops, b))
        }
        TypedStmtKind::Match { cases, .. } => {
            cases.iter().any(|c| stmts_mutate_heap(loops, &c.body))
        }
        TypedStmtKind::Assert { by_block, .. } => by_block
            .as_deref()
            .is_some_and(|b| stmts_mutate_heap(loops, b)),
        TypedStmtKind::ExprStmt(_)
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Expect { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Return { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. }
        | TypedStmtKind::Print(_) => false,
        // The caller of the iterator runs at a `yield`.
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_array_write_checks(
    pb: &mut ProcBuilder<'_, '_>,
    lr: &BoogieExpr,
    lowered_indices: &[BoogieExpr],
    idx_spans: &[Span],
    dims: usize,
    rec_span: Span,
    lhs_span: Span,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) {
    let meta_null = pb.ctx.alloc_assert(
        rec_span,
        None,
        "target object could not be proved to be non-null",
        "well-formedness",
    );
    out.push(BoogieCmd::Assert(
        meta_null,
        BoogieExpr::neq(lr.clone(), BoogieExpr::var("null")),
    ));
    for (d, (idx_sp, li)) in idx_spans.iter().zip(lowered_indices).enumerate() {
        let meta_bounds =
            pb.ctx
                .alloc_assert(*idx_sp, None, array_index_error(dims, d), "well-formedness");
        out.push(BoogieCmd::Assert(
            meta_bounds,
            BoogieExpr::and(
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), li.clone()),
                BoogieExpr::bin(
                    BBinOp::Lt,
                    li.clone(),
                    BoogieExpr::app(array_dim_length_fn(dims, d), vec![lr.clone()]),
                ),
            ),
        ));
    }
    let mod_cond = obj_modifiable(pb, lr, FrameTarget::WholeObject, fuel);
    let meta_mod = pb.ctx.alloc_assert(
        lhs_span,
        None,
        "modified array location could not be proved to be in the current modifies clause",
        "modifies violation",
    );
    out.push(BoogieCmd::Assert(meta_mod, mod_cond));
}

#[allow(clippy::too_many_arguments)]
fn emit_lowered_array_write(
    pb: &mut ProcBuilder<'_, '_>,
    lr: BoogieExpr,
    lowered_indices: &[BoogieExpr],
    idx_spans: &[Span],
    dims: usize,
    elem: &Ty,
    rhs: impl FnOnce(&mut ProcBuilder<'_, '_>, &mut Vec<BoogieCmd>) -> BoogieExpr,
    rec_span: Span,
    lhs_span: Span,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) {
    emit_array_write_checks(
        pb,
        &lr,
        lowered_indices,
        idx_spans,
        dims,
        rec_span,
        lhs_span,
        fuel,
        out,
    );
    // Dafny checks the target and its frame before checking a single
    // assignment's RHS. Parallel assignments pass already evaluated values.
    let lv = rhs(pb, out);
    let boxed = pb.ctx.box_expr(lv, elem);
    out.push(assign_heap(
        &pb.ctx.cur_heap,
        lr,
        array_index_field(lowered_indices),
        boxed,
    ));
    out.push(assume_heap_pred("$IsGoodHeap", &pb.ctx.cur_heap));
}

fn emit_field_write_checks(
    pb: &mut ProcBuilder<'_, '_>,
    lr: &BoogieExpr,
    field: &str,
    lhs_span: Span,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) {
    if pb.new_object.as_ref() == Some(lr) {
        return;
    }
    // As on field reads, the method's receiver is non-null by construction.
    // The frame check still applies to writes through this.
    let receiver = pb
        .method
        .this_param
        .as_ref()
        .and_then(|v| pb.env.get(&v.id));
    if receiver != Some(lr) {
        let meta_null = pb.ctx.alloc_assert(
            lhs_span,
            None,
            "target object could not be proved to be non-null",
            "well-formedness",
        );
        out.push(BoogieCmd::Assert(
            meta_null,
            BoogieExpr::neq(lr.clone(), BoogieExpr::var("null")),
        ));
    }
    let mod_cond = obj_modifiable(pb, lr, FrameTarget::Field(field), fuel);
    let meta_mod = pb.ctx.alloc_assert(
        lhs_span,
        None,
        "modified field could not be proved to be in the current modifies clause",
        "modifies violation",
    );
    out.push(BoogieCmd::Assert(meta_mod, mod_cond));
}

#[allow(clippy::too_many_arguments)]
fn emit_lowered_field_write(
    pb: &mut ProcBuilder<'_, '_>,
    lr: BoogieExpr,
    fname: String,
    ty: &Ty,
    rhs: impl FnOnce(&mut ProcBuilder<'_, '_>, &mut Vec<BoogieCmd>) -> BoogieExpr,
    lhs_span: Span,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) {
    emit_field_write_checks(pb, &lr, &fname, lhs_span, fuel, out);
    let lv = rhs(pb, out);
    iterator::check_new_shrinks(pb, &lr, &fname, &lv, lhs_span, out);
    let boxed = pb.ctx.box_expr(lv, ty);
    out.push(assign_heap(
        &pb.ctx.cur_heap,
        lr,
        BoogieExpr::var(fname),
        boxed,
    ));
    out.push(assume_heap_pred("$IsGoodHeap", &pb.ctx.cur_heap));
}

#[allow(clippy::too_many_arguments)]
fn emit_array_write_checks_and_update(
    pb: &mut ProcBuilder<'_, '_>,
    receiver: &TypedExpr,
    indices: &[TypedExpr],
    dims: usize,
    elem: &Ty,
    rhs: impl FnOnce(&mut ProcBuilder<'_, '_>, &mut Vec<BoogieCmd>) -> BoogieExpr,
    lhs_span: Span,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) {
    let lr = lower_expr(pb.ctx, receiver, &pb.env, fuel.cloned());
    let lowered_indices: Vec<BoogieExpr> = indices
        .iter()
        .map(|i| lower_expr(pb.ctx, i, &pb.env, fuel.cloned()))
        .collect();
    let idx_spans = index_check_spans(indices, lhs_span);
    emit_lowered_array_write(
        pb,
        lr,
        &lowered_indices,
        &idx_spans,
        dims,
        elem,
        rhs,
        receiver.span,
        lhs_span,
        fuel,
        out,
    );
}

/// Where Dafny reports an index of the element at `lhs_span` that is out of range: at the bracket if
/// there is one index, otherwise at the index.
fn index_check_spans(indices: &[TypedExpr], lhs_span: Span) -> Vec<Span> {
    match indices {
        [_] => vec![lhs_span],
        _ => indices.iter().map(|i| i.span).collect(),
    }
}

#[derive(Clone)]
enum PreparedLhs {
    Local {
        id: LocalId,
        vname: String,
        lhs_span: Span,
    },
    Field {
        rec: BoogieExpr,
        field_bname: String,
        ty: Ty,
        lhs_span: Span,
    },
    Index {
        rec: BoogieExpr,
        indices: Vec<BoogieExpr>,
        idx_spans: Vec<Span>,
        dims: usize,
        elem: Ty,
        rec_span: Span,
        lhs_span: Span,
    },
    Other,
}

fn prepare_parallel_lhs(
    pb: &mut ProcBuilder<'_, '_>,
    lhs: &[TypedAssignLhs],
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) -> Vec<PreparedLhs> {
    let mut out_lhs = Vec::with_capacity(lhs.len());
    for l in lhs {
        match l {
            TypedAssignLhs::Local(lid, _, lty, lhs_span) => {
                let vname = pb.register_local(*lid, lty);
                out_lhs.push(PreparedLhs::Local {
                    id: *lid,
                    vname,
                    lhs_span: *lhs_span,
                });
            }
            TypedAssignLhs::Field {
                receiver,
                owner,
                field,
                ty,
                span,
                ..
            } => {
                pb.emit_wf(receiver, out);
                let lr = lower_expr(pb.ctx, receiver, &pb.env, fuel.cloned());
                let rec_tmp = pb.ctx.fresh_var("assign_rec");
                pb.locals.push((rec_tmp.clone(), BoogieSort::Ref));
                out.push(BoogieCmd::Assign(vec![(rec_tmp.clone(), lr)]));
                let field_bname = pb.ctx.field_boogie_name(*owner, &receiver.ty, field);
                out_lhs.push(PreparedLhs::Field {
                    rec: BoogieExpr::var(rec_tmp),
                    field_bname,
                    ty: ty.clone(),
                    lhs_span: *span,
                });
            }
            TypedAssignLhs::Index {
                receiver,
                indices,
                span,
                ..
            } => {
                pb.emit_wf(receiver, out);
                for i in indices {
                    pb.emit_wf(i, out);
                }
                if let Ty::Array { dims, elem, .. } = receiver.ty.unwrap_subset_base().clone() {
                    let lr = lower_expr(pb.ctx, receiver, &pb.env, fuel.cloned());
                    let rec_tmp = pb.ctx.fresh_var("assign_rec");
                    pb.locals.push((rec_tmp.clone(), BoogieSort::Ref));
                    let mut idx_exprs = Vec::with_capacity(indices.len());
                    let mut binds = vec![(rec_tmp.clone(), lr)];
                    for i in indices {
                        let li = lower_expr(pb.ctx, i, &pb.env, fuel.cloned());
                        let itmp = pb.ctx.fresh_var("assign_idx");
                        pb.locals.push((itmp.clone(), BoogieSort::Int));
                        binds.push((itmp.clone(), li));
                        idx_exprs.push(BoogieExpr::var(itmp));
                    }
                    out.push(BoogieCmd::Assign(binds));
                    out_lhs.push(PreparedLhs::Index {
                        rec: BoogieExpr::var(rec_tmp),
                        indices: idx_exprs,
                        idx_spans: index_check_spans(indices, *span),
                        dims,
                        elem: *elem,
                        rec_span: receiver.span,
                        lhs_span: *span,
                    });
                } else {
                    out_lhs.push(PreparedLhs::Other);
                }
            }
        }
    }
    out_lhs
}

fn emit_duplicate_lhs_checks(
    pb: &mut ProcBuilder<'_, '_>,
    prepared: &[PreparedLhs],
    rhs_vals: &[Option<(BoogieExpr, Ty)>],
    stmt_span: Span,
    out: &mut Vec<BoogieCmd>,
) {
    let msg = "left-hand sides for different values may refer to the same location";
    for i in 0..prepared.len() {
        let Some((vi, ti)) = &rhs_vals[i] else {
            continue;
        };
        for j in (i + 1)..prepared.len() {
            let Some((vj, tj)) = &rhs_vals[j] else {
                continue;
            };
            if pb.ctx.sort_of_ty(ti) != pb.ctx.sort_of_ty(tj) {
                continue;
            }
            let cond_opt = match (&prepared[i], &prepared[j]) {
                (PreparedLhs::Local { id: id1, .. }, PreparedLhs::Local { id: id2, .. })
                    if id1 == id2 =>
                {
                    Some(pb.ctx.eq_expr(vi.clone(), vj.clone(), ti))
                }
                (
                    PreparedLhs::Field {
                        rec: r1,
                        field_bname: f1,
                        ..
                    },
                    PreparedLhs::Field {
                        rec: r2,
                        field_bname: f2,
                        ..
                    },
                ) if f1 == f2 => Some(BoogieExpr::implies(
                    BoogieExpr::eq(r1.clone(), r2.clone()),
                    pb.ctx.eq_expr(vi.clone(), vj.clone(), ti),
                )),
                (
                    PreparedLhs::Index {
                        rec: r1,
                        indices: idxs1,
                        dims: d1,
                        ..
                    },
                    PreparedLhs::Index {
                        rec: r2,
                        indices: idxs2,
                        dims: d2,
                        ..
                    },
                ) if d1 == d2 && idxs1.len() == idxs2.len() => {
                    let mut same = BoogieExpr::eq(r1.clone(), r2.clone());
                    for (a, b) in idxs1.iter().zip(idxs2.iter()) {
                        same = BoogieExpr::and(same, BoogieExpr::eq(a.clone(), b.clone()));
                    }
                    Some(BoogieExpr::implies(
                        same,
                        pb.ctx.eq_expr(vi.clone(), vj.clone(), ti),
                    ))
                }
                _ => None,
            };
            if let Some(cond) = cond_opt {
                let at = match &prepared[j] {
                    PreparedLhs::Local { lhs_span, .. }
                    | PreparedLhs::Field { lhs_span, .. }
                    | PreparedLhs::Index { lhs_span, .. } => *lhs_span,
                    PreparedLhs::Other => stmt_span,
                };
                let meta = pb.ctx.alloc_assert(at, None, msg, "well-formedness");
                out.push(BoogieCmd::Assert(meta, cond));
            }
        }
    }
}

fn unwrap_or_havoc_tmp(
    pb: &mut ProcBuilder<'_, '_>,
    rval: Option<(BoogieExpr, Ty)>,
    prefix: &str,
    ty: &Ty,
    out: &mut Vec<BoogieCmd>,
) -> BoogieExpr {
    if let Some((v, _)) = rval {
        v
    } else {
        let tmp = pb.ctx.fresh_var(prefix);
        pb.locals.push((tmp.clone(), pb.ctx.sort_of_ty(ty)));
        out.push(BoogieCmd::Havoc(vec![tmp.clone()]));
        let ve = BoogieExpr::var(tmp);
        assume_var_and_alloc_constraints(
            pb.ctx,
            method_uses_heap(pb.ctx, pb.method.id),
            &ve,
            ty,
            &pb.ctx.cur_heap,
            out,
        );
        ve
    }
}

fn eval_parallel_rhs(
    pb: &mut ProcBuilder<'_, '_>,
    lhs: &[TypedAssignLhs],
    rhs: &[TypedAssignRhs],
    prepared: &[PreparedLhs],
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) -> Vec<Option<(BoogieExpr, Ty)>> {
    let mut rhs_vals = Vec::with_capacity(lhs.len());
    for (idx, l) in lhs.iter().enumerate() {
        let Some(TypedAssignRhs::Expr(e)) = rhs.get(idx) else {
            rhs_vals.push(None);
            continue;
        };
        let target_ty = match l {
            TypedAssignLhs::Local(_, _, ty, _) | TypedAssignLhs::Field { ty, .. } => ty.clone(),
            TypedAssignLhs::Index { ty, .. } => match &prepared[idx] {
                PreparedLhs::Index { elem, .. } => elem.clone(),
                _ => ty.clone(),
            },
        };
        let le = lower_rhs_with_alloc(pb, e, fuel.cloned(), out);
        let coerced = pb.ctx.coerce_to_expected_sort(le, &e.ty, &target_ty);
        if !matches!(prepared[idx], PreparedLhs::Other) {
            check_assigned_type(pb.ctx, e, &coerced, &target_ty, out);
        }
        let fact = pb.ctx.widened_arrow_fact(&coerced, e, &target_ty);
        out.extend(fact.map(BoogieCmd::Assume));
        let rtmp = pb.ctx.fresh_var("assign_rhs");
        pb.locals
            .push((rtmp.clone(), pb.ctx.sort_of_ty(&target_ty)));
        out.push(BoogieCmd::Assign(vec![(rtmp.clone(), coerced)]));
        rhs_vals.push(Some((BoogieExpr::var(rtmp), target_ty)));
    }
    rhs_vals
}

fn lower_parallel_assign(
    pb: &mut ProcBuilder<'_, '_>,
    lhs: &[TypedAssignLhs],
    rhs: &[TypedAssignRhs],
    stmt_span: Span,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) {
    let prepared = prepare_parallel_lhs(pb, lhs, fuel, out);
    let rhs_vals = eval_parallel_rhs(pb, lhs, rhs, &prepared, fuel, out);

    emit_duplicate_lhs_checks(pb, &prepared, &rhs_vals, stmt_span, out);

    let mut pairs = Vec::new();
    let mut havocs: Vec<(String, Ty)> = Vec::new();
    for (idx, (prep, rval)) in prepared.into_iter().zip(rhs_vals).enumerate() {
        match prep {
            PreparedLhs::Local { vname, .. } => match rval {
                Some((v, _)) => pairs.push((vname, v)),
                None => {
                    if let Some(TypedAssignLhs::Local(_, _, lty, _)) = lhs.get(idx) {
                        havocs.push((vname, lty.clone()));
                    }
                }
            },
            PreparedLhs::Field {
                rec,
                field_bname,
                ty,
                lhs_span,
            } => {
                let lv = unwrap_or_havoc_tmp(pb, rval, "havoc_field", &ty, out);
                emit_lowered_field_write(pb, rec, field_bname, &ty, |_, _| lv, lhs_span, fuel, out);
            }
            PreparedLhs::Index {
                rec,
                indices,
                idx_spans,
                dims,
                elem,
                rec_span,
                lhs_span,
            } => {
                let lv = unwrap_or_havoc_tmp(pb, rval, "havoc_elem", &elem, out);
                emit_lowered_array_write(
                    pb,
                    rec,
                    &indices,
                    &idx_spans,
                    dims,
                    &elem,
                    |_, _| lv,
                    rec_span,
                    lhs_span,
                    fuel,
                    out,
                );
            }
            PreparedLhs::Other => {}
        }
    }
    if !pairs.is_empty() {
        out.push(BoogieCmd::Assign(pairs));
    }
    havoc_lhs_locals(pb, lhs.len() == 1, havocs, out);
    mark_lhs_defass(pb, lhs, rhs, out);
}

fn emit_quantified_such_that_wf(
    pb: &mut ProcBuilder<'_, '_>,
    pred: &TypedExpr,
    q_env: &HashMap<LocalId, BoogieExpr>,
    qvars: &[(String, BoogieSort)],
    type_guard: Option<&BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) {
    let fuel = default_fuel();
    let mut pred_obs = Vec::new();
    wf_expr(pb.ctx, pred, q_env, Some(&fuel), &mut pred_obs);
    mark_branch(&mut pred_obs, 0);
    let mut checks = Vec::new();
    close_wf_items(pred_obs, qvars, type_guard, &mut checks);
    emit_wf_cmds(pb.ctx, checks, out);
}

fn lower_var_decl_havoc(
    pb: &mut ProcBuilder<'_, '_>,
    vname: &str,
    vty: &Ty,
    var_hir: Option<&VarDeclHir>,
    is_single: bool,
    uses_heap: bool,
    out: &mut Vec<BoogieCmd>,
) {
    let var_hir = var_hir.filter(|v| !v.is_assumption && !v.name.starts_with('$'));
    let stays_unassigned = var_hir.is_some_and(|v| {
        let is_ghost = pb.ctx.is_ghost_var(v);
        (pb.ctx.opts.enforce_determinism && !is_ghost) || pb.ctx.lacks_default(is_ghost, vty)
    });
    if let Some(v) = var_hir
        && (stays_unassigned
            || (is_single && pb.ctx.has_defass_tracker(pb.ctx.is_ghost_var(v), vty)))
    {
        pb.declare_defass(v, out);
        havoc_assigned(pb, vname, vty, out);
        if !stays_unassigned {
            pb.tracked_defass.remove(&v.id);
            pb.env.remove(&v.id.tracker());
        }
        return;
    }
    out.push(BoogieCmd::Havoc(vec![vname.to_owned()]));
    assume_var_and_alloc_constraints(
        pb.ctx,
        uses_heap,
        &BoogieExpr::var(vname),
        vty,
        &pb.ctx.cur_heap,
        out,
    );
}

/// `x := *`, where `x` is the only variable of the assignment or its type has no default. In
/// Dafny, the tracker is set after the havoc, and only for a type with a default.
fn havoc_assigned(pb: &ProcBuilder<'_, '_>, name: &str, ty: &Ty, out: &mut Vec<BoogieCmd>) {
    out.push(BoogieCmd::Havoc(vec![name.to_owned()]));
    pb.assume_type_if_assigned(name, ty, out);
}

/// The variables that get `*` in an assignment.
fn havoc_lhs_locals(
    pb: &ProcBuilder<'_, '_>,
    is_single: bool,
    havocs: Vec<(String, Ty)>,
    out: &mut Vec<BoogieCmd>,
) {
    for (name, ty) in havocs {
        if is_single || pb.tracker_of(&name).is_some_and(|t| t.lacks_default) {
            havoc_assigned(pb, &name, &ty, out);
        } else {
            pb.havoc_locals(vec![(name, ty)], out);
        }
    }
}

fn lower_var_decl_assign_init(
    pb: &mut ProcBuilder<'_, '_>,
    vars: &[VarDeclHir],
    lhs_names: &[(String, Ty)],
    rhs_list: &[TypedAssignRhs],
    out: &mut Vec<BoogieCmd>,
) {
    let fuel = Some(default_fuel());
    let mut pairs = Vec::new();
    if lhs_names.len() >= 2
        && rhs_list.len() == 1
        && let Some(TypedAssignRhs::Expr(e)) = rhs_list.first()
    {
        pb.ctx.ensure_tuple_arity(lhs_names.len());
        let le = lower_rhs_with_alloc(pb, e, fuel, out);
        let tup_var = pb.bind_local("tup", BoogieSort::Datatype, le, out);
        for (idx, (vname, vty)) in lhs_names.iter().enumerate() {
            let proj = tuple_proj(lhs_names.len(), idx, &tup_var);
            let unboxed = pb.ctx.unbox_expr(proj, vty);
            if let Some(tc) = pb.ctx.type_constraint(&unboxed, vty) {
                let meta = pb.ctx.alloc_assert(
                    e.span,
                    None,
                    pb.ctx.type_check_message(vty, vty),
                    AssertMeta::TYPE_CHECK,
                );
                out.push(BoogieCmd::Assert(meta, tc));
            }
            pairs.push((vname.clone(), unboxed));
        }
    } else {
        let uses_heap = method_uses_heap(pb.ctx, pb.method.id);
        for (idx, r) in rhs_list.iter().enumerate() {
            let Some((vname, vty)) = lhs_names.get(idx) else {
                continue;
            };
            match r {
                TypedAssignRhs::Expr(e) => {
                    let le = lower_rhs_with_alloc(pb, e, fuel.clone(), out);
                    let coerced = pb.ctx.coerce_to_expected_sort(le, &e.ty, vty);
                    check_assigned_value(pb, e, &coerced, vty, out);
                    pairs.push((vname.clone(), coerced));
                }
                TypedAssignRhs::Havoc(_) => {
                    let is_single = vars.len() == 1;
                    lower_var_decl_havoc(pb, vname, vty, vars.get(idx), is_single, uses_heap, out);
                }
            }
        }
    }
    if !pairs.is_empty() {
        out.push(BoogieCmd::Assign(pairs));
    }
}

#[allow(clippy::too_many_arguments)]
fn build_such_that_exists_assert(
    pb: &mut ProcBuilder<'_, '_>,
    typed: &[VarDeclHir],
    pred: &TypedExpr,
    q_env: &HashMap<LocalId, BoogieExpr>,
    qvars: Vec<(String, BoogieSort)>,
    type_guard: Option<BoogieExpr>,
    fuel: Option<&BoogieExpr>,
    q_fuel: Option<BoogieExpr>,
) -> BoogieExpr {
    if let TypedExprKind::Binary {
        op: BinOp::Implies,
        left: premise,
        right: conclusion,
    } = &pred.kind
    {
        let lp_premise = lower_expr(pb.ctx, premise, q_env, q_fuel.clone());
        if qvars
            .iter()
            .all(|(name, _)| !crate::lower::expr::boogie_expr_mentions_var(&lp_premise, name))
        {
            // Pull a witness-independent antecedent out of the triggered existential so the
            // vacuous branch only needs domain nonemptiness (preserving empty-type soundness).
            let lp_conclusion = lower_expr(pb.ctx, conclusion, q_env, q_fuel);
            let conclusion_body = if let Some(ref tg) = type_guard {
                BoogieExpr::and(tg.clone(), lp_conclusion)
            } else {
                lp_conclusion
            };
            let not_premise = BoogieExpr::not(lp_premise);
            let vacuous = if let Some(tg) = type_guard {
                let inhabited = BoogieExpr::Quant {
                    is_forall: false,
                    vars: qvars.clone(),
                    triggers: Vec::new(),
                    weight: None,
                    body: Box::new(tg),
                };
                BoogieExpr::and(not_premise, inhabited)
            } else {
                not_premise
            };
            let witness = crate::lower::expr::build_exists_with_witness_candidates(
                pb.ctx,
                typed,
                conclusion,
                &pb.env,
                qvars,
                conclusion_body,
                fuel,
            );
            return BoogieExpr::or(vacuous, witness);
        }
    }
    let lp_q = lower_expr(pb.ctx, pred, q_env, q_fuel);
    let exists_body = if let Some(tg) = type_guard {
        BoogieExpr::and(tg, lp_q)
    } else {
        lp_q
    };
    crate::lower::expr::build_exists_with_witness_candidates(
        pb.ctx,
        typed,
        pred,
        &pb.env,
        qvars,
        exists_body,
        fuel,
    )
}

fn lower_var_decl_such_that(
    pb: &mut ProcBuilder<'_, '_>,
    vars: &[VarDeclHir],
    lhs_names: &[(String, Ty)],
    pred: &TypedExpr,
    has_assume: bool,
    sp: Span,
    out: &mut Vec<BoogieCmd>,
) {
    let trivial_auto_init = matches!(pred.kind, TypedExprKind::BoolLit(true))
        && lhs_names.iter().all(|(_, ty)| pb.ctx.is_auto_init_ty(ty));
    let uses_heap = method_uses_heap(pb.ctx, pb.method.id);
    let mut q_env = pb.env.clone();
    let mut qvars = Vec::with_capacity(vars.len());
    let mut var_tcs = Vec::new();
    for (idx, (v, (_, vty))) in vars.iter().zip(lhs_names.iter()).enumerate() {
        let qname = pb.ctx.fresh_var(&format!("wst_stmt_{idx}"));
        let qv = BoogieExpr::var(&qname);
        if let Some(tc) = pb.ctx.type_constraint(&qv, vty) {
            var_tcs.push(tc);
        }
        if uses_heap && let Some(ac) = pb.ctx.alloc_constraint(&qv, vty, &pb.ctx.cur_heap) {
            var_tcs.push(ac);
        }
        qvars.push((qname, pb.ctx.sort_of_ty(vty)));
        q_env.insert(v.id, qv);
    }
    let type_guard = var_tcs.into_iter().reduce(BoogieExpr::and);
    emit_quantified_such_that_wf(pb, pred, &q_env, &qvars, type_guard.as_ref(), out);
    let fuel = Some(default_fuel());
    let q_fuel = quantifier_fuel(pb.ctx, fuel.as_ref());
    if !has_assume && !trivial_auto_init {
        let meta = pb.ctx.alloc_assert(
            sp,
            None,
            crate::lower::expr::choice_error(pb.ctx, pred),
            "assertion violation",
        );
        let typed: Vec<VarDeclHir> = vars
            .iter()
            .zip(lhs_names)
            .map(|(v, (_, ty))| VarDeclHir {
                ty: ty.clone(),
                ..v.clone()
            })
            .collect();
        let ex_assert = build_such_that_exists_assert(
            pb,
            &typed,
            pred,
            &q_env,
            qvars,
            type_guard,
            fuel.as_ref(),
            q_fuel,
        );
        out.push(BoogieCmd::Assert(meta, ex_assert));
    }
    out.push(BoogieCmd::Havoc(
        lhs_names.iter().map(|(n, _)| n.clone()).collect(),
    ));
    for (vname, vty) in lhs_names {
        assume_var_and_alloc_constraints(
            pb.ctx,
            uses_heap,
            &BoogieExpr::var(vname),
            vty,
            &pb.ctx.cur_heap,
            out,
        );
    }
    let fact = lower_expr(pb.ctx, pred, &pb.env, fuel);
    pb.ctx.can_call.plain_facts.push(fact.clone());
    out.push(BoogieCmd::Assume(fact));
}

fn lower_var_decl_stmt(
    pb: &mut ProcBuilder<'_, '_>,
    vars: &[VarDeclHir],
    init: Option<&TypedVarInit>,
    sp: Span,
    out: &mut Vec<BoogieCmd>,
) {
    let prev_ghost = pb.ctx.in_ghost_wf;
    if vars.iter().all(|v| v.is_ghost) {
        pb.ctx.in_ghost_wf = true;
    }
    let mut lhs_names = Vec::with_capacity(vars.len());
    for v in vars {
        lhs_names.push((pb.register_local(v.id, &v.ty), v.ty.clone()));
    }
    match init {
        Some(TypedVarInit::Assign(rhs_list)) => {
            lower_var_decl_assign_init(pb, vars, &lhs_names, rhs_list, out);
            // Dafny also tracks a variable with an initial value if its type has no default.
            for v in vars.iter().filter(|v| !v.name.starts_with('$')) {
                if pb.ctx.lacks_default(pb.ctx.is_ghost_var(v), &v.ty) {
                    (pb.env.entry(v.id.tracker())).or_insert(BoogieExpr::BoolLit(true));
                }
            }
        }
        Some(TypedVarInit::SuchThat {
            predicate: pred,
            has_assume,
        }) => {
            lower_var_decl_such_that(pb, vars, &lhs_names, pred, *has_assume, sp, out);
        }
        None => {
            for ((vname, vty), v) in lhs_names.iter().zip(vars.iter()) {
                if v.is_assumption && matches!(v.ty.unwrap_subset_base(), Ty::Bool) {
                    out.push(BoogieCmd::Assign(vec![(
                        vname.clone(),
                        BoogieExpr::BoolLit(true),
                    )]));
                } else {
                    if !v.is_assumption
                        && !v.name.starts_with('$')
                        && pb.ctx.has_defass_tracker(pb.ctx.is_ghost_var(v), vty)
                    {
                        pb.declare_defass(v, out);
                    }
                    pb.assume_type_if_assigned(vname, vty, out);
                }
            }
        }
    }
    pb.ctx.in_ghost_wf = prev_ghost;
}

fn tuple_proj(arity: usize, idx: usize, tup_var: &str) -> BoogieExpr {
    BoogieExpr::app(
        format!("_System.Tuple{arity}._{idx}"),
        vec![BoogieExpr::var(tup_var)],
    )
}

#[derive(Clone, Copy)]
struct TupleUnpack<'a> {
    tup: Option<&'a (String, Span)>,
    idx: usize,
    lhs_len: usize,
}

fn lower_assign_single_rhs_expr(
    pb: &mut ProcBuilder<'_, '_>,
    ty: &Ty,
    unpack: TupleUnpack<'_>,
    rhs_item: Option<&TypedAssignRhs>,
    prefix: &str,
    out: &mut Vec<BoogieCmd>,
) -> BoogieExpr {
    let (lv, rspan) = if let Some((tup_var, rhs_sp)) = unpack.tup {
        let proj = tuple_proj(unpack.lhs_len, unpack.idx, tup_var);
        (pb.ctx.unbox_expr(proj, ty), *rhs_sp)
    } else if let Some(TypedAssignRhs::Expr(e)) = rhs_item {
        let raw = lower_rhs_with_alloc(pb, e, Some(default_fuel()), out);
        let coerced = pb.ctx.coerce_to_expected_sort(raw, &e.ty, ty);
        // As for a local assignment, check each possible result against
        // the target type before storing it in the heap.
        check_assigned_value(pb, e, &coerced, ty, out);
        return coerced;
    } else {
        let tmp = pb.ctx.fresh_var(prefix);
        let lv = BoogieExpr::var(tmp.clone());
        pb.locals.push((tmp.clone(), pb.ctx.sort_of_ty(ty)));
        out.push(BoogieCmd::Havoc(vec![tmp]));
        let uses_heap = method_uses_heap(pb.ctx, pb.method.id);
        assume_var_and_alloc_constraints(pb.ctx, uses_heap, &lv, ty, &pb.ctx.cur_heap, out);
        return lv;
    };
    if let Some(tc) = pb.ctx.is_constraint(&lv, ty) {
        let meta = pb.ctx.alloc_assert(
            rspan,
            None,
            pb.ctx.type_check_message(ty, ty),
            AssertMeta::TYPE_CHECK,
        );
        out.push(BoogieCmd::Assert(meta, tc));
    }
    lv
}

fn declare_implicit_k_locals(
    ctx: &LowerCtx<'_>,
    m: &MethodHir,
    locals: &mut Vec<(String, BoogieSort)>,
    local_tys: &mut HashMap<LocalId, Ty>,
    env: &mut HashMap<LocalId, BoogieExpr>,
    pre_cmds: &mut Vec<BoogieCmd>,
) {
    if !matches!(
        m.kind,
        bayleaf_syntax::MethodKind::LeastLemma | bayleaf_syntax::MethodKind::GreatestLemma
    ) {
        return;
    }
    let mut found = BTreeMap::new();
    for req in &m.requires {
        find_implicit_k_in_expr(&req.expr, &mut found);
    }
    for ens in &m.ensures {
        find_implicit_k_in_expr(&ens.expr, &mut found);
    }
    for d in &m.decreases {
        if let TypedDecreases::Expr(de) = d {
            find_implicit_k_in_expr(de, &mut found);
        }
    }
    if let Some(stmts) = &m.body {
        find_implicit_k_in_stmts(stmts, &mut found);
    }
    for (kid_raw, kty) in found {
        let kid = LocalId(kid_raw);
        if env.contains_key(&kid) {
            continue;
        }
        let kname = format!("v_{kid_raw}");
        let kv = BoogieExpr::var(&kname);
        locals.push((kname, ctx.sort_of_ty(&kty)));
        local_tys.insert(kid, kty.clone());
        env.insert(kid, kv.clone());
        if let Some(tc) = ctx.type_constraint(&kv, &kty) {
            pre_cmds.push(BoogieCmd::Assume(tc));
        }
    }
}

fn find_implicit_k_in_stmts(stmts: &[TypedStmt], out: &mut BTreeMap<u32, Ty>) {
    for s in stmts {
        find_implicit_k_in_stmt(s, out);
    }
}

#[allow(clippy::too_many_lines)]
fn find_implicit_k_in_stmt(stmt: &TypedStmt, out: &mut BTreeMap<u32, Ty>) {
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => find_implicit_k_in_stmts(stmts, out),
        TypedStmtKind::VarDecl {
            init: Some(init), ..
        } => match init {
            TypedVarInit::Assign(rhs) => {
                for r in rhs {
                    if let TypedAssignRhs::Expr(e) = r {
                        find_implicit_k_in_expr(e, out);
                    }
                }
            }
            TypedVarInit::SuchThat { predicate, .. } => find_implicit_k_in_expr(predicate, out),
        },
        TypedStmtKind::Assign { rhs, .. } => {
            for r in rhs {
                if let TypedAssignRhs::Expr(e) = r {
                    find_implicit_k_in_expr(e, out);
                }
            }
        }
        TypedStmtKind::AssignSuchThat { predicate, .. } => find_implicit_k_in_expr(predicate, out),
        TypedStmtKind::MethodCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                find_implicit_k_in_expr(k, out);
            }
            if let Some(r) = receiver {
                find_implicit_k_in_expr(r, out);
            }
            for a in args {
                find_implicit_k_in_expr(a, out);
            }
        }
        TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e, .. }
        | TypedStmtKind::AssumeWf { expr: e } => {
            find_implicit_k_in_expr(e, out);
        }
        TypedStmtKind::Expect { expr, msg } => {
            find_implicit_k_in_expr(expr, out);
            if let Some(m) = msg {
                find_implicit_k_in_expr(m, out);
            }
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            find_implicit_k_in_expr(expr, out);
            if let Some(b) = by_block {
                find_implicit_k_in_stmts(b, out);
            }
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                find_implicit_k_in_expr(c, out);
            }
            find_implicit_k_in_stmts(then_branch, out);
            if let Some(e) = else_branch {
                find_implicit_k_in_stmt(e, out);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                find_implicit_k_in_expr(g, out);
                find_implicit_k_in_stmts(b, out);
            }
        }
        TypedStmtKind::While { cond, body, .. } => {
            if let Some(c) = cond {
                find_implicit_k_in_expr(c, out);
            }
            if let Some(b) = body {
                find_implicit_k_in_stmts(b, out);
            }
        }
        TypedStmtKind::For {
            start, end, body, ..
        } => {
            find_implicit_k_in_expr(start, out);
            if let Some(e) = end {
                find_implicit_k_in_expr(e, out);
            }
            if let Some(b) = body {
                find_implicit_k_in_stmts(b, out);
            }
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            find_implicit_k_in_expr(scrutinee, out);
            for c in cases {
                find_implicit_k_in_stmts(&c.body, out);
            }
        }
        TypedStmtKind::Forall {
            range,
            ensures,
            body,
            ..
        } => {
            if let Some(r) = range {
                find_implicit_k_in_expr(r, out);
            }
            for e in ensures {
                find_implicit_k_in_expr(e, out);
            }
            if let Some(b) = body {
                find_implicit_k_in_stmts(b, out);
            }
        }
        TypedStmtKind::Calc { lines, .. } => {
            for line in lines {
                find_implicit_k_in_expr(&line.expr, out);
                for h in &line.hints {
                    find_implicit_k_in_stmts(h, out);
                }
            }
        }
        TypedStmtKind::Opaque {
            modifies,
            ensures,
            body,
        } => {
            for m in modifies {
                find_implicit_k_in_expr(m, out);
            }
            for e in ensures {
                find_implicit_k_in_expr(&e.expr, out);
            }
            find_implicit_k_in_stmts(body, out);
        }
        TypedStmtKind::Label { stmt, .. } => find_implicit_k_in_stmt(stmt, out),
        TypedStmtKind::Return { values }
        | TypedStmtKind::Print(values)
        | TypedStmtKind::Modify { frames: values, .. }
        | TypedStmtKind::Yield(values) => {
            for v in values {
                find_implicit_k_in_expr(v, out);
            }
        }
        TypedStmtKind::VarDecl { init: None, .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => {}
    }
}

#[allow(clippy::too_many_lines)]
fn find_implicit_k_in_expr(expr: &TypedExpr, out: &mut BTreeMap<u32, Ty>) {
    match &expr.kind {
        TypedExprKind::Local(id, name) if name == "_k" => {
            out.entry(id.0).or_insert_with(|| expr.ty.clone());
        }
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => {
            find_implicit_k_in_expr(left, out);
            find_implicit_k_in_expr(right, out);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            find_implicit_k_in_expr(k, out);
            find_implicit_k_in_expr(left, out);
            find_implicit_k_in_expr(right, out);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            find_implicit_k_in_expr(first, out);
            for (_, e) in ops {
                find_implicit_k_in_expr(e, out);
            }
        }
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::TupleIndex { receiver: e, .. }
        | TypedExprKind::MultiSetFrom(e)
        | TypedExprKind::Cardinality(e)
        | TypedExprKind::Cast { expr: e, .. }
        | TypedExprKind::IsType { expr: e, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver: e, .. }
        | TypedExprKind::DatatypeDestructor { receiver: e, .. }
        | TypedExprKind::MapMember { receiver: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e)
        | TypedExprKind::Assigned(e)
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ConstRef(_, _, Some(e), _)
        | TypedExprKind::ArrayLength { receiver: e, .. } => find_implicit_k_in_expr(e, out),
        TypedExprKind::Tuple(es)
        | TypedExprKind::SeqDisplay(es)
        | TypedExprKind::SetDisplay { elems: es, .. }
        | TypedExprKind::MultiSetDisplay(es)
        | TypedExprKind::DatatypeCtor { args: es, .. }
        | TypedExprKind::NewObject { args: es, .. }
        | TypedExprKind::Unchanged { exprs: es, .. }
        | TypedExprKind::FpBuiltin(_, _, es) => {
            for e in es {
                find_implicit_k_in_expr(e, out);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                find_implicit_k_in_expr(k, out);
                find_implicit_k_in_expr(v, out);
            }
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                find_implicit_k_in_expr(k, out);
            }
            if let Some(r) = receiver {
                find_implicit_k_in_expr(r, out);
            }
            for a in args {
                find_implicit_k_in_expr(a, out);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            find_implicit_k_in_expr(callee, out);
            for a in args {
                find_implicit_k_in_expr(a, out);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            find_implicit_k_in_expr(cond, out);
            find_implicit_k_in_expr(then_branch, out);
            find_implicit_k_in_expr(else_branch, out);
        }
        TypedExprKind::Let { rhs, body, .. } => {
            for r in rhs {
                find_implicit_k_in_expr(r, out);
            }
            find_implicit_k_in_expr(body, out);
        }
        TypedExprKind::Quantifier {
            range,
            body,
            triggers,
            ..
        } => {
            if let Some(r) = range {
                find_implicit_k_in_expr(r, out);
            }
            find_implicit_k_in_expr(body, out);
            for tg in triggers {
                for t in tg {
                    find_implicit_k_in_expr(t, out);
                }
            }
        }
        TypedExprKind::Match { scrutinee, cases } => {
            find_implicit_k_in_expr(scrutinee, out);
            for c in cases {
                find_implicit_k_in_expr(&c.body, out);
            }
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            find_implicit_k_in_stmt(stmt, out);
            find_implicit_k_in_expr(inner, out);
        }
        TypedExprKind::SetComprehension {
            range,
            term,
            map_val,
            triggers,
            ..
        } => {
            if let Some(r) = range {
                find_implicit_k_in_expr(r, out);
            }
            if let Some(t) = term {
                find_implicit_k_in_expr(t, out);
            }
            if let Some(m) = map_val {
                find_implicit_k_in_expr(m, out);
            }
            for tg in triggers {
                for t in tg {
                    find_implicit_k_in_expr(t, out);
                }
            }
        }
        TypedExprKind::Lambda {
            requires,
            reads,
            body,
            ..
        } => {
            for e in requires {
                find_implicit_k_in_expr(e, out);
            }
            for e in reads {
                find_implicit_k_in_expr(e, out);
            }
            find_implicit_k_in_expr(body, out);
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            find_implicit_k_in_expr(receiver, out);
            for (_, v) in updates {
                find_implicit_k_in_expr(v, out);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            find_implicit_k_in_expr(receiver, out);
            for i in indices {
                find_implicit_k_in_expr(i, out);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            find_implicit_k_in_expr(receiver, out);
            find_implicit_k_in_expr(index, out);
            find_implicit_k_in_expr(value, out);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            find_implicit_k_in_expr(receiver, out);
            if let Some(s) = start {
                find_implicit_k_in_expr(s, out);
            }
            if let Some(e) = end {
                find_implicit_k_in_expr(e, out);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                find_implicit_k_in_expr(d, out);
            }
            if let Some(i) = init {
                find_implicit_k_in_expr(i, out);
            }
        }
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::ApproxLit { .. }
        | TypedExprKind::FpConst(_, _)
        | TypedExprKind::CharLit(_, _)
        | TypedExprKind::StringLit(_, _)
        | TypedExprKind::Local(_, _)
        | TypedExprKind::ConstRef(_, _, _, _)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::MemLoc { .. }
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => {}
    }
}

fn lower_assign_local_item(
    pb: &mut ProcBuilder<'_, '_>,
    target: (String, &Ty),
    unpack: TupleUnpack<'_>,
    rhs_item: Option<&TypedAssignRhs>,
    pairs: &mut Vec<(String, BoogieExpr)>,
    havocs: &mut Vec<(String, Ty)>,
    out: &mut Vec<BoogieCmd>,
) {
    let (vname, lty) = target;
    let fuel = Some(default_fuel());
    if let Some((tup_var, rhs_sp)) = unpack.tup {
        let proj = tuple_proj(unpack.lhs_len, unpack.idx, tup_var);
        let unboxed = pb.ctx.unbox_expr(proj, lty);
        if let Some(tc) = pb.ctx.type_constraint(&unboxed, lty) {
            let meta = pb.ctx.alloc_assert(
                *rhs_sp,
                None,
                pb.ctx.type_check_message(lty, lty),
                AssertMeta::TYPE_CHECK,
            );
            out.push(BoogieCmd::Assert(meta, tc));
        }
        pairs.push((vname, unboxed));
    } else if let Some(TypedAssignRhs::Expr(e)) = rhs_item {
        let le = lower_rhs_with_alloc(pb, e, fuel, out);
        let coerced = pb.ctx.coerce_to_expected_sort(le, &e.ty, lty);
        check_assigned_value(pb, e, &coerced, lty, out);
        pairs.push((vname, coerced));
    } else {
        havocs.push((vname, lty.clone()));
    }
}

fn lower_assign_heap_item(
    pb: &mut ProcBuilder<'_, '_>,
    l: &TypedAssignLhs,
    unpack: TupleUnpack<'_>,
    rhs_item: Option<&TypedAssignRhs>,
    out: &mut Vec<BoogieCmd>,
) {
    let fuel = default_fuel();
    match l {
        TypedAssignLhs::Field {
            receiver,
            owner,
            field,
            ty,
            span,
            ..
        } => {
            pb.emit_wf(receiver, out);
            let lr = lower_expr(pb.ctx, receiver, &pb.env, Some(fuel.clone()));
            let lr = pb.ctx.coerce_to_ref(lr, &receiver.ty);
            let fname = pb.ctx.field_boogie_name(*owner, &receiver.ty, field);
            emit_lowered_field_write(
                pb,
                lr,
                fname,
                ty,
                |pb, out| {
                    lower_assign_single_rhs_expr(pb, ty, unpack, rhs_item, "havoc_field", out)
                },
                *span,
                Some(&fuel),
                out,
            );
        }
        TypedAssignLhs::Index {
            receiver,
            indices,
            span,
            ..
        } => {
            pb.emit_wf(receiver, out);
            for i in indices {
                pb.emit_wf(i, out);
            }
            if let Ty::Array { dims, elem, .. } = receiver.ty.unwrap_subset_base().clone() {
                emit_array_write_checks_and_update(
                    pb,
                    receiver,
                    indices,
                    dims,
                    &elem,
                    |pb, out| {
                        lower_assign_single_rhs_expr(pb, &elem, unpack, rhs_item, "havoc_elem", out)
                    },
                    *span,
                    Some(&fuel),
                    out,
                );
            } else if let Some(TypedAssignRhs::Expr(e)) = rhs_item {
                pb.emit_wf(e, out);
            }
        }
        TypedAssignLhs::Local(..) => {}
    }
}

fn lower_assign_target_loop(
    pb: &mut ProcBuilder<'_, '_>,
    lhs: &[TypedAssignLhs],
    rhs: &[TypedAssignRhs],
    unpacked_tup: Option<&(String, Span)>,
    out: &mut Vec<BoogieCmd>,
) {
    let mut pairs = Vec::new();
    let mut havocs: Vec<(String, Ty)> = Vec::new();
    for (idx, l) in lhs.iter().enumerate() {
        let unpack = TupleUnpack {
            tup: unpacked_tup,
            idx,
            lhs_len: lhs.len(),
        };
        if let TypedAssignLhs::Local(lid, _, lty, _) = l {
            let vname = pb.register_local(*lid, lty);
            lower_assign_local_item(
                pb,
                (vname, lty),
                unpack,
                rhs.get(idx),
                &mut pairs,
                &mut havocs,
                out,
            );
        } else {
            lower_assign_heap_item(pb, l, unpack, rhs.get(idx), out);
        }
    }
    if !pairs.is_empty() {
        out.push(BoogieCmd::Assign(pairs));
    }
    havoc_lhs_locals(pb, lhs.len() == 1, havocs, out);
}

fn lower_assign_stmt(
    pb: &mut ProcBuilder<'_, '_>,
    lhs: &[TypedAssignLhs],
    rhs: &[TypedAssignRhs],
    sp: Span,
    out: &mut Vec<BoogieCmd>,
) {
    let fuel = default_fuel();
    let is_tup =
        lhs.len() >= 2 && rhs.len() == 1 && matches!(rhs.first(), Some(TypedAssignRhs::Expr(_)));
    if lhs.len() >= 2 && !is_tup {
        lower_parallel_assign(pb, lhs, rhs, sp, Some(&fuel), out);
        return;
    }
    let unpacked_tup = if is_tup && let Some(TypedAssignRhs::Expr(e)) = rhs.first() {
        pb.ctx.ensure_tuple_arity(lhs.len());
        let le = lower_rhs_with_alloc(pb, e, Some(fuel), out);
        let tup_var = pb.bind_local("tup", BoogieSort::Datatype, le, out);
        Some((tup_var, e.span))
    } else {
        None
    };
    lower_assign_target_loop(pb, lhs, rhs, unpacked_tup.as_ref(), out);
    mark_lhs_defass(pb, lhs, rhs, out);
}

fn assign_lhs_ty(l: &TypedAssignLhs, prep: &PreparedLhs) -> Ty {
    match prep {
        PreparedLhs::Field { ty, .. } => ty.clone(),
        PreparedLhs::Index { elem, .. } => elem.clone(),
        PreparedLhs::Local { .. } | PreparedLhs::Other => match l {
            TypedAssignLhs::Local(_, _, ty, _)
            | TypedAssignLhs::Field { ty, .. }
            | TypedAssignLhs::Index { ty, .. } => ty.clone(),
        },
    }
}

fn emit_such_that_pre_checks(
    pb: &mut ProcBuilder<'_, '_>,
    prepared: &[PreparedLhs],
    fuel: &BoogieExpr,
    out: &mut Vec<BoogieCmd>,
) {
    for prep in prepared {
        match prep {
            PreparedLhs::Field {
                rec,
                lhs_span,
                field_bname,
                ..
            } => {
                emit_field_write_checks(pb, rec, field_bname, *lhs_span, Some(fuel), out);
            }
            PreparedLhs::Index {
                rec,
                indices,
                idx_spans,
                dims,
                rec_span,
                lhs_span,
                ..
            } => {
                emit_array_write_checks(
                    pb,
                    rec,
                    indices,
                    idx_spans,
                    *dims,
                    *rec_span,
                    *lhs_span,
                    Some(fuel),
                    out,
                );
            }
            PreparedLhs::Local { .. } | PreparedLhs::Other => {}
        }
    }
}

fn realize_such_that_heap_slot(
    pb: &mut ProcBuilder<'_, '_>,
    prefix: &str,
    ty: &Ty,
    rec: &BoogieExpr,
    field_key: BoogieExpr,
    uses_heap: bool,
    out: &mut Vec<BoogieCmd>,
) {
    let tmp = pb.ctx.fresh_var(prefix);
    pb.locals.push((tmp.clone(), pb.ctx.sort_of_ty(ty)));
    out.push(BoogieCmd::Havoc(vec![tmp.clone()]));
    let lv = BoogieExpr::var(tmp);
    assume_var_and_alloc_constraints(pb.ctx, uses_heap, &lv, ty, &pb.ctx.cur_heap, out);
    let boxed = pb.ctx.box_expr(lv, ty);
    out.push(assign_heap(&pb.ctx.cur_heap, rec.clone(), field_key, boxed));
}

fn realize_assign_such_that_targets(
    pb: &mut ProcBuilder<'_, '_>,
    prepared: &[PreparedLhs],
    lhs: &[TypedAssignLhs],
    out: &mut Vec<BoogieCmd>,
) {
    let uses_heap = method_uses_heap(pb.ctx, pb.method.id);
    let mut havocs: Vec<(String, Ty)> = Vec::new();
    let mut mutates_heap = false;
    for (idx, (prep, l)) in prepared.iter().zip(lhs.iter()).enumerate() {
        let ty = assign_lhs_ty(l, prep);
        match prep {
            PreparedLhs::Local { vname, .. } => {
                havocs.push((vname.clone(), ty));
            }
            PreparedLhs::Field {
                rec,
                field_bname,
                ty: fty,
                ..
            } => {
                realize_such_that_heap_slot(
                    pb,
                    &format!("st_field_{idx}"),
                    fty,
                    rec,
                    BoogieExpr::var(field_bname),
                    uses_heap,
                    out,
                );
                mutates_heap = true;
            }
            PreparedLhs::Index {
                rec, indices, elem, ..
            } => {
                realize_such_that_heap_slot(
                    pb,
                    &format!("st_elem_{idx}"),
                    elem,
                    rec,
                    array_index_field(indices),
                    uses_heap,
                    out,
                );
                mutates_heap = true;
            }
            PreparedLhs::Other => {}
        }
    }
    if mutates_heap {
        out.push(assume_heap_pred("$IsGoodHeap", &pb.ctx.cur_heap));
    }
    pb.havoc_locals(havocs, out);
}

fn lower_assign_such_that_stmt(
    pb: &mut ProcBuilder<'_, '_>,
    lhs: &[TypedAssignLhs],
    predicate: &TypedExpr,
    sp: Span,
    out: &mut Vec<BoogieCmd>,
) {
    let fuel = default_fuel();
    let prepared = prepare_parallel_lhs(pb, lhs, Some(&fuel), out);
    emit_such_that_pre_checks(pb, &prepared, &fuel, out);

    let uses_heap = method_uses_heap(pb.ctx, pb.method.id);
    let prev_heap = pb.ctx.cur_heap.clone();
    let mut q_heap = prev_heap.clone();
    let mut q_env = pb.env.clone();
    let mut qvars = Vec::with_capacity(lhs.len());
    let mut var_tcs = Vec::new();
    for (idx, (prep, l)) in prepared.iter().zip(lhs.iter()).enumerate() {
        let ty = assign_lhs_ty(l, prep);
        let qname = pb.ctx.fresh_var(&format!("st_lhs_{idx}"));
        let qv = BoogieExpr::var(&qname);
        if let Some(tc) = pb.ctx.type_constraint(&qv, &ty) {
            var_tcs.push(tc);
        }
        if uses_heap && let Some(ac) = pb.ctx.alloc_constraint(&qv, &ty, &prev_heap) {
            var_tcs.push(ac);
        }
        qvars.push((qname, pb.ctx.sort_of_ty(&ty)));
        match prep {
            PreparedLhs::Local { id, .. } => {
                q_env.insert(*id, qv);
                q_env.remove(&id.tracker());
            }
            PreparedLhs::Field {
                rec,
                field_bname,
                ty: fty,
                ..
            } => {
                let boxed = pb.ctx.box_expr(qv, fty);
                q_heap = BoogieExpr::app(
                    "update",
                    vec![q_heap, rec.clone(), BoogieExpr::var(field_bname), boxed],
                );
            }
            PreparedLhs::Index {
                rec, indices, elem, ..
            } => {
                let boxed = pb.ctx.box_expr(qv, elem);
                q_heap = BoogieExpr::app(
                    "update",
                    vec![q_heap, rec.clone(), array_index_field(indices), boxed],
                );
            }
            PreparedLhs::Other => {}
        }
    }

    let trivial_auto_init = matches!(predicate.kind, TypedExprKind::BoolLit(true))
        && lhs.iter().all(|l| {
            matches!(
                l,
                TypedAssignLhs::Local(_, _, ty, _) if pb.ctx.is_auto_init_ty(ty)
            )
        });
    let q_fuel = quantifier_fuel(pb.ctx, Some(&fuel)).unwrap_or_else(|| fuel.clone());
    let type_guard = var_tcs.into_iter().reduce(BoogieExpr::and);
    pb.ctx.cur_heap = q_heap;
    emit_quantified_such_that_wf(pb, predicate, &q_env, &qvars, type_guard.as_ref(), out);
    let lp_q = lower_expr(pb.ctx, predicate, &q_env, Some(q_fuel.clone()));
    pb.ctx.cur_heap = prev_heap;

    let exists_body = if let Some(tg) = type_guard {
        BoogieExpr::and(tg, lp_q)
    } else {
        lp_q
    };
    if !trivial_auto_init {
        emit_assign_such_that_exists_assert(
            pb,
            lhs,
            predicate,
            qvars,
            exists_body,
            &q_fuel,
            sp,
            out,
        );
    }
    realize_assign_such_that_targets(pb, &prepared, lhs, out);
    let fact = lower_expr(pb.ctx, predicate, &pb.env, Some(fuel));
    pb.ctx.can_call.plain_facts.push(fact.clone());
    out.push(BoogieCmd::Assume(fact));
    mark_lhs_defass(pb, lhs, &[], out);
}

#[allow(clippy::too_many_arguments)]
fn emit_assign_such_that_exists_assert(
    pb: &mut ProcBuilder<'_, '_>,
    lhs: &[TypedAssignLhs],
    predicate: &TypedExpr,
    qvars: Vec<(String, BoogieSort)>,
    exists_body: BoogieExpr,
    fuel: &BoogieExpr,
    sp: Span,
    out: &mut Vec<BoogieCmd>,
) {
    let meta = pb.ctx.alloc_assert(
        sp,
        None,
        crate::lower::expr::choice_error(pb.ctx, predicate),
        "assertion violation",
    );
    let locals: Option<Vec<VarDeclHir>> = lhs
        .iter()
        .map(|l| match l {
            TypedAssignLhs::Local(id, name, ty, span) => Some(VarDeclHir {
                id: *id,
                name: name.clone(),
                ty: ty.clone(),
                is_ghost: true,
                is_assumption: false,
                is_new: false,
                is_older: false,
                default: None,
                span: *span,
            }),
            _ => None,
        })
        .collect();
    if let Some(locals) = locals {
        let ex_assert = crate::lower::expr::build_exists_with_witness_candidates(
            pb.ctx,
            &locals,
            predicate,
            &pb.env,
            qvars,
            exists_body,
            Some(fuel),
        );
        out.push(BoogieCmd::Assert(meta, ex_assert));
    } else {
        out.push(BoogieCmd::Assert(
            meta,
            BoogieExpr::Quant {
                is_forall: false,
                vars: qvars,
                triggers: Vec::new(),
                weight: None,
                body: Box::new(exists_body),
            },
        ));
    }
}

fn collect_direct_fn_callees_expr(expr: &TypedExpr, out: &mut HashSet<DefId>) {
    let mut visitor = |e: &TypedExpr| {
        if let TypedExprKind::FunctionCall { func, .. } = &e.kind {
            out.insert(*func);
        }
        false
    };
    let _ = crate::lower::expr::expr_any(expr, &mut visitor);
}

#[allow(clippy::too_many_lines)]
fn collect_direct_fn_callees_stmt(stmt: &TypedStmt, out: &mut HashSet<DefId>) {
    match &stmt.kind {
        TypedStmtKind::VarDecl {
            init: Some(TypedVarInit::Assign(rhss)),
            ..
        }
        | TypedStmtKind::Assign { rhs: rhss, .. } => {
            for r in rhss {
                if let TypedAssignRhs::Expr(e) = r {
                    collect_direct_fn_callees_expr(e, out);
                }
            }
        }
        TypedStmtKind::VarDecl {
            init: Some(TypedVarInit::SuchThat { predicate, .. }),
            ..
        }
        | TypedStmtKind::AssignSuchThat { predicate, .. }
        | TypedStmtKind::ExprStmt(predicate)
        | TypedStmtKind::Assume {
            expr: predicate, ..
        }
        | TypedStmtKind::AssumeWf { expr: predicate }
        | TypedStmtKind::Expect {
            expr: predicate, ..
        } => {
            collect_direct_fn_callees_expr(predicate, out);
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            collect_direct_fn_callees_expr(expr, out);
            if let Some(b) = by_block {
                for s in b {
                    collect_direct_fn_callees_stmt(s, out);
                }
            }
        }
        TypedStmtKind::MethodCall {
            receiver,
            args,
            by_block,
            ..
        } => {
            if let Some(r) = receiver {
                collect_direct_fn_callees_expr(r, out);
            }
            for a in args {
                collect_direct_fn_callees_expr(a, out);
            }
            if let Some(b) = by_block {
                for s in b {
                    collect_direct_fn_callees_stmt(s, out);
                }
            }
        }
        TypedStmtKind::Block(ss) => {
            for s in ss {
                collect_direct_fn_callees_stmt(s, out);
            }
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                collect_direct_fn_callees_expr(c, out);
            }
            for s in then_branch {
                collect_direct_fn_callees_stmt(s, out);
            }
            if let Some(eb) = else_branch {
                collect_direct_fn_callees_stmt(eb, out);
            }
        }
        TypedStmtKind::While {
            cond,
            invariants,
            body,
            ..
        } => {
            if let Some(c) = cond {
                collect_direct_fn_callees_expr(c, out);
            }
            for i in invariants {
                collect_direct_fn_callees_expr(&i.expr, out);
            }
            if let Some(b) = body {
                for s in b {
                    collect_direct_fn_callees_stmt(s, out);
                }
            }
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            collect_direct_fn_callees_expr(scrutinee, out);
            for c in cases {
                for s in &c.body {
                    collect_direct_fn_callees_stmt(s, out);
                }
            }
        }
        TypedStmtKind::Forall {
            range,
            ensures,
            body,
            ..
        } => {
            if let Some(r) = range {
                collect_direct_fn_callees_expr(r, out);
            }
            for e in ensures {
                collect_direct_fn_callees_expr(e, out);
            }
            if let Some(b) = body {
                for s in b {
                    collect_direct_fn_callees_stmt(s, out);
                }
            }
        }
        TypedStmtKind::Opaque {
            modifies,
            ensures,
            body,
        } => {
            for m in modifies {
                collect_direct_fn_callees_expr(m, out);
            }
            for e in ensures {
                collect_direct_fn_callees_expr(&e.expr, out);
            }
            for s in body {
                collect_direct_fn_callees_stmt(s, out);
            }
        }
        TypedStmtKind::Return { values }
        | TypedStmtKind::Print(values)
        | TypedStmtKind::Modify { frames: values, .. }
        | TypedStmtKind::Yield(values) => {
            for v in values {
                collect_direct_fn_callees_expr(v, out);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => collect_direct_fn_callees_stmt(inner, out),
        _ => {}
    }
}

fn emit_auto_reveal_assumptions(
    ctx: &LowerCtx<'_>,
    seeds: &HashSet<DefId>,
    self_fn: Option<DefId>,
    depth_limit: usize,
    out: &mut Vec<BoogieCmd>,
) {
    if depth_limit == 0 && self_fn.is_none() {
        return;
    }
    // Breadth-first over sorted ids: the depth of each function, and so the emitted
    // assumptions and their order, must not depend on hash order.
    let mut revealed: BTreeSet<DefId> = BTreeSet::new();
    let mut frontier: VecDeque<(DefId, usize)> = VecDeque::new();
    if let Some(sid) = self_fn {
        revealed.insert(sid);
    }
    if depth_limit > 0 {
        let mut sorted_seeds: Vec<DefId> = seeds.iter().copied().collect();
        sorted_seeds.sort_unstable();
        for id in sorted_seeds {
            if let Some(f) = ctx.functions_by_id.get(&id).copied()
                && !f.is_opaque
                && revealed.insert(id)
            {
                frontier.push_back((id, 1));
            }
        }
    }
    while let Some((fid, d)) = frontier.pop_front() {
        if d >= depth_limit {
            continue;
        }
        let Some(f) = ctx.functions_by_id.get(&fid).copied() else {
            continue;
        };
        let mut next = HashSet::new();
        if let Some(b) = &f.body {
            collect_direct_fn_callees_expr(b, &mut next);
        }
        for r in &f.requires {
            collect_direct_fn_callees_expr(&r.expr, &mut next);
        }
        for e in &f.ensures {
            collect_direct_fn_callees_expr(&e.expr, &mut next);
        }
        let mut callees: Vec<DefId> = next.into_iter().collect();
        callees.sort_unstable();
        for nid in callees {
            if let Some(nf) = ctx.functions_by_id.get(&nid).copied()
                && !nf.is_opaque
                && revealed.insert(nid)
            {
                frontier.push_back((nid, d + 1));
            }
        }
    }
    for id in revealed {
        if let Some(f) = ctx.functions_by_id.get(&id).copied()
            && ctx.fn_is_reveal_guarded(f)
        {
            out.push(BoogieCmd::Assume(BoogieExpr::var(format!(
                "reveal_{}",
                f.boogie_name
            ))));
        }
    }
}

struct MethodCallSite<'a> {
    at_label: Option<&'a str>,
    method: DefId,
    owner_args: &'a [Ty],
    type_args: &'a [Ty],
    receiver: Option<&'a TypedExpr>,
    prefix_k: Option<&'a TypedExpr>,
    args: &'a [TypedExpr],
    outs: &'a [TypedAssignLhs],
    span: Span,
    has_by_block: bool,
}

struct SavedCallState {
    this: Option<BoogieExpr>,
    this_sort: Option<BoogieSort>,
    tp_tags: HashMap<u32, BoogieExpr>,
    tp_tys: HashMap<u32, Ty>,
    focal_preds: Option<(HashSet<DefId>, BoogieExpr)>,
}

fn resolve_call_prefix_k(
    pb: &mut ProcBuilder<'_, '_>,
    callee: &MethodHir,
    explicit_k: Option<&TypedExpr>,
    sp: Span,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) -> Option<(TypedExpr, BoogieExpr)> {
    let callee_is_prefix = matches!(
        callee.kind,
        bayleaf_syntax::MethodKind::GreatestLemma | bayleaf_syntax::MethodKind::LeastLemma
    );
    let is_scc_call = callee.id == pb.method.id
        || (callee.is_recursive && callee.scc_id.is_some() && callee.scc_id == pb.method.scc_id);
    let eff_prefix_k: Option<TypedExpr> = if let Some(ke) = explicit_k {
        pb.emit_wf(ke, out);
        Some(ke.clone())
    } else if is_scc_call
        && callee_is_prefix
        && let Some((_, _, caller_k_ref)) = &pb.k_param_ref
    {
        Some(TypedExpr {
            kind: TypedExprKind::Binary {
                op: bayleaf_syntax::BinOp::Sub,
                left: Box::new(caller_k_ref.clone()),
                right: Box::new(TypedExpr {
                    kind: TypedExprKind::IntLit("1".to_owned()),
                    ty: Ty::Int,
                    span: sp,
                }),
            },
            ty: Ty::Nat,
            span: sp,
        })
    } else {
        None
    };
    let ke = eff_prefix_k.as_ref()?;
    let lk = lower_expr(pb.ctx, ke, &pb.env, fuel.cloned());
    let k_tmp = pb.ctx.fresh_var("call_k");
    pb.locals.push((k_tmp.clone(), BoogieSort::Int));
    out.push(BoogieCmd::Assign(vec![(k_tmp.clone(), lk)]));
    let k_bv = BoogieExpr::var(&k_tmp);
    if !matches!(ke.ty.unwrap_subset_base(), Ty::Nat | Ty::Ordinal)
        || (explicit_k.is_some() && !matches!(ke.ty.unwrap_subset_base(), Ty::Nat))
    {
        let meta = pb.ctx.alloc_assert(
            ke.span,
            None,
            "prefix depth could not be proved to be non-negative",
            "well-formedness",
        );
        out.push(BoogieCmd::Assert(
            meta,
            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), k_bv.clone()),
        ));
    }
    let synth_k_id = LocalId(9_600_000 + callee.id.0);
    let synth_k_expr = TypedExpr {
        kind: TypedExprKind::Local(synth_k_id, "_k".to_owned()),
        ty: Ty::Nat,
        span: sp,
    };
    Some((synth_k_expr, k_bv))
}

/// The part of the caller that is lowered.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CallerPart {
    /// The body of a function, which can have co-recursive calls.
    FunctionBody,
    /// The default value of a parameter, which cannot have recursive calls.
    DefaultValue,
    /// The postcondition of a function, which can give its own result.
    Postcondition,
    Other,
}

/// The `decreases` clause of the member whose procedure is lowered.
#[derive(Debug, Clone)]
pub struct CallerMeasure {
    id: DefId,
    scc_id: Option<usize>,
    decreases: Vec<TypedDecreases>,
    reads: Vec<TypedExpr>,
    /// Without a frame for the default clause, as for a method.
    has_no_frame: bool,
    this_param: Option<bayleaf_resolve::VarDeclHir>,
    params: Vec<bayleaf_resolve::VarDeclHir>,
    env: HashMap<LocalId, BoogieExpr>,
    this: Option<(BoogieExpr, BoogieSort)>,
    /// The first part of the clause of a prefix lemma.
    prefix_k: Option<BoogieExpr>,
    is_forced: bool,
    message: &'static str,
    pub part: CallerPart,
}

impl CallerMeasure {
    fn new(
        ctx: &LowerCtx<'_>,
        (id, scc_id): (DefId, Option<usize>),
        (decreases, is_explicit): (&[TypedDecreases], bool),
        frame: Option<&[TypedExpr]>,
        this_param: Option<&bayleaf_resolve::VarDeclHir>,
        params: &[bayleaf_resolve::VarDeclHir],
        env: &HashMap<LocalId, BoogieExpr>,
    ) -> Option<Self> {
        let is_star = (decreases.iter()).any(|d| matches!(d, TypedDecreases::Star(_)));
        // A function's postcondition may mention its own result without
        // making the definition recursive. Such calls still check the
        // bound and descent, with the same-arguments exception.
        if is_star
            || (scc_id.is_none()
                && ctx
                    .functions_by_id
                    .get(&id)
                    .is_none_or(|f| f.ensures.is_empty()))
        {
            return None;
        }
        Some(Self {
            id,
            scc_id,
            decreases: decreases.to_vec(),
            reads: frame.unwrap_or_default().to_vec(),
            has_no_frame: frame.is_none(),
            this_param: this_param.cloned(),
            params: params.to_vec(),
            env: env.clone(),
            this: ctx.cur_this.clone().zip(ctx.cur_this_sort.clone()),
            prefix_k: None,
            is_forced: has_own_decreases(ctx, decreases, frame.unwrap_or_default(), params),
            message: if is_explicit {
                "decreases clause could not be proved to decrease"
            } else {
                "cannot prove termination; try supplying a decreases clause"
            },
            part: CallerPart::Other,
        })
    }

    pub(crate) const fn id(&self) -> DefId {
        self.id
    }

    /// The error for a call that does not terminate.
    pub(crate) fn message(&self) -> &'static str {
        if self.part == CallerPart::DefaultValue {
            "default-value expression is not allowed to involve recursive or mutually recursive calls"
        } else {
            self.message
        }
    }

    /// Whether a call of a member in the component `scc_id` needs a check.
    pub(crate) fn is_recursive_call(&self, scc_id: Option<usize>) -> bool {
        scc_id.is_some() && scc_id == self.scc_id
    }

    /// Whether the check stays an obligation if the call is in a copy of a refined declaration.
    pub(crate) const fn is_forced(&self) -> bool {
        self.is_forced
    }

    /// The clause in the heap `heap`.
    pub(crate) fn lower(
        &self,
        ctx: &mut LowerCtx<'_>,
        heap: BoogieExpr,
    ) -> (Vec<BoogieExpr>, Vec<Ty>) {
        let (this, this_sort) = self.this.clone().unzip();
        let prev_this = std::mem::replace(&mut ctx.cur_this, this);
        let prev_this_sort = std::mem::replace(&mut ctx.cur_this_sort, this_sort);
        let prev_heap = std::mem::replace(&mut ctx.cur_heap, heap);
        let (mut exprs, mut tys) = if self.decreases.is_empty() {
            default_decreases_for_member(
                ctx,
                &self.reads,
                self.has_no_frame,
                self.this_param.as_ref(),
                &self.params,
                &self.env,
            )
        } else {
            lower_decreases_exprs(ctx, &self.decreases, &self.env, Some(&default_fuel()))
        };
        if let Some(k) = &self.prefix_k {
            exprs.insert(0, k.clone());
            tys.insert(0, Ty::Nat);
        }
        ctx.cur_this = prev_this;
        ctx.cur_this_sort = prev_this_sort;
        ctx.cur_heap = prev_heap;
        (exprs, tys)
    }

    /// Default decreases components for parameters follow the optional prefix,
    /// reads set and receiver. Walk from the end to skip these synthetic slots.
    fn component_span(&self, ctx: &LowerCtx<'_>, k: usize, arity: usize) -> Option<Span> {
        if !self.decreases.is_empty() {
            let index = k.checked_sub(usize::from(self.prefix_k.is_some()))?;
            return match self.decreases.get(index)? {
                TypedDecreases::Expr(expr) => Some(
                    ctx.prog
                        .program
                        .decreases_tokens
                        .get(&expr.span)
                        .copied()
                        .unwrap_or(expr.span),
                ),
                TypedDecreases::Star(_) => None,
            };
        }
        self.params
            .iter()
            .rev()
            .filter(|p| is_default_decreases_ty(ctx, &p.ty))
            .nth(arity - 1 - k)
            .map(|p| p.span)
    }

    pub(super) fn check_termination(
        &self,
        ctx: &LowerCtx<'_>,
        at: Span,
        new: (&[BoogieExpr], &[Ty]),
        old: (&[BoogieExpr], &[Ty]),
        own_result: Option<&BoogieExpr>,
        out: &mut Vec<WfItem>,
    ) {
        let (bounds, descent) = call_checks(ctx, new, old);
        let mut check = |clause, message, condition| {
            let goal = if let Some(value) = own_result {
                BoogieExpr::or(value.clone(), condition)
            } else {
                condition
            };
            let site = TerminationSite {
                call: at,
                clause,
                message,
                forced: self.is_forced(),
            };
            out.push(WfItem::Termination(site, goal));
        };
        for (k, message, bound) in bounds {
            check(self.component_span(ctx, k, old.0.len()), message, bound);
        }
        check(None, self.message().to_owned(), descent);
    }

    /// Whether the call of the function `callee` gives the result of the function whose
    /// postcondition is lowered.
    pub(crate) fn own_result(
        &self,
        ctx: &LowerCtx<'_>,
        callee: &FunctionHir,
        args: &HashMap<LocalId, BoogieExpr>,
    ) -> Option<BoogieExpr> {
        if self.part != CallerPart::Postcondition || callee.id != self.id {
            return None;
        }
        let mut same = BoogieExpr::BoolLit(true);
        for p in callee.this_param.iter().chain(&callee.params) {
            let (arg, param) = (args.get(&p.id)?, self.env.get(&p.id)?);
            same = BoogieExpr::and(same, ctx.eq_expr(arg.clone(), param.clone(), &p.ty));
        }
        Some(same)
    }
}

/// Whether no part of the `decreases` clause comes from a refined module. Dafny then proves again
/// that inherited calls terminate. Without a clause, the parameters are the clause, and a refining
/// member takes them from the refined member.
pub(crate) fn has_own_decreases(
    ctx: &LowerCtx<'_>,
    decreases: &[TypedDecreases],
    reads: &[TypedExpr],
    params: &[bayleaf_resolve::VarDeclHir],
) -> bool {
    if decreases.is_empty() {
        return reads.is_empty() && !params.iter().any(|p| is_default_decreases_ty(ctx, &p.ty));
    }
    decreases.iter().all(|d| match d {
        TypedDecreases::Expr(e) => !e.span.is_copy(),
        TypedDecreases::Star(span) => !span.is_copy(),
    })
}

/// Checks the default values of the fields of a constructor.
pub fn emit_ctor_defaults_wf(
    ctx: &mut LowerCtx<'_>,
    dt: &bayleaf_resolve::DatatypeHir,
    ctor: &bayleaf_resolve::DatatypeCtorHir,
) {
    let has_default = ctor.params.iter().any(|p| p.default.is_some());
    let is_included = (ctx.prog.program.included_files).contains(&dt.span.file.source());
    if !has_default || (is_included && !ctx.opts.verify_included_files) {
        return;
    }
    ctx.has_call = false;
    let saved_tags = ctx.active_type_param_tags.clone();
    let saved_heap_in_scope = ctx.heap_in_scope;
    let mut params = Vec::new();
    let mut body = Vec::new();
    for (i, tp) in dt.type_params.iter().enumerate() {
        let tag = format!("$ty_{i}");
        ctx.active_type_param_tags
            .insert(tp.id, BoogieExpr::var(&tag));
        params.push((tag, BoogieSort::Int));
    }
    ctx.heap_in_scope = (ctor.params.iter().filter_map(|p| p.default.as_deref()))
        .any(|e| super::decls::expr_uses_heap(e, &ctx.heap_funcs, &ctx.heap_methods));
    if ctx.heap_in_scope {
        params.push(("$Heap".to_owned(), BoogieSort::Heap));
        body.push(assume_heap_pred("$IsGoodHeap", &BoogieExpr::var("$Heap")));
    }
    let mut env = HashMap::new();
    for field in &ctor.params {
        let name = format!("v_{}", field.id.0);
        params.push((name.clone(), ctx.sort_of_ty(&field.ty)));
        assume_var_constraints(ctx, &BoogieExpr::var(&name), &field.ty, &mut body);
        env.insert(field.id, BoogieExpr::var(name));
    }
    let scc_id = ctx.prog.program.datatype_sccs.get(&dt.id).copied();
    ctx.caller = CallerMeasure::new(ctx, (dt.id, scc_id), (&[], true), None, None, &[], &env)
        .map(std::rc::Rc::new);
    let reads_frames = ctx.cur_reads_frames.replace(Rc::default());
    if ctx.auto_reveal_opacity {
        let mut seeds = HashSet::new();
        for value in ctor.params.iter().filter_map(|p| p.default.as_deref()) {
            collect_direct_fn_callees_expr(value, &mut seeds);
        }
        emit_auto_reveal_assumptions(ctx, &seeds, None, 1, &mut body);
    }
    let values = (ctor.params.iter()).filter_map(|p| Some((p.default.as_deref()?, &p.ty)));
    check_default_values(ctx, values, &env, None, &mut body);
    ctx.cur_reads_frames = reads_frames;
    ctx.caller = None;
    ctx.contains_hide = false;
    ctx.active_type_param_tags = saved_tags;
    ctx.heap_in_scope = saved_heap_in_scope;
    if ctx.has_call || body.iter().any(cmd_has_assert) {
        let name = format!("{}.{}", dt.name, ctor.name);
        ctx.push_proc(BoogieProc {
            name: format!("CheckWellformed$${}.{}", dt.boogie_name, ctor.name),
            verbose_name: format!("{name} (well-formedness)"),
            member_name: name,
            kind: "well-formedness",
            file_id: dt.span.file,
            is_included,
            arithmetic_solver: ctx.arithmetic_solver(&dt.module_path),
            resource_limit: None,
            isolate_assertions: false,
            time_limit: None,
            span: ctor.span,
            params,
            locals: Vec::new(),
            body,
            has_call: ctx.has_call,
            proof_deps: Vec::new(),
            is_method_or_ctor: false,
            body_start: ctor.span,
        });
    }
    ctx.has_call = false;
}

/// The default values of the parameters, with the types of the parameters.
fn default_values(params: &[VarDeclHir]) -> impl Iterator<Item = (&TypedExpr, &Ty)> {
    (params.iter()).filter_map(|p| Some((p.default.as_deref()?, &p.ty)))
}

/// Checks default values. As in Dafny, a call that uses a default value does not check it again.
fn check_default_values<'e>(
    ctx: &mut LowerCtx<'_>,
    values: impl Iterator<Item = (&'e TypedExpr, &'e Ty)>,
    env: &HashMap<LocalId, BoogieExpr>,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) {
    ctx.set_caller_part(CallerPart::DefaultValue);
    for (value, ty) in values {
        let mut checks = Vec::new();
        wf_expr(ctx, value, env, fuel, &mut checks);
        let lowered = lower_expr(ctx, value, env, fuel.cloned());
        crate::lower::expr::wf_default_value_type(ctx, value, &lowered, ty, &mut checks);
        emit_wf_cmds(ctx, checks, out);
    }
    ctx.set_caller_part(CallerPart::Other);
}

/// The measure of `callee` for the arguments in `args`. Its receiver is the current `this`.
fn callee_measure(
    ctx: &mut LowerCtx<'_>,
    callee: &MethodHir,
    args: &HashMap<LocalId, BoogieExpr>,
    prefix_k: Option<&BoogieExpr>,
) -> (Vec<BoogieExpr>, Vec<Ty>) {
    let (mut exprs, mut tys) = if callee.decreases.is_empty() {
        let this_param = callee.this_param.as_ref();
        default_decreases_for_member(ctx, &[], true, this_param, &callee.params, args)
    } else {
        lower_decreases_exprs(ctx, &callee.decreases, args, Some(&default_fuel()))
    };
    if let Some(k) = prefix_k {
        exprs.insert(0, k.clone());
        tys.insert(0, Ty::Nat);
    }
    (exprs, tys)
}

/// The termination condition of a call of `callee`, if the call is in a cycle. The receiver of
/// the call is the current `this`.
pub(crate) fn method_call_termination(
    ctx: &mut LowerCtx<'_>,
    callee: &MethodHir,
    args: &HashMap<LocalId, BoogieExpr>,
    prefix_k: Option<&BoogieExpr>,
    at: Span,
    out: &mut Vec<WfItem>,
) {
    let Some(measure) = (ctx.caller.clone()).filter(|c| c.is_recursive_call(callee.scc_id)) else {
        return;
    };
    if measure.part == CallerPart::DefaultValue {
        let site = TerminationSite {
            call: at,
            clause: None,
            message: measure.message().to_owned(),
            forced: measure.is_forced(),
        };
        out.push(WfItem::Termination(site, BoogieExpr::BoolLit(false)));
        return;
    }
    let (new, new_tys) = callee_measure(ctx, callee, args, prefix_k);
    let entry_heap = ctx.old_heap.clone();
    let (old, old_tys) = measure.lower(ctx, entry_heap);
    measure.check_termination(ctx, at, (&new, &new_tys), (&old, &old_tys), None, out);
}

fn check_recursive_call_decreases(
    ctx: &mut LowerCtx<'_>,
    callee: &MethodHir,
    c_env: &HashMap<LocalId, BoogieExpr>,
    prefix_k: Option<&BoogieExpr>,
    sp: Span,
    out: &mut Vec<BoogieCmd>,
) {
    let mut checks = Vec::new();
    method_call_termination(ctx, callee, c_env, prefix_k, sp, &mut checks);
    emit_wf_cmds(ctx, checks, out);
}

/// The condition that `value`, a receiver of type `ty`, is a value of the type that declares the
/// method. The static type gives the dynamic type, so only null is of interest.
fn receiver_condition(
    ctx: &LowerCtx<'_>,
    value: &BoogieExpr,
    ty: &Ty,
    this_ty: &Ty,
) -> Option<BoogieExpr> {
    if ctx.is_ref_ty(ty) {
        return Some(BoogieExpr::neq(value.clone(), BoogieExpr::var("null")));
    }
    if ctx.mentions_reference(this_ty, 0) {
        return None;
    }
    ctx.type_constraint(value, this_ty)
}

fn bind_method_call_this_and_args(
    pb: &mut ProcBuilder<'_, '_>,
    callee: &MethodHir,
    site: &MethodCallSite<'_>,
    out: &mut Vec<BoogieCmd>,
) -> (
    HashMap<LocalId, BoogieExpr>,
    Option<BoogieExpr>,
    Option<BoogieSort>,
) {
    let fuel = Some(default_fuel());
    let mut c_env = HashMap::new();
    let mut arg_binds = Vec::new();
    let prev_this = pb.ctx.cur_this.clone();
    let prev_this_sort = pb.ctx.cur_this_sort.clone();
    let mut next_this = None;
    let mut next_this_sort = None;
    if let Some(r) = site.receiver {
        let lr = lower_expr(pb.ctx, r, &pb.env, fuel.clone());
        if let Some(tp) = &callee.this_param {
            if let Some(tc) = receiver_condition(pb.ctx, &lr, &r.ty, &tp.ty) {
                let meta = pb.ctx.alloc_assert(
                    r.span,
                    None,
                    "target object could not be proved to be non-null",
                    "well-formedness",
                );
                out.push(BoogieCmd::Assert(meta, tc));
            }
            if pb.ctx.heap_in_scope
                && matches!(callee.kind, bayleaf_syntax::MethodKind::TwostateLemma)
                && !pb.ctx.is_no_references_ty(&r.ty)
            {
                let old_h = pb.ctx.old_heap.clone();
                let old_alloc =
                    crate::lower::expr::lower_allocated_val(pb.ctx, lr.clone(), &r.ty, &old_h);
                let meta = pb.ctx.alloc_assert(
                    r.span,
                    None,
                    "receiver could not be proved to be allocated in the two-state lemma's previous state",
                    "well-formedness",
                );
                out.push(BoogieCmd::Assert(meta, old_alloc));
            }
            let coerced = pb.ctx.coerce_to_expected_sort(lr, &r.ty, &tp.ty);
            let this_tmp = pb.ctx.fresh_var("call_this");
            let this_sort = pb.ctx.sort_of_ty(&tp.ty);
            pb.locals.push((this_tmp.clone(), this_sort.clone()));
            arg_binds.push((this_tmp.clone(), coerced));
            c_env.insert(tp.id, BoogieExpr::var(&this_tmp));
            next_this = Some(BoogieExpr::var(this_tmp));
            next_this_sort = Some(this_sort);
        }
    } else if let Some(tp) = &callee.this_param
        && let Some(t_e) = prev_this.clone()
    {
        let coerced_t = pb.method.this_param.as_ref().map_or_else(
            || t_e.clone(),
            |caller_tp| {
                pb.ctx
                    .coerce_to_expected_sort(t_e.clone(), &caller_tp.ty, &tp.ty)
            },
        );
        c_env.insert(tp.id, coerced_t.clone());
        next_this = Some(coerced_t);
        next_this_sort = Some(pb.ctx.sort_of_ty(&tp.ty));
    }
    let caller_uses_heap = method_uses_heap(pb.ctx, pb.method.id);
    let mapping = pb.ctx.call_type_args(
        callee.enclosing_datatype,
        site.owner_args,
        &callee.type_params,
        site.type_args,
    );
    for (idx, p) in callee.params.iter().enumerate() {
        bind_method_call_arg(
            pb,
            callee.kind,
            p,
            site.args.get(idx),
            &mapping,
            caller_uses_heap,
            fuel.as_ref(),
            &mut arg_binds,
            &mut c_env,
            out,
        );
    }
    if next_this.is_some() {
        pb.ctx.cur_this = next_this;
        pb.ctx.cur_this_sort = next_this_sort;
    }
    if !arg_binds.is_empty() {
        out.push(BoogieCmd::Assign(arg_binds));
    }
    (c_env, prev_this, prev_this_sort)
}

#[allow(clippy::too_many_arguments)]
fn bind_method_call_arg(
    pb: &mut ProcBuilder<'_, '_>,
    callee_kind: bayleaf_syntax::MethodKind,
    p: &VarDeclHir,
    arg: Option<&TypedExpr>,
    type_args: &[(u32, Ty)],
    caller_uses_heap: bool,
    fuel: Option<&BoogieExpr>,
    arg_binds: &mut Vec<(String, BoogieExpr)>,
    c_env: &mut HashMap<LocalId, BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) {
    if let Some(a) = arg {
        let la = lower_expr(pb.ctx, a, &pb.env, fuel.cloned());
        if pb.ctx.heap_in_scope
            && matches!(callee_kind, bayleaf_syntax::MethodKind::TwostateLemma)
            && !p.is_new
            && !pb.ctx.is_no_references_ty(&p.ty)
            && !pb.ctx.is_no_references_ty(&a.ty)
        {
            let old_h = pb.ctx.old_heap.clone();
            let old_alloc =
                crate::lower::expr::lower_allocated_val(pb.ctx, la.clone(), &a.ty, &old_h);
            let meta = pb.ctx.alloc_assert(
                a.span,
                Some(p.span),
                format!(
                    "argument for parameter '{}' could not be proved to be allocated in the two-state lemma's previous state",
                    p.name
                ),
                "well-formedness",
            );
            out.push(BoogieCmd::Assert(meta, old_alloc));
        }
        pb.check_argument_type(&la, a, p, type_args, out);
        let coerced = pb.ctx.coerce_to_expected_sort(la, &a.ty, &p.ty);
        let in_tmp = pb.ctx.fresh_var("call_arg");
        pb.locals.push((in_tmp.clone(), pb.ctx.sort_of_ty(&p.ty)));
        arg_binds.push((in_tmp.clone(), coerced));
        c_env.insert(p.id, BoogieExpr::var(in_tmp));
    } else {
        let in_tmp = pb.ctx.fresh_var("call_arg");
        pb.locals.push((in_tmp.clone(), pb.ctx.sort_of_ty(&p.ty)));
        out.push(BoogieCmd::Havoc(vec![in_tmp.clone()]));
        assume_var_and_alloc_constraints(
            pb.ctx,
            caller_uses_heap,
            &BoogieExpr::var(&in_tmp),
            &p.ty,
            &pb.ctx.cur_heap,
            out,
        );
        c_env.insert(p.id, BoogieExpr::var(in_tmp));
    }
}

/// As in Dafny, a `hide` statement in the called method, and not one in the caller, decides if the
/// check of a precondition has the bodies of its predicates.
fn lower_call_requires(
    ctx: &mut LowerCtx<'_>,
    callee: &MethodHir,
    requires: &TypedExpr,
    env: &HashMap<LocalId, BoogieExpr>,
) -> BoogieExpr {
    let is_hidden = method_contains_hide(callee);
    let of_caller = std::mem::replace(&mut ctx.contains_hide, is_hidden);
    let check = lower_assert_expr(ctx, requires, env, Some(default_fuel()));
    ctx.contains_hide = of_caller;
    check
}

fn assert_call_requires(
    ctx: &mut LowerCtx<'_>,
    callee: &MethodHir,
    c_env: &HashMap<LocalId, BoogieExpr>,
    call_k_callee_expr: Option<&(TypedExpr, BoogieExpr)>,
    sp: Span,
    has_by_block: bool,
    out: &mut Vec<BoogieCmd>,
) {
    for req in &callee.requires {
        let eff_req = if callee.kind == bayleaf_syntax::MethodKind::LeastLemma
            && let Some((sk_expr, _)) = call_k_callee_expr
        {
            crate::lower::coinduction::rewrite_least_focal(ctx, &req.expr, sk_expr)
        } else {
            req.expr.clone()
        };
        let cond = lower_call_requires(ctx, callee, &eff_req, c_env);
        let is_forced = ctx.is_refining_callee(callee, sp);
        let is_plain = (ctx.reachability.as_ref()).is_some_and(|r| !r.inline.contains(&callee.id));
        let error = GoalError {
            at: Some(sp),
            message: "a precondition for this call could not be proved",
            kind: if is_plain {
                CALL_PRECONDITION
            } else {
                "precondition violation"
            },
        };
        let goal = split_goal(ctx, &req.expr, cond).with_error(req.error_message.as_deref());
        let req_count = callee.requires.len();
        let req_tid = ctx.track_proof_deps.then(|| {
            ctx.alloc_proof_dep(
                sp,
                ProofDepKind::CallRequires {
                    call_span: sp,
                    requires_span: req.span,
                    req_count,
                    has_by_block,
                },
                true,
            )
        });
        goal.emit(ctx, &error, out, |meta| {
            meta.is_forced = is_forced;
            meta.track_id.clone_from(&req_tid);
        });
    }
}

#[allow(clippy::too_many_lines)]
fn bind_method_call_inputs(
    pb: &mut ProcBuilder<'_, '_>,
    callee: &MethodHir,
    site: &MethodCallSite<'_>,
    call_k_callee_expr: Option<&(TypedExpr, BoogieExpr)>,
    out: &mut Vec<BoogieCmd>,
) -> (HashMap<LocalId, BoogieExpr>, SavedCallState) {
    if let Some(r) = site.receiver {
        pb.emit_wf(r, out);
    }
    for (i, a) in site.args.iter().enumerate() {
        if !(callee.params.get(i)).is_some_and(|p| p.is_default_argument(a)) {
            pb.emit_wf(a, out);
        }
    }
    let owner_tags =
        pb.ctx
            .owner_tag_args(callee.enclosing_datatype, callee.is_static, site.owner_args);
    let class_tags = if callee.is_static {
        Vec::new()
    } else {
        (pb.ctx).class_tag_args(callee.enclosing_datatype, site.owner_args)
    };
    let (mut c_env, prev_this, prev_this_sort) =
        bind_method_call_this_and_args(pb, callee, site, out);
    let prev_tp_tags = pb.ctx.active_type_param_tags.clone();
    let prev_tp_tys = pb.ctx.active_type_param_tys.clone();
    let prev_focal_preds = pb.ctx.focal_body_preds.take();
    let bound_tp_tags: Vec<(u32, BoogieExpr, Ty)> = callee
        .type_params
        .iter()
        .enumerate()
        .map(|(i, tp)| {
            let ta = site.type_args.get(i).cloned().unwrap_or(Ty::Int);
            (tp.id, pb.ctx.type_tag_expr(&ta), ta)
        })
        .collect();
    pb.ctx
        .bind_owner_tags(callee.enclosing_datatype, owner_tags);
    pb.ctx.bind_class_tags(class_tags);
    for (tp_id, tag, arg) in bound_tp_tags {
        pb.ctx.active_type_param_tags.insert(tp_id, tag);
        pb.ctx.active_type_param_tys.insert(tp_id, arg);
    }
    if let Some((_, k_bv)) = call_k_callee_expr {
        let synth_k_id = LocalId(9_600_000 + callee.id.0);
        c_env.insert(synth_k_id, k_bv.clone());
    }
    assert_call_requires(
        pb.ctx,
        callee,
        &c_env,
        call_k_callee_expr,
        site.span,
        site.has_by_block,
        out,
    );
    let saved = SavedCallState {
        this: prev_this,
        this_sort: prev_this_sort,
        tp_tags: prev_tp_tags,
        tp_tys: prev_tp_tys,
        focal_preds: prev_focal_preds,
    };
    let prefix_k = call_k_callee_expr.map(|(_, k)| k);
    check_recursive_call_decreases(pb.ctx, callee, &c_env, prefix_k, site.span, out);
    (c_env, saved)
}

/// The current frame permits a change of each object in `item`, a part of a `modifies` clause.
fn frame_item_modifiable(
    pb: &mut ProcBuilder<'_, '_>,
    item: FrameItem,
    fuel: Option<&BoogieExpr>,
) -> BoogieExpr {
    let FrameItem {
        value: item,
        ty,
        field,
    } = item;
    let ty = &ty;
    let target = field
        .as_deref()
        .map_or(FrameTarget::WholeObject, FrameTarget::Field);
    match ty.unwrap_subset_base() {
        Ty::Set(_) | Ty::ISet(_) => {
            let o = BoogieExpr::var("$o");
            let mem = BoogieExpr::Select(
                Box::new(item),
                Box::new(BoogieExpr::app("Box_Ref", vec![o.clone()])),
            );
            let mod_o = obj_modifiable(pb, &o, target, fuel);
            BoogieExpr::forall(
                vec![("$o".to_owned(), BoogieSort::Ref)],
                vec![vec![mem.clone()]],
                None,
                BoogieExpr::implies(
                    BoogieExpr::and(mem, BoogieExpr::neq(o, BoogieExpr::var("null"))),
                    mod_o,
                ),
            )
        }
        Ty::MultiSet(_) => {
            let o = BoogieExpr::var("$o");
            let count = BoogieExpr::Select(
                Box::new(item),
                Box::new(BoogieExpr::app("Box_Ref", vec![o.clone()])),
            );
            let mem = BoogieExpr::bin(BBinOp::Lt, BoogieExpr::int(0), count.clone());
            let mod_o = obj_modifiable(pb, &o, target, fuel);
            BoogieExpr::forall(
                vec![("$o".to_owned(), BoogieSort::Ref)],
                vec![vec![count]],
                None,
                BoogieExpr::implies(
                    BoogieExpr::and(mem, BoogieExpr::neq(o, BoogieExpr::var("null"))),
                    mod_o,
                ),
            )
        }
        Ty::Seq(_) => {
            let i = BoogieExpr::var("$i");
            let elem = BoogieExpr::app(
                "Unbox_Ref",
                vec![BoogieExpr::app("Seq#Index", vec![item.clone(), i.clone()])],
            );
            let bounds = BoogieExpr::and(
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), i.clone()),
                BoogieExpr::bin(BBinOp::Lt, i, BoogieExpr::app("Seq#Length", vec![item])),
            );
            let mod_e = obj_modifiable(pb, &elem, target, fuel);
            BoogieExpr::forall(
                vec![("$i".to_owned(), BoogieSort::Int)],
                vec![vec![elem.clone()]],
                None,
                BoogieExpr::implies(
                    BoogieExpr::and(bounds, BoogieExpr::neq(elem, BoogieExpr::var("null"))),
                    mod_e,
                ),
            )
        }
        _ => {
            let lref = pb.ctx.coerce_to_ref(item, ty);
            BoogieExpr::or(
                BoogieExpr::eq(lref.clone(), BoogieExpr::var("null")),
                obj_modifiable(pb, &lref, target, fuel),
            )
        }
    }
}

fn assert_callee_modifies(
    pb: &mut ProcBuilder<'_, '_>,
    callee: &MethodHir,
    c_env: &HashMap<LocalId, BoogieExpr>,
    saved: &SavedCallState,
    fuel: Option<&BoogieExpr>,
    sp: Span,
    out: &mut Vec<BoogieCmd>,
) {
    // A single source clause can expand into multiple frame expressions
    // (for example, the implicit frame of MoveNext). Its subset check
    // requires every component, in a single assertion batch.
    for frame in callee.modifies.chunk_by(|a, b| a.span == b.span) {
        let mut condition = BoogieExpr::BoolLit(true);
        for me in frame {
            let (value, ty) = lower_frame_expr(pb.ctx, me, c_env, fuel.cloned());
            let item = FrameItem {
                value,
                ty,
                field: frame_field(pb.ctx, callee.enclosing_datatype, me),
            };
            let callee_this = pb.ctx.cur_this.clone();
            let callee_this_sort = pb.ctx.cur_this_sort.clone();
            pb.ctx.cur_this.clone_from(&saved.this);
            pb.ctx.cur_this_sort.clone_from(&saved.this_sort);
            let cond = frame_item_modifiable(pb, item, fuel);
            pb.ctx.cur_this = callee_this;
            pb.ctx.cur_this_sort = callee_this_sort;
            condition = BoogieExpr::and(condition, cond);
        }
        let meta = pb.ctx.alloc_assert(
            sp,
            frame.first().map(|me| me.span),
            CALL_FRAME_ERROR,
            "modifies violation",
        );
        out.push(BoogieCmd::Assert(meta, condition));
    }
}

/// A method with a `reads` clause can call only methods that read no more than this clause.
fn check_callee_reads(
    pb: &mut ProcBuilder<'_, '_>,
    callee: &MethodHir,
    c_env: &HashMap<LocalId, BoogieExpr>,
    sp: Span,
    out: &mut Vec<BoogieCmd>,
) {
    if pb.ctx.cur_reads_frames.is_none() || is_lemma_kind(callee.kind) {
        return;
    }
    let owner = callee.enclosing_datatype;
    let frame = (callee.has_explicit_reads && !callee.reads_star)
        .then(|| ReadsFrame::new(pb.ctx, &callee.reads, owner, c_env, None));
    let message = "insufficient reads clause to call";
    let check = check_callee_frame(pb.ctx, sp, message, frame.as_ref());
    emit_wf_cmds(pb.ctx, check.into_iter().collect(), out);
}

fn is_lemma_kind(kind: bayleaf_syntax::MethodKind) -> bool {
    matches!(
        kind,
        bayleaf_syntax::MethodKind::Lemma
            | bayleaf_syntax::MethodKind::TwostateLemma
            | bayleaf_syntax::MethodKind::LeastLemma
            | bayleaf_syntax::MethodKind::GreatestLemma
    )
}

fn prepare_and_havoc_call_heap(
    pb: &mut ProcBuilder<'_, '_>,
    callee: &MethodHir,
    c_env: &HashMap<LocalId, BoogieExpr>,
    saved: &SavedCallState,
    sp: Span,
    out: &mut Vec<BoogieCmd>,
    heap_post: &mut Vec<BoogieCmd>,
) -> Option<BoogieExpr> {
    let this_uses_heap = method_uses_heap(pb.ctx, pb.method.id);
    let advances_heap =
        !is_lemma_kind(callee.kind) && (method_uses_heap(pb.ctx, callee.id) || !callee.is_ghost);
    if !(this_uses_heap && advances_heap) {
        return None;
    }
    let fuel = Some(default_fuel());
    let heap = pb.ctx.cur_heap.clone();
    let pre_h_e = BoogieExpr::var(pb.bind_local("call_h", BoogieSort::Heap, heap, out));
    assert_callee_modifies(pb, callee, c_env, saved, fuel.as_ref(), sp, out);
    havoc_call_heap(pb, &pre_h_e, out);
    out.push(assume_heap_pred("$IsHeapAnchor", &pb.ctx.cur_heap));
    let cur_h = pb.ctx.cur_heap.clone();
    let fields = fields_in_modifies(pb.ctx, callee);
    let o = BoogieExpr::var("$o");
    let is_in_frame = |target: FrameTarget<'_>| {
        let frames = frames_with(pb.ctx, callee, target);
        obj_in_frame_expr(pb.ctx, &o, &frames, c_env, pre_h_e.clone(), fuel.as_ref())
    };
    // Build the frame from the captured inputs before binding results.
    // The call procedure puts its frame and heap succession clauses after
    // the user's ensures, before any result is written back to the caller.
    assume_frame_preservation(&pre_h_e, &cur_h, &fields, is_in_frame, heap_post);
    if callee.is_ghost && !callee.modifies.is_empty() {
        assume_only_ghost_fields_change(&pre_h_e, &cur_h, heap_post);
    }
    heap_post.push(BoogieCmd::Assume(BoogieExpr::and(
        BoogieExpr::app("$IsGoodHeap", vec![pb.ctx.cur_heap.clone()]),
        BoogieExpr::app("$HeapSucc", vec![pre_h_e.clone(), pb.ctx.cur_heap.clone()]),
    )));
    Some(std::mem::replace(&mut pb.ctx.old_heap, pre_h_e))
}

/// A result of a call that is assigned after the postconditions of the call are assumed.
struct CallOutWrite {
    result: String,
    result_ty: Ty,
    lhs: PreparedLhs,
    lhs_ty: Ty,
    span: Span,
}

/// Binds the results of a call. A result has the type that the callee declares for it, and not the
/// type of the variable that receives it. If the two are different, the result goes to a temporary
/// variable, and [`write_call_outs`] checks it against the type of the target.
fn bind_call_out_vars(
    pb: &mut ProcBuilder<'_, '_>,
    callee: &MethodHir,
    site: &MethodCallSite<'_>,
    prepared_outs: &[PreparedLhs],
    c_env: &mut HashMap<LocalId, BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) -> Vec<CallOutWrite> {
    let type_args = pb.ctx.call_type_args(
        callee.enclosing_datatype,
        site.owner_args,
        &callee.type_params,
        site.type_args,
    );
    let mut out_vars = Vec::new();
    let mut writes = Vec::new();
    for (idx, r) in callee.returns.iter().enumerate() {
        let result_ty = r.ty.substitute_params(&type_args);
        let lhs = prepared_outs
            .get(idx)
            .filter(|l| !matches!(l, PreparedLhs::Other));
        let result = match (lhs, site.outs.get(idx)) {
            (Some(PreparedLhs::Local { vname, .. }), Some(target)) if *target.ty() == result_ty => {
                vname.clone()
            }
            (lhs, target) => {
                let tmp = pb.ctx.fresh_var("call_out");
                pb.locals.push((tmp.clone(), pb.ctx.sort_of_ty(&result_ty)));
                if let (Some(lhs), Some(target)) = (lhs, target) {
                    writes.push(CallOutWrite {
                        result: tmp.clone(),
                        result_ty: result_ty.clone(),
                        lhs: lhs.clone(),
                        lhs_ty: target.ty().clone(),
                        span: target.span(),
                    });
                }
                tmp
            }
        };
        c_env.insert(
            r.id,
            pb.ctx
                .coerce_to_expected_sort(BoogieExpr::var(&result), &result_ty, &r.ty),
        );
        out_vars.push((result, result_ty));
    }
    pb.havoc_locals(out_vars, out);
    writes
}

fn write_call_outs(
    pb: &mut ProcBuilder<'_, '_>,
    writes: Vec<CallOutWrite>,
    fuel: &BoogieExpr,
    out: &mut Vec<BoogieCmd>,
) {
    let mut checked = Vec::with_capacity(writes.len());
    for w in writes {
        let lv = pb
            .ctx
            .coerce_to_expected_sort(BoogieExpr::var(w.result), &w.result_ty, &w.lhs_ty);
        if let Some(tc) = (pb.ctx).assert_type_constraint(&lv, &w.result_ty, &w.lhs_ty, true) {
            let meta = pb.ctx.alloc_assert(
                w.span,
                None,
                pb.ctx.type_check_message(&w.result_ty, &w.lhs_ty),
                AssertMeta::TYPE_CHECK,
            );
            out.push(BoogieCmd::Assert(meta, tc));
        }
        checked.push((lv, w.lhs));
    }
    for (lv, prep_lhs) in checked {
        match prep_lhs {
            PreparedLhs::Field {
                rec,
                field_bname,
                ty,
                lhs_span,
            } => {
                emit_lowered_field_write(
                    pb,
                    rec,
                    field_bname,
                    &ty,
                    |_, _| lv,
                    lhs_span,
                    Some(fuel),
                    out,
                );
            }
            PreparedLhs::Index {
                rec,
                indices,
                idx_spans,
                dims,
                elem,
                rec_span,
                lhs_span,
            } => {
                emit_lowered_array_write(
                    pb,
                    rec,
                    &indices,
                    &idx_spans,
                    dims,
                    &elem,
                    |_, _| lv,
                    rec_span,
                    lhs_span,
                    Some(fuel),
                    out,
                );
            }
            PreparedLhs::Local { vname, .. } => {
                out.push(BoogieCmd::Assign(vec![(vname, lv)]));
            }
            PreparedLhs::Other => {}
        }
    }
}

fn lower_method_call_stmt(
    pb: &mut ProcBuilder<'_, '_>,
    site: &MethodCallSite<'_>,
    out: &mut Vec<BoogieCmd>,
) {
    let Some(callee) = pb.ctx.methods_by_id.get(&site.method).copied() else {
        return;
    };
    let callee_is_ghost = callee.is_ghost
        || matches!(
            callee.kind,
            bayleaf_syntax::MethodKind::Lemma
                | bayleaf_syntax::MethodKind::TwostateLemma
                | bayleaf_syntax::MethodKind::LeastLemma
                | bayleaf_syntax::MethodKind::GreatestLemma
        );
    pb.ctx.has_call = true;
    let fuel = default_fuel();
    let call_k_callee_expr =
        resolve_call_prefix_k(pb, callee, site.prefix_k, site.span, Some(&fuel), out);
    let twostate_label_prev_old = (callee.kind == bayleaf_syntax::MethodKind::TwostateLemma
        && site.at_label.is_some())
    .then(|| {
        let target_heap = site
            .at_label
            .and_then(|lbl| pb.ctx.label_heaps.get(lbl))
            .map_or_else(|| pb.ctx.old_heap.clone(), BoogieExpr::var);
        std::mem::replace(&mut pb.ctx.old_heap, target_heap)
    });
    let (mut c_env, saved) =
        bind_method_call_inputs(pb, callee, site, call_k_callee_expr.as_ref(), out);
    let prepared_outs = prepare_parallel_lhs(pb, site.outs, Some(&fuel), out);
    check_callee_reads(pb, callee, &c_env, site.span, out);
    let mut heap_post = Vec::new();
    let pre_h_opt =
        prepare_and_havoc_call_heap(pb, callee, &c_env, &saved, site.span, out, &mut heap_post);
    // The previous `old_heap` is in `pre_h_opt`; `old_heap` is now the heap before the call.
    let call_pre_heap = pre_h_opt.as_ref().map(|_| pb.ctx.old_heap.clone());
    let prev_old_opt = pre_h_opt.or_else(|| {
        (callee.kind == bayleaf_syntax::MethodKind::TwostateLemma && site.at_label.is_none())
            .then(|| std::mem::replace(&mut pb.ctx.old_heap, pb.ctx.cur_heap.clone()))
    });
    let out_writes = bind_call_out_vars(pb, callee, site, &prepared_outs, &mut c_env, out);
    if let Some(reach) = &pb.ctx.reachability
        && reach.inline.contains(&callee.id)
    {
        let bind = |v: &VarDeclHir| Some((format!("v_{}", v.id.0), c_env.get(&v.id)?.clone()));
        let caller_heap = method_uses_heap(pb.ctx, pb.method.id);
        let heap_after = caller_heap.then(|| pb.ctx.cur_heap.clone());
        out.push(BoogieCmd::Inline(Box::new(InlineSite {
            callee: format!("Impl$${}", callee.boogie_name),
            params: callee
                .this_param
                .iter()
                .chain(&callee.params)
                .filter_map(bind)
                .collect(),
            results: callee.returns.iter().filter_map(bind).collect(),
            heap_before: heap_after
                .clone()
                .map(|cur| call_pre_heap.clone().unwrap_or(cur)),
            heap_after,
        })));
    }
    for ens in &callee.ensures {
        let eff_ens = if callee.kind == bayleaf_syntax::MethodKind::GreatestLemma
            && let Some((sk_expr, _)) = &call_k_callee_expr
        {
            crate::lower::coinduction::rewrite_greatest_focal(pb.ctx, &ens.expr, sk_expr, true)
        } else {
            ens.expr.clone()
        };
        let lowered_ens = lower_expr(pb.ctx, &eff_ens, &c_env, Some(fuel.clone()));
        out.push(pb.ctx.tracked_assume(
            site.span,
            ProofDepKind::CallEnsures {
                call_span: site.span,
                ensures_span: ens.span,
            },
            lowered_ens,
        ));
    }
    out.extend(heap_post);
    let callee_old = prev_old_opt.map(|prev| std::mem::replace(&mut pb.ctx.old_heap, prev));
    if let Some(prev_old) = twostate_label_prev_old {
        pb.ctx.old_heap = prev_old;
    }
    pb.ctx.cur_this = saved.this;
    pb.ctx.cur_this_sort = saved.this_sort;
    pb.ctx.active_type_param_tags = saved.tp_tags;
    pb.ctx.active_type_param_tys = saved.tp_tys;
    pb.ctx.focal_body_preds = saved.focal_preds;
    write_call_outs(pb, out_writes, &fuel, out);
    if let Some(before) = callee_old.filter(|_| !callee_is_ghost) {
        iterator::record_new_objects(pb, &before, out);
    }
    mark_lhs_defass(pb, site.outs, &[], out);
}

fn lower_if_case_stmt(
    pb: &mut ProcBuilder<'_, '_>,
    cases: &[(TypedExpr, Vec<TypedStmt>, Span)],
    sp: Span,
    out: &mut Vec<BoogieCmd>,
) {
    let fuel = default_fuel();
    let mut any_guard = BoogieExpr::BoolLit(false);
    let mut guards = Vec::with_capacity(cases.len());
    for (g, _, _) in cases {
        pb.emit_wf(g, out);
        let lg = lower_expr(pb.ctx, g, &pb.env, Some(fuel.clone()));
        any_guard = BoogieExpr::or(any_guard, lg.clone());
        guards.push(lg);
    }
    let meta = pb.ctx.alloc_assert(
        sp,
        None,
        "alternative cases fail to cover all possibilities",
        "assertion violation",
    );
    out.push(BoogieCmd::Assert(meta, any_guard));
    let mut chain: Option<BoogieCmd> = None;
    for (idx, (_, branch, _)) in cases.iter().enumerate().rev() {
        let mut b_cmds = vec![BoogieCmd::Assume(guards[idx].clone())];
        for s in branch {
            lower_stmt(pb, s, &mut b_cmds);
        }
        chain = Some(match chain {
            None => BoogieCmd::Block(b_cmds),
            Some(else_c) => BoogieCmd::If {
                cond: None,
                then_cmds: b_cmds,
                else_cmds: vec![else_c],
            },
        });
    }
    if let Some(c) = chain {
        out.push(c);
    }
}

fn lower_opaque_stmt(
    pb: &mut ProcBuilder<'_, '_>,
    modifies: &[TypedExpr],
    ensures: &[bayleaf_resolve::SpecClauseHir],
    body: &[TypedStmt],
    sp: Span,
    out: &mut Vec<BoogieCmd>,
) {
    let opaque_frame = (!modifies.is_empty()).then(|| {
        let (frame, checks) = lower_frame(pb, modifies, out);
        let meta = pb.ctx.alloc_assert(
            sp,
            None,
            "modified object in opaque block could not be proved to be in the current modifies clause",
            "modifies violation",
        );
        out.push(BoogieCmd::Assert(meta, crate::lower::conjunction(checks)));
        frame
    });
    let fuel = default_fuel();
    let mut check_branch = Vec::new();
    for s in body {
        lower_stmt(pb, s, &mut check_branch);
    }
    let prev_ghost = pb.ctx.in_ghost_wf;
    pb.ctx.in_ghost_wf = true;
    for ens in ensures {
        pb.emit_wf_condition(&ens.expr, &mut check_branch);
        let cond = lower_expr(pb.ctx, &ens.expr, &pb.env, Some(fuel.clone()));
        let meta = pb.ctx.alloc_assert(
            ens.span,
            None,
            "a postcondition could not be proved",
            "postcondition violation",
        );
        check_branch.push(BoogieCmd::Assert(meta, cond));
    }
    pb.ctx.in_ghost_wf = prev_ghost;
    check_branch.push(BoogieCmd::Assume(BoogieExpr::BoolLit(false)));
    out.push(BoogieCmd::If {
        cond: None,
        then_cmds: check_branch,
        else_cmds: Vec::new(),
    });

    let uses_heap = method_uses_heap(pb.ctx, pb.method.id);
    let mut mod_locals = BTreeSet::new();
    // Dafny leaves out the frames of the loops without a body.
    let no_loops = HashMap::new();
    for s in body {
        collect_modified_locals(&no_loops, s, &mut mod_locals);
    }
    let mut havoc_vars = Vec::new();
    let mut assume_vars = Vec::new();
    for lid in mod_locals {
        if let Some(BoogieExpr::Var(vname)) = pb.env.get(&lid).cloned() {
            havoc_vars.push(vname.clone());
            if let Some(ty) = pb.local_tys.get(&lid).cloned() {
                assume_vars.push((vname, ty));
            }
        }
    }
    if !havoc_vars.is_empty() {
        out.push(BoogieCmd::Havoc(havoc_vars));
    }
    if uses_heap && stmts_mutate_heap(pb.ctx.bodyless_loops, body) {
        let heap = pb.ctx.cur_heap.clone();
        let pre_h_e = BoogieExpr::var(pb.bind_local("opaque_h", BoogieSort::Heap, heap, out));
        havoc_heap(pb.ctx, &pre_h_e, out);
        if let Some(frame) = opaque_frame {
            let cur_heap = pb.ctx.cur_heap.clone();
            let fields = frame
                .objects
                .iter()
                .filter_map(|i| i.field.clone())
                .collect();
            let o = BoogieExpr::var("$o");
            let is_in_frame =
                |target: FrameTarget<'_>| obj_in_items(pb.ctx, &o, &frame.objects, target);
            assume_frame_preservation(&pre_h_e, &cur_heap, &fields, is_in_frame, out);
        } else {
            assume_current_frame_preservation(pb, &pre_h_e, out);
        }
    }
    for (vname, vty) in assume_vars {
        pb.assume_type_if_assigned(&vname, &vty, out);
    }
    for ens in ensures {
        out.push(BoogieCmd::Assume(lower_expr(
            pb.ctx,
            &ens.expr,
            &pb.env,
            Some(fuel.clone()),
        )));
    }
}

/// Export a universal recursive call as in Dafny's TrForallStmtCall. Only the
/// induction parameters vary, but the comparison uses the whole method measure.
fn lower_named_induction(pb: &mut ProcBuilder<'_, '_>, expr: &TypedExpr) -> BoogieExpr {
    let TypedExprKind::Quantifier {
        binders,
        range,
        body,
        triggers,
        ..
    } = &expr.kind
    else {
        unreachable!("the induction rewriter emits a quantifier")
    };
    let mut args = pb.env.clone();
    let (vars, domain) = crate::lower::expr::lower_quantifier_domain(pb.ctx, binders, &mut args);
    let fuel = BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]);
    let triggers = crate::lower::expr::lower_triggers(pb.ctx, triggers, &args, Some(&fuel));
    let post = lower_expr(pb.ctx, body, &args, Some(fuel.clone()));
    let mut fact = pb.ctx.can_call.with_assumption(post);
    if let Some(range) = range {
        let pre = lower_expr(pb.ctx, range, &args, Some(fuel));
        fact = pb
            .ctx
            .can_call
            .with_assumption_of(&pre, BoogieExpr::implies(pre.clone(), fact));
    } else if pb.method.requires.is_empty() {
        // Dafny starts the parallel call range with the source literal true.
        // An explicit requires may already be normalized into the body.
        let pre = pb.ctx.lit_wrap(BoogieExpr::BoolLit(true), &Ty::Bool);
        fact = BoogieExpr::implies(pre, fact);
    }

    for (id, binder) in pb.method.induction_vars.iter().zip(binders) {
        args.insert(*id, args[&binder.id].clone());
    }
    let (old, types) = callee_measure(pb.ctx, pb.method, &pb.env, None);
    let (new, _) = callee_measure(pb.ctx, pb.method, &args, None);
    let steps = types
        .iter()
        .zip(&new)
        .zip(&old)
        .map(|((ty, n), o)| MeasureStep::for_induction(pb.ctx, ty, n, o))
        .collect::<Vec<_>>();
    let mut guard = measure_decreases(&steps);
    if let Some(domain) = domain {
        guard = BoogieExpr::and(domain, guard);
    }
    let hypothesis = BoogieExpr::forall(vars, triggers, None, BoogieExpr::implies(guard, fact));
    // The call permissions share the quantifier and its triggers. Generating
    // a separate permission quantifier would give it different triggers.
    pb.ctx.can_call.plain_facts.push(hypothesis.clone());
    hypothesis
}

#[allow(clippy::too_many_lines)]
fn lower_stmt_spec(pb: &mut ProcBuilder<'_, '_>, stmt: &TypedStmt, out: &mut Vec<BoogieCmd>) {
    let fuel = Some(default_fuel());
    let sp = stmt.span;
    match &stmt.kind {
        TypedStmtKind::Assert {
            label: Some(label),
            expr,
            by_block: Some(_),
            ..
        } => {
            // The rewriter checked the condition in a branch. It is hidden until `reveal label`.
            let assume = TypedStmt {
                kind: TypedStmtKind::Assume {
                    expr: expr.clone(),
                    assume_wf: false,
                    origin: bayleaf_resolve::AssumeOrigin::Synthetic,
                },
                span: sp,
            };
            lower_stmt_kind(pb, &assume, out);
            if let Some(BoogieCmd::Assume(cond)) = out.pop() {
                let revealed = format!("$reveal_lbl_{label}");
                if !pb.locals.iter().any(|(n, _)| n == &revealed) {
                    pb.locals.push((revealed.clone(), BoogieSort::Bool));
                }
                let revealed = BoogieExpr::var(revealed);
                out.push(BoogieCmd::Assume(BoogieExpr::implies(revealed, cond)));
            }
        }
        TypedStmtKind::Assert {
            expr,
            by_block,
            is_split_here,
            is_focus,
            is_calc_step,
            is_contradiction,
            from_by_block,
            error_message,
            ..
        } => {
            lower_stmt_assert(
                pb,
                expr,
                by_block.as_ref(),
                *is_split_here,
                *is_focus,
                *is_calc_step,
                *is_contradiction,
                *from_by_block,
                error_message.as_deref(),
                sp,
                fuel.as_ref(),
                out,
            );
        }
        TypedStmtKind::Assume {
            expr,
            assume_wf,
            origin,
        } => {
            let named_induction = *origin == bayleaf_resolve::AssumeOrigin::NamedInduction;
            let forall_conclusion = *origin == bayleaf_resolve::AssumeOrigin::ForallConclusion;
            let is_synth_induction = named_induction
                || matches!(
                    &expr.kind,
                    bayleaf_resolve::TypedExprKind::Quantifier { binders, .. }
                        if binders
                            .iter()
                            .any(|b| b.is_ghost && (b.name.starts_with("$ind_") || b.name.starts_with("_ind_")))
                );
            let prev_ghost = pb.ctx.in_ghost_wf;
            pb.ctx.in_ghost_wf = true;
            if *assume_wf {
                pb.emit_wf_assumed(expr, out);
            } else if !is_synth_induction && !forall_conclusion {
                pb.emit_wf_condition(expr, out);
            }
            let eff_fuel = if is_synth_induction {
                Some(BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]))
            } else if matches!(expr.kind, bayleaf_resolve::TypedExprKind::Quantifier { .. }) {
                Some(default_fuel())
            } else {
                Some(BoogieExpr::app("$LS", vec![default_fuel()]))
            };
            let le = if named_induction {
                lower_named_induction(pb, expr)
            } else {
                lower_expr(pb.ctx, expr, &pb.env, eff_fuel)
            };
            pb.ctx.in_ghost_wf = prev_ghost;
            let cmd = match origin {
                bayleaf_resolve::AssumeOrigin::User => {
                    let sp = if pb.ctx.track_proof_deps {
                        expr_full_span(expr)
                    } else {
                        expr.span
                    };
                    pb.ctx.tracked_assume(
                        sp,
                        ProofDepKind::Assumption {
                            description: "assume statement".to_owned(),
                            warn_when_unused: true,
                            is_assume_true: matches!(
                                expr.kind,
                                bayleaf_resolve::TypedExprKind::BoolLit(true)
                            ),
                        },
                        le,
                    )
                }
                bayleaf_resolve::AssumeOrigin::AssumedAssert => pb.ctx.tracked_assume(
                    sp,
                    ProofDepKind::AssumedProofObligation {
                        description: "assertion always holds".to_owned(),
                    },
                    le,
                ),
                bayleaf_resolve::AssumeOrigin::ForallConclusion => {
                    if let Some(can_calls) = pb.ctx.can_call.assumption(&le) {
                        out.push(BoogieCmd::Assume(can_calls));
                    }
                    BoogieCmd::Assume(le)
                }
                bayleaf_resolve::AssumeOrigin::Synthetic
                | bayleaf_resolve::AssumeOrigin::CalcConclusion
                | bayleaf_resolve::AssumeOrigin::NamedInduction => BoogieCmd::Assume(le),
            };
            out.push(cmd);
        }
        TypedStmtKind::AssumeWf { expr } => {
            let prev_ghost = pb.ctx.in_ghost_wf;
            pb.ctx.in_ghost_wf = true;
            pb.emit_wf_assumed(expr, out);
            pb.ctx.in_ghost_wf = prev_ghost;
        }
        TypedStmtKind::Expect { expr, msg } => {
            pb.emit_wf_condition(expr, out);
            let cond = lower_expr(pb.ctx, expr, &pb.env, fuel);
            if let Some(m) = msg {
                let mut msg_cmds = Vec::new();
                pb.emit_wf_condition(m, &mut msg_cmds);
                if !msg_cmds.is_empty() {
                    out.push(BoogieCmd::If {
                        cond: Some(BoogieExpr::not(cond.clone())),
                        then_cmds: msg_cmds,
                        else_cmds: Vec::new(),
                    });
                }
            }
            out.push(BoogieCmd::Assume(cond));
        }
        TypedStmtKind::Print(args) => {
            for a in args {
                pb.emit_wf_condition(a, out);
            }
        }
        TypedStmtKind::Yield(values) => iterator::lower_yield(pb, values, sp, out),
        TypedStmtKind::ExprStmt(expr) => {
            pb.emit_wf(expr, out);
        }
        TypedStmtKind::Reveal {
            targets,
            consts,
            labels,
        } => {
            pb.emit_reveal_cmds(&stmt.kind, out);
            for flag in targets.iter().filter_map(|t| pb.ctx.reveal_flag(*t)) {
                out.push(BoogieCmd::Assume(BoogieExpr::var(flag)));
            }
            for e in consts {
                let def = crate::lower::expr::const_definition_at(pb.ctx, e, &pb.env, fuel.clone());
                if let Some(def) = def {
                    pb.emit_wf(e, out);
                    out.push(BoogieCmd::Assume(def));
                }
            }
            for lbl in labels.iter().filter(|lbl| !lbl.starts_with('$')) {
                let rev_var = format!("$reveal_lbl_{lbl}");
                if !pb.locals.iter().any(|(n, _)| n == &rev_var) {
                    pb.locals.push((rev_var.clone(), BoogieSort::Bool));
                }
                out.push(BoogieCmd::Assume(BoogieExpr::var(rev_var)));
            }
        }
        TypedStmtKind::Hide { .. } => pb.emit_reveal_cmds(&stmt.kind, out),
        _ => {}
    }
}

#[allow(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    clippy::fn_params_excessive_bools
)]
fn lower_stmt_assert(
    pb: &mut ProcBuilder<'_, '_>,
    expr: &TypedExpr,
    by_block: Option<&Vec<TypedStmt>>,
    is_split_here: bool,
    is_focus: bool,
    is_calc_step: bool,
    is_contradiction: bool,
    from_by_block: bool,
    error_message: Option<&str>,
    sp: Span,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) {
    let prev_ghost = pb.ctx.in_ghost_wf;
    pb.ctx.in_ghost_wf = true;
    if by_block.is_none()
        && !is_split_here
        && let bayleaf_resolve::TypedExprKind::Quantifier {
            kind: bayleaf_syntax::QuantKind::Forall,
            binders,
            range,
            body,
            has_induction,
            induction_disabled,
            ..
        } = &expr.kind
        && (*has_induction || (pb.ctx.induction_mode == Some(3) && !*induction_disabled))
        && let Some(ind_idx) = binders.iter().position(|b| is_quant_inductive_ty(&b.ty))
    {
        lower_assert_forall_induction(
            pb,
            QuantInductionTarget {
                full_expr: expr,
                binders,
                range: range.as_deref(),
                body,
                ind_idx,
                sp: expr.span,
                related: None,
                error_message,
                msg: "assertion could not be proved",
                kind: "assertion violation",
                emit_wf: true,
                assume_after: true,
                fuel,
            },
            out,
        );
        pb.ctx.in_ghost_wf = prev_ghost;
        return;
    }
    pb.emit_wf_condition(expr, out);
    let le = lower_assert_expr(pb.ctx, expr, &pb.env, fuel.cloned());
    // `assert ...;` stands for the proposition of the refined module.
    let refined = (expr.span.is_copy() && !sp.is_copy()).then(|| expr.span.in_copy(0));
    // Like Dafny, assume the expression itself when the check has it with inlined predicates. The
    // solver could use only the inlined part, and then the calls are no trigger later.
    let fact = lower_expr(pb.ctx, expr, &pb.env, fuel.cloned());
    let has_inlined_parts = fact != le;
    let goal = split_goal(pb.ctx, expr, le);
    let error = GoalError {
        at: (refined.is_some() || is_calc_step || !goal.is_split).then_some(sp),
        message: "assertion could not be proved",
        kind: "assertion violation",
    };
    let is_split = goal.is_split;
    let is_assert_false = matches!(expr.kind, bayleaf_resolve::TypedExprKind::BoolLit(false));
    let is_assert_true = matches!(expr.kind, bayleaf_resolve::TypedExprKind::BoolLit(true));
    let assert_tid = pb.ctx.track_proof_deps.then(|| {
        pb.ctx.alloc_proof_dep(
            sp,
            ProofDepKind::ProofObligation {
                description: "assertion always holds".to_owned(),
                is_assert_stmt: true,
                is_assert_false,
                is_contradiction,
                proved_outside_user_code: false,
                is_definite_assignment: false,
                has_by_block: by_block.is_some() || from_by_block,
            },
            true,
        )
    });
    goal.emit(pb.ctx, &error, out, |meta| {
        meta.error_message = error_message.map(str::to_owned);
        meta.related = refined;
        meta.related_message = refined.map(|_| "refined proposition".to_owned());
        meta.is_split_here = is_split_here;
        meta.is_focus = is_focus;
        meta.track_id.clone_from(&assert_tid);
    });
    if has_inlined_parts || (pb.ctx.track_proof_deps && is_split) {
        if pb.ctx.track_proof_deps && is_split {
            let assume_span = expr_full_span(expr);
            out.push(pb.ctx.tracked_assume(
                assume_span,
                ProofDepKind::Assumption {
                    description: "assert statement".to_owned(),
                    warn_when_unused: true,
                    is_assume_true: is_assert_true,
                },
                fact,
            ));
        } else {
            out.push(BoogieCmd::Assume(fact));
        }
    }
    emit_tautology_assert_seeds(pb, expr, fuel, out);
    if matches!(
        expr.kind,
        bayleaf_resolve::TypedExprKind::Quantifier {
            kind: bayleaf_syntax::QuantKind::Forall,
            ..
        }
    ) {
        let one_step = Some(BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]));
        let le_one = lower_expr(pb.ctx, expr, &pb.env, one_step);
        out.push(BoogieCmd::Assume(le_one));
    }
    pb.ctx.in_ghost_wf = prev_ghost;
}

fn resolve_loop_target(
    pb: &ProcBuilder<'_, '_>,
    label: Option<&String>,
    count: usize,
) -> Option<String> {
    label.map_or_else(
        || {
            // The innermost loop also needs its name: without one, the target would be a labeled
            // block in the loop.
            pb.loop_labels
                .len()
                .checked_sub(count)
                .and_then(|idx| pb.loop_labels.get(idx))
                .cloned()
        },
        |lbl| Some(lbl.clone()),
    )
}

fn rename_continue(cmds: &mut [BoogieCmd], from: &str, to: &str) {
    for cmd in cmds {
        match cmd {
            BoogieCmd::Continue(Some(label)) if label == from => to.clone_into(label),
            BoogieCmd::Block(body) | BoogieCmd::LoopScope { body, .. } => {
                rename_continue(body, from, to);
            }
            BoogieCmd::If {
                then_cmds,
                else_cmds,
                ..
            } => {
                rename_continue(then_cmds, from, to);
                rename_continue(else_cmds, from, to);
            }
            BoogieCmd::Label(_, inner) => rename_continue(std::slice::from_mut(inner), from, to),
            _ => {}
        }
    }
}

/// Check the type of the right-hand side of an assignment or return.
fn check_assigned_value(
    pb: &mut ProcBuilder<'_, '_>,
    val: &TypedExpr,
    coerced: &BoogieExpr,
    rty: &Ty,
    out: &mut Vec<BoogieCmd>,
) {
    let fact = pb.ctx.widened_arrow_fact(coerced, val, rty);
    out.extend(fact.map(BoogieCmd::Assume));
    check_assigned_type(pb.ctx, val, coerced, rty, out);
}

fn check_assigned_type(
    ctx: &mut LowerCtx<'_>,
    val: &TypedExpr,
    coerced: &BoogieExpr,
    ty: &Ty,
    out: &mut Vec<BoogieCmd>,
) {
    let Some(fits) = ctx.value_constraint(coerced, val, ty) else {
        return;
    };
    let message = ctx.type_check_message(&ctx.own_type(val), ty);
    if matches!(ty.unwrap_subset_base(), Ty::Arrow { .. }) {
        // As in CheckWellformedWithResult, each possible function value
        // must satisfy the target precondition on the path that selects it.
        let results = body_results(ctx, val, coerced);
        check_result_paths(ctx, &results, fits, &message, AssertMeta::TYPE_CHECK, out);
    } else {
        let meta = ctx.alloc_assert(val.display_span(), None, message, AssertMeta::TYPE_CHECK);
        out.push(BoogieCmd::Assert(meta, fits));
    }
}

pub(super) fn check_result_paths(
    ctx: &mut LowerCtx<'_>,
    results: &[BodyResult],
    fits: BoogieExpr,
    message: &str,
    kind: &'static str,
    out: &mut Vec<BoogieCmd>,
) {
    let mut parts = Vec::with_capacity(results.len());
    for result in results {
        let meta = ctx.alloc_assert(result.at, None, message, kind);
        parts.push(BoogieCmd::Assert(meta, result.when_reached(fits.clone())));
    }
    push_goal(ctx, fits, parts, out);
}

fn lower_stmt_jump_or_label(
    pb: &mut ProcBuilder<'_, '_>,
    stmt: &TypedStmt,
    out: &mut Vec<BoogieCmd>,
) {
    let fuel = Some(default_fuel());
    let sp = stmt.span;
    match &stmt.kind {
        TypedStmtKind::Return { values } => {
            if !values.is_empty() {
                let mut pairs = Vec::new();
                for (idx, val) in values.iter().enumerate() {
                    if let Some((rname, rty)) = pb.return_vars.get(idx).cloned() {
                        let lowered = lower_rhs_with_alloc(pb, val, fuel.clone(), out);
                        let coerced = pb.ctx.coerce_to_expected_sort(lowered, &val.ty, &rty);
                        check_assigned_value(pb, val, &coerced, &rty, out);
                        pairs.push((rname, coerced));
                    }
                }
                if !pairs.is_empty() {
                    out.push(BoogieCmd::Assign(pairs));
                }
                for (r, _) in pb.method.returns.iter().zip(values) {
                    if let Some(t) = pb.tracked_defass.get(&r.id) {
                        let assigned = (t.dvar.clone(), BoogieExpr::BoolLit(true));
                        out.push(BoogieCmd::Assign(vec![assigned]));
                    }
                }
                pb.capture(sp, true, "", out);
            }
            pb.emit_postconditions(sp, false, out);
            out.push(BoogieCmd::Return);
        }
        TypedStmtKind::Break { label, count } => {
            let target = resolve_loop_target(pb, label.as_ref(), *count);
            pb.leave_scopes_to_label(target.as_deref(), out);
            out.push(BoogieCmd::Break(target));
        }
        TypedStmtKind::Continue { label, count } => {
            let target = resolve_loop_target(pb, label.as_ref(), *count);
            pb.leave_scopes_to_label(target.as_deref(), out);
            out.push(BoogieCmd::Continue(target));
        }
        TypedStmtKind::Label { label, stmt: inner } => {
            if method_uses_heap(pb.ctx, pb.method.id) {
                let lh = pb.ctx.fresh_var("heap_lbl");
                pb.locals.push((lh.clone(), BoogieSort::Heap));
                out.push(BoogieCmd::Assign(vec![(
                    lh.clone(),
                    pb.ctx.cur_heap.clone(),
                )]));
                pb.ctx.label_heaps.insert(label.clone(), lh);
            }
            pb.label_scopes.insert(label.clone(), pb.reveal_scopes);
            let (before, labeled) = split_for_loop(inner);
            if let TypedStmtKind::While {
                cond,
                invariants,
                decreases,
                modifies,
                body,
            } = &labeled.kind
            {
                for s in before {
                    lower_stmt(pb, s, out);
                }
                let spec = WhileSpec {
                    loop_label: Some(label.clone()),
                    cond: cond.as_ref(),
                    invariants,
                    decreases,
                    modifies,
                    body: body.as_deref(),
                    span: inner.span,
                };
                lower_while(pb, &spec, out);
            } else {
                let mut inner_cmds = Vec::new();
                lower_stmt(pb, inner, &mut inner_cmds);
                // `label A: label B: while ..`: the loop has the name B, and `continue A` also
                // goes to it.
                if let TypedStmtKind::Label { label: next, .. } = &inner.kind {
                    rename_continue(&mut inner_cmds, label, next);
                }
                out.push(BoogieCmd::Label(
                    label.clone(),
                    Box::new(BoogieCmd::Block(inner_cmds)),
                ));
            }
        }
        _ => {}
    }
}

fn is_quant_inductive_ty(ty: &Ty) -> bool {
    matches!(
        ty.unwrap_subset_base(),
        Ty::Nat
            | Ty::Int
            | Ty::Ordinal
            | Ty::Seq(_)
            | Ty::Set(_)
            | Ty::MultiSet(_)
            | Ty::Map(_, _)
            | Ty::Datatype { .. }
    )
}

fn build_quant_ind_lt(smaller: &BoogieExpr, larger: &BoogieExpr, ty: &Ty) -> Option<BoogieExpr> {
    match ty.unwrap_subset_base() {
        Ty::Nat | Ty::Int | Ty::Ordinal => Some(BoogieExpr::and(
            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), smaller.clone()),
            BoogieExpr::bin(BBinOp::Lt, smaller.clone(), larger.clone()),
        )),
        Ty::Seq(_) => Some(BoogieExpr::bin(
            BBinOp::Lt,
            BoogieExpr::app("Seq#Length", vec![smaller.clone()]),
            BoogieExpr::app("Seq#Length", vec![larger.clone()]),
        )),
        Ty::Set(_) | Ty::MultiSet(_) => Some(super::expr::subset_rel(
            if matches!(ty.unwrap_subset_base(), Ty::Set(_)) {
                "Set"
            } else {
                "MultiSet"
            },
            true,
            smaller.clone(),
            larger.clone(),
        )),
        Ty::Map(_, _) => {
            let ds = BoogieExpr::app("Map#Domain", vec![smaller.clone()]);
            let dl = BoogieExpr::app("Map#Domain", vec![larger.clone()]);
            Some(super::expr::subset_rel("Set", true, ds, dl))
        }
        Ty::Datatype { .. } => Some(BoogieExpr::bin(
            BBinOp::Lt,
            BoogieExpr::app("DtRank", vec![smaller.clone()]),
            BoogieExpr::app("DtRank", vec![larger.clone()]),
        )),
        _ => None,
    }
}

fn collect_assert_forall_inductive_binders(
    ctx: &LowerCtx<'_>,
    binders: &[bayleaf_resolve::VarDeclHir],
    body: &TypedExpr,
) -> Vec<usize> {
    let mut changing_by_fn: HashMap<DefId, Vec<usize>> = HashMap::new();
    let mut inductive_lids: HashSet<LocalId> = HashSet::new();
    let _ = crate::lower::expr::expr_any(body, &mut |sub| {
        if let TypedExprKind::FunctionCall { func, args, .. } = &sub.kind
            && let Some(f) = ctx.functions_by_id.get(func).copied()
            && f.is_recursive
            && let Some(f_body) = &f.body
        {
            let changing = changing_by_fn.entry(*func).or_insert_with(|| {
                let mut idxs = BTreeSet::new();
                let _ = crate::lower::expr::expr_any(f_body, &mut |fsub| {
                    if let TypedExprKind::FunctionCall {
                        func: callee_id,
                        args: fargs,
                        ..
                    } = &fsub.kind
                        && (*callee_id == f.id
                            || (f.scc_id.is_some()
                                && ctx
                                    .functions_by_id
                                    .get(callee_id)
                                    .is_some_and(|cf| cf.scc_id == f.scc_id)))
                    {
                        for (p_idx, (param, arg)) in f.params.iter().zip(fargs.iter()).enumerate() {
                            if !matches!(&arg.kind, TypedExprKind::Local(id, _) if *id == param.id)
                            {
                                idxs.insert(p_idx);
                            }
                        }
                    }
                    false
                });
                idxs.into_iter().collect()
            });
            for &p_idx in &*changing {
                if let Some(arg) = args.get(p_idx)
                    && let TypedExprKind::Local(lid, _) = &arg.kind
                {
                    inductive_lids.insert(*lid);
                }
            }
        }
        false
    });
    binders
        .iter()
        .enumerate()
        .filter_map(|(i, b)| {
            (is_quant_inductive_ty(&b.ty) && inductive_lids.contains(&b.id)).then_some(i)
        })
        .collect()
}

#[allow(clippy::too_many_arguments)]
fn build_multi_assert_forall_ih(
    pb: &mut ProcBuilder<'_, '_>,
    binders: &[bayleaf_resolve::VarDeclHir],
    ind_indices: &[usize],
    range: Option<&TypedExpr>,
    body: &TypedExpr,
    triggers: &[Vec<TypedExpr>],
    sk_vars: &[BoogieExpr],
    sk_env: &HashMap<LocalId, BoogieExpr>,
) -> Vec<BoogieExpr> {
    let uses_heap = pb.ctx.heap_methods.contains(&pb.method.id);
    let mut q_env = sk_env.clone();
    let mut qvars = Vec::with_capacity(binders.len());
    let mut q_exprs = Vec::with_capacity(binders.len());
    let mut base_guards = Vec::new();
    for b in binders {
        let qname = pb.ctx.fresh_var("ind_p");
        let qsort = pb.ctx.sort_of_ty(&b.ty);
        let qe = BoogieExpr::var(&qname);
        if let Some(tc) = pb.ctx.type_constraint(&qe, &b.ty) {
            base_guards.push(tc);
        }
        if uses_heap && let Some(ac) = pb.ctx.binder_alloc_constraint(&qe, &b.ty, &pb.ctx.cur_heap)
        {
            base_guards.push(ac);
        }
        q_env.insert(b.id, qe.clone());
        q_exprs.push(qe);
        qvars.push((qname, qsort));
    }
    let mut disj: Option<BoogieExpr> = None;
    for (k, &idx_k) in ind_indices.iter().enumerate() {
        let Some(mut term) =
            build_quant_ind_lt(&q_exprs[idx_k], &sk_vars[idx_k], &binders[idx_k].ty)
        else {
            return Vec::new();
        };
        for &idx_j in &ind_indices[..k] {
            let eq = BoogieExpr::eq(q_exprs[idx_j].clone(), sk_vars[idx_j].clone());
            term = BoogieExpr::and(eq, term);
        }
        disj = Some(match disj {
            None => term,
            Some(prev) => BoogieExpr::or(prev, term),
        });
    }
    let Some(disj_expr) = disj else {
        return Vec::new();
    };
    base_guards.push(disj_expr);

    let emit_for_fuel = |pb: &mut ProcBuilder<'_, '_>,
                         fuel: BoogieExpr,
                         guards: &[BoogieExpr]|
     -> (BoogieExpr, BoogieExpr) {
        let mut g_vec = guards.to_vec();
        if let Some(r) = range {
            g_vec.push(lower_expr(pb.ctx, r, &q_env, Some(fuel.clone())));
        }
        let goal = lower_expr(pb.ctx, body, &q_env, Some(fuel.clone()));
        let triggers = ih_triggers(pb.ctx, triggers, &q_env, &fuel, &goal, &qvars);
        let ih_body = g_vec
            .into_iter()
            .reduce(BoogieExpr::and)
            .map_or_else(|| goal.clone(), |g| BoogieExpr::implies(g, goal.clone()));
        let q = BoogieExpr::Quant {
            is_forall: true,
            vars: qvars.clone(),
            triggers,
            weight: None,
            body: Box::new(ih_body),
        };
        (goal, q)
    };

    let base_fuel = BoogieExpr::var("$LZ");
    let (base_goal, base_ih) = emit_for_fuel(pb, base_fuel, &base_guards);
    if !expr_has_multiple_rec_calls(pb.ctx, body) {
        return vec![base_ih];
    }
    let step_fuel = BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]);
    let (step_goal, step_ih) = emit_for_fuel(pb, step_fuel, &base_guards);
    if base_goal == step_goal {
        vec![base_ih]
    } else {
        vec![base_ih, step_ih]
    }
}

fn expr_has_multiple_rec_calls(ctx: &LowerCtx<'_>, expr: &TypedExpr) -> bool {
    let mut count = 0_usize;
    let _ = crate::lower::expr::expr_any(expr, &mut |e| {
        if let TypedExprKind::FunctionCall { func, .. } = &e.kind
            && ctx
                .functions_by_id
                .get(func)
                .is_some_and(|g| g.is_recursive)
        {
            count += 1;
            count >= 2
        } else {
            false
        }
    });
    count >= 2
}

fn ih_expr_mentions_var(e: &BoogieExpr, target: &str) -> bool {
    match e {
        BoogieExpr::Var(n) => n == target,
        BoogieExpr::App(_, args) => args.iter().any(|a| ih_expr_mentions_var(a, target)),
        BoogieExpr::Unary(_, x)
        | BoogieExpr::BvZeroExtend(_, x)
        | BoogieExpr::BvExtract(_, _, x)
        | BoogieExpr::BvToInt(x)
        | BoogieExpr::IntToBv(_, x)
        | BoogieExpr::ConstArray(_, _, x) => ih_expr_mentions_var(x, target),
        BoogieExpr::Binary(_, a, b) | BoogieExpr::Select(a, b) => {
            ih_expr_mentions_var(a, target) || ih_expr_mentions_var(b, target)
        }
        BoogieExpr::Ite(a, b, c) | BoogieExpr::Store(a, b, c) => {
            ih_expr_mentions_var(a, target)
                || ih_expr_mentions_var(b, target)
                || ih_expr_mentions_var(c, target)
        }
        BoogieExpr::Let(bs, body) => {
            bs.iter().any(|(_, v)| ih_expr_mentions_var(v, target))
                || (!bs.iter().any(|(n, _)| n == target) && ih_expr_mentions_var(body, target))
        }
        BoogieExpr::Quant { vars, body, .. } => {
            !vars.iter().any(|(n, _)| n == target) && ih_expr_mentions_var(body, target)
        }
        BoogieExpr::BoolLit(_)
        | BoogieExpr::IntLit(_)
        | BoogieExpr::RealLit(_)
        | BoogieExpr::Fp32Lit(_)
        | BoogieExpr::Fp64Lit(_)
        | BoogieExpr::BvLit(_, _) => false,
    }
}

fn is_bad_ih_trigger_fn(name: &str) -> bool {
    matches!(
        name,
        "DtRank"
            | "BoxRank"
            | "Seq#Rank"
            | "LitInt"
            | "LitBool"
            | "LitDt"
            | "LitBox"
            | "Box_Int"
            | "Box_Bool"
            | "Box_Dt"
            | "Box_Ref"
            | "Unbox_Int"
            | "Unbox_Bool"
            | "Unbox_Dt"
            | "Unbox_Ref"
            | "Mul"
            | "Div"
            | "Mod"
    ) || name.starts_with("$Is")
        || name.starts_with("is#")
        || name.ends_with("#requires")
        || name.ends_with("#canCall")
}

/// The triggers of an induction hypothesis: those of its quantifier, as in Dafny.
fn ih_triggers(
    ctx: &mut LowerCtx<'_>,
    triggers: &[Vec<TypedExpr>],
    env: &HashMap<LocalId, BoogieExpr>,
    fuel: &BoogieExpr,
    goal: &BoogieExpr,
    qvars: &[(String, BoogieSort)],
) -> Vec<Vec<BoogieExpr>> {
    let mut lowered = crate::lower::expr::lower_triggers(ctx, triggers, env, Some(fuel));
    lowered.retain(|group| {
        (qvars.iter()).all(|(name, _)| group.iter().any(|e| ih_expr_mentions_var(e, name)))
    });
    if lowered.is_empty() {
        return collect_ih_triggers(goal, qvars);
    }
    lowered
}

fn collect_ih_triggers(expr: &BoogieExpr, qvars: &[(String, BoogieSort)]) -> Vec<Vec<BoogieExpr>> {
    fn walk(e: &BoogieExpr, names: &[&str], out: &mut Vec<BoogieExpr>) {
        if out.len() >= 4 {
            return;
        }
        match e {
            BoogieExpr::App(name, args) => {
                if !is_bad_ih_trigger_fn(name)
                    && names.iter().all(|n| ih_expr_mentions_var(e, n))
                    && !args.iter().any(|a| {
                        matches!(
                            a,
                            BoogieExpr::Binary(
                                BBinOp::Add | BBinOp::Sub | BBinOp::Mul | BBinOp::Div | BBinOp::Mod,
                                ..
                            )
                        )
                    })
                    && !out.contains(e)
                {
                    out.push(e.clone());
                    return;
                }
                for a in args {
                    walk(a, names, out);
                }
            }
            BoogieExpr::Unary(_, x)
            | BoogieExpr::BvZeroExtend(_, x)
            | BoogieExpr::BvExtract(_, _, x)
            | BoogieExpr::BvToInt(x)
            | BoogieExpr::IntToBv(_, x)
            | BoogieExpr::ConstArray(_, _, x) => walk(x, names, out),
            BoogieExpr::Binary(_, a, b) | BoogieExpr::Select(a, b) => {
                walk(a, names, out);
                walk(b, names, out);
            }
            BoogieExpr::Ite(a, b, c) | BoogieExpr::Store(a, b, c) => {
                walk(a, names, out);
                walk(b, names, out);
                walk(c, names, out);
            }
            BoogieExpr::Let(bs, body) => {
                for (_, v) in bs {
                    walk(v, names, out);
                }
                walk(body, names, out);
            }
            BoogieExpr::Quant { .. }
            | BoogieExpr::Var(_)
            | BoogieExpr::BoolLit(_)
            | BoogieExpr::IntLit(_)
            | BoogieExpr::RealLit(_)
            | BoogieExpr::Fp32Lit(_)
            | BoogieExpr::Fp64Lit(_)
            | BoogieExpr::BvLit(_, _) => {}
        }
    }
    let names: Vec<&str> = qvars.iter().map(|(n, _)| n.as_str()).collect();
    if names.is_empty() {
        return Vec::new();
    }
    let mut found = Vec::new();
    walk(expr, &names, &mut found);
    // Prefer $LZ triggers over $LS($LZ) triggers if present to avoid unfolding loops.
    if found.iter().any(|e| ih_expr_mentions_var(e, "$LZ")) {
        found.retain(|e| {
            !matches!(e, BoogieExpr::App(_, args) if args.iter().any(|a| matches!(a, BoogieExpr::App(n, _) if n == "$LS")))
        });
    }
    found.into_iter().map(|e| vec![e]).collect()
}

#[derive(Clone, Copy)]
struct QuantInductionTarget<'a> {
    full_expr: &'a TypedExpr,
    binders: &'a [VarDeclHir],
    range: Option<&'a TypedExpr>,
    body: &'a TypedExpr,
    ind_idx: usize,
    sp: Span,
    related: Option<Span>,
    error_message: Option<&'a str>,
    msg: &'static str,
    kind: &'static str,
    emit_wf: bool,
    assume_after: bool,
    fuel: Option<&'a BoogieExpr>,
}

#[allow(clippy::too_many_lines)]
fn lower_assert_forall_induction(
    pb: &mut ProcBuilder<'_, '_>,
    target: QuantInductionTarget<'_>,
    out: &mut Vec<BoogieCmd>,
) {
    let QuantInductionTarget {
        full_expr,
        binders,
        range,
        body,
        ind_idx,
        sp,
        related,
        error_message,
        msg,
        kind,
        emit_wf,
        assume_after,
        fuel,
    } = target;
    let triggers = match &full_expr.kind {
        TypedExprKind::Quantifier { triggers, .. } => triggers.as_slice(),
        _ => &[],
    };
    if emit_wf {
        pb.emit_wf_condition(full_expr, out);
    }
    let uses_heap = pb.ctx.heap_methods.contains(&pb.method.id);
    let mut then_cmds = Vec::new();
    let mut sk_env = pb.env.clone();
    let mut sk_vars = Vec::with_capacity(binders.len());
    for b in binders {
        let sk_name = pb.ctx.fresh_var("ind_sk");
        pb.locals.push((sk_name.clone(), pb.ctx.sort_of_ty(&b.ty)));
        let sk_e = BoogieExpr::var(&sk_name);
        assume_var_and_alloc_constraints(
            pb.ctx,
            uses_heap,
            &sk_e,
            &b.ty,
            &pb.ctx.cur_heap,
            &mut then_cmds,
        );
        sk_env.insert(b.id, sk_e.clone());
        sk_vars.push(sk_e);
    }
    if let Some(r) = range {
        then_cmds.push(BoogieCmd::Assume(lower_expr(
            pb.ctx,
            r,
            &sk_env,
            fuel.cloned(),
        )));
    }

    let all_ind: Vec<usize> = binders
        .iter()
        .enumerate()
        .filter_map(|(i, b)| is_quant_inductive_ty(&b.ty).then_some(i))
        .collect();
    let filtered = collect_assert_forall_inductive_binders(pb.ctx, binders, body);
    let ind_indices = if filtered.is_empty() {
        all_ind
    } else {
        filtered
    };
    let eff_ind_idx = ind_indices.first().copied().unwrap_or(ind_idx);
    let multi_ih = if (1..=4).contains(&ind_indices.len()) {
        build_multi_assert_forall_ih(
            pb,
            binders,
            &ind_indices,
            range,
            body,
            triggers,
            &sk_vars,
            &sk_env,
        )
    } else {
        Vec::new()
    };

    if multi_ih.is_empty() {
        let ind_b = &binders[eff_ind_idx];
        let qname = pb.ctx.fresh_var("ind_p");
        let qsort = pb.ctx.sort_of_ty(&ind_b.ty);
        let qe = BoogieExpr::var(&qname);
        let mut q_env = sk_env.clone();
        q_env.insert(ind_b.id, qe.clone());
        let mut ih_guards = Vec::new();
        if let Some(tc) = pb.ctx.type_constraint(&qe, &ind_b.ty) {
            ih_guards.push(tc);
        }
        if uses_heap
            && let Some(ac) = pb
                .ctx
                .binder_alloc_constraint(&qe, &ind_b.ty, &pb.ctx.cur_heap)
        {
            ih_guards.push(ac);
        }
        if let Some(lt) = build_quant_ind_lt(&qe, &sk_vars[eff_ind_idx], &ind_b.ty) {
            ih_guards.push(lt);
        }
        let ih_fuel = BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]);
        if let Some(r) = range {
            ih_guards.push(lower_expr(pb.ctx, r, &q_env, Some(ih_fuel.clone())));
        }
        let ih_goal = lower_expr(pb.ctx, body, &q_env, Some(ih_fuel.clone()));
        let qvars = vec![(qname, qsort)];
        let triggers = ih_triggers(pb.ctx, triggers, &q_env, &ih_fuel, &ih_goal, &qvars);
        let ih_body = if let Some(g) = ih_guards.into_iter().reduce(BoogieExpr::and) {
            BoogieExpr::implies(g, ih_goal)
        } else {
            ih_goal
        };
        then_cmds.push(BoogieCmd::Assume(BoogieExpr::Quant {
            is_forall: true,
            vars: qvars,
            triggers,
            weight: None,
            body: Box::new(ih_body),
        }));
    } else {
        for ih_quant in multi_ih {
            then_cmds.push(BoogieCmd::Assume(ih_quant));
        }
    }

    let sk_goal = lower_expr(pb.ctx, body, &sk_env, fuel.cloned());
    let mut meta = pb.ctx.alloc_assert(sp, related, msg, kind);
    if let Some(text) = error_message {
        if related.is_some() {
            meta.related_message = Some(text.to_owned());
        } else {
            meta.error_message = Some(text.to_owned());
        }
    }
    then_cmds.push(BoogieCmd::Assert(meta, sk_goal));
    then_cmds.push(BoogieCmd::Assume(BoogieExpr::BoolLit(false)));

    out.push(BoogieCmd::If {
        cond: None,
        then_cmds,
        else_cmds: Vec::new(),
    });
    if assume_after {
        out.push(BoogieCmd::Assume(lower_expr(
            pb.ctx,
            full_expr,
            &pb.env,
            fuel.cloned(),
        )));
    }
}

fn unwrap_single_assign_stmt(mut stmts: &[TypedStmt]) -> Option<&TypedStmt> {
    loop {
        if stmts.len() != 1 {
            return None;
        }
        match &stmts[0].kind {
            TypedStmtKind::Block(inner) => stmts = inner,
            TypedStmtKind::Assign { lhs, rhs }
                if lhs.len() == 1
                    && rhs.len() == 1
                    && matches!(
                        lhs[0],
                        TypedAssignLhs::Index { .. } | TypedAssignLhs::Field { .. }
                    )
                    && matches!(rhs[0], TypedAssignRhs::Expr(_)) =>
            {
                return Some(&stmts[0]);
            }
            _ => return None,
        }
    }
}

/// One symbolic instance of the heap write performed by an aggregate `forall` assignment.
struct ForallWrite {
    qvars: Vec<(String, BoogieSort)>,
    guard: BoogieExpr,
    obj: BoogieExpr,
    field: BoogieExpr,
    value: BoogieExpr,
}

/// Instantiates the write over bound variables named `{prefix}_{id}`; `None` for a local target.
#[allow(clippy::too_many_arguments)]
fn instantiate_forall_write(
    pb: &mut ProcBuilder<'_, '_>,
    prefix: &str,
    binders: &[VarDeclHir],
    range: Option<&TypedExpr>,
    lhs: &TypedAssignLhs,
    rhs_expr: &TypedExpr,
    pre_heap: &BoogieExpr,
    fuel: Option<&BoogieExpr>,
) -> Option<ForallWrite> {
    let mut qvars = Vec::with_capacity(binders.len());
    let mut q_env = pb.env.clone();
    let mut guards = Vec::new();
    for b in binders {
        let qname = format!("{prefix}_{}", b.id.0);
        let qsort = pb.ctx.sort_of_ty(&b.ty);
        let qe = BoogieExpr::var(&qname);
        if let Some(tc) = pb.ctx.type_constraint(&qe, &b.ty) {
            guards.push(tc);
        }
        if let Some(ac) = pb.ctx.binder_alloc_constraint(&qe, &b.ty, pre_heap) {
            guards.push(ac);
        }
        qvars.push((qname, qsort));
        q_env.insert(b.id, qe);
    }
    if let Some(r) = range {
        guards.push(lower_expr(pb.ctx, r, &q_env, fuel.cloned()));
    }
    let guard = guards
        .into_iter()
        .reduce(BoogieExpr::and)
        .unwrap_or(BoogieExpr::BoolLit(true));

    let (obj, field, value) = match lhs {
        TypedAssignLhs::Index {
            receiver,
            indices,
            ty: lhs_ty,
            ..
        } => {
            let obj = lower_expr(pb.ctx, receiver, &q_env, fuel.cloned());
            let idx_exprs: Vec<BoogieExpr> = indices
                .iter()
                .map(|i| lower_expr(pb.ctx, i, &q_env, fuel.cloned()))
                .collect();
            let fld = array_index_field(&idx_exprs);
            let elem_ty = match receiver.ty.unwrap_subset_base() {
                Ty::Array { elem, .. } => (**elem).clone(),
                _ => lhs_ty.clone(),
            };
            let lv = lower_expr(pb.ctx, rhs_expr, &q_env, fuel.cloned());
            let coerced = pb.ctx.coerce_to_expected_sort(lv, &rhs_expr.ty, &elem_ty);
            (obj, fld, pb.ctx.box_expr(coerced, &elem_ty))
        }
        TypedAssignLhs::Field {
            receiver,
            owner,
            field,
            ty,
            ..
        } => {
            let obj = lower_expr(pb.ctx, receiver, &q_env, fuel.cloned());
            let fname = pb.ctx.field_boogie_name(*owner, &receiver.ty, field);
            let lv = lower_expr(pb.ctx, rhs_expr, &q_env, fuel.cloned());
            let coerced = pb.ctx.coerce_to_expected_sort(lv, &rhs_expr.ty, ty);
            (obj, BoogieExpr::var(fname), pb.ctx.box_expr(coerced, ty))
        }
        TypedAssignLhs::Local(..) => return None,
    };
    Some(ForallWrite {
        qvars,
        guard,
        obj,
        field,
        value,
    })
}

#[allow(clippy::too_many_lines)]
fn lower_aggregate_assign_forall(
    pb: &mut ProcBuilder<'_, '_>,
    binders: &[bayleaf_resolve::VarDeclHir],
    range: Option<&TypedExpr>,
    body_stmts: &[TypedStmt],
    sp: Span,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) {
    let Some(assign_stmt) = unwrap_single_assign_stmt(body_stmts) else {
        return;
    };
    let TypedStmtKind::Assign { lhs, rhs } = &assign_stmt.kind else {
        return;
    };
    let TypedAssignRhs::Expr(rhs_expr) = &rhs[0] else {
        return;
    };

    let uses_heap = pb.ctx.heap_methods.contains(&pb.method.id);
    let mut then_cmds = Vec::new();
    let orig_env = pb.env.clone();
    let orig_tys = pb.local_tys.clone();
    let prev_ghost = pb.ctx.in_ghost_wf;
    pb.ctx.in_ghost_wf = true;
    for b in binders {
        let bvar = pb.register_local(b.id, &b.ty);
        assume_var_and_alloc_constraints(
            pb.ctx,
            uses_heap,
            &BoogieExpr::var(&bvar),
            &b.ty,
            &pb.ctx.cur_heap,
            &mut then_cmds,
        );
    }
    if let Some(r) = range {
        pb.emit_wf(r, &mut then_cmds);
        then_cmds.push(BoogieCmd::Assume(lower_expr(
            pb.ctx,
            r,
            &pb.env,
            fuel.cloned(),
        )));
    }
    lower_stmt(pb, assign_stmt, &mut then_cmds);
    then_cmds.push(BoogieCmd::Assume(BoogieExpr::BoolLit(false)));
    pb.ctx.in_ghost_wf = prev_ghost;
    pb.env = orig_env;
    pb.local_tys = orig_tys;

    out.push(BoogieCmd::If {
        cond: None,
        then_cmds,
        else_cmds: Vec::new(),
    });

    if !uses_heap {
        return;
    }

    let heap = pb.ctx.cur_heap.clone();
    let pre_h_e = BoogieExpr::var(pb.bind_local("fa_h", BoogieSort::Heap, heap, out));

    let saved_heap = std::mem::replace(&mut pb.ctx.cur_heap, pre_h_e.clone());
    let mut instantiate = |prefix| {
        instantiate_forall_write(
            pb, prefix, binders, range, &lhs[0], rhs_expr, &pre_h_e, fuel,
        )
    };
    // A local target must stop after one instantiation: lowering consumes fresh-name counters.
    let Some((first, second)) =
        instantiate("fa").and_then(|first| Some((first, instantiate("fa2")?)))
    else {
        pb.ctx.cur_heap = saved_heap;
        return;
    };
    let ForallWrite {
        qvars,
        guard,
        obj: write_obj,
        field: write_fld,
        value: rhs_boxed,
    } = first;
    let mut all_qvars = qvars.clone();
    all_qvars.extend(second.qvars);
    let uniq_meta = pb.ctx.alloc_assert(
        sp,
        None,
        "possible duplicate assignment in forall statement with differing right-hand sides",
        "well-formedness",
    );
    out.push(BoogieCmd::Assert(
        uniq_meta,
        BoogieExpr::forall(
            all_qvars,
            Vec::new(),
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::and(guard.clone(), second.guard),
                    BoogieExpr::and(
                        BoogieExpr::eq(write_obj.clone(), second.obj),
                        BoogieExpr::eq(write_fld.clone(), second.field),
                    ),
                ),
                BoogieExpr::eq(rhs_boxed.clone(), second.value),
            ),
        ),
    ));
    pb.ctx.cur_heap = saved_heap;
    havoc_heap(pb.ctx, &pre_h_e, out);

    let post_read = BoogieExpr::app(
        "read",
        vec![
            pb.ctx.cur_heap.clone(),
            write_obj.clone(),
            write_fld.clone(),
        ],
    );
    let all_mentioned = qvars
        .iter()
        .all(|(qn, _)| crate::lower::expr::boogie_expr_mentions_var(&post_read, qn));
    let triggers = if all_mentioned {
        vec![vec![post_read.clone()]]
    } else {
        Vec::new()
    };
    out.push(BoogieCmd::Assume(BoogieExpr::Quant {
        is_forall: true,
        vars: qvars.clone(),
        triggers,
        weight: None,
        body: Box::new(BoogieExpr::implies(
            guard.clone(),
            BoogieExpr::eq(post_read, rhs_boxed),
        )),
    }));

    let vo = BoogieExpr::var("$o");
    let vf = BoogieExpr::var("$f");
    let post_sel = BoogieExpr::app(
        "read",
        vec![pb.ctx.cur_heap.clone(), vo.clone(), vf.clone()],
    );
    let pre_sel = BoogieExpr::app("read", vec![pre_h_e.clone(), vo.clone(), vf.clone()]);
    let alloc_pre = BoogieExpr::app(
        "Unbox_Bool",
        vec![BoogieExpr::app(
            "read",
            vec![pre_h_e, vo.clone(), BoogieExpr::var("alloc")],
        )],
    );
    let written = BoogieExpr::Quant {
        is_forall: false,
        vars: qvars,
        triggers: Vec::new(),
        weight: None,
        body: Box::new(BoogieExpr::and(
            guard,
            BoogieExpr::and(
                BoogieExpr::eq(vo.clone(), write_obj),
                BoogieExpr::eq(vf, write_fld),
            ),
        )),
    };
    let frame_cond = BoogieExpr::and(
        BoogieExpr::neq(vo, BoogieExpr::var("null")),
        BoogieExpr::and(
            alloc_pre,
            BoogieExpr::Unary(crate::ir::ast::BUnOp::Not, Box::new(written)),
        ),
    );
    out.push(BoogieCmd::Assume(BoogieExpr::Quant {
        is_forall: true,
        vars: vec![
            ("$o".to_owned(), BoogieSort::Ref),
            ("$f".to_owned(), BoogieSort::Field),
        ],
        triggers: vec![vec![post_sel.clone()]],
        weight: None,
        body: Box::new(BoogieExpr::implies(
            frame_cond,
            BoogieExpr::eq(post_sel, pre_sel),
        )),
    }));
}

/// Lower `stmt`. For `find-dead-code`, also capture the state after it, as Dafny does. A label
/// that starts with `#` does not come from the source; it names a special state.
fn lower_stmt(pb: &mut ProcBuilder<'_, '_>, stmt: &TypedStmt, out: &mut Vec<BoogieCmd>) {
    if let Some(proof) = pb.next_proof.take() {
        lower_with_proof(pb, stmt, &proof, out);
        return;
    }
    if let TypedStmtKind::Assert {
        label: Some(label),
        by_block: Some(proof),
        ..
    } = &stmt.kind
        && label == NEXT_STMT_PROOF
    {
        pb.next_proof = Some(proof.clone());
        return;
    }
    if let TypedStmtKind::MethodCall {
        by_block: Some(proof),
        ..
    } = &stmt.kind
    {
        let mut call = stmt.clone();
        if let TypedStmtKind::MethodCall { by_block, .. } = &mut call.kind {
            *by_block = None;
        }
        lower_with_proof(pb, &call, proof, out);
        return;
    }
    let Some(reach) = &mut pb.ctx.reachability else {
        lower_stmt_kind(pb, stmt, out);
        return;
    };
    if let TypedStmtKind::Label { label, stmt: inner } = &stmt.kind
        && let Some(name) = label.strip_prefix('#')
    {
        let (kind, number) = name.split_once('@').unwrap_or((name, ""));
        let suffix = match kind {
            "then" => "#thenBranch",
            "else" => "#elseBranch",
            "end" | "case" => "",
            _ => ": initial state",
        };
        lower_stmt_kind(pb, inner, out);
        pb.capture(inner.span, true, suffix, out);
        if kind == "case"
            && let Some(BoogieCmd::Capture(state)) = out.last_mut()
        {
            state.order = number.parse().unwrap_or(0);
        }
        return;
    }
    // The desugared parts of a statement can have its span. They get no state of their own.
    let inline = std::rc::Rc::clone(&reach.inline);
    let is_captured =
        !matches!(stmt.kind, TypedStmtKind::Return { .. }) && reach.captured.remove(&stmt.span);
    inline_function_call(pb, stmt, &inline, out);
    if let TypedStmtKind::Assert { expr, .. } | TypedStmtKind::Assume { expr, .. } = &stmt.kind
        && has_checked_branch(expr)
    {
        // Dafny checks that the operands are well-formed in branches of their own. Bayleaf leaves
        // out the checks that always succeed, but a branch also starts a new basic block.
        out.push(block_boundary());
    }
    lower_stmt_kind(pb, stmt, out);
    if is_captured {
        pb.capture(stmt.span, true, "", out);
        if let Some(reach) = &mut pb.ctx.reachability {
            reach.captured.insert(stmt.span);
        }
    }
}

const CALL_FRAME_ERROR: &str =
    "modified object in call could not be proved to be in the current modifies clause";

/// Check `stmt` after its proof, in a branch of its own. After that, assume what shows that the
/// values are well-formed, that the assignments are in the frame, and an assertion after `:-`. As in Dafny, the
/// precondition, the termination and the frame of a call stay unknown, and the proof does not
/// help the postconditions if a failure ends the method.
fn lower_with_proof(
    pb: &mut ProcBuilder<'_, '_>,
    stmt: &TypedStmt,
    proof: &[TypedStmt],
    out: &mut Vec<BoogieCmd>,
) {
    let mut checked = Vec::new();
    for s in proof {
        lower_stmt(pb, s, &mut checked);
    }
    let mut cmds = Vec::new();
    let prev_by = pb.ctx.in_call_by_block;
    pb.ctx.in_call_by_block = true;
    lower_stmt(pb, stmt, &mut cmds);
    pb.ctx.in_call_by_block = prev_by;
    let mut own_checks = cmds.clone();
    replace_checks(&mut own_checks, &|meta| match meta.kind {
        "postcondition violation" => Check::Remove,
        _ => Check::Keep,
    });
    let last_check = own_checks.iter().rposition(has_assert);
    own_checks.truncate(last_check.map_or(0, |i| i + 1));
    checked.extend(own_checks);
    checked.push(BoogieCmd::Assume(BoogieExpr::BoolLit(false)));
    out.push(BoogieCmd::If {
        cond: None,
        then_cmds: checked,
        else_cmds: Vec::new(),
    });
    replace_checks(&mut cmds, &|meta| match meta.kind {
        "postcondition violation" => Check::Keep,
        "well-formedness"
        | "read"
        | "assertion violation"
        | AssertMeta::LAMBDA_TYPE_CHECK
        | AssertMeta::TYPE_CHECK
        | AssertMeta::READS_CHECK
        | AssertMeta::READS_CHECK_ONLY => Check::Assume,
        "modifies violation" if meta.message != CALL_FRAME_ERROR => Check::Assume,
        _ => Check::Remove,
    });
    out.extend(cmds);
}

/// Unlike `cmd_has_assert`, this does not count the states for `find-dead-code`.
fn has_assert(cmd: &BoogieCmd) -> bool {
    match cmd {
        BoogieCmd::Assert(..) | BoogieCmd::Goal { .. } => true,
        BoogieCmd::If {
            then_cmds,
            else_cmds,
            ..
        } => then_cmds.iter().chain(else_cmds).any(has_assert),
        BoogieCmd::Block(cmds) | BoogieCmd::LoopScope { body: cmds, .. } => {
            cmds.iter().any(has_assert)
        }
        BoogieCmd::Label(_, inner) => has_assert(inner),
        _ => false,
    }
}

/// Dafny's `SetAssertionOnlyFilter` visits a parent assertion before its proof.
/// A nested selection replaces the enclosing range, without extending past its end.
fn assertion_ranges(ctx: &LowerCtx<'_>, member: Span) -> Vec<std::ops::Range<u32>> {
    let mut ranges = Vec::<std::ops::Range<u32>>::new();
    for (site, kind) in ctx.prog.program.assertion_selections(member) {
        let end = if let Some(index) = ranges.iter().position(|r| r.contains(&site.start)) {
            if kind == AssertOnly::Before {
                ranges[index].end = site.end;
                continue;
            }
            ranges.remove(index).end
        } else {
            member.end
        };
        match kind {
            AssertOnly::Single => ranges.push(site.start..site.end),
            AssertOnly::After => ranges.push(site.start..end),
            AssertOnly::Before => {
                // Every earlier selection intersects this prefix and takes precedence.
                if ranges.is_empty() {
                    ranges.push(member.start..site.end);
                }
            }
        }
    }
    ranges
}

impl LowerCtx<'_> {
    /// Apply the same member-local filter to specification and body obligations, including
    /// generated checks such as call preconditions. Keep the facts of unchecked assertions.
    pub(super) fn push_member_proc(&mut self, mut proc: BoogieProc) {
        let ranges = assertion_ranges(self, proc.span);
        if !ranges.is_empty() {
            let selected = |at: Span| {
                at.file == proc.span.file && ranges.iter().any(|r| r.contains(&at.start))
            };
            replace_checks(&mut proc.body, &|meta| {
                if meta.is_at_exit() {
                    // Method postconditions are free in this mode. Function postconditions
                    // are checked by the function's well-formedness procedure.
                    if proc.is_method_or_ctor {
                        Check::Remove
                    } else {
                        Check::Keep
                    }
                } else if selected(meta.span) {
                    Check::Keep
                } else if AssertMeta::is_non_subsuming(meta.kind) {
                    Check::Remove
                } else {
                    Check::Assume
                }
            });
            if self.track_proof_deps {
                // A suppressed assertion must not be reported as a vacuous proof.
                let omitted: HashSet<_> = self
                    .proof_deps
                    .iter()
                    .filter(|dep| match dep.kind {
                        ProofDepKind::ProofObligation { .. } => !selected(dep.span),
                        ProofDepKind::Ensures => proc.is_method_or_ctor,
                        _ => false,
                    })
                    .map(|dep| &dep.id)
                    .collect();
                self.cur_proc_deps.retain(|id| !omitted.contains(id));
            }
        }
        self.push_proc(proc);
    }
}

fn replace_checks(cmds: &mut Vec<BoogieCmd>, action: &impl Fn(&AssertMeta) -> Check) {
    cmds.retain_mut(|cmd| replace_check(cmd, action));
}

/// Whether `cmd` stays.
fn replace_check(cmd: &mut BoogieCmd, action: &impl Fn(&AssertMeta) -> Check) -> bool {
    if let BoogieCmd::Goal { .. } = cmd {
        if cmd.checks().all(|meta| action(meta) == Check::Remove) {
            return false;
        }
        cmd.replace_goal(action);
    }
    match cmd {
        BoogieCmd::Assert(meta, cond) => match action(meta) {
            Check::Keep => {}
            Check::Assume => {
                let cond = std::mem::replace(cond, BoogieExpr::BoolLit(true));
                *cmd = BoogieCmd::Assume(cond);
            }
            Check::Remove => return false,
        },
        BoogieCmd::If {
            then_cmds,
            else_cmds,
            ..
        } => {
            replace_checks(then_cmds, action);
            replace_checks(else_cmds, action);
        }
        BoogieCmd::Block(cmds) | BoogieCmd::LoopScope { body: cmds, .. } => {
            replace_checks(cmds, action);
        }
        BoogieCmd::Label(_, inner) => {
            if !replace_check(inner, action) {
                **inner = BoogieCmd::Block(Vec::new());
            }
        }
        _ => {}
    }
    true
}

fn has_checked_branch(e: &TypedExpr) -> bool {
    crate::lower::expr::expr_any(e, &mut |sub| {
        matches!(
            sub.kind,
            TypedExprKind::If { .. }
                | TypedExprKind::Quantifier { .. }
                | TypedExprKind::Binary {
                    op: bayleaf_syntax::BinOp::And
                        | bayleaf_syntax::BinOp::Or
                        | bayleaf_syntax::BinOp::Implies
                        | bayleaf_syntax::BinOp::Explies,
                    ..
                }
        )
    })
}

/// Dafny calls the method of a function to inline if the call is the whole right-hand side.
fn inline_function_call(
    pb: &mut ProcBuilder<'_, '_>,
    stmt: &TypedStmt,
    inline: &HashSet<DefId>,
    out: &mut Vec<BoogieCmd>,
) {
    let (TypedStmtKind::Assign { rhs, .. }
    | TypedStmtKind::VarDecl {
        init: Some(TypedVarInit::Assign(rhs)),
        ..
    }) = &stmt.kind
    else {
        return;
    };
    let [TypedAssignRhs::Expr(call)] = rhs.as_slice() else {
        return;
    };
    let TypedExprKind::FunctionCall {
        func,
        receiver,
        args,
        ..
    } = &call.kind
    else {
        return;
    };
    let Some(f) = pb.ctx.functions_by_id.get(func).copied() else {
        return;
    };
    if !inline.contains(func) {
        return;
    }
    let fuel = Some(default_fuel());
    let mut params = Vec::new();
    let actuals = f.this_param.iter().zip(receiver.as_deref());
    for (param, arg) in actuals.chain(f.params.iter().zip(args)) {
        let value = lower_expr(pb.ctx, arg, &pb.env, fuel.clone());
        let value = pb.ctx.coerce_to_expected_sort(value, &arg.ty, &param.ty);
        params.push((format!("v_{}", param.id.0), value));
    }
    let value = lower_expr(pb.ctx, call, &pb.env, fuel);
    let results = f.return_var.iter().map(|r| {
        let value = pb
            .ctx
            .coerce_to_expected_sort(value.clone(), &call.ty, &r.ty);
        (format!("v_{}", r.id.0), value)
    });
    let results = results.collect();
    let heap = method_uses_heap(pb.ctx, pb.method.id).then(|| pb.ctx.cur_heap.clone());
    out.push(BoogieCmd::Inline(Box::new(InlineSite {
        callee: format!("Impl$${}_by_method", f.boogie_name),
        params,
        results,
        heap_before: heap.clone(),
        heap_after: heap,
    })));
}

#[allow(clippy::too_many_lines, clippy::similar_names)]
fn lower_stmt_kind(pb: &mut ProcBuilder<'_, '_>, stmt: &TypedStmt, out: &mut Vec<BoogieCmd>) {
    let fuel = Some(default_fuel());
    let sp = stmt.span;
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => {
            if let [head, body @ ..] = stmts.as_slice()
                && let TypedStmtKind::Modify {
                    frames,
                    is_block_start: true,
                } = &head.kind
            {
                lower_modify_block(pb, frames, head.span, body, out);
                return;
            }
            for s in stmts {
                lower_stmt(pb, s, out);
            }
        }
        TypedStmtKind::Modify { frames, .. } => lower_modify_stmt(pb, frames, sp, out),
        TypedStmtKind::VarDecl { vars, init } => {
            lower_var_decl_stmt(pb, vars, init.as_ref(), sp, out);
        }
        TypedStmtKind::ConstructorDivider => {
            pb.assert_ctor_fields(sp, out);
            pb.assume_ctor_consts(out);
            pb.ctor_consts.clear();
            pb.new_object = None;
        }
        TypedStmtKind::Assign { lhs, rhs } => lower_assign_stmt(pb, lhs, rhs, sp, out),
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            lower_assign_such_that_stmt(pb, lhs, predicate, sp, out);
        }
        TypedStmtKind::MethodCall {
            at_label,
            method,
            owner_args,
            type_args,
            receiver,
            prefix_k,
            args,
            outs,
            by_block,
            ..
        } => {
            let site = MethodCallSite {
                at_label: at_label.as_deref(),
                method: *method,
                owner_args,
                type_args,
                receiver: receiver.as_ref(),
                prefix_k: prefix_k.as_deref(),
                args,
                outs,
                span: pb.ctx.call_token(sp),
                has_by_block: by_block.is_some() || pb.ctx.in_call_by_block,
            };
            lower_method_call_stmt(pb, &site, out);
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => lower_if_stmt(
            pb,
            cond.as_ref(),
            then_branch,
            else_branch.as_deref(),
            fuel,
            out,
        ),
        TypedStmtKind::IfCase { cases } => lower_if_case_stmt(pb, cases, sp, out),
        TypedStmtKind::While {
            cond,
            invariants,
            decreases,
            modifies,
            body,
        } => {
            let spec = WhileSpec {
                loop_label: None,
                cond: cond.as_ref(),
                invariants,
                decreases,
                modifies,
                body: body.as_deref(),
                span: sp,
            };
            lower_while(pb, &spec, out);
        }
        TypedStmtKind::Assert { .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Expect { .. }
        | TypedStmtKind::Print(_)
        | TypedStmtKind::Yield(_)
        | TypedStmtKind::ExprStmt(_)
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Hide { .. } => lower_stmt_spec(pb, stmt, out),
        TypedStmtKind::Return { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. }
        | TypedStmtKind::Label { .. } => lower_stmt_jump_or_label(pb, stmt, out),
        TypedStmtKind::Opaque {
            modifies,
            ensures,
            body,
        } => lower_opaque_stmt(pb, modifies, ensures, body, sp, out),
        TypedStmtKind::Forall {
            binders,
            range,
            ensures: _,
            body: Some(body_stmts),
        } => {
            lower_aggregate_assign_forall(
                pb,
                binders,
                range.as_ref(),
                body_stmts,
                sp,
                fuel.as_ref(),
                out,
            );
        }
        // Desugared by `bayleaf-rewrite` prior to Boogie lowering.
        TypedStmtKind::For { .. }
        | TypedStmtKind::Match { .. }
        | TypedStmtKind::Forall { body: None, .. }
        | TypedStmtKind::Calc { .. } => {}
    }
}

fn mark_first_assert_split_here(cmds: &mut [BoogieCmd]) -> bool {
    for cmd in cmds {
        match cmd {
            BoogieCmd::Assert(meta, _) => {
                meta.is_path_split = true;
                return true;
            }
            BoogieCmd::Block(inner) | BoogieCmd::Goal { parts: inner, .. } => {
                if mark_first_assert_split_here(inner) {
                    return true;
                }
            }
            BoogieCmd::If {
                then_cmds,
                else_cmds,
                ..
            } => {
                if mark_first_assert_split_here(then_cmds)
                    || mark_first_assert_split_here(else_cmds)
                {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn lower_if_stmt(
    pb: &mut ProcBuilder<'_, '_>,
    cond: Option<&TypedExpr>,
    then_branch: &[TypedStmt],
    else_branch: Option<&TypedStmt>,
    fuel: Option<BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) {
    let mut t_cmds = Vec::new();
    let mut e_cmds = Vec::new();
    let mut then_body = then_branch;
    let lcond = cond.and_then(|c| {
        pb.emit_wf(c, out);
        let guard = lower_expr(pb.ctx, c, &pb.env, fuel);
        let Some(choice) = existential_guard(pb, c, &guard, then_branch, &mut t_cmds, out) else {
            return Some(guard);
        };
        let branch = if choice.binds {
            // The quantified guard checked the synthetic declaration. Only
            // the body runs with the satisfying values on this edge.
            then_body = &then_branch[1..];
            t_cmds.push(BoogieCmd::Assume(choice.witness.clone()));
            e_cmds.push(BoogieCmd::Assume(BoogieExpr::not(guard)));
            None
        } else {
            Some(guard)
        };
        if choice.instantiate {
            // !exists x. P(x) entails !P(w), including the domain test.
            e_cmds.push(BoogieCmd::Assume(BoogieExpr::not(choice.witness)));
        }
        branch
    });
    for s in then_body {
        lower_stmt(pb, s, &mut t_cmds);
    }
    if let Some(el) = else_branch {
        lower_stmt(pb, el, &mut e_cmds);
    }
    // Only an unguarded source choice introduces a path split. A binding
    // guard chooses the value, but the two paths exclude each other.
    if cond.is_none() && !t_cmds.is_empty() && !e_cmds.is_empty() {
        mark_first_assert_split_here(&mut t_cmds);
        mark_first_assert_split_here(&mut e_cmds);
    }
    out.push(BoogieCmd::If {
        cond: lcond,
        then_cmds: t_cmds,
        else_cmds: e_cmds,
    });
}

struct GuardChoice {
    witness: BoogieExpr,
    binds: bool,
    instantiate: bool,
}

/// Choose an arbitrary tuple w before an existential guard. The true edge
/// executes with w when P(w). The false edge requires !exists x. P(x),
/// with the domain tests in P so an empty subtype can take the false branch.
fn existential_guard(
    pb: &mut ProcBuilder<'_, '_>,
    cond: &TypedExpr,
    guard: &BoogieExpr,
    then_branch: &[TypedStmt],
    then_cmds: &mut Vec<BoogieCmd>,
    out: &mut Vec<BoogieCmd>,
) -> Option<GuardChoice> {
    let TypedExprKind::Quantifier { binders, .. } = &cond.kind else {
        return None;
    };
    let BoogieExpr::Quant {
        is_forall: false,
        vars: quantified,
        triggers,
        body,
        ..
    } = guard
    else {
        return None;
    };
    // wrap_guard_vars_branch reuses the bound IDs. An ordinary existential
    // and a declaration in its branch have different IDs, even if shadowed.
    let binds = matches!(
        then_branch.first().map(|s| &s.kind),
        Some(TypedStmtKind::VarDecl {
            vars,
            init: Some(TypedVarInit::SuchThat { has_assume: true, .. }),
            ..
        }) if binders.iter().map(|b| b.id).eq(vars.iter().map(|v| v.id))
    );
    // Seed a ground read when the only map select is under a quantifier.
    // Avoid manufacturing new constructor or function applications for
    // triggers. Untriggered arithmetic can be instantiated directly.
    let instantiate = triggers.is_empty()
        || triggers
            .iter()
            .flatten()
            .any(|t| matches!(t, BoogieExpr::Select(..)));
    if !binds && !instantiate {
        return None;
    }
    let vars = binders;
    if vars.is_empty()
        || !vars
            .iter()
            .map(|v| pb.ctx.sort_of_ty(&v.ty))
            .eq(quantified.iter().map(|(_, sort)| sort.clone()))
    {
        return None;
    }
    let uses_heap = method_uses_heap(pb.ctx, pb.method.id);
    let mut names = Vec::with_capacity(vars.len());
    let mut bindings = Vec::with_capacity(vars.len());
    for (v, (q, _)) in vars.iter().zip(quantified) {
        let name = pb.register_local(v.id, &v.ty);
        let value = BoogieExpr::var(&name);
        if binds {
            assume_var_and_alloc_constraints(
                pb.ctx,
                uses_heap,
                &value,
                &v.ty,
                &pb.ctx.cur_heap,
                then_cmds,
            );
        }
        bindings.push((q.clone(), value));
        names.push(name);
    }
    out.push(BoogieCmd::Havoc(names));
    // If T has no values we can still test the false edge with an
    // arbitrary carrier element. Inhabited types supply typed witnesses.
    for (v, (_, value)) in vars.iter().zip(&bindings) {
        if let Some(domain) = pb.ctx.param_domain(value, &v.ty)
            && let Some(inhabited) = pb.ctx.param_inhabited(&v.ty)
        {
            out.push(BoogieCmd::Assume(BoogieExpr::implies(inhabited, domain)));
        }
    }
    Some(GuardChoice {
        witness: BoogieExpr::Let(bindings, body.clone()),
        binds,
        instantiate,
    })
}

struct WhileSpec<'a> {
    loop_label: Option<String>,
    cond: Option<&'a TypedExpr>,
    invariants: &'a [bayleaf_resolve::SpecClauseHir],
    decreases: &'a [TypedDecreases],
    modifies: &'a [TypedExpr],
    body: Option<&'a [TypedStmt]>,
    span: Span,
}

/// What the checks of a loop need to know about its termination measure.
struct LoopMeasure {
    exprs: Vec<TypedExpr>,
    /// The positions of `exprs` in diagnostics.
    spans: Vec<Span>,
    /// Dafny guessed the measure, or tried to.
    inferred: bool,
    yields: Option<BoogieExpr>,
}

/// The variable of an iterator body that counts the `yield` statements.
fn yield_count(pb: &mut ProcBuilder<'_, '_>) -> Option<BoogieExpr> {
    const NAME: &str = "$_yieldCount";
    pb.iterator.as_ref()?;
    if !pb.locals.iter().any(|(name, _)| name == NAME) {
        pb.locals.push((NAME.to_owned(), BoogieSort::Int));
    }
    Some(BoogieExpr::var(NAME))
}

/// The rewriter makes a block from a `for` loop: some declarations and then the loop. A label of
/// the `for` loop is a label of that loop, because `continue` can name it.
fn split_for_loop(stmt: &TypedStmt) -> (&[TypedStmt], &TypedStmt) {
    if let TypedStmtKind::Block(stmts) = &stmt.kind
        && let Some((last, before)) = stmts.split_last()
        && last.span == stmt.span
        && matches!(last.kind, TypedStmtKind::While { .. })
    {
        return (before, last);
    }
    (&[], stmt)
}

/// `while { case .. }`. The parser makes one `if { case .. }` with the position of the loop.
fn is_alternative_loop(spec: &WhileSpec<'_>) -> bool {
    matches!(spec.body, Some([s])
        if s.span == spec.span && matches!(s.kind, TypedStmtKind::IfCase { .. }))
}

/// The measure to check, or `None` if Dafny does not check that the loop terminates: a loop with
/// `decreases *`, and a `for` loop with a bound.
fn loop_measure(
    pb: &mut ProcBuilder<'_, '_>,
    spec: &WhileSpec<'_>,
    has_for_bound: bool,
) -> Option<LoopMeasure> {
    if has_for_bound {
        return None;
    }
    // Resolution permits `for i := a to *` without a `decreases` clause only in a method that has
    // `decreases *`.
    let is_for = is_for_loop(spec);
    if is_for && spec.decreases.is_empty() {
        return None;
    }
    let explicit: Option<Vec<TypedExpr>> = spec
        .decreases
        .iter()
        .map(|d| match d {
            TypedDecreases::Expr(e) => Some(e.clone()),
            TypedDecreases::Star(_) => None,
        })
        .collect();
    let explicit = explicit?;
    let guard = spec
        .cond
        .filter(|_| explicit.is_empty() && !is_alternative_loop(spec));
    let inferred = guard.is_some();
    let exprs = guard.map_or(explicit, guess_loop_measure);
    let spans = exprs.iter().map(|e| e.span).collect();
    let yields = if is_for { None } else { yield_count(pb) };
    Some(LoopMeasure {
        exprs,
        spans,
        inferred: inferred || yields.is_some(),
        yields,
    })
}

/// The values of a measure at one point of the program.
struct MeasureValues {
    yields: Option<BoogieExpr>,
    exprs: Vec<BoogieExpr>,
}

impl LoopMeasure {
    fn current(&self, pb: &mut ProcBuilder<'_, '_>) -> MeasureValues {
        MeasureValues {
            yields: self.yields.clone(),
            exprs: self
                .exprs
                .iter()
                .map(|e| lower_expr(pb.ctx, e, &pb.env, Some(default_fuel())))
                .collect(),
        }
    }

    fn save(
        &self,
        pb: &mut ProcBuilder<'_, '_>,
        name: &str,
        out: &mut Vec<BoogieCmd>,
    ) -> MeasureValues {
        let now = self.current(pb);
        let yields = now
            .yields
            .map(|v| BoogieExpr::var(pb.bind_local(name, BoogieSort::Int, v, out)));
        let exprs = self
            .exprs
            .iter()
            .zip(now.exprs)
            .map(|(e, v)| {
                let sort = pb.ctx.sort_of_ty(&e.ty);
                BoogieExpr::var(pb.bind_local(name, sort, v, out))
            })
            .collect();
        MeasureValues { yields, exprs }
    }

    /// Compares the measure now with an earlier value of it.
    fn steps(&self, pb: &mut ProcBuilder<'_, '_>, old: &MeasureValues) -> Vec<MeasureStep> {
        let now = self.current(pb);
        let mut steps: Vec<MeasureStep> = now
            .yields
            .iter()
            .zip(&old.yields)
            .map(|(n, o)| MeasureStep::increasing(n, o))
            .collect();
        for ((e, n), o) in self.exprs.iter().zip(&now.exprs).zip(&old.exprs) {
            steps.push(MeasureStep::new(pb.ctx, &e.ty, n, o));
        }
        steps
    }
}

/// A `for` loop with a bound, after its translation to a `while` loop.
struct ForBound {
    /// The index is not at the end of its range yet.
    guard: BoogieExpr,
    /// The index is in its range.
    in_range: BoogieExpr,
}

/// The rewriter gives the parts that it makes for a `for` loop the position of the loop.
fn for_bound(
    pb: &mut ProcBuilder<'_, '_>,
    spec: &WhileSpec<'_>,
    out: &mut Vec<BoogieCmd>,
) -> Option<ForBound> {
    let first = spec.invariants.first()?;
    let TypedExprKind::Binary { op, left, right } = &spec.cond?.kind else {
        return None;
    };
    if first.span != spec.span {
        return None;
    }
    let sort = pb.ctx.sort_of_ty(&left.ty);
    let le = if matches!(sort, BoogieSort::BitVec(_)) {
        BBinOp::BvULe
    } else {
        BBinOp::Le
    };
    let index = lower_expr(pb.ctx, left, &pb.env, Some(default_fuel()));
    let end = lower_expr(pb.ctx, right, &pb.env, Some(default_fuel()));
    let start = pb.bind_local("for_start", sort.clone(), index.clone(), out);
    let end = BoogieExpr::var(pb.bind_local("for_end", sort, end, out));
    let start = BoogieExpr::var(start);
    let (low, high) = if *op == bayleaf_syntax::BinOp::Lt {
        (start, end.clone())
    } else {
        (end.clone(), start)
    };
    Some(ForBound {
        in_range: BoogieExpr::and(
            BoogieExpr::bin(le, low, index.clone()),
            BoogieExpr::bin(le, index.clone(), high),
        ),
        guard: BoogieExpr::neq(index, end),
    })
}

fn is_step(spec: &WhileSpec<'_>, stmt: &TypedStmt) -> bool {
    stmt.span == spec.span && matches!(stmt.kind, TypedStmtKind::Assign { .. })
}

/// The rewriter puts the step of a `for` loop first (`downto`) or last (`to`) in the body.
fn is_for_loop(spec: &WhileSpec<'_>) -> bool {
    spec.body.is_some_and(|stmts| {
        let mut ends = stmts.first().into_iter().chain(stmts.last());
        ends.any(|s| is_step(spec, s))
    })
}

/// The step at the end of the body of an upward `for` loop. A `continue` also goes to this step.
fn for_step<'a>(spec: &WhileSpec<'a>) -> Option<&'a TypedStmt> {
    let last = spec.body?.last()?;
    // In a `downto` loop with an empty body, the step is also the last statement. No `continue`
    // can skip it, so its place makes no difference.
    is_step(spec, last).then_some(last)
}

/// Since `pre_heap`, the heap changed only in the current frame.
fn assume_current_frame_preservation(
    pb: &mut ProcBuilder<'_, '_>,
    pre_heap: &BoogieExpr,
    out: &mut Vec<BoogieCmd>,
) {
    let fuel = default_fuel();
    let cur_heap = pb.ctx.cur_heap.clone();
    let fields = fields_in_frame(pb);
    let o = BoogieExpr::var("$o");
    let is_in_frame = |target: FrameTarget<'_>| obj_modifiable(pb, &o, target, Some(&fuel));
    assume_frame_preservation(pre_heap, &cur_heap, &fields, is_in_frame, out);
}

/// `modify frames;` gives arbitrary values to the fields in `frames`. The statement with a block
/// has only the check of the frame, which [`lower_modify_block`] uses.
fn lower_modify_stmt(
    pb: &mut ProcBuilder<'_, '_>,
    frames: &[TypedExpr],
    span: Span,
    out: &mut Vec<BoogieCmd>,
) {
    let frame = modify_frame(pb, frames, span, out);
    let pre_heap = frame.entry_heap;
    havoc_heap(pb.ctx, &pre_heap, out);
    let cur_heap = pb.ctx.cur_heap.clone();
    let fields = frame
        .objects
        .iter()
        .filter_map(|i| i.field.clone())
        .collect();
    let o = BoogieExpr::var("$o");
    let is_in_frame = |target: FrameTarget<'_>| obj_in_items(pb.ctx, &o, &frame.objects, target);
    assume_frame_preservation(&pre_heap, &cur_heap, &fields, is_in_frame, out);
    if is_ghost_frame(pb, span) {
        assume_only_ghost_fields_change(&pre_heap, &cur_heap, out);
    }
}

/// `modify frames { body }`: the body can change only `frames`.
fn lower_modify_block(
    pb: &mut ProcBuilder<'_, '_>,
    frames: &[TypedExpr],
    span: Span,
    body: &[TypedStmt],
    out: &mut Vec<BoogieCmd>,
) {
    let frame = modify_frame(pb, frames, span, out);
    let outer = pb.loop_modifies.replace(frame);
    for s in body {
        lower_stmt(pb, s, out);
    }
    pb.loop_modifies = outer;
}

/// Checks the frame of a `modify` statement against the current frame.
fn modify_frame(
    pb: &mut ProcBuilder<'_, '_>,
    frames: &[TypedExpr],
    span: Span,
    out: &mut Vec<BoogieCmd>,
) -> LoopModifies {
    let (frame, checks) = lower_frame(pb, frames, out);
    let meta = pb.ctx.alloc_assert(
        span,
        None,
        "modified object in modify statement could not be proved to be in the current modifies clause",
        "modifies violation",
    );
    out.push(BoogieCmd::Assert(meta, crate::lower::conjunction(checks)));
    frame
}

/// Checks the `modifies` clause of a loop against the current frame, and returns the frame that it
/// makes for the loop.
fn loop_modifies(
    pb: &mut ProcBuilder<'_, '_>,
    spec: &WhileSpec<'_>,
    out: &mut Vec<BoogieCmd>,
) -> LoopModifies {
    let (frame, checks) = lower_frame(pb, spec.modifies, out);
    let meta = pb.ctx.alloc_assert(
        spec.span,
        None,
        "modified object in loop modifies clause could not be proved to be in the current modifies clause",
        "modifies violation",
    );
    out.push(BoogieCmd::Assert(meta, crate::lower::conjunction(checks)));
    frame
}

/// The current values of `frames`, and for each one the condition that the current frame has it.
fn lower_frame(
    pb: &mut ProcBuilder<'_, '_>,
    frames: &[TypedExpr],
    out: &mut Vec<BoogieCmd>,
) -> (LoopModifies, Vec<BoogieExpr>) {
    let fuel = Some(default_fuel());
    let heap = pb.ctx.cur_heap.clone();
    let entry_heap = BoogieExpr::var(pb.bind_local("loop_frame_h", BoogieSort::Heap, heap, out));
    let owner = pb.method.enclosing_datatype;
    let mut objects = Vec::with_capacity(frames.len());
    let mut checks = Vec::with_capacity(frames.len());
    for item in frames {
        pb.emit_wf(item, out);
        let (value, ty) = lower_frame_expr(pb.ctx, item, &pb.env, fuel.clone());
        let sort = pb.ctx.sort_of_ty(&ty);
        let value = BoogieExpr::var(pb.bind_local("loop_frame", sort, value, out));
        let field = frame_field(pb.ctx, owner, item);
        let item = || FrameItem {
            value: value.clone(),
            ty: ty.clone(),
            field: field.clone(),
        };
        checks.push(frame_item_modifiable(pb, item(), fuel.as_ref()));
        objects.push(item());
    }
    let frame = LoopModifies {
        entry_heap,
        objects,
    };
    (frame, checks)
}

fn havoc_while_heap(
    pb: &mut ProcBuilder<'_, '_>,
    loop_h0: &str,
    span: Span,
    out: &mut Vec<BoogieCmd>,
) {
    let lh0_e = BoogieExpr::var(loop_h0);
    out.push(BoogieCmd::Assume(BoogieExpr::and(
        BoogieExpr::app("$IsGoodHeap", vec![pb.ctx.cur_heap.clone()]),
        BoogieExpr::app("$HeapSucc", vec![lh0_e.clone(), pb.ctx.cur_heap.clone()]),
    )));
    out.push(assume_heap_pred("$IsHeapAnchor", &pb.ctx.cur_heap));
    assume_current_frame_preservation(pb, &lh0_e, out);
    if pb.ctx.has_ghost_frames && is_ghost_frame(pb, span) {
        assume_only_ghost_fields_change(&lh0_e, &pb.ctx.cur_heap, out);
    }
}

/// Saves values before the loop in `out`, writes what holds for each iteration to `head`, and
/// returns the variables that an iteration can change.
fn havoc_while_state(
    pb: &mut ProcBuilder<'_, '_>,
    spec: &WhileSpec<'_>,
    modified_ids: &BTreeSet<LocalId>,
    out: &mut Vec<BoogieCmd>,
    head: &mut Vec<BoogieCmd>,
) -> Vec<String> {
    let caller_uses_heap = method_uses_heap(pb.ctx, pb.method.id);
    let mut havoc_vars = Vec::new();
    let mut mod_var_tys: Vec<(String, Ty)> = Vec::new();
    let mut defass_preserves = Vec::new();
    for lid in modified_ids {
        if let Some(BoogieExpr::Var(vname)) = pb.env.get(lid).cloned() {
            havoc_vars.push(vname.clone());
            if let Some(ty) = pb.local_tys.get(lid).cloned() {
                mod_var_tys.push((vname, ty));
            }
        }
        if let Some(DefassTracker { dvar, .. }) = pb.tracked_defass.get(lid).cloned() {
            let value = BoogieExpr::var(&dvar);
            let pre = pb.bind_local("defass_pre", BoogieSort::Bool, value, out);
            havoc_vars.push(dvar.clone());
            defass_preserves.push((pre, dvar));
        }
    }
    if !pb.ctx.ctor_defass_fields.is_empty()
        && let Some(stmts) = spec.body
    {
        let mut mod_fields = BTreeSet::new();
        collect_modified_this_fields(pb, stmts, &mut mod_fields);
        for fname in mod_fields {
            if let Some(dvar) = pb.ctx.ctor_defass_fields.get(&fname).cloned() {
                let value = BoogieExpr::var(&dvar);
                let pre = pb.bind_local("defass_pre", BoogieSort::Bool, value, out);
                havoc_vars.push(dvar.clone());
                defass_preserves.push((pre, dvar));
            }
        }
    }
    let changes_heap = spec.body.map_or_else(
        || {
            pb.ctx
                .bodyless_loops
                .get(&spec.span)
                .is_some_and(|f| f.heap)
        },
        |stmts| stmts_mutate_heap(pb.ctx.bodyless_loops, stmts),
    );
    let loop_mutates_heap = caller_uses_heap && changes_heap;
    if loop_mutates_heap {
        let before = pb.ctx.cur_heap.clone();
        let lh0 = pb.bind_local("loop_h0", BoogieSort::Heap, before, out);
        havoc_vars.push("$Heap".to_owned());
        havoc_while_heap(pb, &lh0, spec.span, head);
    }
    if let Some(BoogieExpr::Var(count)) = yield_count(pb) {
        havoc_vars.push(count);
    }
    for (vname, ty) in mod_var_tys {
        pb.assume_type_if_assigned(&vname, &ty, head);
    }
    for (pre, dvar) in defass_preserves {
        head.push(BoogieCmd::Assume(BoogieExpr::implies(
            BoogieExpr::var(pre),
            BoogieExpr::var(dvar),
        )));
    }
    havoc_vars
}

fn emit_loop_check(
    pb: &mut ProcBuilder<'_, '_>,
    span: Span,
    message: &str,
    kind: &'static str,
    check: BoogieExpr,
    out: &mut Vec<BoogieCmd>,
) {
    let meta = pb.ctx.alloc_assert(span, None, message, kind);
    out.push(BoogieCmd::Assert(meta, check));
}

fn emit_invariant_checks(
    pb: &mut ProcBuilder<'_, '_>,
    inv: &SpecClauseHir,
    message: &str,
    kind: &'static str,
    out: &mut Vec<BoogieCmd>,
) {
    let check = lower_assert_expr(pb.ctx, &inv.expr, &pb.env, Some(default_fuel()));
    let error = GoalError {
        at: None,
        message,
        kind,
    };
    let mut goal = split_goal(pb.ctx, &inv.expr, check);
    if !goal.is_split {
        // Like Dafny, report the invariant at the parenthesis before it.
        let (whole, inner) = (inv.span, inv.expr.span);
        let has_parentheses =
            whole.file == inner.file && whole.start < inner.start && inner.end < whole.end;
        for part in goal.parts.iter_mut().filter(|_| has_parentheses) {
            part.at = whole;
        }
    }
    goal.emit(pb.ctx, &error, out, |meta| {
        meta.related_message.clone_from(&inv.error_message);
    });
}

fn lower_while_iter_branch(
    pb: &mut ProcBuilder<'_, '_>,
    spec: &WhileSpec<'_>,
    invariants: &[SpecClauseHir],
    eff_label: &str,
    measure: Option<&LoopMeasure>,
    targets: &[String],
) -> Vec<BoogieCmd> {
    if spec.body.is_none() {
        // The havoc tells the interval analysis what an iteration can change.
        return vec![
            BoogieCmd::Havoc(targets.to_vec()),
            BoogieCmd::Assume(BoogieExpr::BoolLit(false)),
        ];
    }
    let mut iter_cmds = Vec::new();
    let measure = measure.map(|m| (m, m.save(pb, "decr", &mut iter_cmds)));

    let step = for_step(spec);
    let mut stmts = spec.body.unwrap_or_default();
    if step.is_some() {
        stmts = stmts.split_last().map_or(stmts, |(_, rest)| rest);
    }
    pb.loop_labels.push(eff_label.to_owned());
    pb.label_scopes
        .insert(eff_label.to_owned(), pb.reveal_scopes);
    for s in stmts {
        lower_stmt(pb, s, &mut iter_cmds);
    }
    pb.loop_labels.pop();
    iter_cmds.push(BoogieCmd::ContinueTarget);
    if let Some(step) = step {
        lower_stmt(pb, step, &mut iter_cmds);
    }

    if let Some((measure, old)) = measure {
        let steps = measure.steps(pb, &old);
        let first_expr = usize::from(measure.yields.is_some());
        for (k, message, check) in measure_bounds(&steps, " at end of loop iteration") {
            let span = measure.spans[k - first_expr];
            emit_loop_check(
                pb,
                span,
                &message,
                "termination violation",
                check,
                &mut iter_cmds,
            );
        }
        let message = if measure.inferred {
            "cannot prove termination; try supplying a decreases clause for the loop"
        } else {
            "decreases expression could not be proved to decrease"
        };
        emit_loop_check(
            pb,
            spec.span,
            message,
            "termination violation",
            measure_decreases(&steps),
            &mut iter_cmds,
        );
    }

    iterator::assert_new_is_fresh(pb, spec.span, &mut iter_cmds);
    for inv in invariants {
        emit_invariant_checks(
            pb,
            inv,
            "this invariant could not be proved to be maintained by the loop",
            AssertMeta::INVARIANT,
            &mut iter_cmds,
        );
    }
    iter_cmds.push(BoogieCmd::Assume(BoogieExpr::BoolLit(false)));
    iter_cmds
}

/// Like `$w$loop` in Dafny: a variable that says if the invariants hold, for invariants with calls.
/// In the other case the loop only checks that the invariants are well-formed, and this check must
/// not know `#canCall` for their calls.
fn invariants_with_calls_guard(
    pb: &mut ProcBuilder<'_, '_>,
    entry_checks: &[BoogieCmd],
) -> Option<BoogieExpr> {
    let has_call = entry_checks.iter().any(|cmd| {
        matches!(cmd, BoogieCmd::Assert(_, expr) | BoogieCmd::Goal { whole: expr, .. }
            if pb.ctx.can_call.assumption(expr).is_some())
    });
    has_call.then(|| {
        let name = pb.ctx.fresh_var("$w$loop");
        pb.locals.push((name.clone(), BoogieSort::Bool));
        BoogieExpr::var(name)
    })
}

/// A branch that makes the checks in `cmds` and then stops. `None` if there is no check.
pub(super) fn separate_check(mut cmds: Vec<BoogieCmd>) -> Option<BoogieCmd> {
    if !cmds.iter().any(cmd_has_assert) {
        return None;
    }
    cmds.push(BoogieCmd::Assume(BoogieExpr::BoolLit(false)));
    Some(BoogieCmd::If {
        cond: None,
        then_cmds: cmds,
        else_cmds: Vec::new(),
    })
}

/// Dafny assumes the invariants only on one of two paths from the head. Thus the head is reachable
/// even if the invariants are never true.
fn capture_loop_head(pb: &ProcBuilder<'_, '_>, spec: &WhileSpec<'_>, out: &mut Vec<BoogieCmd>) {
    if pb.ctx.reachability.is_some() {
        pb.capture(spec.span, false, ": after some loop iterations", out);
        out.push(block_boundary());
    }
}

/// Lower the first `visits` visits of the loop head, as Boogie's `/loopUnroll` does. An execution
/// that visits the loop head more often is ignored.
///
/// The visits follow each other, so that their number does not limit the later recursive passes:
/// a scope for the whole loop has one scope for each visit, which `continue` ends.
fn lower_unrolled_while(
    pb: &mut ProcBuilder<'_, '_>,
    spec: &WhileSpec<'_>,
    eff_label: &str,
    visits: usize,
    out: &mut Vec<BoogieCmd>,
) {
    let exit_label = format!("{eff_label}$exit");
    let mut all = Vec::new();
    for _ in 0..visits {
        lower_loop_visit(pb, spec, eff_label, &exit_label, &mut all);
    }
    all.push(block_boundary());
    all.push(BoogieCmd::Assume(BoogieExpr::BoolLit(false)));
    out.push(BoogieCmd::LoopScope {
        label: Some(exit_label),
        body: all,
    });
}

fn lower_loop_visit(
    pb: &mut ProcBuilder<'_, '_>,
    spec: &WhileSpec<'_>,
    eff_label: &str,
    exit_label: &str,
    out: &mut Vec<BoogieCmd>,
) {
    let fuel = Some(default_fuel());
    capture_loop_head(pb, spec, out);
    for inv in spec.invariants {
        let cond = lower_expr(pb.ctx, &inv.expr, &pb.env, fuel.clone());
        out.push(BoogieCmd::Assume(cond));
    }
    if let Some(c) = spec.cond {
        pb.emit_wf(c, out);
    }
    let mut then_cmds = lower_while_iter_branch(pb, spec, &[], eff_label, None, &[]);
    // The next visit replaces the final `assume false`.
    then_cmds.pop();
    leave_loop_by(&mut then_cmds, eff_label, exit_label, false);
    let cond = spec
        .cond
        .map(|c| lower_expr(pb.ctx, c, &pb.env, fuel.clone()));
    out.push(BoogieCmd::LoopScope {
        label: Some(eff_label.to_owned()),
        // The second command shows that the branch does not jump back to the head.
        body: vec![
            BoogieCmd::If {
                cond,
                then_cmds,
                else_cmds: vec![BoogieCmd::Break(Some(exit_label.to_owned()))],
            },
            BoogieCmd::Block(Vec::new()),
        ],
    });
}

/// Let each `break` out of the loop `label` go to `exit_label`. In a scope in the body, a `break`
/// without a label ends that scope.
fn leave_loop_by(cmds: &mut [BoogieCmd], label: &str, exit_label: &str, is_nested: bool) {
    for cmd in cmds {
        match cmd {
            BoogieCmd::Break(target) => {
                if target.as_deref().map_or(!is_nested, |t| t == label) {
                    *target = Some(exit_label.to_owned());
                }
            }
            BoogieCmd::Block(cmds) => leave_loop_by(cmds, label, exit_label, is_nested),
            BoogieCmd::If {
                then_cmds,
                else_cmds,
                ..
            } => {
                leave_loop_by(then_cmds, label, exit_label, is_nested);
                leave_loop_by(else_cmds, label, exit_label, is_nested);
            }
            BoogieCmd::LoopScope { body, .. } => leave_loop_by(body, label, exit_label, true),
            BoogieCmd::Label(_, inner) => {
                leave_loop_by(std::slice::from_mut(inner), label, exit_label, true);
            }
            _ => {}
        }
    }
}

/// Lowers a loop to one arbitrary iteration. `intervals` reads the first four commands of the
/// `LoopScope`: the havoc of the changed variables, a block of assumptions about them, a block of
/// facts that Boogie also gives to its interval analysis, and a block that checks the measure.
#[allow(clippy::too_many_lines)]
fn lower_while(pb: &mut ProcBuilder<'_, '_>, spec: &WhileSpec<'_>, out: &mut Vec<BoogieCmd>) {
    if let Some(visits) = pb.ctx.reachability.as_ref().and_then(|r| r.loop_unroll) {
        let label = spec
            .loop_label
            .clone()
            .unwrap_or_else(|| pb.ctx.fresh_var("$loop"));
        if visits == 0 {
            // The states in the loop are still a part of the output.
            lower_unrolled_while(pb, spec, &label, 0, out);
        }
        lower_unrolled_while(pb, spec, &label, visits.max(1), out);
        return;
    }
    let fuel = Some(default_fuel());
    let outer_frame = if spec.modifies.is_empty() || !method_uses_heap(pb.ctx, pb.method.id) {
        None
    } else {
        let frame = loop_modifies(pb, spec, out);
        Some(pb.loop_modifies.replace(frame))
    };
    if let Some(visits) = pb.ctx.reachability.as_ref().and_then(|r| r.loop_unroll) {
        let label = (spec.loop_label.clone()).unwrap_or_else(|| pb.ctx.fresh_var("$loop"));
        if visits == 0 {
            // The states in the loop are still a part of the output.
            lower_unrolled_while(pb, spec, &label, 0, out);
        }
        lower_unrolled_while(pb, spec, &label, visits.max(1), out);
        if let Some(outer) = outer_frame {
            pb.loop_modifies = outer;
        }
        return;
    }
    let bound = for_bound(pb, spec, out);
    // `bound` replaces the invariant that the rewriter makes for a `for` loop.
    let invariants = if bound.is_some() {
        spec.invariants.get(1..).unwrap_or_default()
    } else {
        spec.invariants
    };
    let carried = spec.body.map_or_else(
        || {
            let frame = pb.ctx.bodyless_loops.get(&spec.span);
            CarriedLoopState {
                modified: frame.into_iter().flat_map(|f| &f.locals).copied().collect(),
                has_back_edge: true,
            }
        },
        |stmts| collect_loop_carried_state(pb.ctx.bodyless_loops, stmts, &pb.loop_labels),
    );
    let guard_is_false = spec
        .cond
        .is_some_and(|c| matches!(c.kind, TypedExprKind::BoolLit(false)));
    // Boogie uses its plain assertion diagnostic when a loop has no back edge.
    let (entry_message, entry_kind) = if carried.has_back_edge && !guard_is_false {
        (
            "this loop invariant could not be proved on entry",
            AssertMeta::INVARIANT,
        )
    } else {
        (
            "loop invariant violation",
            AssertMeta::INVARIANT_NO_BACK_EDGE,
        )
    };
    let prev_ghost = pb.ctx.in_ghost_wf;
    pb.ctx.in_ghost_wf = true;
    let mut entry_checks = Vec::new();
    // `find-dead-code` does not check invariants, and does not assume them before the loop.
    let checked = if pb.ctx.reachability.is_some() {
        &[]
    } else {
        invariants
    };
    for inv in checked {
        emit_invariant_checks(pb, inv, entry_message, entry_kind, &mut entry_checks);
    }
    pb.ctx.in_ghost_wf = prev_ghost;
    let use_invariants = invariants_with_calls_guard(pb, &entry_checks);
    match &use_invariants {
        Some(guard) => out.push(BoogieCmd::If {
            cond: Some(guard.clone()),
            then_cmds: entry_checks,
            else_cmds: Vec::new(),
        }),
        None => out.append(&mut entry_checks),
    }
    iterator::assert_new_is_fresh(pb, spec.span, out);

    let measure = loop_measure(pb, spec, bound.is_some());
    let is_seq = |e: &TypedExpr| matches!(e.ty.unwrap_newtype_and_subset_base(), Ty::Seq(_));
    if measure.as_ref().is_some_and(|m| m.exprs.iter().any(is_seq)) {
        out.push(BoogieCmd::Assume(sequence_rank_fact()));
    }
    let initial = measure.as_ref().map(|m| m.save(pb, "decr_init", out));

    let mut head = Vec::new();
    let havoc_vars = havoc_while_state(pb, spec, &carried.modified, out, &mut head);
    iterator::assume_loop_head(pb, spec, &mut head);
    capture_loop_head(pb, spec, &mut head);

    let head_facts = head.len();
    let one_step_fuel = Some(BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]));
    for inv in invariants {
        let high = lower_expr(pb.ctx, &inv.expr, &pb.env, fuel.clone());
        let low = lower_expr(pb.ctx, &inv.expr, &pb.env, one_step_fuel.clone());
        head.push(
            pb.ctx
                .tracked_assume(inv.expr.span, ProofDepKind::Invariant, high.clone()),
        );
        if low != high {
            head.push(BoogieCmd::Assume(low));
        }
    }

    let mut facts = Vec::new();
    if let Some(b) = &bound {
        facts.push(BoogieCmd::Assume(b.in_range.clone()));
    }
    let mut measure_wf = Vec::new();
    if let (Some(m), Some(initial)) = (&measure, &initial) {
        // Each iteration makes the measure smaller, so it is never larger than before the loop.
        let not_larger = measure_at_most(&m.steps(pb, initial));
        if not_larger != BoogieExpr::BoolLit(true) {
            facts.push(BoogieCmd::Assume(not_larger));
        }
        pb.ctx.in_ghost_wf = true;
        for e in &m.exprs {
            pb.emit_wf(e, &mut measure_wf);
        }
        pb.ctx.in_ghost_wf = prev_ghost;
        measure_wf = separate_check(measure_wf).into_iter().collect();
    }
    // Like Dafny, check that the invariants are well-formed in each iteration, in a branch that
    // gives no fact to the rest of the proof.
    let mut invariant_wf = facts.clone();
    pb.ctx.in_ghost_wf = true;
    for inv in invariants {
        pb.emit_wf_condition(&inv.expr, &mut invariant_wf);
        let holds = lower_expr(pb.ctx, &inv.expr, &pb.env, fuel.clone());
        invariant_wf.push(BoogieCmd::Assume(holds));
    }
    pb.ctx.in_ghost_wf = prev_ghost;
    let mut invariant_wf = separate_check(invariant_wf);
    if let Some(guard) = use_invariants {
        match &mut invariant_wf {
            Some(BoogieCmd::If { cond, .. }) => *cond = Some(BoogieExpr::not(guard)),
            _ => invariant_wf = Some(BoogieCmd::Assume(guard)),
        }
    }
    // A loop without a body has no second iteration, so these checks see the state on entry.
    if spec.body.is_none() {
        out.extend(invariant_wf);
    } else {
        head.splice(head_facts..head_facts, invariant_wf);
    }
    let mut loop_body = vec![
        BoogieCmd::Havoc(havoc_vars.clone()),
        BoogieCmd::Block(head),
        BoogieCmd::Block(facts),
        BoogieCmd::Block(measure_wf),
    ];

    let eff_label = spec
        .loop_label
        .clone()
        .unwrap_or_else(|| pb.ctx.fresh_var("$loop"));
    let lcond = match (bound, spec.cond) {
        (Some(b), _) => Some(b.guard),
        (None, Some(c)) => {
            pb.emit_wf(c, &mut loop_body);
            Some(lower_expr(pb.ctx, c, &pb.env, fuel))
        }
        (None, None) => None,
    };
    let then_cmds = lower_while_iter_branch(
        pb,
        spec,
        invariants,
        &eff_label,
        measure.as_ref(),
        &havoc_vars,
    );
    let else_cmds = lcond
        .iter()
        .map(|c| BoogieCmd::Assume(BoogieExpr::not(c.clone())))
        .collect();
    loop_body.push(BoogieCmd::If {
        cond: lcond,
        then_cmds,
        else_cmds,
    });
    out.push(BoogieCmd::LoopScope {
        label: Some(eff_label),
        body: loop_body,
    });
    if let Some(outer) = outer_frame {
        pb.loop_modifies = outer;
    }
}

#[derive(Default)]
struct CarriedLoopState {
    modified: BTreeSet<LocalId>,
    has_back_edge: bool,
}

/// The variables whose change in one iteration a later iteration can see. `outer` has the labels
/// of the loops around this one.
fn collect_loop_carried_state(
    loops: &LoopFrames,
    stmts: &[TypedStmt],
    outer: &[String],
) -> CarriedLoopState {
    let mut top_cur = BTreeSet::new();
    let mut carried = CarriedLoopState::default();
    if collect_loop_carried_seq(loops, stmts, outer, &mut top_cur, &mut carried) {
        carried.has_back_edge = true;
        carried.modified.extend(top_cur);
    }
    carried
}

fn collect_loop_carried_seq(
    loops: &LoopFrames,
    stmts: &[TypedStmt],
    outer: &[String],
    cur: &mut BTreeSet<LocalId>,
    out_carried: &mut CarriedLoopState,
) -> bool {
    for stmt in stmts {
        if !collect_loop_carried_stmt(loops, stmt, outer, cur, out_carried) {
            return false;
        }
    }
    true
}

fn collect_loop_carried_branch(
    loops: &LoopFrames,
    stmt: &TypedStmt,
    outer: &[String],
    cur: &mut BTreeSet<LocalId>,
    out_carried: &mut CarriedLoopState,
) -> bool {
    match &stmt.kind {
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            let mut then_cur = cur.clone();
            let mut else_cur = cur.clone();
            let t_fall =
                collect_loop_carried_seq(loops, then_branch, outer, &mut then_cur, out_carried);
            let e_fall = else_branch.as_ref().is_none_or(|el| {
                collect_loop_carried_stmt(loops, el, outer, &mut else_cur, out_carried)
            });
            if t_fall {
                cur.extend(then_cur);
            }
            if e_fall {
                cur.extend(else_cur);
            }
            t_fall || e_fall
        }
        TypedStmtKind::IfCase { cases } => {
            let orig = cur.clone();
            let mut any_fall = false;
            for (_, b, _) in cases {
                let mut b_cur = orig.clone();
                if collect_loop_carried_seq(loops, b, outer, &mut b_cur, out_carried) {
                    any_fall = true;
                    cur.extend(b_cur);
                }
            }
            any_fall
        }
        TypedStmtKind::Match { cases, .. } => {
            let orig = cur.clone();
            let mut any_fall = false;
            for case in cases {
                let mut c_cur = orig.clone();
                if collect_loop_carried_seq(loops, &case.body, outer, &mut c_cur, out_carried) {
                    any_fall = true;
                    cur.extend(c_cur);
                }
            }
            any_fall
        }
        _ => true,
    }
}

fn collect_loop_carried_stmt(
    loops: &LoopFrames,
    stmt: &TypedStmt,
    outer: &[String],
    cur: &mut BTreeSet<LocalId>,
    out_carried: &mut CarriedLoopState,
) -> bool {
    match &stmt.kind {
        TypedStmtKind::Block(xs) | TypedStmtKind::Opaque { body: xs, .. } => {
            collect_loop_carried_seq(loops, xs, outer, cur, out_carried)
        }
        TypedStmtKind::VarDecl { vars, .. } => {
            for v in vars {
                cur.insert(v.id);
            }
            true
        }
        TypedStmtKind::Assign { lhs, .. } | TypedStmtKind::AssignSuchThat { lhs, .. } => {
            for l in lhs {
                if let TypedAssignLhs::Local(id, _, _, _) = l {
                    cur.insert(*id);
                }
            }
            true
        }
        TypedStmtKind::MethodCall { outs, .. } => {
            for o in outs {
                if let TypedAssignLhs::Local(id, _, _, _) = o {
                    cur.insert(*id);
                }
            }
            true
        }
        TypedStmtKind::Break { .. } | TypedStmtKind::Return { .. } => false,
        TypedStmtKind::Continue { label, count } => {
            let leaves_loop = label
                .as_ref()
                .map_or(*count > 1, |label| outer.contains(label));
            if !leaves_loop {
                out_carried.has_back_edge = true;
                out_carried.modified.extend(cur.iter().copied());
            }
            false
        }
        TypedStmtKind::If { .. } | TypedStmtKind::IfCase { .. } | TypedStmtKind::Match { .. } => {
            collect_loop_carried_branch(loops, stmt, outer, cur, out_carried)
        }
        TypedStmtKind::While { body: Some(b), .. }
        | TypedStmtKind::Forall { body: Some(b), .. } => {
            for s in b {
                collect_modified_locals(loops, s, cur);
            }
            true
        }
        TypedStmtKind::For {
            var, body: Some(b), ..
        } => {
            cur.insert(var.id);
            for s in b {
                collect_modified_locals(loops, s, cur);
            }
            true
        }
        TypedStmtKind::Assert { by_block, .. } => by_block
            .as_deref()
            .is_none_or(|b| collect_loop_carried_seq(loops, b, outer, cur, out_carried)),
        // A `break` to this label goes on after the statement, so each change in it counts.
        TypedStmtKind::Label { stmt: inner, .. } => {
            collect_loop_carried_stmt(loops, inner, outer, cur, out_carried);
            collect_modified_locals(loops, inner, cur);
            true
        }
        TypedStmtKind::While { body: None, .. } | TypedStmtKind::For { body: None, .. } => {
            collect_modified_locals(loops, stmt, cur);
            true
        }
        TypedStmtKind::ExprStmt(_)
        | TypedStmtKind::Forall { body: None, .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Expect { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Print(_)
        | TypedStmtKind::Modify { .. }
        | TypedStmtKind::Yield(_) => true,
    }
}

fn collect_modified_locals(loops: &LoopFrames, stmt: &TypedStmt, out: &mut BTreeSet<LocalId>) {
    match &stmt.kind {
        TypedStmtKind::Block(xs) | TypedStmtKind::Opaque { body: xs, .. } => {
            for s in xs {
                collect_modified_locals(loops, s, out);
            }
        }
        TypedStmtKind::VarDecl { vars, .. } => {
            for v in vars {
                out.insert(v.id);
            }
        }
        TypedStmtKind::Assign { lhs, .. } | TypedStmtKind::AssignSuchThat { lhs, .. } => {
            for l in lhs {
                if let TypedAssignLhs::Local(id, _, _, _) = l {
                    out.insert(*id);
                }
            }
        }
        TypedStmtKind::MethodCall { outs, .. } => {
            for o in outs {
                if let TypedAssignLhs::Local(id, _, _, _) = o {
                    out.insert(*id);
                }
            }
        }
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            for s in then_branch {
                collect_modified_locals(loops, s, out);
            }
            if let Some(el) = else_branch {
                collect_modified_locals(loops, el, out);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (_, b, _) in cases {
                for s in b {
                    collect_modified_locals(loops, s, out);
                }
            }
        }
        TypedStmtKind::While { body: Some(b), .. }
        | TypedStmtKind::Forall { body: Some(b), .. }
        | TypedStmtKind::Assert {
            by_block: Some(b), ..
        } => {
            for s in b {
                collect_modified_locals(loops, s, out);
            }
        }
        TypedStmtKind::For {
            var, body: Some(b), ..
        } => {
            out.insert(var.id);
            for s in b {
                collect_modified_locals(loops, s, out);
            }
        }
        TypedStmtKind::While { body: None, .. } | TypedStmtKind::For { body: None, .. } => {
            if let TypedStmtKind::For { var, .. } = &stmt.kind {
                out.insert(var.id);
            }
            out.extend(loops.get(&stmt.span).into_iter().flat_map(|f| &f.locals));
        }
        TypedStmtKind::Match { cases, .. } => {
            for c in cases {
                for s in &c.body {
                    collect_modified_locals(loops, s, out);
                }
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => collect_modified_locals(loops, inner, out),
        TypedStmtKind::ExprStmt(_)
        | TypedStmtKind::Forall { body: None, .. }
        | TypedStmtKind::Assert { by_block: None, .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Expect { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Return { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. }
        | TypedStmtKind::Print(_)
        | TypedStmtKind::Modify { .. }
        | TypedStmtKind::Yield(_) => {}
    }
}

/// The obligation that `value`, the lowered form of `e`, has the type `ty`.
fn assert_value_type(
    pb: &mut ProcBuilder<'_, '_>,
    e: &TypedExpr,
    value: &BoogieExpr,
    ty: &Ty,
    out: &mut Vec<BoogieCmd>,
) {
    let value = pb.ctx.coerce_to_expected_sort(value.clone(), &e.ty, ty);
    if let Some(constraint) = pb.ctx.value_constraint(&value, e, ty) {
        let message = pb.ctx.type_check_message(&pb.ctx.own_type(e), ty);
        let meta = pb
            .ctx
            .alloc_assert(e.display_span(), None, message, AssertMeta::TYPE_CHECK);
        out.push(BoogieCmd::Assert(meta, constraint));
    }
}
