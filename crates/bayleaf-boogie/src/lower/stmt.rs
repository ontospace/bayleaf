use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::hash::BuildHasher;

use bayleaf_core::Span;
use bayleaf_resolve::{
    ClassHir, DefId, FunctionHir, LocalId, MethodHir, SpecClauseHir, Ty, TypedAssignLhs,
    TypedAssignRhs, TypedDecreases, TypedExpr, TypedExprKind, TypedPattern, TypedStmt,
    TypedStmtKind, TypedVarInit, VarDeclHir,
};

use crate::ir::ast::{BBinOp, BoogieCmd, BoogieExpr, BoogieProc, BoogieSort};
use crate::lower::LowerCtx;
use crate::lower::expr::{
    WfItem, array_dim_length_fn, array_index_field, emit_wf_cmds, fold_isolated_wf_items,
    lower_assert_expr, lower_decreases_pair_typed, lower_expr, obj_in_lowered_frames, wf_expr,
    wf_expr_with_callee_decreases,
};

fn quantifier_fuel(ctx: &LowerCtx<'_>, fuel: Option<&BoogieExpr>) -> Option<BoogieExpr> {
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
        | TypedExprKind::FieldRead { receiver: e, .. }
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
    if let Some(ag) = ctx.assumption_only_type_guard(var_expr, ty) {
        cmds.push(BoogieCmd::Assume(ag));
    }
    if let Some(rt) = ctx.box_roundtrip_assumption(var_expr, ty) {
        cmds.push(BoogieCmd::Assume(rt));
    }
    if ctx.heap_in_scope
        && let Some(da) = ctx.dtype_assumption(var_expr, ty)
    {
        cmds.push(BoogieCmd::Assume(da));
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

fn frame_lowered_ty(expr: &TypedExpr) -> Ty {
    match &expr.kind {
        bayleaf_resolve::TypedExprKind::MemLoc {
            receiver: Some(rec),
            ..
        } => rec.ty.clone(),
        bayleaf_resolve::TypedExprKind::MemLoc { receiver: None, .. } => {
            Ty::Object { nullable: false }
        }
        _ => expr.ty.clone(),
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

fn find_trait_type_args(ctx: &LowerCtx<'_>, owner: DefId, target_trait: DefId) -> Option<Vec<Ty>> {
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
            "function might read an object not in the parent trait context's reads clause",
            "well-formedness",
        );
        body.push(BoogieCmd::Assert(meta, BoogieExpr::BoolLit(false)));
        return;
    }
    if f.reads.is_empty() {
        return;
    }
    let parent_owner = parent_f.enclosing_datatype;
    let parent_tps = parent_f.type_params.clone();
    let parent_reads = parent_f.reads.clone();
    let parent_reqs = parent_f.requires.clone();
    let parent_this = parent_f
        .this_param
        .as_ref()
        .map(|pt| ctx.sort_of_ty(&pt.ty));
    let parent_this_id = parent_f.this_param.as_ref().map(|pt| pt.id);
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
        child_frames.push((lower_expr(ctx, r, env, None), frame_lowered_ty(r)));
    }
    let (prev_tp_tags, prev_tp_tys) = push_override_type_tags(
        ctx,
        f.enclosing_datatype,
        parent_owner,
        &f.type_params,
        &parent_tps,
    );
    let prev_this = ctx.cur_this.clone();
    let prev_this_sort = ctx.cur_this_sort.clone();
    if let Some(pid) = parent_this_id
        && let Some(pe) = parent_env.get(&pid).cloned()
    {
        ctx.cur_this = Some(pe);
        ctx.cur_this_sort = parent_this;
    }
    let mut parent_frames = Vec::with_capacity(parent_reads.len());
    for r in &parent_reads {
        parent_frames.push((lower_expr(ctx, r, &parent_env, None), frame_lowered_ty(r)));
    }
    let parent_req_conj = parent_reqs
        .iter()
        .map(|req| lower_expr(ctx, &req.expr, &parent_env, None))
        .reduce(BoogieExpr::and);
    ctx.cur_this = prev_this;
    ctx.cur_this_sort = prev_this_sort;
    ctx.active_type_param_tags = prev_tp_tags;
    ctx.active_type_param_tys = prev_tp_tys;
    let o_var = BoogieExpr::var("$o");
    let lhs = obj_in_lowered_frames(ctx, &o_var, &child_frames);
    let rhs = obj_in_lowered_frames(ctx, &o_var, &parent_frames);
    let subset_forall = BoogieExpr::forall(
        vec![("$o".to_owned(), BoogieSort::Ref)],
        Vec::new(),
        None,
        BoogieExpr::implies(lhs, rhs),
    );
    let cond = if let Some(req) = parent_req_conj {
        BoogieExpr::implies(req, subset_forall)
    } else {
        subset_forall
    };
    let meta = ctx.alloc_assert(
        f.span,
        None,
        "function might read an object not in the parent trait context's reads clause",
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
    let parent_owner = parent_m.enclosing_datatype;
    let parent_tps = parent_m.type_params.clone();
    let parent_modifies = parent_m.modifies.clone();
    let parent_reqs = parent_m.requires.clone();
    let parent_this = parent_m
        .this_param
        .as_ref()
        .map(|pt| ctx.sort_of_ty(&pt.ty));
    let parent_this_id = parent_m.this_param.as_ref().map(|pt| pt.id);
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
    let (prev_tp_tags, prev_tp_tys) = push_override_type_tags(
        ctx,
        m.enclosing_datatype,
        parent_owner,
        &m.type_params,
        &parent_tps,
    );
    let prev_this = ctx.cur_this.clone();
    let prev_this_sort = ctx.cur_this_sort.clone();
    if let Some(pid) = parent_this_id
        && let Some(pe) = parent_env.get(&pid).cloned()
    {
        ctx.cur_this = Some(pe);
        ctx.cur_this_sort = parent_this;
    }
    let rhs = obj_in_frame_expr(ctx, &o_var, &parent_modifies, &parent_env, heap, fuel);
    let parent_req_conj = parent_reqs
        .iter()
        .map(|req| lower_expr(ctx, &req.expr, &parent_env, fuel.cloned()))
        .reduce(BoogieExpr::and);
    ctx.cur_this = prev_this;
    ctx.cur_this_sort = prev_this_sort;
    ctx.active_type_param_tags = prev_tp_tags;
    ctx.active_type_param_tys = prev_tp_tys;
    let subset_forall = BoogieExpr::forall(
        vec![("$o".to_owned(), BoogieSort::Ref)],
        Vec::new(),
        None,
        BoogieExpr::implies(lhs, rhs),
    );
    let cond = if let Some(req) = parent_req_conj {
        BoogieExpr::implies(req, subset_forall)
    } else {
        subset_forall
    };
    let meta = ctx.alloc_assert(
        m.span,
        None,
        "method might modify an object not in the parent trait context's modifies clause",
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
            .map(|r| (lower_expr(ctx, r, env, None), frame_lowered_ty(r)))
            .collect();
        let o = BoogieExpr::var("$o");
        let not_in = BoogieExpr::not(crate::lower::expr::obj_in_lowered_frames(ctx, &o, &frames));
        let meta = ctx.alloc_assert(f.span, None, msg, "well-formedness");
        body.push(BoogieCmd::Assert(
            meta,
            BoogieExpr::forall(
                vec![("$o".to_owned(), BoogieSort::Ref)],
                Vec::new(),
                None,
                not_in,
            ),
        ));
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
        pre_cmds.push(BoogieCmd::Assert(
            meta,
            BoogieExpr::forall(
                vec![("$o".to_owned(), BoogieSort::Ref)],
                Vec::new(),
                None,
                BoogieExpr::not(in_r),
            ),
        ));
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
        pre_cmds.push(BoogieCmd::Assert(
            meta,
            BoogieExpr::forall(
                vec![("$o".to_owned(), BoogieSort::Ref)],
                Vec::new(),
                None,
                BoogieExpr::not(in_m),
            ),
        ));
    }
}

fn eval_parent_override_decreases<S: BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    f: &FunctionHir,
    parent_f: &FunctionHir,
    env: &HashMap<LocalId, BoogieExpr, S>,
) -> (Vec<BoogieExpr>, Vec<Ty>, Option<BoogieExpr>) {
    let parent_owner = parent_f.enclosing_datatype;
    let parent_tps = parent_f.type_params.clone();
    let parent_reqs = parent_f.requires.clone();
    let parent_decs_hir = parent_f.decreases.clone();
    let parent_reads = parent_f.reads.clone();
    let parent_reads_star = parent_f.reads_star;
    let parent_this = parent_f.this_param.clone();
    let parent_params = parent_f.params.clone();
    let parent_env = map_override_env(
        ctx,
        parent_this.as_ref(),
        &parent_params,
        f.this_param.as_ref(),
        ctx.cur_this.as_ref(),
        &f.params,
        env,
    );
    let (prev_tp_tags, prev_tp_tys) = push_override_type_tags(
        ctx,
        f.enclosing_datatype,
        parent_owner,
        &f.type_params,
        &parent_tps,
    );
    let prev_this = ctx.cur_this.clone();
    let prev_this_sort = ctx.cur_this_sort.clone();
    if let Some(ref pt) = parent_this
        && let Some(pe) = parent_env.get(&pt.id).cloned()
    {
        ctx.cur_this = Some(pe);
        ctx.cur_this_sort = Some(ctx.sort_of_ty(&pt.ty));
    }
    let (p_decs, p_tys): (Vec<BoogieExpr>, Vec<Ty>) = if parent_decs_hir.is_empty() {
        default_decreases_for_member(
            ctx,
            &parent_reads,
            parent_reads_star,
            parent_this.as_ref(),
            &parent_params,
            &parent_env,
        )
    } else {
        let mut es = Vec::new();
        let mut ts = Vec::new();
        for d in &parent_decs_hir {
            if let TypedDecreases::Expr(e) = d {
                es.push(lower_expr(ctx, e, &parent_env, None));
                ts.push(e.ty.clone());
            }
        }
        (es, ts)
    };
    let parent_req_conj = parent_reqs
        .iter()
        .map(|req| lower_expr(ctx, &req.expr, &parent_env, None))
        .reduce(BoogieExpr::and);
    ctx.cur_this = prev_this;
    ctx.cur_this_sort = prev_this_sort;
    ctx.active_type_param_tags = prev_tp_tags;
    ctx.active_type_param_tys = prev_tp_tys;
    (p_decs, p_tys, parent_req_conj)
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
    let (prev_tp_tags, prev_tp_tys) = push_override_type_tags(
        ctx,
        f.enclosing_datatype,
        parent_f.enclosing_datatype,
        &f.type_params,
        &parent_f.type_params,
    );
    let prev_this = ctx.cur_this.clone();
    let prev_this_sort = ctx.cur_this_sort.clone();
    if let Some(pid) = parent_f.this_param.as_ref().map(|pt| pt.id)
        && let Some(pe) = parent_env.get(&pid).cloned()
    {
        ctx.cur_this = Some(pe);
        ctx.cur_this_sort = parent_f
            .this_param
            .as_ref()
            .map(|pt| ctx.sort_of_ty(&pt.ty));
    }
    let parent_req_conj = parent_f
        .requires
        .iter()
        .map(|req| lower_expr(ctx, &req.expr, &parent_env, None))
        .reduce(BoogieExpr::and);
    let parent_ens: Vec<BoogieExpr> = parent_f
        .ensures
        .iter()
        .map(|ens| {
            let mut e_env = parent_env.clone();
            if let Some(rv) = &parent_f.return_var {
                let f_res = f
                    .return_var
                    .as_ref()
                    .and_then(|fr| env.get(&fr.id).cloned());
                let res_e = f_res.unwrap_or_else(|| BoogieExpr::var(format!("res_{}", f.id.0)));
                e_env.insert(rv.id, res_e);
            }
            lower_expr(ctx, &ens.expr, &e_env, None)
        })
        .collect();
    ctx.cur_this = prev_this;
    ctx.cur_this_sort = prev_this_sort;
    ctx.active_type_param_tags = prev_tp_tags;
    ctx.active_type_param_tys = prev_tp_tys;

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
                let mut e_env = env.clone();
                if let Some(fr) = &f.return_var {
                    e_env.insert(fr.id, child_res.clone());
                }
                lower_expr(ctx, &ens.expr, &e_env, None)
            })
            .reduce(BoogieExpr::and);
        if let Some(pr) = &parent_req_conj {
            child_ens_conj = Some(
                child_ens_conj.map_or_else(|| pr.clone(), |ce| BoogieExpr::and(pr.clone(), ce)),
            );
        }
        for (pe, p_hir) in parent_ens.into_iter().zip(&parent_f.ensures) {
            let cond = match &child_ens_conj {
                Some(g) => BoogieExpr::implies(g.clone(), pe),
                None => pe,
            };
            let meta = ctx.alloc_assert(
                f.span,
                Some(p_hir.span),
                "function's postcondition might not imply the trait's postcondition",
                "well-formedness",
            );
            check_cmds.push(BoogieCmd::Assert(meta, cond));
        }
        if !check_cmds.is_empty() {
            if f.body.is_some() {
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
                if f.return_var.is_some()
                    && let Some(tc) = ctx.type_constraint(&child_res, &f.return_ty)
                {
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
    let (prev_tp_tags, prev_tp_tys) = push_override_type_tags(
        ctx,
        f.enclosing_datatype,
        parent_f.enclosing_datatype,
        &f.type_params,
        &parent_f.type_params,
    );
    let prev_this = ctx.cur_this.clone();
    let prev_this_sort = ctx.cur_this_sort.clone();
    if let Some(pid) = parent_f.this_param.as_ref().map(|pt| pt.id)
        && let Some(pe) = parent_env.get(&pid).cloned()
    {
        ctx.cur_this = Some(pe);
        ctx.cur_this_sort = parent_f
            .this_param
            .as_ref()
            .map(|pt| ctx.sort_of_ty(&pt.ty));
    }
    let parent_req_conj = parent_f
        .requires
        .iter()
        .map(|req| lower_expr(ctx, &req.expr, &parent_env, None))
        .reduce(BoogieExpr::and);
    ctx.cur_this = prev_this;
    ctx.cur_this_sort = prev_this_sort;
    ctx.active_type_param_tags = prev_tp_tags;
    ctx.active_type_param_tys = prev_tp_tys;
    for req in &f.requires {
        let child_req = lower_expr(ctx, &req.expr, env, None);
        let cond = match &parent_req_conj {
            Some(pr) => BoogieExpr::implies(pr.clone(), child_req),
            None => child_req,
        };
        let meta = ctx.alloc_assert(
            req.span,
            None,
            "function's precondition might not be weaker than or equal to the trait's precondition",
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
    let (prev_tp_tags, prev_tp_tys) = push_override_type_tags(
        ctx,
        m.enclosing_datatype,
        parent_m.enclosing_datatype,
        &m.type_params,
        &parent_m.type_params,
    );
    let prev_this = ctx.cur_this.clone();
    let prev_this_sort = ctx.cur_this_sort.clone();
    if let Some(pid) = parent_m.this_param.as_ref().map(|pt| pt.id)
        && let Some(pe) = parent_env.get(&pid).cloned()
    {
        ctx.cur_this = Some(pe);
        ctx.cur_this_sort = parent_m
            .this_param
            .as_ref()
            .map(|pt| ctx.sort_of_ty(&pt.ty));
    }
    let parent_req_conj = parent_m
        .requires
        .iter()
        .map(|req| lower_expr(ctx, &req.expr, &parent_env, fuel.cloned()))
        .reduce(BoogieExpr::and);
    ctx.cur_this = prev_this;
    ctx.cur_this_sort = prev_this_sort;
    ctx.active_type_param_tags = prev_tp_tags;
    ctx.active_type_param_tys = prev_tp_tys;
    for req in &m.requires {
        let child_req = lower_expr(ctx, &req.expr, env, fuel.cloned());
        let cond = match &parent_req_conj {
            Some(pr) => BoogieExpr::implies(pr.clone(), child_req),
            None => child_req,
        };
        let meta = ctx.alloc_assert(
            req.span,
            None,
            "method's precondition might not be weaker than or equal to the trait's precondition",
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
    let (prev_tp_tags, prev_tp_tys) = push_override_type_tags(
        ctx,
        m.enclosing_datatype,
        parent_m.enclosing_datatype,
        &m.type_params,
        &parent_m.type_params,
    );
    let prev_this = ctx.cur_this.clone();
    let prev_this_sort = ctx.cur_this_sort.clone();
    if let Some(pid) = parent_m.this_param.as_ref().map(|pt| pt.id)
        && let Some(pe) = parent_env.get(&pid).cloned()
    {
        ctx.cur_this = Some(pe);
        ctx.cur_this_sort = parent_m
            .this_param
            .as_ref()
            .map(|pt| ctx.sort_of_ty(&pt.ty));
    }
    let parent_req_conj = parent_m
        .requires
        .iter()
        .map(|req| lower_expr(ctx, &req.expr, &parent_env, fuel.cloned()))
        .reduce(BoogieExpr::and);
    let parent_ens: Vec<(BoogieExpr, Span)> = parent_m
        .ensures
        .iter()
        .map(|ens| {
            (
                lower_expr(ctx, &ens.expr, &parent_env, fuel.cloned()),
                ens.span,
            )
        })
        .collect();
    let parent_decs: Option<(Vec<BoogieExpr>, Vec<Ty>)> = if parent_m
        .decreases
        .iter()
        .any(|d| matches!(d, TypedDecreases::Star(_)))
        || parent_m.decreases.is_empty()
    {
        None
    } else {
        let mut es = Vec::new();
        let mut ts = Vec::new();
        for d in &parent_m.decreases {
            if let TypedDecreases::Expr(e) = d {
                es.push(lower_expr(ctx, e, &parent_env, fuel.cloned()));
                ts.push(e.ty.clone());
            }
        }
        Some((es, ts))
    };
    ctx.cur_this = prev_this;
    ctx.cur_this_sort = prev_this_sort;
    ctx.active_type_param_tags = prev_tp_tags;
    ctx.active_type_param_tys = prev_tp_tys;

    if let Some((p_decs, p_tys)) = parent_decs {
        let (c_decs, c_tys): (Vec<BoogieExpr>, Vec<Ty>) = if m.decreases.is_empty() {
            (Vec::new(), Vec::new())
        } else {
            let mut es = Vec::new();
            let mut ts = Vec::new();
            for d in &m.decreases {
                if let TypedDecreases::Expr(e) = d {
                    es.push(lower_expr(ctx, e, env, fuel.cloned()));
                    ts.push(e.ty.clone());
                }
            }
            (es, ts)
        };
        let mut acc = BoogieExpr::BoolLit(c_decs.len() >= p_decs.len());
        let min_len = c_decs.len().min(p_decs.len());
        for idx in (0..min_len).rev() {
            let c_ty = c_tys.get(idx).unwrap_or(&Ty::Int);
            let p_ty = p_tys.get(idx).unwrap_or(&Ty::Int);
            let lt = lower_decreases_pair_typed(ctx, &c_decs[idx], c_ty, &p_decs[idx], p_ty);
            let eq = if ctx.sort_of_ty(c_ty) == ctx.sort_of_ty(p_ty) {
                ctx.eq_expr(c_decs[idx].clone(), p_decs[idx].clone(), c_ty)
            } else {
                BoogieExpr::BoolLit(false)
            };
            acc = BoogieExpr::or(lt, BoogieExpr::and(eq, acc));
        }
        let cond = match &parent_req_conj {
            Some(pr) => BoogieExpr::implies(pr.clone(), acc),
            None => acc,
        };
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
        let child_ens_conj = m
            .ensures
            .iter()
            .map(|ens| lower_expr(ctx, &ens.expr, env, fuel.cloned()))
            .reduce(BoogieExpr::and);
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
                "method's postcondition might not imply the trait's postcondition",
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

    let mut acc = BoogieExpr::BoolLit(dec_exprs.len() >= p_decs.len());
    let min_len = dec_exprs.len().min(p_decs.len());
    for idx in (0..min_len).rev() {
        let c_ty = dec_tys.get(idx).unwrap_or(&Ty::Int);
        let p_ty = p_tys.get(idx).unwrap_or(&Ty::Int);
        let lt = lower_decreases_pair_typed(ctx, &dec_exprs[idx], c_ty, &p_decs[idx], p_ty);
        let eq = if ctx.sort_of_ty(c_ty) == ctx.sort_of_ty(p_ty) {
            ctx.eq_expr(dec_exprs[idx].clone(), p_decs[idx].clone(), c_ty)
        } else {
            BoogieExpr::BoolLit(false)
        };
        acc = BoogieExpr::or(lt, BoogieExpr::and(eq, acc));
    }
    let cond = if let Some(req) = parent_req_conj {
        BoogieExpr::implies(req, acc)
    } else {
        acc
    };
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

fn is_default_decreases_ty(ty: &Ty) -> bool {
    matches!(
        ty.unwrap_newtype_and_subset_base(),
        Ty::Int
            | Ty::Nat
            | Ty::Bool
            | Ty::Char
            | Ty::Ordinal
            | Ty::Seq(_)
            | Ty::Set(_)
            | Ty::MultiSet(_)
            | Ty::Map(_, _)
            | Ty::Datatype { .. }
    ) || matches!(ty.unwrap_newtype_and_subset_base(), Ty::BitVec(w) if *w > 0)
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
        let lr = lower_expr(ctx, r, env, None);
        let is_ref = match r.ty.unwrap_newtype_and_subset_base() {
            Ty::Set(_) | Ty::ISet(_) => {
                set_exprs.push(lr);
                continue;
            }
            _ => ctx.is_ref_ty(&r.ty),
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
        && is_default_decreases_ty(&tp.ty)
    {
        exprs.push(
            env.get(&tp.id)
                .cloned()
                .unwrap_or_else(|| BoogieExpr::var(format!("v_{}", tp.id.0))),
        );
        tys.push(tp.ty.clone());
    }
    for p in params {
        if is_default_decreases_ty(&p.ty) {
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
) -> (Vec<BoogieExpr>, Vec<Ty>) {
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

    let result = if callee.decreases.is_empty() {
        default_decreases_for_member(
            ctx,
            &callee.reads,
            callee.reads_star,
            callee.this_param.as_ref(),
            &callee.params,
            &c_env,
        )
    } else {
        let mut exprs = Vec::new();
        let mut tys = Vec::new();
        for d in &callee.decreases {
            if let TypedDecreases::Expr(e) = d {
                exprs.push(lower_expr(ctx, e, &c_env, None));
                tys.push(e.ty.clone());
            }
        }
        (exprs, tys)
    };

    ctx.cur_this = prev_this;
    ctx.cur_this_sort = prev_this_sort;
    result
}

#[must_use]
pub fn build_lex_decreases(
    ctx: &LowerCtx<'_>,
    new_decs: &[BoogieExpr],
    new_tys: &[Ty],
    old_decs: &[BoogieExpr],
    old_tys: &[Ty],
) -> BoogieExpr {
    if new_decs.is_empty() {
        return BoogieExpr::BoolLit(false);
    }
    let min_len = new_decs.len().min(old_decs.len());
    let mut acc = BoogieExpr::BoolLit(new_decs.len() > old_decs.len());
    for idx in (0..min_len).rev() {
        let n_ty = new_tys.get(idx).unwrap_or(&Ty::Int);
        let o_ty = old_tys.get(idx).unwrap_or(&Ty::Int);
        let lt = lower_decreases_pair_typed(ctx, &new_decs[idx], n_ty, &old_decs[idx], o_ty);
        let eq = if ctx.sort_of_ty(n_ty) == ctx.sort_of_ty(o_ty) {
            ctx.eq_expr(new_decs[idx].clone(), old_decs[idx].clone(), n_ty)
        } else {
            BoogieExpr::BoolLit(false)
        };
        acc = BoogieExpr::or(lt, BoogieExpr::and(eq, acc));
    }
    acc
}

#[allow(clippy::too_many_lines)]
pub fn emit_proc_wf(ctx: &mut LowerCtx<'_>, f: &FunctionHir) {
    let uses_heap = ctx.heap_funcs.contains(&f.id);
    let is_twostate = crate::lower::decls::is_twostate_fn(f);
    let prev_old_heap = ctx.old_heap.clone();
    let prev_heap_in_scope = ctx.heap_in_scope;
    let prev_in_ghost_wf = ctx.in_ghost_wf;
    let prev_tp_tags = std::mem::take(&mut ctx.active_type_param_tags);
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
    for (i, tp) in f.type_params.iter().enumerate() {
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
        if uses_heap
            && ctx.is_ref_ty(&tp.ty)
            && let Ty::Class { id, .. } = tp.ty.unwrap_newtype_and_subset_base()
        {
            body.push(BoogieCmd::Assume(BoogieExpr::eq(
                BoogieExpr::app("dtype", vec![BoogieExpr::var(&v)]),
                BoogieExpr::int(i64::from(id.0)),
            )));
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
    if uses_heap && !f.reads_star {
        for r in &f.reads {
            let mut r_obs = Vec::new();
            wf_expr(ctx, r, &env, None, &mut r_obs);
            emit_wf_cmds(ctx, r_obs, &mut body);
        }
        let frames = f
            .reads
            .iter()
            .filter(|r| {
                !matches!(
                    &r.kind,
                    TypedExprKind::FieldRead { receiver, field, .. }
                        if field == "reads"
                            && matches!(receiver.ty.unwrap_subset_base(), Ty::Arrow { .. })
                )
            })
            .map(|r| (lower_expr(ctx, r, &env, None), frame_lowered_ty(r)))
            .collect();
        ctx.cur_reads_frames = Some(frames);
    }
    if ctx.auto_reveal_opacity {
        let mut seeds = HashSet::new();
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
    } else {
        let proc_hidden = HashSet::new();
        emit_hide_entry_assumptions(ctx, &proc_hidden, false, &mut body);
    }
    check_trait_override_function_requires(ctx, f, &env, &mut body);
    for req in &f.requires {
        let mut req_obs = Vec::new();
        wf_expr(ctx, &req.expr, &env, None, &mut req_obs);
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
            body.push(BoogieCmd::Assume(req_expr));
        }
    }
    check_trait_override_reads(ctx, f, &env, &mut body);
    check_concurrent_fn(ctx, f, &env, &mut body);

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
        let mut es = Vec::new();
        let mut ts = Vec::new();
        for d in &f.decreases {
            if let TypedDecreases::Expr(e) = d {
                es.push(lower_expr(ctx, e, &env, None));
                ts.push(e.ty.clone());
            }
        }
        (es, ts)
    };
    check_trait_override_decreases(ctx, f, &env, &dec_exprs, &dec_tys, &mut body);

    if let Some(fbody) = &f.body {
        ctx.in_ghost_wf = f.is_ghost;
        let fuel = f.is_recursive.then(|| BoogieExpr::var("$LZ"));
        let mut obs = Vec::new();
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
        let ret_var = format!("res_{}", f.id.0);
        let ret_sort = ctx.sort_of_ty(&f.return_ty);
        locals.push((ret_var.clone(), ret_sort));

        ctx.def_rec_scc = f.is_recursive.then_some((f.scc_id, f.id));
        let raw_lowered = lower_expr(ctx, fbody, &env, fuel);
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

        if let Some(tc) =
            ctx.assert_type_constraint(&BoogieExpr::var(&ret_var), &fbody.ty, &f.return_ty)
        {
            let meta = ctx.alloc_assert(
                fbody.span,
                None,
                format!("return value might not satisfy type '{}'", f.return_ty),
                "well-formedness",
            );
            body.push(BoogieCmd::Assert(meta, tc));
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
            let mut e_obs = Vec::new();
            wf_expr(ctx, &replaced, &ens_env, ls_lz.as_ref(), &mut e_obs);
            emit_wf_cmds(ctx, e_obs, &mut body);
            ctx.ensures_rec_scc = f.is_recursive.then_some((f.scc_id, f.id));
            let e_assert = lower_assert_expr(ctx, &replaced, &ens_env, Some(default_fuel()));
            ctx.ensures_rec_scc = None;
            let e_assume = lower_expr(ctx, &replaced, &ens_env, ls_lz.clone());
            let meta = ctx.alloc_assert(
                ens.span,
                Some(f.span),
                "a postcondition could not be proved on this return path",
                "postcondition violation",
            );
            body.push(BoogieCmd::Assert(meta, e_assert));
            body.push(BoogieCmd::Assume(e_assume));
        }
    }
    check_trait_override_function_contracts(ctx, f, &env, &mut body);

    if body.iter().any(cmd_has_assert) {
        ensure_reveal_lbl_locals(&body, &mut locals);
        ctx.procs.push(BoogieProc {
            name: format!("CheckWellformed$${}", f.boogie_name),
            verbose_name: format!("{} (well-formedness)", f.full_name),
            member_name: f.full_name.clone(),
            kind: "well-formedness",
            file_id: f.file_id,
            is_included: f.is_included,
            resource_limit: f.resource_limit,
            time_limit: f.time_limit,
            span: f.span,
            params,
            locals,
            body,
        });
    }
    ctx.cur_this = None;
    ctx.cur_this_sort = None;
    ctx.cur_reads_frames = None;
    ctx.old_heap = prev_old_heap;
    ctx.heap_in_scope = prev_heap_in_scope;
    ctx.in_ghost_wf = prev_in_ghost_wf;
    ctx.active_type_param_tags = prev_tp_tags;
}

fn ensure_reveal_lbl_locals(cmds: &[BoogieCmd], locals: &mut Vec<(String, BoogieSort)>) {
    for cmd in cmds {
        match cmd {
            BoogieCmd::Assume(BoogieExpr::Var(name)) if name.starts_with("$reveal_lbl_") => {
                if !locals.iter().any(|(n, _)| n == name) {
                    locals.push((name.clone(), BoogieSort::Bool));
                }
            }
            BoogieCmd::Block(cs) => ensure_reveal_lbl_locals(cs, locals),
            BoogieCmd::If {
                then_cmds,
                else_cmds,
                ..
            } => {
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

fn invariant_ref_mismatch(src: &Ty, dst: &Ty) -> bool {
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

fn emit_invariant_ref_assert(
    ctx: &mut LowerCtx<'_>,
    val: &BoogieExpr,
    src_ty: &Ty,
    dst_ty: &Ty,
    span: Span,
    rel_span: Option<Span>,
    out: &mut Vec<BoogieCmd>,
) {
    if invariant_ref_mismatch(src_ty, dst_ty) {
        let meta = ctx.alloc_assert(
            span,
            rel_span,
            format!("value might not satisfy type '{dst_ty}'"),
            "well-formedness",
        );
        out.push(BoogieCmd::Assert(
            meta,
            BoogieExpr::eq(val.clone(), BoogieExpr::var("null")),
        ));
    }
}

pub fn lower_function_by_method(ctx: &mut LowerCtx<'_>, f: &FunctionHir) {
    let Some(stmts) = &f.by_method else {
        return;
    };
    let synthetic = MethodHir {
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
        is_recursive: f.is_recursive,
        scc_id: f.scc_id,
        induction_disabled: true,
        induction_vars: Vec::new(),
        resource_limit: f.resource_limit,
        time_limit: f.time_limit,
        auto_reveal_depth: f.auto_reveal_depth,
        type_params: f.type_params.clone(),
        this_param: f.this_param.clone(),
        params: f.params.clone(),
        returns: f.return_var.iter().cloned().collect(),
        requires: f.requires.clone(),
        ensures: f.ensures.clone(),
        reads: f.reads.clone(),
        has_explicit_reads: true,
        reads_star: f.reads_star,
        modifies: Vec::new(),
        decreases: f.decreases.clone(),
        has_explicit_decreases: f.has_explicit_decreases,
        k_param: None,
        body: Some(stmts.clone()),
        refined_own_body_span: None,
        file_id: f.file_id,
        is_included: f.is_included,
        span: f.span,
    };
    lower_method_impl(ctx, &synthetic);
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
            let all_args: Vec<&TypedExpr> =
                receiver.as_deref().into_iter().chain(args.iter()).collect();
            if all_args.len() == param_ids.len()
                && all_args
                    .iter()
                    .zip(param_ids.iter())
                    .enumerate()
                    .all(|(idx, (a, pid))| {
                        (idx == 0
                            && has_this_param
                            && matches!(&a.kind, bayleaf_resolve::TypedExprKind::This))
                            || matches!(
                                &a.kind,
                                bayleaf_resolve::TypedExprKind::Local(id, _) if *id == *pid
                            )
                    })
            {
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
        | bayleaf_resolve::TypedExprKind::Allocated(e) => {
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
        bayleaf_resolve::TypedExprKind::Quantifier { range, body, .. } => {
            if let Some(r) = range {
                replace_exact_self_calls(r, fn_id, param_ids, has_this_param, rep_id);
            }
            replace_exact_self_calls(body, fn_id, param_ids, has_this_param, rep_id);
        }
        _ => {}
    }
}

struct ProcBuilder<'a, 'b> {
    ctx: &'a mut LowerCtx<'b>,
    locals: Vec<(String, BoogieSort)>,
    local_tys: HashMap<LocalId, Ty>,
    env: HashMap<LocalId, BoogieExpr>,
    method: &'a MethodHir,
    ensures_list: Vec<(Span, BoogieExpr, Option<TypedExpr>)>,
    return_vars: Vec<(String, Ty)>,
    tracked_defass: BTreeMap<LocalId, (String, String)>,
    ctor_defass_fields: BTreeMap<String, String>,
    k_param_ref: Option<(LocalId, String, TypedExpr)>,
    loop_labels: Vec<String>,
    refined_own_body_span: Option<Span>,
    yield_ensures: Option<(&'a ClassHir, &'a [SpecClauseHir])>,
}

fn is_inherited_span(own: Option<Span>, sp: Span) -> bool {
    own.is_some_and(|o| sp.file != o.file || !(o.start <= sp.start && sp.end <= o.end))
}

impl ProcBuilder<'_, '_> {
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

    fn emit_wf(&mut self, expr: &TypedExpr, out: &mut Vec<BoogieCmd>) {
        let fuel = default_fuel();
        let mut obs = Vec::new();
        wf_expr(self.ctx, expr, &self.env, Some(&fuel), &mut obs);
        emit_wf_cmds(self.ctx, obs, out);
    }

    fn emit_wf_assumed(&mut self, expr: &TypedExpr, out: &mut Vec<BoogieCmd>) {
        let fuel = default_fuel();
        let mut obs = Vec::new();
        wf_expr(self.ctx, expr, &self.env, Some(&fuel), &mut obs);
        for item in obs {
            match item {
                WfItem::Assert(_, _, g) | WfItem::Assume(g) => out.push(BoogieCmd::Assume(g)),
            }
        }
    }

    fn emit_postconditions(&mut self, return_span: Span, out: &mut Vec<BoogieCmd>) {
        for (fname, dvar) in &self.ctor_defass_fields {
            let meta = self.ctx.alloc_assert(
                return_span,
                None,
                format!("field '{fname}', which is subject to definite-assignment rules, might be uninitialized at this point in the constructor body"),
                "well-formedness",
            );
            out.push(BoogieCmd::Assert(meta, BoogieExpr::var(dvar)));
        }
        let ensures_items = self.ensures_list.clone();
        for (ens_span, cond, ind_quant) in ensures_items {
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
                        sp: return_span,
                        related: Some(ens_span),
                        msg: "a postcondition could not be proved on this return path",
                        kind: "postcondition violation",
                        emit_wf: false,
                        assume_after: false,
                        fuel: Some(&ind_fuel),
                    },
                    out,
                );
                continue;
            }
            let meta = self.ctx.alloc_assert(
                return_span,
                Some(ens_span),
                "a postcondition could not be proved on this return path",
                "postcondition violation",
            );
            out.push(BoogieCmd::Assert(meta, cond));
        }
        for (rname, rty) in &self.return_vars {
            if self.ctx.ty_has_refinement_constraint(rty)
                && let Some(tc) = self.ctx.type_constraint(&BoogieExpr::var(rname), rty)
            {
                let meta = self.ctx.alloc_assert(
                    return_span,
                    None,
                    format!("return value might not satisfy type '{rty}'"),
                    "well-formedness",
                );
                out.push(BoogieCmd::Assert(meta, tc));
            }
        }
    }
}

fn init_ctor_defass_fields(
    ctx: &LowerCtx<'_>,
    m: &MethodHir,
    locals: &mut Vec<(String, BoogieSort)>,
    pre_cmds: &mut Vec<BoogieCmd>,
) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    if !matches!(m.kind, bayleaf_syntax::MethodKind::Constructor) || m.is_ghost {
        return out;
    }
    let Some(owner_id) = m.enclosing_datatype else {
        return out;
    };
    let Some(cls) = ctx.classes_by_id.get(&owner_id) else {
        return out;
    };
    for f in &cls.fields {
        if !f.is_ghost && (ctx.opts.enforce_determinism || !ctx.is_auto_init_ty(&f.ty)) {
            let dvar = format!("$defass_fld_{}", f.name);
            locals.push((dvar.clone(), BoogieSort::Bool));
            pre_cmds.push(BoogieCmd::Assign(vec![(
                dvar.clone(),
                BoogieExpr::BoolLit(false),
            )]));
            out.insert(f.name.clone(), dvar);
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
    if !pb.ctor_defass_fields.is_empty()
        && is_this_expr(pb, receiver)
        && let Some(dvar) = pb.ctor_defass_fields.get(field)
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
            | TypedStmtKind::Hide { .. }
            | TypedStmtKind::Return { .. }
            | TypedStmtKind::Break { .. }
            | TypedStmtKind::Continue { .. }
            | TypedStmtKind::Print(_)
            | TypedStmtKind::Yield(_) => {}
        }
    }
}

fn collect_pattern_ids(pat: &TypedPattern, out: &mut Vec<LocalId>) {
    match pat {
        TypedPattern::Wildcard(..) | TypedPattern::Lit(_) => {}
        TypedPattern::Var(v) => out.push(v.id),
        TypedPattern::Ctor { args, .. } => {
            for a in args {
                collect_pattern_ids(a, out);
            }
        }
        TypedPattern::Tuple { elems, .. } => {
            for e in elems {
                collect_pattern_ids(e, out);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            collect_pattern_ids(left, out);
            collect_pattern_ids(right, out);
        }
    }
}

fn push_bound_ids(vars: &[VarDeclHir], bound: &mut HashSet<LocalId>) -> Vec<LocalId> {
    let mut added = Vec::new();
    for v in vars {
        if bound.insert(v.id) {
            added.push(v.id);
        }
    }
    added
}

fn pop_bound_ids(added: Vec<LocalId>, bound: &mut HashSet<LocalId>) {
    for id in added {
        bound.remove(&id);
    }
}

fn collect_read_locals_expr(
    expr: &TypedExpr,
    bound: &mut HashSet<LocalId>,
    out: &mut Vec<(LocalId, Span)>,
) {
    match &expr.kind {
        TypedExprKind::Local(id, _) => {
            if !bound.contains(id) {
                out.push((*id, expr.span));
            }
        }
        TypedExprKind::Tuple(es)
        | TypedExprKind::SeqDisplay(es)
        | TypedExprKind::SetDisplay { elems: es, .. }
        | TypedExprKind::MultiSetDisplay(es)
        | TypedExprKind::DatatypeCtor { args: es, .. }
        | TypedExprKind::NewObject { args: es, .. }
        | TypedExprKind::Unchanged { exprs: es, .. } => {
            for e in es {
                collect_read_locals_expr(e, bound, out);
            }
        }
        TypedExprKind::TupleIndex { receiver, .. }
        | TypedExprKind::Cardinality(receiver)
        | TypedExprKind::Unary { expr: receiver, .. }
        | TypedExprKind::Cast { expr: receiver, .. }
        | TypedExprKind::IsType { expr: receiver, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver, .. }
        | TypedExprKind::DatatypeDestructor { receiver, .. }
        | TypedExprKind::MapMember { receiver, .. }
        | TypedExprKind::RealFloor(receiver)
        | TypedExprKind::FieldRead { receiver, .. }
        | TypedExprKind::ArrayLength { receiver, .. }
        | TypedExprKind::MultiSetFrom(receiver)
        | TypedExprKind::Old { expr: receiver, .. }
        | TypedExprKind::Fresh { expr: receiver, .. }
        | TypedExprKind::Allocated(receiver) => {
            collect_read_locals_expr(receiver, bound, out);
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            let mut added = Vec::new();
            collect_read_locals_stmt(stmt, bound, &mut added, out);
            collect_read_locals_expr(inner, bound, out);
            pop_bound_ids(added, bound);
        }
        TypedExprKind::SeqComprehension { len, init } => {
            collect_read_locals_expr(len, bound, out);
            collect_read_locals_expr(init, bound, out);
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                collect_read_locals_expr(k, bound, out);
                collect_read_locals_expr(v, bound, out);
            }
        }
        TypedExprKind::Binary { left, right, .. } => {
            collect_read_locals_expr(left, bound, out);
            collect_read_locals_expr(right, bound, out);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            collect_read_locals_expr(k, bound, out);
            collect_read_locals_expr(left, bound, out);
            collect_read_locals_expr(right, bound, out);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            collect_read_locals_expr(first, bound, out);
            for (_, e) in ops {
                collect_read_locals_expr(e, bound, out);
            }
        }
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::ConstRef(..)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => {}
        _ => collect_read_locals_complex(expr, bound, out),
    }
}

fn collect_read_locals_complex(
    expr: &TypedExpr,
    bound: &mut HashSet<LocalId>,
    out: &mut Vec<(LocalId, Span)>,
) {
    match &expr.kind {
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            collect_read_locals_expr(receiver, bound, out);
            for (_, v) in updates {
                collect_read_locals_expr(v, bound, out);
            }
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                collect_read_locals_expr(k, bound, out);
            }
            if let Some(r) = receiver {
                collect_read_locals_expr(r, bound, out);
            }
            for a in args {
                collect_read_locals_expr(a, bound, out);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            collect_read_locals_expr(callee, bound, out);
            for a in args {
                collect_read_locals_expr(a, bound, out);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            collect_read_locals_expr(receiver, bound, out);
            for i in indices {
                collect_read_locals_expr(i, bound, out);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            collect_read_locals_expr(receiver, bound, out);
            collect_read_locals_expr(index, bound, out);
            collect_read_locals_expr(value, bound, out);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            collect_read_locals_expr(receiver, bound, out);
            if let Some(s) = start {
                collect_read_locals_expr(s, bound, out);
            }
            if let Some(e) = end {
                collect_read_locals_expr(e, bound, out);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_read_locals_expr(cond, bound, out);
            collect_read_locals_expr(then_branch, bound, out);
            collect_read_locals_expr(else_branch, bound, out);
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            if let Some(r) = receiver {
                collect_read_locals_expr(r, bound, out);
            }
            for i in indices {
                collect_read_locals_expr(i, bound, out);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                collect_read_locals_expr(d, bound, out);
            }
            if let Some(i) = init {
                collect_read_locals_expr(i, bound, out);
            }
        }
        _ => collect_read_locals_binders(expr, bound, out),
    }
}

fn collect_read_locals_lambda_or_match(
    expr: &TypedExpr,
    bound: &mut HashSet<LocalId>,
    out: &mut Vec<(LocalId, Span)>,
) {
    match &expr.kind {
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            ..
        } => {
            let added = push_bound_ids(binders, bound);
            if let Some(r) = range {
                collect_read_locals_expr(r, bound, out);
            }
            collect_read_locals_expr(body, bound, out);
            pop_bound_ids(added, bound);
        }
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            body,
            ..
        } => {
            let added = push_bound_ids(params, bound);
            for r in requires {
                collect_read_locals_expr(r, bound, out);
            }
            for r in reads {
                collect_read_locals_expr(r, bound, out);
            }
            collect_read_locals_expr(body, bound, out);
            pop_bound_ids(added, bound);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            collect_read_locals_expr(scrutinee, bound, out);
            for c in cases {
                let mut pids = Vec::new();
                collect_pattern_ids(&c.pattern, &mut pids);
                let mut added = Vec::new();
                for id in pids {
                    if bound.insert(id) {
                        added.push(id);
                    }
                }
                collect_read_locals_expr(&c.body, bound, out);
                pop_bound_ids(added, bound);
            }
        }
        _ => {}
    }
}

fn collect_read_locals_let_or_comp(
    expr: &TypedExpr,
    bound: &mut HashSet<LocalId>,
    out: &mut Vec<(LocalId, Span)>,
) {
    match &expr.kind {
        TypedExprKind::Let {
            is_such_that,
            vars,
            rhs,
            body,
            ..
        } => {
            if *is_such_that {
                let added = push_bound_ids(vars, bound);
                for r in rhs {
                    collect_read_locals_expr(r, bound, out);
                }
                collect_read_locals_expr(body, bound, out);
                pop_bound_ids(added, bound);
            } else {
                for r in rhs {
                    collect_read_locals_expr(r, bound, out);
                }
                let added = push_bound_ids(vars, bound);
                collect_read_locals_expr(body, bound, out);
                pop_bound_ids(added, bound);
            }
        }
        TypedExprKind::SetComprehension {
            binders,
            range,
            term,
            map_val,
            ..
        } => {
            let added = push_bound_ids(binders, bound);
            if let Some(r) = range {
                collect_read_locals_expr(r, bound, out);
            }
            if let Some(t) = term {
                collect_read_locals_expr(t, bound, out);
            }
            if let Some(mv) = map_val {
                collect_read_locals_expr(mv, bound, out);
            }
            pop_bound_ids(added, bound);
        }
        _ => {}
    }
}

fn collect_read_locals_binders(
    expr: &TypedExpr,
    bound: &mut HashSet<LocalId>,
    out: &mut Vec<(LocalId, Span)>,
) {
    match &expr.kind {
        TypedExprKind::Let { .. } | TypedExprKind::SetComprehension { .. } => {
            collect_read_locals_let_or_comp(expr, bound, out);
        }
        TypedExprKind::Quantifier { .. }
        | TypedExprKind::Lambda { .. }
        | TypedExprKind::Match { .. } => {
            collect_read_locals_lambda_or_match(expr, bound, out);
        }
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Local(..)
        | TypedExprKind::ConstRef(..)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Tuple(_)
        | TypedExprKind::SeqDisplay(_)
        | TypedExprKind::SeqComprehension { .. }
        | TypedExprKind::SetDisplay { .. }
        | TypedExprKind::MultiSetDisplay(_)
        | TypedExprKind::MultiSetFrom(_)
        | TypedExprKind::MapDisplay { .. }
        | TypedExprKind::MapMember { .. }
        | TypedExprKind::Cardinality(_)
        | TypedExprKind::Unary { .. }
        | TypedExprKind::Binary { .. }
        | TypedExprKind::PrefixEq { .. }
        | TypedExprKind::ChainedRel { .. }
        | TypedExprKind::Cast { .. }
        | TypedExprKind::IsType { .. }
        | TypedExprKind::TupleIndex { .. }
        | TypedExprKind::DatatypeCtor { .. }
        | TypedExprKind::DatatypeDiscriminator { .. }
        | TypedExprKind::DatatypeDestructor { .. }
        | TypedExprKind::DatatypeUpdate { .. }
        | TypedExprKind::FunctionCall { .. }
        | TypedExprKind::Apply { .. }
        | TypedExprKind::ArrowRequires { .. }
        | TypedExprKind::ArrowReads { .. }
        | TypedExprKind::Index { .. }
        | TypedExprKind::IndexUpdate { .. }
        | TypedExprKind::Slice { .. }
        | TypedExprKind::RealFloor(_)
        | TypedExprKind::If { .. }
        | TypedExprKind::FieldRead { .. }
        | TypedExprKind::ArrayLength { .. }
        | TypedExprKind::MemLoc { .. }
        | TypedExprKind::NewObject { .. }
        | TypedExprKind::NewArray { .. }
        | TypedExprKind::Old { .. }
        | TypedExprKind::Fresh { .. }
        | TypedExprKind::Allocated(_)
        | TypedExprKind::Unchanged { .. }
        | TypedExprKind::StmtExpr { .. }
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => {}
    }
}

fn collect_read_locals_lhs(
    lhs: &TypedAssignLhs,
    bound: &mut HashSet<LocalId>,
    out: &mut Vec<(LocalId, Span)>,
) {
    match lhs {
        TypedAssignLhs::Local(..) => {}
        TypedAssignLhs::Field { receiver, .. } => {
            collect_read_locals_expr(receiver, bound, out);
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            collect_read_locals_expr(receiver, bound, out);
            for i in indices {
                collect_read_locals_expr(i, bound, out);
            }
        }
    }
}

fn collect_read_locals_stmt(
    stmt: &TypedStmt,
    bound: &mut HashSet<LocalId>,
    added_out: &mut Vec<LocalId>,
    out: &mut Vec<(LocalId, Span)>,
) {
    match &stmt.kind {
        TypedStmtKind::Block(ss) | TypedStmtKind::Opaque { body: ss, .. } => {
            let mut inner = Vec::new();
            for s in ss {
                collect_read_locals_stmt(s, bound, &mut inner, out);
            }
            pop_bound_ids(inner, bound);
        }
        TypedStmtKind::VarDecl { vars, init } => {
            if let Some(TypedVarInit::Assign(rhs)) = init {
                for r in rhs {
                    if let TypedAssignRhs::Expr(e) = r {
                        collect_read_locals_expr(e, bound, out);
                    }
                }
            }
            added_out.extend(push_bound_ids(vars, bound));
            if let Some(TypedVarInit::SuchThat {
                predicate: pred, ..
            }) = init
            {
                collect_read_locals_expr(pred, bound, out);
            }
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            for l in lhs {
                collect_read_locals_lhs(l, bound, out);
            }
            for r in rhs {
                if let TypedAssignRhs::Expr(e) = r {
                    collect_read_locals_expr(e, bound, out);
                }
            }
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            for l in lhs {
                collect_read_locals_lhs(l, bound, out);
            }
            collect_read_locals_expr(predicate, bound, out);
        }
        TypedStmtKind::MethodCall {
            receiver,
            args,
            outs,
            ..
        } => {
            if let Some(r) = receiver {
                collect_read_locals_expr(r, bound, out);
            }
            for a in args {
                collect_read_locals_expr(a, bound, out);
            }
            for o in outs {
                collect_read_locals_lhs(o, bound, out);
            }
        }
        TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e, .. }
        | TypedStmtKind::AssumeWf { expr: e }
        | TypedStmtKind::Expect { expr: e, .. } => {
            collect_read_locals_expr(e, bound, out);
        }
        TypedStmtKind::Assert { expr, by_block, .. } => {
            collect_read_locals_expr(expr, bound, out);
            if let Some(ss) = by_block {
                let mut inner = Vec::new();
                for s in ss {
                    collect_read_locals_stmt(s, bound, &mut inner, out);
                }
                pop_bound_ids(inner, bound);
            }
        }
        _ => collect_read_locals_stmt_ctrl(stmt, bound, out),
    }
}

fn collect_read_locals_forall_or_match(
    stmt: &TypedStmt,
    bound: &mut HashSet<LocalId>,
    out: &mut Vec<(LocalId, Span)>,
) {
    match &stmt.kind {
        TypedStmtKind::Forall {
            binders,
            range,
            ensures,
            body,
        } => {
            let added = push_bound_ids(binders, bound);
            if let Some(r) = range {
                collect_read_locals_expr(r, bound, out);
            }
            for e in ensures {
                collect_read_locals_expr(e, bound, out);
            }
            if let Some(ss) = body {
                let mut inner = Vec::new();
                for s in ss {
                    collect_read_locals_stmt(s, bound, &mut inner, out);
                }
                pop_bound_ids(inner, bound);
            }
            pop_bound_ids(added, bound);
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            collect_read_locals_expr(scrutinee, bound, out);
            for c in cases {
                let mut pids = Vec::new();
                collect_pattern_ids(&c.pattern, &mut pids);
                let mut added = Vec::new();
                for id in pids {
                    if bound.insert(id) {
                        added.push(id);
                    }
                }
                for s in &c.body {
                    collect_read_locals_stmt(s, bound, &mut added, out);
                }
                pop_bound_ids(added, bound);
            }
        }
        _ => {}
    }
}

fn collect_read_locals_stmt_ctrl(
    stmt: &TypedStmt,
    bound: &mut HashSet<LocalId>,
    out: &mut Vec<(LocalId, Span)>,
) {
    match &stmt.kind {
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                collect_read_locals_expr(c, bound, out);
            }
            let mut inner = Vec::new();
            for s in then_branch {
                collect_read_locals_stmt(s, bound, &mut inner, out);
            }
            pop_bound_ids(inner, bound);
            if let Some(eb) = else_branch {
                let mut e_inner = Vec::new();
                collect_read_locals_stmt(eb, bound, &mut e_inner, out);
                pop_bound_ids(e_inner, bound);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                collect_read_locals_expr(g, bound, out);
                let mut inner = Vec::new();
                for s in b {
                    collect_read_locals_stmt(s, bound, &mut inner, out);
                }
                pop_bound_ids(inner, bound);
            }
        }
        TypedStmtKind::Calc { lines, .. } => {
            for l in lines {
                collect_read_locals_expr(&l.expr, bound, out);
                for h in &l.hints {
                    let mut inner = Vec::new();
                    for s in h {
                        collect_read_locals_stmt(s, bound, &mut inner, out);
                    }
                    pop_bound_ids(inner, bound);
                }
            }
        }
        TypedStmtKind::Forall { .. } | TypedStmtKind::Match { .. } => {
            collect_read_locals_forall_or_match(stmt, bound, out);
        }
        TypedStmtKind::Label { stmt: inner_s, .. } => {
            let mut inner = Vec::new();
            collect_read_locals_stmt(inner_s, bound, &mut inner, out);
            pop_bound_ids(inner, bound);
        }
        TypedStmtKind::Return { values }
        | TypedStmtKind::Print(values)
        | TypedStmtKind::Yield(values) => {
            for v in values {
                collect_read_locals_expr(v, bound, out);
            }
        }
        TypedStmtKind::While { .. }
        | TypedStmtKind::For { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Block(_)
        | TypedStmtKind::Opaque { .. }
        | TypedStmtKind::VarDecl { .. }
        | TypedStmtKind::Assign { .. }
        | TypedStmtKind::AssignSuchThat { .. }
        | TypedStmtKind::MethodCall { .. }
        | TypedStmtKind::ExprStmt(_)
        | TypedStmtKind::Assert { .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Expect { .. } => {}
    }
}

fn check_expr_defass(
    pb: &mut ProcBuilder<'_, '_>,
    expr: &TypedExpr,
    excluded: &HashSet<LocalId>,
    out: &mut Vec<BoogieCmd>,
) {
    if pb.tracked_defass.is_empty() || pb.ctx.in_ghost_wf {
        return;
    }
    let mut bound = excluded.clone();
    let mut reads = Vec::new();
    collect_read_locals_expr(expr, &mut bound, &mut reads);
    let mut seen = HashSet::new();
    for (lid, sp) in reads {
        if seen.insert(lid)
            && let Some((dvar, name)) = pb.tracked_defass.get(&lid)
        {
            let meta = pb.ctx.alloc_assert(
                sp,
                None,
                format!("variable '{name}', which is subject to definite-assignment rules, might be uninitialized here"),
                "definite-assignment",
            );
            out.push(BoogieCmd::Assert(meta, BoogieExpr::var(dvar)));
        }
    }
}

fn check_lhs_defass(
    pb: &mut ProcBuilder<'_, '_>,
    lhs: &[TypedAssignLhs],
    out: &mut Vec<BoogieCmd>,
) {
    if pb.tracked_defass.is_empty() || pb.ctx.in_ghost_wf {
        return;
    }
    let empty = HashSet::new();
    for l in lhs {
        match l {
            TypedAssignLhs::Local(..) => {}
            TypedAssignLhs::Field { receiver, .. } => {
                check_expr_defass(pb, receiver, &empty, out);
            }
            TypedAssignLhs::Index {
                receiver, indices, ..
            } => {
                check_expr_defass(pb, receiver, &empty, out);
                for idx in indices {
                    check_expr_defass(pb, idx, &empty, out);
                }
            }
        }
    }
}

fn mark_lhs_defass(pb: &ProcBuilder<'_, '_>, lhs: &[TypedAssignLhs], out: &mut Vec<BoogieCmd>) {
    if pb.tracked_defass.is_empty() && pb.ctor_defass_fields.is_empty() {
        return;
    }
    for l in lhs {
        match l {
            TypedAssignLhs::Local(lid, ..) => {
                if let Some((dvar, _)) = pb.tracked_defass.get(lid) {
                    out.push(BoogieCmd::Assign(vec![(
                        dvar.clone(),
                        BoogieExpr::BoolLit(true),
                    )]));
                }
            }
            TypedAssignLhs::Field {
                receiver, field, ..
            } => {
                mark_ctor_field_defass(pb, receiver, field, out);
            }
            TypedAssignLhs::Index { .. } => {}
        }
    }
}

#[allow(clippy::too_many_lines)]
pub fn lower_iterator_body_proc(ctx: &mut LowerCtx<'_>, cls: &ClassHir) {
    let Some(stmts) = &cls.iterator_body else {
        return;
    };
    if cls.yield_ensures.is_empty() {
        return;
    }
    let Some(mm) = cls
        .methods
        .iter()
        .filter_map(|mid| ctx.methods_by_id.get(mid).copied())
        .find(|m| m.name == "MoveNext")
    else {
        return;
    };
    let prev_heap_in_scope = ctx.heap_in_scope;
    let prev_old_heap = ctx.old_heap.clone();
    let prev_cur_heap = ctx.cur_heap.clone();
    let prev_this = ctx.cur_this.clone();
    let prev_this_sort = ctx.cur_this_sort.clone();
    ctx.heap_in_scope = true;
    ctx.cur_heap = BoogieExpr::var("$Heap");
    ctx.old_heap = BoogieExpr::var("$Heap_old");

    let locals = vec![
        ("$Heap".to_owned(), BoogieSort::Heap),
        ("$Heap_old".to_owned(), BoogieSort::Heap),
    ];
    let mut params = Vec::new();
    let mut env = HashMap::new();
    let mut pre_cmds = vec![
        BoogieCmd::Assume(BoogieExpr::app(
            "$IsGoodHeap",
            vec![BoogieExpr::var("$Heap")],
        )),
        BoogieCmd::Assign(vec![("$Heap_old".to_owned(), BoogieExpr::var("$Heap"))]),
        BoogieCmd::Assume(BoogieExpr::app(
            "$IsHeapAnchor",
            vec![BoogieExpr::var("$Heap")],
        )),
    ];
    if let Some(tp) = &mm.this_param {
        let tname = format!("v_{}", tp.id.0);
        let tsort = ctx.sort_of_ty(&tp.ty);
        params.push((tname.clone(), tsort.clone()));
        let tvar = BoogieExpr::var(&tname);
        env.insert(tp.id, tvar.clone());
        ctx.cur_this = Some(tvar.clone());
        ctx.cur_this_sort = Some(tsort);
        pre_cmds.push(BoogieCmd::Assume(BoogieExpr::neq(
            tvar.clone(),
            BoogieExpr::var("null"),
        )));
        pre_cmds.push(BoogieCmd::Assume(BoogieExpr::eq(
            BoogieExpr::app("dtype", vec![tvar.clone()]),
            BoogieExpr::int(i64::from(cls.id.0)),
        )));
        pre_cmds.push(BoogieCmd::Assume(BoogieExpr::app(
            "Unbox_Bool",
            vec![BoogieExpr::app(
                "read",
                vec![
                    BoogieExpr::var("$Heap"),
                    tvar.clone(),
                    BoogieExpr::var("alloc"),
                ],
            )],
        )));
        for yname in &cls.iterator_yields {
            let hname = format!("{yname}s");
            if cls.fields.iter().any(|f| f.name == hname) {
                let h_fld = format!("{}.{hname}", cls.boogie_name);
                pre_cmds.push(BoogieCmd::Assume(BoogieExpr::eq(
                    BoogieExpr::app(
                        "Unbox_Seq",
                        vec![BoogieExpr::app(
                            "read",
                            vec![
                                BoogieExpr::var("$Heap"),
                                tvar.clone(),
                                BoogieExpr::var(h_fld),
                            ],
                        )],
                    ),
                    BoogieExpr::app("Seq#Empty", Vec::new()),
                )));
            }
        }
        if let Some(ctor) = cls
            .methods
            .iter()
            .filter_map(|mid| ctx.methods_by_id.get(mid).copied())
            .find(|m| matches!(m.kind, bayleaf_syntax::MethodKind::Constructor))
        {
            let mut c_env = HashMap::new();
            if let Some(ctp) = &ctor.this_param {
                c_env.insert(ctp.id, tvar.clone());
            }
            for p in &ctor.params {
                if cls.fields.iter().any(|f| f.name == p.name) {
                    let pfld = format!("{}.{}", cls.boogie_name, p.name);
                    let raw = BoogieExpr::app(
                        "read",
                        vec![
                            BoogieExpr::var("$Heap"),
                            tvar.clone(),
                            BoogieExpr::var(pfld),
                        ],
                    );
                    c_env.insert(p.id, ctx.unbox_expr(raw, &p.ty));
                }
            }
            for req in &ctor.requires {
                let lr = lower_expr(ctx, &req.expr, &c_env, None);
                pre_cmds.push(BoogieCmd::Assume(lr));
            }
        }
    }
    let mut pb = ProcBuilder {
        ctx,
        locals,
        local_tys: HashMap::new(),
        env,
        method: mm,
        ensures_list: Vec::new(),
        return_vars: Vec::new(),
        tracked_defass: BTreeMap::new(),
        ctor_defass_fields: BTreeMap::new(),
        k_param_ref: None,
        loop_labels: Vec::new(),
        refined_own_body_span: None,
        yield_ensures: Some((cls, &cls.yield_ensures)),
    };
    pb.ctx.in_ghost_wf = false;
    for s in stmts {
        lower_stmt(&mut pb, s, &mut pre_cmds);
    }
    if pre_cmds.iter().any(cmd_has_assert) {
        ensure_reveal_lbl_locals(&pre_cmds, &mut pb.locals);
        pb.ctx.procs.push(BoogieProc {
            name: format!("Impl$${}.__iterator_body", cls.boogie_name),
            verbose_name: format!("{} (iterator body)", cls.name),
            member_name: cls.name.clone(),
            kind: "correctness",
            file_id: mm.file_id,
            is_included: false,
            resource_limit: mm.resource_limit,
            time_limit: mm.time_limit,
            span: cls.span,
            params,
            locals: pb.locals,
            body: pre_cmds,
        });
    }
    ctx.heap_in_scope = prev_heap_in_scope;
    ctx.old_heap = prev_old_heap;
    ctx.cur_heap = prev_cur_heap;
    ctx.cur_this = prev_this;
    ctx.cur_this_sort = prev_this_sort;
}

#[allow(clippy::too_many_lines)]
pub fn lower_method_impl(ctx: &mut LowerCtx<'_>, m: &MethodHir) {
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
        pre_cmds.push(BoogieCmd::Assume(BoogieExpr::app(
            "ORD#IsNat",
            vec![BoogieExpr::var(&kv)],
        )));
        let k_ref = TypedExpr {
            kind: TypedExprKind::Local(k_id, "_k".to_owned()),
            ty: Ty::Nat,
            span: m.span,
        };
        Some((k_id, kv, k_ref))
    } else {
        None
    };
    if uses_heap {
        if is_twostate {
            pre_cmds.push(BoogieCmd::Assume(BoogieExpr::app(
                "$IsGoodHeap",
                vec![ctx.old_heap.clone()],
            )));
            pre_cmds.push(BoogieCmd::Assume(BoogieExpr::app(
                "$IsGoodHeap",
                vec![ctx.cur_heap.clone()],
            )));
            pre_cmds.push(BoogieCmd::Assume(BoogieExpr::app(
                "$HeapSucc",
                vec![ctx.old_heap.clone(), ctx.cur_heap.clone()],
            )));
        } else {
            pre_cmds.push(BoogieCmd::Assume(BoogieExpr::app(
                "$IsGoodHeap",
                vec![ctx.cur_heap.clone()],
            )));
            pre_cmds.push(BoogieCmd::Assign(vec![(
                "$Heap_old".to_owned(),
                ctx.cur_heap.clone(),
            )]));
        }
        pre_cmds.push(BoogieCmd::Assume(BoogieExpr::app(
            "$IsHeapAnchor",
            vec![ctx.cur_heap.clone()],
        )));
    }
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
        if uses_heap
            && ctx.is_ref_ty(&tp.ty)
            && let Ty::Class { id, .. } = tp.ty.unwrap_newtype_and_subset_base()
        {
            pre_cmds.push(BoogieCmd::Assume(BoogieExpr::eq(
                BoogieExpr::app("dtype", vec![t_var]),
                BoogieExpr::int(i64::from(id.0)),
            )));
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
    declare_implicit_k_locals(ctx, m, &mut locals, &mut local_tys, &mut env, &mut pre_cmds);
    if ctx.auto_reveal_opacity {
        let mut seeds = HashSet::new();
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
    } else {
        let mut proc_hidden = HashSet::new();
        let mut proc_hide_all = false;
        if let Some(b) = &m.body {
            for s in b {
                collect_proc_hides_stmt(s, &mut proc_hidden, &mut proc_hide_all);
            }
        }
        emit_hide_entry_assumptions(ctx, &proc_hidden, proc_hide_all, &mut pre_cmds);
    }
    check_trait_override_method_requires(ctx, m, &env, fuel.as_ref(), &mut pre_cmds);
    let mut seen_reveal_lbls = HashSet::new();
    for req in &m.requires {
        let eff_req = if is_least_lemma && let Some((_, _, k_ref)) = &k_param_ref {
            crate::lower::coinduction::rewrite_least_focal(ctx, &req.expr, k_ref)
        } else {
            req.expr.clone()
        };
        let mut req_obs = Vec::new();
        wf_expr(ctx, &eff_req, &env, fuel.as_ref(), &mut req_obs);
        emit_wf_cmds(ctx, req_obs, &mut pre_cmds);
        let req_expr = lower_expr(ctx, &eff_req, &env, fuel.clone());
        if let Some(lbl) = &req.label {
            let rev_var = format!("$reveal_lbl_{lbl}");
            if seen_reveal_lbls.insert(lbl.clone()) {
                locals.push((rev_var.clone(), BoogieSort::Bool));
            }
            pre_cmds.push(BoogieCmd::Assume(BoogieExpr::implies(
                BoogieExpr::var(rev_var),
                req_expr,
            )));
        } else {
            pre_cmds.push(BoogieCmd::Assume(req_expr));
        }
    }
    if uses_heap
        && matches!(m.kind, bayleaf_syntax::MethodKind::Constructor)
        && let Some(tp) = &m.this_param
        && ctx.is_ref_ty(&tp.ty)
    {
        let t_var = BoogieExpr::var(format!("v_{}", tp.id.0));
        pre_cmds.push(BoogieCmd::Assign(vec![(
            "$Heap".to_owned(),
            BoogieExpr::app(
                "update",
                vec![
                    ctx.cur_heap.clone(),
                    t_var,
                    BoogieExpr::var("alloc"),
                    BoogieExpr::app("Box_Bool", vec![BoogieExpr::BoolLit(true)]),
                ],
            ),
        )]));
        pre_cmds.push(BoogieCmd::Assume(BoogieExpr::app(
            "$IsGoodHeap",
            vec![ctx.cur_heap.clone()],
        )));
    }
    check_trait_override_modifies(ctx, m, &env, fuel.as_ref(), &mut pre_cmds);
    check_trait_override_method_contracts(ctx, m, &env, fuel.as_ref(), &mut pre_cmds);
    check_concurrent_method(ctx, m, &env, fuel.as_ref(), &mut pre_cmds);

    let mut ensures_list = Vec::with_capacity(m.ensures.len());
    if !m.ensures.is_empty() {
        let mut wf_branch = Vec::new();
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
        if !wf_branch.is_empty() {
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
            ensures_list.push((ens.span, lowered, ind_quant));
        }
    }

    let focal_preds = if is_greatest_lemma {
        crate::lower::coinduction::collect_focal_preds(ctx, &m.ensures, true)
    } else if is_least_lemma {
        crate::lower::coinduction::collect_focal_preds(ctx, &m.requires, false)
    } else {
        HashSet::new()
    };
    let ctor_defass_fields = init_ctor_defass_fields(ctx, m, &mut locals, &mut pre_cmds);
    let mut tracked_defass = BTreeMap::new();
    if !m.is_ghost && !ctx.opts.relax_definite_assignment {
        for r in &m.returns {
            if !r.is_ghost && !ctx.is_auto_init_ty(&r.ty) {
                let dvar = format!("$defass_ret_{}", r.id.0);
                locals.push((dvar.clone(), BoogieSort::Bool));
                pre_cmds.push(BoogieCmd::Assign(vec![(
                    dvar.clone(),
                    BoogieExpr::BoolLit(false),
                )]));
                tracked_defass.insert(r.id, (dvar, r.name.clone()));
            }
        }
    }
    let mut pb = ProcBuilder {
        ctx,
        locals,
        local_tys,
        env,
        method: m,
        ensures_list,
        return_vars,
        tracked_defass,
        ctor_defass_fields,
        k_param_ref,
        loop_labels: Vec::new(),
        refined_own_body_span: m.refined_own_body_span,
        yield_ensures: None,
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
            pre_cmds.push(BoogieCmd::If {
                cond: Some(BoogieExpr::bin(
                    BBinOp::Lt,
                    BoogieExpr::int(0),
                    BoogieExpr::var(kv),
                )),
                then_cmds: step_cmds,
                else_cmds: Vec::new(),
            });
        } else {
            for s in stmts {
                lower_stmt(&mut pb, s, &mut pre_cmds);
            }
        }
        if !m.ensures.is_empty() || !m.returns.is_empty() || !pb.ctor_defass_fields.is_empty() {
            pb.emit_postconditions(m.span, &mut pre_cmds);
        }
        pb.ctx.procs.push(BoogieProc {
            name: format!("Impl$${}", m.boogie_name),
            verbose_name: format!("{} (correctness)", m.full_name),
            member_name: m.full_name.clone(),
            kind: "correctness",
            file_id: m.file_id,
            is_included: m.is_included,
            resource_limit: m.resource_limit,
            time_limit: m.time_limit,
            span: m.span,
            params,
            locals: pb.locals,
            body: pre_cmds,
        });
    } else if pre_cmds.iter().any(cmd_has_assert) {
        pb.ctx.procs.push(BoogieProc {
            name: format!("CheckWellformed$${}", m.boogie_name),
            verbose_name: format!("{} (well-formedness)", m.full_name),
            member_name: m.full_name.clone(),
            kind: "well-formedness",
            file_id: m.file_id,
            is_included: m.is_included,
            resource_limit: m.resource_limit,
            time_limit: m.time_limit,
            span: m.span,
            params,
            locals: pb.locals,
            body: pre_cmds,
        });
    }
    ctx.cur_this = None;
    ctx.cur_this_sort = None;
    ctx.heap_in_scope = prev_heap_in_scope;
    ctx.in_ghost_wf = prev_in_ghost_wf;
}

pub(crate) fn cmd_has_assert(cmd: &BoogieCmd) -> bool {
    match cmd {
        BoogieCmd::Assert(..) => true,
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
        .map(|me| {
            (
                lower_expr(ctx, me, frame_env, fuel.cloned()),
                frame_lowered_ty(me),
            )
        })
        .collect();
    ctx.cur_heap = prev_heap;
    crate::lower::expr::obj_in_lowered_frames(ctx, obj, &lowered)
}

fn obj_modifiable_in_method(
    pb: &mut ProcBuilder<'_, '_>,
    obj: &BoogieExpr,
    fuel: Option<&BoogieExpr>,
) -> BoogieExpr {
    let mut cond = BoogieExpr::not(BoogieExpr::app(
        "Unbox_Bool",
        vec![BoogieExpr::app(
            "read",
            vec![
                pb.ctx.old_heap.clone(),
                obj.clone(),
                BoogieExpr::var("alloc"),
            ],
        )],
    ));
    if matches!(pb.method.kind, bayleaf_syntax::MethodKind::Constructor)
        && let Some(this_e) = pb.ctx.cur_this.clone()
    {
        cond = BoogieExpr::or(cond, BoogieExpr::eq(obj.clone(), this_e));
    }
    if !pb.method.modifies.is_empty() {
        let in_mod = obj_in_frame_expr(
            pb.ctx,
            obj,
            &pb.method.modifies,
            &pb.env,
            pb.ctx.old_heap.clone(),
            fuel,
        );
        cond = BoogieExpr::or(cond, in_mod);
    }
    cond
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
    let guard = BoogieExpr::and(
        BoogieExpr::and(BoogieExpr::neq(o, BoogieExpr::var("null")), was_alloc),
        BoogieExpr::not(skip_cond),
    );
    out.push(BoogieCmd::Assume(BoogieExpr::forall(
        vec![("$o".to_owned(), BoogieSort::Ref)],
        vec![vec![cur_sel.clone()]],
        None,
        BoogieExpr::implies(guard, BoogieExpr::eq(cur_sel, pre_sel)),
    )));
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
            args,
            ..
        } => {
            let nw = pb.ctx.fresh_var("nw");
            pb.locals.push((nw.clone(), BoogieSort::Ref));
            let nw_e = BoogieExpr::var(&nw);
            out.push(BoogieCmd::Havoc(vec![nw]));
            out.push(BoogieCmd::Assume(BoogieExpr::and(
                BoogieExpr::neq(nw_e.clone(), BoogieExpr::var("null")),
                BoogieExpr::not(BoogieExpr::app(
                    "Unbox_Bool",
                    vec![BoogieExpr::app(
                        "read",
                        vec![
                            pb.ctx.cur_heap.clone(),
                            nw_e.clone(),
                            BoogieExpr::var("alloc"),
                        ],
                    )],
                )),
            )));
            if let Some(cid) = class_id {
                out.push(BoogieCmd::Assume(BoogieExpr::eq(
                    BoogieExpr::app("dtype", vec![nw_e.clone()]),
                    BoogieExpr::int(i64::from(cid.0)),
                )));
                if let Some(rtag) = pb.ctx.ref_type_tag(&rhs_expr.ty) {
                    out.push(BoogieCmd::Assume(BoogieExpr::eq(
                        BoogieExpr::app("$RefTypeTag", vec![nw_e.clone()]),
                        BoogieExpr::int(rtag),
                    )));
                }
            }

            if let Some(cid) = ctor_id
                && let Some(callee) = pb.ctx.methods_by_id.get(cid).copied().cloned()
            {
                let pre_h = pb.ctx.fresh_var("ctor_h");
                pb.locals.push((pre_h.clone(), BoogieSort::Heap));
                let pre_h_e = BoogieExpr::var(&pre_h);
                out.push(BoogieCmd::Assign(vec![(pre_h, pb.ctx.cur_heap.clone())]));
                for a in args {
                    pb.emit_wf(a, out);
                }
                let mut c_env = HashMap::new();
                let mut arg_binds = Vec::new();
                if let Some(tp) = &callee.this_param {
                    c_env.insert(tp.id, nw_e.clone());
                }
                for (p, a) in callee.params.iter().zip(args.iter()) {
                    let la = lower_expr(pb.ctx, a, &pb.env, fuel.clone());
                    if let Some(tc) = pb.ctx.assert_type_constraint(&la, &a.ty, &p.ty) {
                        let meta = pb.ctx.alloc_assert(
                            a.span,
                            Some(p.span),
                            format!("argument might not satisfy parameter type '{}'", p.ty),
                            "well-formedness",
                        );
                        out.push(BoogieCmd::Assert(meta, tc));
                    }
                    let coerced = pb.ctx.coerce_to_expected_sort(la, &a.ty, &p.ty);
                    let in_tmp = pb.ctx.fresh_var("ctor_arg");
                    pb.locals.push((in_tmp.clone(), pb.ctx.sort_of_ty(&p.ty)));
                    arg_binds.push((in_tmp.clone(), coerced));
                    c_env.insert(p.id, BoogieExpr::var(in_tmp));
                }
                if !arg_binds.is_empty() {
                    out.push(BoogieCmd::Assign(arg_binds));
                }
                let prev_this = pb.ctx.cur_this.replace(nw_e.clone());
                let prev_this_sort = pb.ctx.cur_this_sort.replace(BoogieSort::Ref);
                let prev_focal_preds = pb.ctx.focal_body_preds.take();
                for req in &callee.requires {
                    let cond = lower_assert_expr(pb.ctx, &req.expr, &c_env, Some(default_fuel()));
                    let meta = pb.ctx.alloc_assert(
                        rhs_expr.span,
                        Some(req.span),
                        "a precondition for this constructor call could not be proved",
                        "precondition violation",
                    );
                    out.push(BoogieCmd::Assert(meta, cond));
                }
                out.push(BoogieCmd::Havoc(vec!["$Heap".to_owned()]));
                out.push(BoogieCmd::Assume(BoogieExpr::and(
                    BoogieExpr::app("$IsGoodHeap", vec![pb.ctx.cur_heap.clone()]),
                    BoogieExpr::app("$HeapSucc", vec![pre_h_e.clone(), pb.ctx.cur_heap.clone()]),
                )));
                out.push(BoogieCmd::Assume(BoogieExpr::app(
                    "$IsHeapAnchor",
                    vec![pb.ctx.cur_heap.clone()],
                )));
                out.push(BoogieCmd::Assume(BoogieExpr::app(
                    "Unbox_Bool",
                    vec![BoogieExpr::app(
                        "read",
                        vec![
                            pb.ctx.cur_heap.clone(),
                            nw_e.clone(),
                            BoogieExpr::var("alloc"),
                        ],
                    )],
                )));
                if let Some(cl_id) = class_id {
                    out.push(BoogieCmd::Assume(BoogieExpr::eq(
                        BoogieExpr::app("dtype", vec![nw_e.clone()]),
                        BoogieExpr::int(i64::from(cl_id.0)),
                    )));
                    if let Some(rtag) = pb.ctx.ref_type_tag(&rhs_expr.ty) {
                        out.push(BoogieCmd::Assume(BoogieExpr::eq(
                            BoogieExpr::app("$RefTypeTag", vec![nw_e.clone()]),
                            BoogieExpr::int(rtag),
                        )));
                    }
                }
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
                let prev_old = std::mem::replace(&mut pb.ctx.old_heap, pre_h_e);
                for ens in &callee.ensures {
                    let le = lower_expr(pb.ctx, &ens.expr, &c_env, fuel.clone());
                    out.push(BoogieCmd::Assume(le));
                }
                pb.ctx.old_heap = prev_old;
                pb.ctx.cur_this = prev_this;
                pb.ctx.cur_this_sort = prev_this_sort;
                pb.ctx.focal_body_preds = prev_focal_preds;
            } else {
                out.push(BoogieCmd::Assign(vec![(
                    "$Heap".to_owned(),
                    BoogieExpr::app(
                        "update",
                        vec![
                            pb.ctx.cur_heap.clone(),
                            nw_e.clone(),
                            BoogieExpr::var("alloc"),
                            BoogieExpr::app("Box_Bool", vec![BoogieExpr::BoolLit(true)]),
                        ],
                    ),
                )]));
                out.push(BoogieCmd::Assume(BoogieExpr::app(
                    "$IsGoodHeap",
                    vec![pb.ctx.cur_heap.clone()],
                )));
                out.push(BoogieCmd::Assume(BoogieExpr::app(
                    "$IsHeapAnchor",
                    vec![pb.ctx.cur_heap.clone()],
                )));
            }
            nw_e
        }
        TypedExprKind::NewArray {
            elem_ty,
            dims,
            init,
        } => {
            let mut dim_exprs = Vec::with_capacity(dims.len());
            for d in dims {
                pb.emit_wf(d, out);
                let ld = lower_expr(pb.ctx, d, &pb.env, fuel.clone());
                let meta = pb.ctx.alloc_assert(
                    d.span,
                    None,
                    "array size might be negative",
                    "well-formedness",
                );
                out.push(BoogieCmd::Assert(
                    meta,
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), ld.clone()),
                ));
                dim_exprs.push(ld);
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
            let nw = pb.ctx.fresh_var("nw_arr");
            pb.locals.push((nw.clone(), BoogieSort::Ref));
            let nw_e = BoogieExpr::var(&nw);
            out.push(BoogieCmd::Havoc(vec![nw]));
            out.push(BoogieCmd::Assume(BoogieExpr::and(
                BoogieExpr::neq(nw_e.clone(), BoogieExpr::var("null")),
                BoogieExpr::not(BoogieExpr::app(
                    "Unbox_Bool",
                    vec![BoogieExpr::app(
                        "read",
                        vec![
                            pb.ctx.cur_heap.clone(),
                            nw_e.clone(),
                            BoogieExpr::var("alloc"),
                        ],
                    )],
                )),
            )));
            out.push(BoogieCmd::Assume(BoogieExpr::eq(
                BoogieExpr::app("dtype", vec![nw_e.clone()]),
                BoogieExpr::int(-i64::try_from(dim_exprs.len()).unwrap_or(1)),
            )));
            if let Some(rtag) = pb.ctx.ref_type_tag(&rhs_expr.ty) {
                out.push(BoogieCmd::Assume(BoogieExpr::eq(
                    BoogieExpr::app("$RefTypeTag", vec![nw_e.clone()]),
                    BoogieExpr::int(rtag),
                )));
            }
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
            out.push(BoogieCmd::Assign(vec![(
                "$Heap".to_owned(),
                BoogieExpr::app(
                    "update",
                    vec![
                        pb.ctx.cur_heap.clone(),
                        nw_e.clone(),
                        BoogieExpr::var("alloc"),
                        BoogieExpr::app("Box_Bool", vec![BoogieExpr::BoolLit(true)]),
                    ],
                ),
            )]));
            out.push(BoogieCmd::Assume(BoogieExpr::app(
                "$IsGoodHeap",
                vec![pb.ctx.cur_heap.clone()],
            )));

            if dim_exprs.len() == 1
                && let Some(init_e) = init
            {
                pb.emit_wf(init_e, out);
                let arr_len = dim_exprs[0].clone();
                match &init_e.kind {
                    TypedExprKind::Lambda { params, body, .. } => {
                        if let Some(p) = params.first() {
                            let idx_v = BoogieExpr::var("$i");
                            let mut lam_env = pb.env.clone();
                            lam_env.insert(p.id, idx_v.clone());
                            let lbody = lower_expr(pb.ctx, body, &lam_env, fuel);
                            let sel = BoogieExpr::Select(
                                Box::new(BoogieExpr::Select(
                                    Box::new(pb.ctx.cur_heap.clone()),
                                    Box::new(nw_e.clone()),
                                )),
                                Box::new(BoogieExpr::app("IndexField", vec![idx_v.clone()])),
                            );
                            let bounds = BoogieExpr::and(
                                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), idx_v.clone()),
                                BoogieExpr::bin(BBinOp::Lt, idx_v, arr_len),
                            );
                            out.push(BoogieCmd::Assume(BoogieExpr::forall(
                                vec![("$i".to_owned(), BoogieSort::Int)],
                                vec![vec![sel.clone()]],
                                None,
                                BoogieExpr::implies(
                                    bounds,
                                    BoogieExpr::eq(sel, pb.ctx.box_expr(lbody, elem_ty)),
                                ),
                            )));
                        }
                    }
                    TypedExprKind::SeqDisplay(es) => {
                        let meta = pb.ctx.alloc_assert(
                            init_e.span,
                            None,
                            format!(
                                "number of initializing elements ({}) must equal array length",
                                es.len()
                            ),
                            "well-formedness",
                        );
                        out.push(BoogieCmd::Assert(
                            meta,
                            BoogieExpr::eq(
                                arr_len,
                                BoogieExpr::int(i64::try_from(es.len()).unwrap_or(i64::MAX)),
                            ),
                        ));
                        for (k, el) in es.iter().enumerate() {
                            let le = lower_expr(pb.ctx, el, &pb.env, fuel.clone());
                            out.push(BoogieCmd::Assume(BoogieExpr::eq(
                                BoogieExpr::app(
                                    "read",
                                    vec![
                                        pb.ctx.cur_heap.clone(),
                                        nw_e.clone(),
                                        BoogieExpr::app(
                                            "IndexField",
                                            vec![BoogieExpr::int(
                                                i64::try_from(k).unwrap_or(i64::MAX),
                                            )],
                                        ),
                                    ],
                                ),
                                pb.ctx.box_expr(le, elem_ty),
                            )));
                        }
                    }
                    _ => {
                        let linit = lower_expr(pb.ctx, init_e, &pb.env, fuel);
                        let idx_v = BoogieExpr::var("$i");
                        let sel = BoogieExpr::Select(
                            Box::new(BoogieExpr::Select(
                                Box::new(pb.ctx.cur_heap.clone()),
                                Box::new(nw_e.clone()),
                            )),
                            Box::new(BoogieExpr::app("IndexField", vec![idx_v.clone()])),
                        );
                        let bounds = BoogieExpr::and(
                            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), idx_v.clone()),
                            BoogieExpr::bin(BBinOp::Lt, idx_v.clone(), arr_len),
                        );
                        let app = BoogieExpr::app(
                            "Apply#1",
                            vec![linit, BoogieExpr::app("Box_Int", vec![idx_v])],
                        );
                        out.push(BoogieCmd::Assume(BoogieExpr::forall(
                            vec![("$i".to_owned(), BoogieSort::Int)],
                            vec![vec![sel.clone()]],
                            None,
                            BoogieExpr::implies(bounds, BoogieExpr::eq(sel, app)),
                        )));
                    }
                }
            }
            nw_e
        }
        _ => {
            pb.emit_wf(rhs_expr, out);
            lower_expr(pb.ctx, rhs_expr, &pb.env, fuel)
        }
    }
}

fn stmts_mutate_heap(stmts: &[TypedStmt]) -> bool {
    stmts.iter().any(stmt_mutates_heap)
}

fn expr_allocates_heap(expr: &TypedExpr) -> bool {
    matches!(
        expr.kind,
        TypedExprKind::NewObject { .. } | TypedExprKind::NewArray { .. }
    )
}

fn stmt_mutates_heap(stmt: &TypedStmt) -> bool {
    match &stmt.kind {
        TypedStmtKind::Block(xs) | TypedStmtKind::Opaque { body: xs, .. } => stmts_mutate_heap(xs),
        TypedStmtKind::Label { stmt: inner, .. } => stmt_mutates_heap(inner),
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
        TypedStmtKind::MethodCall { .. } => true,
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            stmts_mutate_heap(then_branch) || else_branch.as_deref().is_some_and(stmt_mutates_heap)
        }
        TypedStmtKind::IfCase { cases } => cases.iter().any(|(_, b, _)| stmts_mutate_heap(b)),
        TypedStmtKind::While { modifies, body, .. } | TypedStmtKind::For { modifies, body, .. } => {
            !modifies.is_empty() || body.as_deref().is_some_and(stmts_mutate_heap)
        }
        TypedStmtKind::Forall { body, .. } => body.as_deref().is_some_and(stmts_mutate_heap),
        TypedStmtKind::Match { cases, .. } => cases.iter().any(|c| stmts_mutate_heap(&c.body)),
        TypedStmtKind::Assert { by_block, .. } => {
            by_block.as_deref().is_some_and(stmts_mutate_heap)
        }
        TypedStmtKind::ExprStmt(_)
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Expect { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Return { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. }
        | TypedStmtKind::Print(_)
        | TypedStmtKind::Yield(_) => false,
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
    stmt_span: Span,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) {
    let meta_null = pb.ctx.alloc_assert(
        rec_span,
        None,
        "target object might be null",
        "well-formedness",
    );
    out.push(BoogieCmd::Assert(
        meta_null,
        BoogieExpr::neq(lr.clone(), BoogieExpr::var("null")),
    ));
    for (d, (idx_sp, li)) in idx_spans.iter().zip(lowered_indices).enumerate() {
        let meta_bounds =
            pb.ctx
                .alloc_assert(*idx_sp, None, "index out of range", "well-formedness");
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
    let mod_cond = obj_modifiable_in_method(pb, lr, fuel);
    let meta_mod = pb.ctx.alloc_assert(
        stmt_span,
        None,
        "assignment might update an array element not in the enclosing context's modifies clause",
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
    lv: BoogieExpr,
    rec_span: Span,
    stmt_span: Span,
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
        stmt_span,
        fuel,
        out,
    );
    let boxed = pb.ctx.box_expr(lv, elem);
    out.push(BoogieCmd::Assign(vec![(
        "$Heap".to_owned(),
        BoogieExpr::app(
            "update",
            vec![
                pb.ctx.cur_heap.clone(),
                lr,
                array_index_field(lowered_indices),
                boxed,
            ],
        ),
    )]));
    out.push(BoogieCmd::Assume(BoogieExpr::app(
        "$IsGoodHeap",
        vec![pb.ctx.cur_heap.clone()],
    )));
}

fn emit_field_write_checks(
    pb: &mut ProcBuilder<'_, '_>,
    lr: &BoogieExpr,
    rec_span: Span,
    stmt_span: Span,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) {
    let meta_null = pb.ctx.alloc_assert(
        rec_span,
        None,
        "target object might be null",
        "well-formedness",
    );
    out.push(BoogieCmd::Assert(
        meta_null,
        BoogieExpr::neq(lr.clone(), BoogieExpr::var("null")),
    ));
    let mod_cond = obj_modifiable_in_method(pb, lr, fuel);
    let meta_mod = pb.ctx.alloc_assert(
        stmt_span,
        None,
        "assignment might update an object field not in the enclosing context's modifies clause",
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
    lv: BoogieExpr,
    rec_span: Span,
    stmt_span: Span,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) {
    emit_field_write_checks(pb, &lr, rec_span, stmt_span, fuel, out);
    let boxed = pb.ctx.box_expr(lv, ty);
    out.push(BoogieCmd::Assign(vec![(
        "$Heap".to_owned(),
        BoogieExpr::app(
            "update",
            vec![pb.ctx.cur_heap.clone(), lr, BoogieExpr::var(fname), boxed],
        ),
    )]));
    out.push(BoogieCmd::Assume(BoogieExpr::app(
        "$IsGoodHeap",
        vec![pb.ctx.cur_heap.clone()],
    )));
}

#[allow(clippy::too_many_arguments)]
fn emit_array_write_checks_and_update(
    pb: &mut ProcBuilder<'_, '_>,
    receiver: &TypedExpr,
    indices: &[TypedExpr],
    dims: usize,
    elem: &Ty,
    lv: BoogieExpr,
    stmt_span: Span,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) {
    let lr = lower_expr(pb.ctx, receiver, &pb.env, fuel.cloned());
    let lowered_indices: Vec<BoogieExpr> = indices
        .iter()
        .map(|i| lower_expr(pb.ctx, i, &pb.env, fuel.cloned()))
        .collect();
    let idx_spans: Vec<Span> = indices.iter().map(|i| i.span).collect();
    emit_lowered_array_write(
        pb,
        lr,
        &lowered_indices,
        &idx_spans,
        dims,
        elem,
        lv,
        receiver.span,
        stmt_span,
        fuel,
        out,
    );
}

#[derive(Clone)]
enum PreparedLhs {
    Local {
        id: LocalId,
        vname: String,
    },
    Field {
        rec: BoogieExpr,
        field_bname: String,
        ty: Ty,
        rec_span: Span,
    },
    Index {
        rec: BoogieExpr,
        indices: Vec<BoogieExpr>,
        idx_spans: Vec<Span>,
        dims: usize,
        elem: Ty,
        rec_span: Span,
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
            TypedAssignLhs::Local(lid, _, lty, _) => {
                let vname = pb.register_local(*lid, lty);
                out_lhs.push(PreparedLhs::Local { id: *lid, vname });
            }
            TypedAssignLhs::Field {
                receiver,
                owner,
                field,
                ty,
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
                    rec_span: receiver.span,
                });
            }
            TypedAssignLhs::Index {
                receiver, indices, ..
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
                    let mut idx_spans = Vec::with_capacity(indices.len());
                    let mut binds = vec![(rec_tmp.clone(), lr)];
                    for i in indices {
                        let li = lower_expr(pb.ctx, i, &pb.env, fuel.cloned());
                        let itmp = pb.ctx.fresh_var("assign_idx");
                        pb.locals.push((itmp.clone(), BoogieSort::Int));
                        binds.push((itmp.clone(), li));
                        idx_exprs.push(BoogieExpr::var(itmp));
                        idx_spans.push(i.span);
                    }
                    out.push(BoogieCmd::Assign(binds));
                    out_lhs.push(PreparedLhs::Index {
                        rec: BoogieExpr::var(rec_tmp),
                        indices: idx_exprs,
                        idx_spans,
                        dims,
                        elem: *elem,
                        rec_span: receiver.span,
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
                let meta = pb.ctx.alloc_assert(stmt_span, None, msg, "well-formedness");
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
        let (target_ty, rel_span): (Ty, Option<Span>) = match l {
            TypedAssignLhs::Local(_, _, lty, lsp) => (lty.clone(), Some(*lsp)),
            TypedAssignLhs::Field { ty, .. } => (ty.clone(), None),
            TypedAssignLhs::Index { ty, .. } => match &prepared[idx] {
                PreparedLhs::Index { elem, .. } => (elem.clone(), None),
                _ => (ty.clone(), None),
            },
        };
        let le = lower_rhs_with_alloc(pb, e, fuel.cloned(), out);
        let coerced = pb.ctx.coerce_to_expected_sort(le, &e.ty, &target_ty);
        if !matches!(prepared[idx], PreparedLhs::Other) {
            emit_invariant_ref_assert(pb.ctx, &coerced, &e.ty, &target_ty, e.span, rel_span, out);
        }
        if !matches!(prepared[idx], PreparedLhs::Other)
            && let Some(tc) = pb.ctx.assert_type_constraint(&coerced, &e.ty, &target_ty)
        {
            let meta = pb.ctx.alloc_assert(
                e.span,
                rel_span,
                format!("value might not satisfy type '{target_ty}'"),
                "well-formedness",
            );
            out.push(BoogieCmd::Assert(meta, tc));
        }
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
    check_lhs_defass(pb, lhs, out);
    let empty = HashSet::new();
    for r in rhs {
        if let TypedAssignRhs::Expr(e) = r {
            check_expr_defass(pb, e, &empty, out);
        }
    }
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
                rec_span,
            } => {
                let lv = unwrap_or_havoc_tmp(pb, rval, "havoc_field", &ty, out);
                emit_lowered_field_write(
                    pb,
                    rec,
                    field_bname,
                    &ty,
                    lv,
                    rec_span,
                    stmt_span,
                    fuel,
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
            } => {
                let lv = unwrap_or_havoc_tmp(pb, rval, "havoc_elem", &elem, out);
                emit_lowered_array_write(
                    pb, rec, &indices, &idx_spans, dims, &elem, lv, rec_span, stmt_span, fuel, out,
                );
            }
            PreparedLhs::Other => {}
        }
    }
    if !pairs.is_empty() {
        out.push(BoogieCmd::Assign(pairs));
    }
    if !havocs.is_empty() {
        let uses_heap = method_uses_heap(pb.ctx, pb.method.id);
        out.push(BoogieCmd::Havoc(
            havocs.iter().map(|(n, _)| n.clone()).collect(),
        ));
        for (vname, vty) in havocs {
            assume_var_and_alloc_constraints(
                pb.ctx,
                uses_heap,
                &BoogieExpr::var(vname),
                &vty,
                &pb.ctx.cur_heap,
                out,
            );
        }
    }
    mark_lhs_defass(pb, lhs, out);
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
    let mut folded_pred = Vec::new();
    fold_isolated_wf_items(pred_obs, &mut folded_pred);
    for item in folded_pred {
        let vars_q = qvars.to_vec();
        let tg = type_guard.cloned();
        let wrapped = item.map_expr(|g| {
            let body_g = if let Some(t) = tg {
                BoogieExpr::implies(t, g)
            } else {
                g
            };
            if vars_q.is_empty() {
                body_g
            } else {
                BoogieExpr::forall(vars_q, Vec::new(), None, body_g)
            }
        });
        emit_wf_cmds(pb.ctx, vec![wrapped], out);
    }
}

fn method_default_frame_skip(
    pb: &mut ProcBuilder<'_, '_>,
    ref_heap: &BoogieExpr,
    fuel: Option<&BoogieExpr>,
) -> BoogieExpr {
    let o = BoogieExpr::var("$o");
    let mut s = BoogieExpr::not(BoogieExpr::app(
        "Unbox_Bool",
        vec![BoogieExpr::app(
            "read",
            vec![pb.ctx.old_heap.clone(), o.clone(), BoogieExpr::var("alloc")],
        )],
    ));
    if matches!(pb.method.kind, bayleaf_syntax::MethodKind::Constructor)
        && let Some(this_e) = pb.ctx.cur_this.clone()
    {
        s = BoogieExpr::or(s, BoogieExpr::eq(o.clone(), this_e));
    }
    if !pb.method.modifies.is_empty() {
        s = BoogieExpr::or(
            s,
            obj_in_frame_expr(
                pb.ctx,
                &o,
                &pb.method.modifies,
                &pb.env,
                ref_heap.clone(),
                fuel,
            ),
        );
    }
    s
}

fn lower_var_decl_havoc(
    pb: &mut ProcBuilder<'_, '_>,
    vname: &str,
    vty: &Ty,
    var_hir: Option<&VarDeclHir>,
    uses_heap: bool,
    out: &mut Vec<BoogieCmd>,
) {
    out.push(BoogieCmd::Havoc(vec![vname.to_owned()]));
    assume_var_and_alloc_constraints(
        pb.ctx,
        uses_heap,
        &BoogieExpr::var(vname),
        vty,
        &pb.ctx.cur_heap,
        out,
    );
    if let Some(v) = var_hir
        && !pb.ctx.in_ghost_wf
        && !v.is_ghost
        && !v.is_assumption
        && !v.name.starts_with('$')
        && (pb.ctx.opts.enforce_determinism || !pb.ctx.is_auto_init_ty(vty))
    {
        let dvar = format!("$defass_{}", v.id.0);
        pb.locals.push((dvar.clone(), BoogieSort::Bool));
        out.push(BoogieCmd::Assign(vec![(
            dvar.clone(),
            BoogieExpr::BoolLit(false),
        )]));
        pb.tracked_defass.insert(v.id, (dvar, v.name.clone()));
    }
}

fn lower_var_decl_assign_init(
    pb: &mut ProcBuilder<'_, '_>,
    vars: &[VarDeclHir],
    lhs_names: &[(String, Ty, Span)],
    rhs_list: &[TypedAssignRhs],
    out: &mut Vec<BoogieCmd>,
) {
    let fuel = Some(default_fuel());
    let empty = HashSet::new();
    for r in rhs_list {
        if let TypedAssignRhs::Expr(e) = r {
            check_expr_defass(pb, e, &empty, out);
        }
    }
    let mut pairs = Vec::new();
    if lhs_names.len() >= 2
        && rhs_list.len() == 1
        && let Some(TypedAssignRhs::Expr(e)) = rhs_list.first()
    {
        pb.ctx.ensure_tuple_arity(lhs_names.len());
        let le = lower_rhs_with_alloc(pb, e, fuel, out);
        let tup_var = pb.ctx.fresh_var("tup");
        pb.locals.push((tup_var.clone(), BoogieSort::Datatype));
        out.push(BoogieCmd::Assign(vec![(tup_var.clone(), le)]));
        for (idx, (vname, vty, vsp)) in lhs_names.iter().enumerate() {
            let proj = BoogieExpr::app(
                format!("_System.Tuple{}._{idx}", lhs_names.len()),
                vec![BoogieExpr::var(&tup_var)],
            );
            let unboxed = pb.ctx.unbox_expr(proj, vty);
            if let Some(tc) = pb.ctx.type_constraint(&unboxed, vty) {
                let meta = pb.ctx.alloc_assert(
                    e.span,
                    Some(*vsp),
                    format!("value might not satisfy type '{vty}'"),
                    "well-formedness",
                );
                out.push(BoogieCmd::Assert(meta, tc));
            }
            pairs.push((vname.clone(), unboxed));
        }
    } else {
        let uses_heap = method_uses_heap(pb.ctx, pb.method.id);
        for (idx, r) in rhs_list.iter().enumerate() {
            let Some((vname, vty, vsp)) = lhs_names.get(idx) else {
                continue;
            };
            match r {
                TypedAssignRhs::Expr(e) => {
                    let le = lower_rhs_with_alloc(pb, e, fuel.clone(), out);
                    let coerced = pb.ctx.coerce_to_expected_sort(le, &e.ty, vty);
                    emit_invariant_ref_assert(
                        pb.ctx,
                        &coerced,
                        &e.ty,
                        vty,
                        e.span,
                        Some(*vsp),
                        out,
                    );
                    if let Some(tc) = pb.ctx.assert_type_constraint(&coerced, &e.ty, vty) {
                        let meta = pb.ctx.alloc_assert(
                            e.span,
                            Some(*vsp),
                            format!("value might not satisfy type '{vty}'"),
                            "well-formedness",
                        );
                        out.push(BoogieCmd::Assert(meta, tc));
                    }
                    pairs.push((vname.clone(), coerced));
                }
                TypedAssignRhs::Havoc(_) => {
                    lower_var_decl_havoc(pb, vname, vty, vars.get(idx), uses_heap, out);
                }
            }
        }
    }
    if !pairs.is_empty() {
        out.push(BoogieCmd::Assign(pairs));
    }
}

fn lower_var_decl_such_that(
    pb: &mut ProcBuilder<'_, '_>,
    vars: &[VarDeclHir],
    lhs_names: &[(String, Ty, Span)],
    pred: &TypedExpr,
    has_assume: bool,
    sp: Span,
    out: &mut Vec<BoogieCmd>,
) {
    let excluded: HashSet<LocalId> = vars.iter().map(|v| v.id).collect();
    let trivial_auto_init = matches!(pred.kind, TypedExprKind::BoolLit(true))
        && lhs_names
            .iter()
            .all(|(_, ty, _)| pb.ctx.is_auto_init_ty(ty));
    if !has_assume && !trivial_auto_init {
        check_expr_defass(pb, pred, &excluded, out);
    }
    let uses_heap = method_uses_heap(pb.ctx, pb.method.id);
    let mut q_env = pb.env.clone();
    let mut qvars = Vec::with_capacity(vars.len());
    let mut var_tcs = Vec::new();
    for (idx, (v, (_, vty, _))) in vars.iter().zip(lhs_names.iter()).enumerate() {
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
        let lp_q = lower_expr(pb.ctx, pred, &q_env, q_fuel);
        let exists_body = if let Some(tg) = type_guard {
            BoogieExpr::and(tg, lp_q)
        } else {
            lp_q
        };
        let meta = pb.ctx.alloc_assert(
            sp,
            None,
            "cannot establish the existence of LHS values that satisfy the such-that predicate",
            "assertion violation",
        );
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
    out.push(BoogieCmd::Havoc(
        lhs_names.iter().map(|(n, _, _)| n.clone()).collect(),
    ));
    for (vname, vty, _) in lhs_names {
        assume_var_and_alloc_constraints(
            pb.ctx,
            uses_heap,
            &BoogieExpr::var(vname),
            vty,
            &pb.ctx.cur_heap,
            out,
        );
    }
    out.push(BoogieCmd::Assume(lower_expr(pb.ctx, pred, &pb.env, fuel)));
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
        lhs_names.push((pb.register_local(v.id, &v.ty), v.ty.clone(), v.span));
    }
    match init {
        Some(TypedVarInit::Assign(rhs_list)) => {
            lower_var_decl_assign_init(pb, vars, &lhs_names, rhs_list, out);
        }
        Some(TypedVarInit::SuchThat {
            predicate: pred,
            has_assume,
        }) => {
            lower_var_decl_such_that(pb, vars, &lhs_names, pred, *has_assume, sp, out);
        }
        None => {
            let uses_heap = method_uses_heap(pb.ctx, pb.method.id);
            for ((vname, vty, _), v) in lhs_names.iter().zip(vars.iter()) {
                if v.is_assumption && matches!(v.ty.unwrap_subset_base(), Ty::Bool) {
                    out.push(BoogieCmd::Assign(vec![(
                        vname.clone(),
                        BoogieExpr::BoolLit(true),
                    )]));
                } else {
                    assume_var_and_alloc_constraints(
                        pb.ctx,
                        uses_heap,
                        &BoogieExpr::var(vname),
                        vty,
                        &pb.ctx.cur_heap,
                        out,
                    );
                    if !pb.ctx.in_ghost_wf
                        && !v.is_ghost
                        && !v.is_assumption
                        && !v.name.starts_with('$')
                        && (pb.ctx.opts.enforce_determinism
                            || !pb.ctx.opts.relax_definite_assignment
                            || !pb.ctx.is_auto_init_ty(vty))
                    {
                        let dvar = format!("$defass_{}", v.id.0);
                        pb.locals.push((dvar.clone(), BoogieSort::Bool));
                        out.push(BoogieCmd::Assign(vec![(
                            dvar.clone(),
                            BoogieExpr::BoolLit(false),
                        )]));
                        pb.tracked_defass.insert(v.id, (dvar, v.name.clone()));
                    }
                }
            }
        }
    }
    pb.ctx.in_ghost_wf = prev_ghost;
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
    sp: Span,
    out: &mut Vec<BoogieCmd>,
) -> BoogieExpr {
    let fuel = Some(default_fuel());
    let (lv, rspan, src_ty) = if let Some((tup_var, rhs_sp)) = unpack.tup {
        let proj = BoogieExpr::app(
            format!("_System.Tuple{}._{}", unpack.lhs_len, unpack.idx),
            vec![BoogieExpr::var(tup_var)],
        );
        (pb.ctx.unbox_expr(proj, ty), *rhs_sp, None)
    } else if let Some(TypedAssignRhs::Expr(e)) = rhs_item {
        let raw = lower_rhs_with_alloc(pb, e, fuel, out);
        (
            pb.ctx.coerce_to_expected_sort(raw, &e.ty, ty),
            e.span,
            Some(&e.ty),
        )
    } else {
        let tmp = pb.ctx.fresh_var(prefix);
        pb.locals.push((tmp.clone(), pb.ctx.sort_of_ty(ty)));
        out.push(BoogieCmd::Havoc(vec![tmp.clone()]));
        (BoogieExpr::var(tmp), sp, None)
    };
    let tc_opt = match src_ty {
        Some(sty) => pb.ctx.assert_type_constraint(&lv, sty, ty),
        None => pb.ctx.type_constraint(&lv, ty),
    };
    if let Some(tc) = tc_opt {
        let meta = pb.ctx.alloc_assert(
            rspan,
            None,
            format!("value might not satisfy type '{ty}'"),
            "well-formedness",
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
        TypedStmtKind::Opaque { ensures, body } => {
            for e in ensures {
                find_implicit_k_in_expr(&e.expr, out);
            }
            find_implicit_k_in_stmts(body, out);
        }
        TypedStmtKind::Label { stmt, .. } => find_implicit_k_in_stmt(stmt, out),
        TypedStmtKind::Return { values }
        | TypedStmtKind::Print(values)
        | TypedStmtKind::Yield(values) => {
            for v in values {
                find_implicit_k_in_expr(v, out);
            }
        }
        TypedStmtKind::VarDecl { init: None, .. }
        | TypedStmtKind::Reveal { .. }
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
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ArrayLength { receiver: e, .. } => find_implicit_k_in_expr(e, out),
        TypedExprKind::Tuple(es)
        | TypedExprKind::SeqDisplay(es)
        | TypedExprKind::SetDisplay { elems: es, .. }
        | TypedExprKind::MultiSetDisplay(es)
        | TypedExprKind::DatatypeCtor { args: es, .. }
        | TypedExprKind::NewObject { args: es, .. }
        | TypedExprKind::Unchanged { exprs: es, .. } => {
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
        | TypedExprKind::CharLit(_, _)
        | TypedExprKind::StringLit(_, _)
        | TypedExprKind::Local(_, _)
        | TypedExprKind::ConstRef(_, _, _)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::MemLoc { .. }
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => {}
    }
}

fn lower_assign_local_item(
    pb: &mut ProcBuilder<'_, '_>,
    target: (String, &Ty, Span),
    unpack: TupleUnpack<'_>,
    rhs_item: Option<&TypedAssignRhs>,
    pairs: &mut Vec<(String, BoogieExpr)>,
    havocs: &mut Vec<(String, Ty)>,
    out: &mut Vec<BoogieCmd>,
) {
    let (vname, lty, lsp) = target;
    let fuel = Some(default_fuel());
    if let Some((tup_var, rhs_sp)) = unpack.tup {
        let proj = BoogieExpr::app(
            format!("_System.Tuple{}._{}", unpack.lhs_len, unpack.idx),
            vec![BoogieExpr::var(tup_var)],
        );
        let unboxed = pb.ctx.unbox_expr(proj, lty);
        if let Some(tc) = pb.ctx.type_constraint(&unboxed, lty) {
            let meta = pb.ctx.alloc_assert(
                *rhs_sp,
                Some(lsp),
                format!("value might not satisfy type '{lty}'"),
                "well-formedness",
            );
            out.push(BoogieCmd::Assert(meta, tc));
        }
        pairs.push((vname, unboxed));
    } else if let Some(TypedAssignRhs::Expr(e)) = rhs_item {
        let le = lower_rhs_with_alloc(pb, e, fuel, out);
        let coerced = pb.ctx.coerce_to_expected_sort(le, &e.ty, lty);
        emit_invariant_ref_assert(pb.ctx, &coerced, &e.ty, lty, e.span, Some(lsp), out);
        if let Some(tc) = pb.ctx.assert_type_constraint(&coerced, &e.ty, lty) {
            let meta = pb.ctx.alloc_assert(
                e.span,
                Some(lsp),
                format!("value might not satisfy type '{lty}'"),
                "well-formedness",
            );
            out.push(BoogieCmd::Assert(meta, tc));
        }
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
    sp: Span,
    out: &mut Vec<BoogieCmd>,
) {
    let fuel = default_fuel();
    match l {
        TypedAssignLhs::Field {
            receiver,
            owner,
            field,
            ty,
            ..
        } => {
            pb.emit_wf(receiver, out);
            let lr = lower_expr(pb.ctx, receiver, &pb.env, Some(fuel.clone()));
            let lr = pb.ctx.coerce_to_ref(lr, &receiver.ty);
            let lv = lower_assign_single_rhs_expr(pb, ty, unpack, rhs_item, "havoc_field", sp, out);
            let fname = pb.ctx.field_boogie_name(*owner, &receiver.ty, field);
            emit_lowered_field_write(pb, lr, fname, ty, lv, receiver.span, sp, Some(&fuel), out);
        }
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            pb.emit_wf(receiver, out);
            for i in indices {
                pb.emit_wf(i, out);
            }
            if let Ty::Array { dims, elem, .. } = receiver.ty.unwrap_subset_base().clone() {
                let lv = lower_assign_single_rhs_expr(
                    pb,
                    &elem,
                    unpack,
                    rhs_item,
                    "havoc_elem",
                    sp,
                    out,
                );
                emit_array_write_checks_and_update(
                    pb,
                    receiver,
                    indices,
                    dims,
                    &elem,
                    lv,
                    sp,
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
    sp: Span,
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
        if let TypedAssignLhs::Local(lid, _, lty, lsp) = l {
            let vname = pb.register_local(*lid, lty);
            lower_assign_local_item(
                pb,
                (vname, lty, *lsp),
                unpack,
                rhs.get(idx),
                &mut pairs,
                &mut havocs,
                out,
            );
        } else {
            lower_assign_heap_item(pb, l, unpack, rhs.get(idx), sp, out);
        }
    }
    if !pairs.is_empty() {
        out.push(BoogieCmd::Assign(pairs));
    }
    if !havocs.is_empty() {
        let uses_heap = method_uses_heap(pb.ctx, pb.method.id);
        out.push(BoogieCmd::Havoc(
            havocs.iter().map(|(n, _)| n.clone()).collect(),
        ));
        for (vname, vty) in havocs {
            assume_var_and_alloc_constraints(
                pb.ctx,
                uses_heap,
                &BoogieExpr::var(vname),
                &vty,
                &pb.ctx.cur_heap,
                out,
            );
        }
    }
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
    check_lhs_defass(pb, lhs, out);
    let empty = HashSet::new();
    for r in rhs {
        if let TypedAssignRhs::Expr(e) = r {
            check_expr_defass(pb, e, &empty, out);
        }
    }
    let unpacked_tup = if is_tup && let Some(TypedAssignRhs::Expr(e)) = rhs.first() {
        pb.ctx.ensure_tuple_arity(lhs.len());
        let le = lower_rhs_with_alloc(pb, e, Some(fuel), out);
        let tup_var = pb.ctx.fresh_var("tup");
        pb.locals.push((tup_var.clone(), BoogieSort::Datatype));
        out.push(BoogieCmd::Assign(vec![(tup_var.clone(), le)]));
        Some((tup_var, e.span))
    } else {
        None
    };
    lower_assign_target_loop(pb, lhs, rhs, unpacked_tup.as_ref(), sp, out);
    mark_lhs_defass(pb, lhs, out);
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
    sp: Span,
    fuel: &BoogieExpr,
    out: &mut Vec<BoogieCmd>,
) {
    for prep in prepared {
        match prep {
            PreparedLhs::Field { rec, rec_span, .. } => {
                emit_field_write_checks(pb, rec, *rec_span, sp, Some(fuel), out);
            }
            PreparedLhs::Index {
                rec,
                indices,
                idx_spans,
                dims,
                rec_span,
                ..
            } => {
                emit_array_write_checks(
                    pb,
                    rec,
                    indices,
                    idx_spans,
                    *dims,
                    *rec_span,
                    sp,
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
    out.push(BoogieCmd::Assign(vec![(
        "$Heap".to_owned(),
        BoogieExpr::app(
            "update",
            vec![pb.ctx.cur_heap.clone(), rec.clone(), field_key, boxed],
        ),
    )]));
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
        out.push(BoogieCmd::Assume(BoogieExpr::app(
            "$IsGoodHeap",
            vec![pb.ctx.cur_heap.clone()],
        )));
    }
    if !havocs.is_empty() {
        out.push(BoogieCmd::Havoc(
            havocs.iter().map(|(n, _)| n.clone()).collect(),
        ));
        for (n, ty) in havocs {
            assume_var_and_alloc_constraints(
                pb.ctx,
                uses_heap,
                &BoogieExpr::var(n),
                &ty,
                &pb.ctx.cur_heap,
                out,
            );
        }
    }
}

fn lower_assign_such_that_stmt(
    pb: &mut ProcBuilder<'_, '_>,
    lhs: &[TypedAssignLhs],
    predicate: &TypedExpr,
    sp: Span,
    out: &mut Vec<BoogieCmd>,
) {
    let fuel = default_fuel();
    check_lhs_defass(pb, lhs, out);
    let excluded: HashSet<LocalId> = lhs
        .iter()
        .filter_map(|l| match l {
            TypedAssignLhs::Local(id, ..) => Some(*id),
            TypedAssignLhs::Field { .. } | TypedAssignLhs::Index { .. } => None,
        })
        .collect();
    check_expr_defass(pb, predicate, &excluded, out);
    let prepared = prepare_parallel_lhs(pb, lhs, Some(&fuel), out);
    emit_such_that_pre_checks(pb, &prepared, sp, &fuel, out);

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
    out.push(BoogieCmd::Assume(lower_expr(
        pb.ctx,
        predicate,
        &pb.env,
        Some(fuel),
    )));
    mark_lhs_defass(pb, lhs, out);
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
        "cannot establish the existence of LHS values that satisfy the such-that predicate",
        "assertion violation",
    );
    if lhs.len() == 1
        && let TypedAssignLhs::Local(id, name, ty, lspan) = &lhs[0]
    {
        let v_hir = VarDeclHir {
            id: *id,
            name: name.clone(),
            ty: ty.clone(),
            is_ghost: true,
            is_assumption: false,
            is_new: false,
            is_older: false,
            default: None,
            span: *lspan,
        };
        let ex_assert = crate::lower::expr::build_exists_with_witness_candidates(
            pb.ctx,
            &[v_hir],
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
        TypedStmtKind::Opaque { ensures, body } => {
            for e in ensures {
                collect_direct_fn_callees_expr(&e.expr, out);
            }
            for s in body {
                collect_direct_fn_callees_stmt(s, out);
            }
        }
        TypedStmtKind::Return { values }
        | TypedStmtKind::Print(values)
        | TypedStmtKind::Yield(values) => {
            for v in values {
                collect_direct_fn_callees_expr(v, out);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => collect_direct_fn_callees_stmt(inner, out),
        _ => {}
    }
}

fn collect_proc_hides_stmt(stmt: &TypedStmt, out: &mut HashSet<DefId>, hide_all: &mut bool) {
    match &stmt.kind {
        TypedStmtKind::Hide {
            targets,
            hide_all: ha,
        } => {
            if *ha {
                *hide_all = true;
            }
            for tid in targets {
                out.insert(*tid);
            }
        }
        TypedStmtKind::Block(ss) => {
            for s in ss {
                collect_proc_hides_stmt(s, out, hide_all);
            }
        }
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            for s in then_branch {
                collect_proc_hides_stmt(s, out, hide_all);
            }
            if let Some(eb) = else_branch {
                collect_proc_hides_stmt(eb, out, hide_all);
            }
        }
        TypedStmtKind::While { body: Some(b), .. }
        | TypedStmtKind::For { body: Some(b), .. }
        | TypedStmtKind::Forall { body: Some(b), .. }
        | TypedStmtKind::Opaque { body: b, .. } => {
            for s in b {
                collect_proc_hides_stmt(s, out, hide_all);
            }
        }
        TypedStmtKind::Match { cases, .. } => {
            for c in cases {
                for s in &c.body {
                    collect_proc_hides_stmt(s, out, hide_all);
                }
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            collect_proc_hides_stmt(inner, out, hide_all);
        }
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
    let mut revealed: HashSet<DefId> = HashSet::new();
    let mut frontier: Vec<(DefId, usize)> = Vec::new();
    if let Some(sid) = self_fn {
        revealed.insert(sid);
    }
    if depth_limit > 0 {
        for &id in seeds {
            if let Some(f) = ctx.functions_by_id.get(&id).copied()
                && !f.is_opaque
                && revealed.insert(id)
            {
                frontier.push((id, 1));
            }
        }
    }
    while let Some((fid, d)) = frontier.pop() {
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
        for nid in next {
            if let Some(nf) = ctx.functions_by_id.get(&nid).copied()
                && !nf.is_opaque
                && revealed.insert(nid)
            {
                frontier.push((nid, d + 1));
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

fn emit_hide_entry_assumptions(
    ctx: &LowerCtx<'_>,
    proc_hidden: &HashSet<DefId>,
    proc_hide_all: bool,
    out: &mut Vec<BoogieCmd>,
) {
    if proc_hide_all || (ctx.hidden_defs.is_empty() && !ctx.has_hide_all) {
        return;
    }
    for f in &ctx.prog.program.functions {
        if !f.is_opaque && ctx.fn_is_reveal_guarded(f) && !proc_hidden.contains(&f.id) {
            out.push(BoogieCmd::Assume(BoogieExpr::var(format!(
                "reveal_{}",
                f.boogie_name
            ))));
        }
    }
    for c in &ctx.prog.program.consts {
        if !c.is_opaque && ctx.const_is_reveal_guarded(c) && !proc_hidden.contains(&c.id) {
            out.push(BoogieCmd::Assume(BoogieExpr::var(format!(
                "reveal_{}",
                crate::lower::const_boogie_name(c)
            ))));
        }
    }
}

struct MethodCallSite<'a> {
    method: DefId,
    type_args: &'a [Ty],
    receiver: Option<&'a TypedExpr>,
    prefix_k: Option<&'a TypedExpr>,
    args: &'a [TypedExpr],
    outs: &'a [TypedAssignLhs],
    by_block: Option<&'a [TypedStmt]>,
    span: Span,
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
            "prefix depth might be negative",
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

#[allow(clippy::too_many_arguments)]
fn check_recursive_call_decreases(
    pb: &mut ProcBuilder<'_, '_>,
    callee: &MethodHir,
    c_env: &HashMap<LocalId, BoogieExpr>,
    prev_this: Option<&BoogieExpr>,
    prev_this_sort: Option<&BoogieSort>,
    call_k_callee_expr: Option<&(TypedExpr, BoogieExpr)>,
    sp: Span,
    out: &mut Vec<BoogieCmd>,
) {
    let callee_is_prefix = matches!(
        callee.kind,
        bayleaf_syntax::MethodKind::GreatestLemma | bayleaf_syntax::MethodKind::LeastLemma
    );
    let is_scc = callee.id == pb.method.id
        || (callee.is_recursive && callee.scc_id.is_some() && callee.scc_id == pb.method.scc_id);
    if !is_scc
        || pb
            .method
            .decreases
            .iter()
            .any(|d| matches!(d, TypedDecreases::Star(_)))
        || (callee_is_prefix && call_k_callee_expr.is_none())
    {
        return;
    }
    let fuel = Some(default_fuel());
    let callee_this = pb.ctx.cur_this.clone();
    let callee_this_sort = pb.ctx.cur_this_sort.clone();
    pb.ctx.cur_this = prev_this.cloned();
    pb.ctx.cur_this_sort = prev_this_sort.cloned();
    let (mut old_decs, mut dec_tys) = if pb.method.decreases.is_empty() {
        default_decreases_for_member(
            pb.ctx,
            &[],
            true,
            pb.method.this_param.as_ref(),
            &pb.method.params,
            &pb.env,
        )
    } else {
        let mut es = Vec::new();
        let mut ts = Vec::new();
        for d in &pb.method.decreases {
            if let TypedDecreases::Expr(e) = d {
                es.push(lower_expr(pb.ctx, e, &pb.env, fuel.clone()));
                ts.push(e.ty.clone());
            }
        }
        (es, ts)
    };
    pb.ctx.cur_this = callee_this;
    pb.ctx.cur_this_sort = callee_this_sort;
    let (mut new_decs, mut new_tys) = if callee.decreases.is_empty() {
        default_decreases_for_member(
            pb.ctx,
            &[],
            true,
            callee.this_param.as_ref(),
            &callee.params,
            c_env,
        )
    } else {
        let mut es = Vec::new();
        let mut ts = Vec::new();
        for d in &callee.decreases {
            if let TypedDecreases::Expr(e) = d {
                es.push(lower_expr(pb.ctx, e, c_env, fuel.clone()));
                ts.push(e.ty.clone());
            }
        }
        (es, ts)
    };
    if callee_is_prefix
        && let Some((_, caller_kv, _)) = &pb.k_param_ref
        && let Some((_, k_bv)) = call_k_callee_expr
    {
        old_decs.insert(0, BoogieExpr::var(caller_kv));
        dec_tys.insert(0, Ty::Nat);
        new_decs.insert(0, k_bv.clone());
        new_tys.insert(0, Ty::Nat);
    }
    let meta = pb.ctx.alloc_assert(
        sp,
        None,
        "cannot prove termination; try supplying a decreases clause",
        "termination violation",
    );
    let term = build_lex_decreases(pb.ctx, &new_decs, &new_tys, &old_decs, &dec_tys);
    out.push(BoogieCmd::Assert(meta, term));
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
            if let Some(tc) = pb.ctx.type_constraint(&lr, &tp.ty) {
                let meta = pb.ctx.alloc_assert(
                    r.span,
                    None,
                    "target object might be null",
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
    for (idx, p) in callee.params.iter().enumerate() {
        bind_method_call_arg(
            pb,
            callee.kind,
            p,
            site.args.get(idx),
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
        let coerced = pb.ctx.coerce_to_expected_sort(la, &a.ty, &p.ty);
        if let Some(tc) = pb.ctx.assert_type_constraint(&coerced, &a.ty, &p.ty) {
            let meta = pb.ctx.alloc_assert(
                a.span,
                Some(p.span),
                format!("argument might not satisfy parameter type '{}'", p.ty),
                "well-formedness",
            );
            out.push(BoogieCmd::Assert(meta, tc));
        }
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

#[allow(clippy::too_many_lines)]
fn bind_method_call_inputs(
    pb: &mut ProcBuilder<'_, '_>,
    callee: &MethodHir,
    site: &MethodCallSite<'_>,
    callee_is_ghost: bool,
    call_k_callee_expr: Option<&(TypedExpr, BoogieExpr)>,
    out: &mut Vec<BoogieCmd>,
) -> (HashMap<LocalId, BoogieExpr>, SavedCallState) {
    if !callee_is_ghost {
        check_lhs_defass(pb, site.outs, out);
        let empty = HashSet::new();
        if let Some(r) = site.receiver {
            check_expr_defass(pb, r, &empty, out);
        }
        for a in site.args {
            check_expr_defass(pb, a, &empty, out);
        }
    }
    if let Some(r) = site.receiver {
        pb.emit_wf(r, out);
    }
    for a in site.args {
        pb.emit_wf(a, out);
    }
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
    for (tp_id, tag, arg) in bound_tp_tags {
        pb.ctx.active_type_param_tags.insert(tp_id, tag);
        pb.ctx.active_type_param_tys.insert(tp_id, arg);
    }
    if let Some((_, k_bv)) = call_k_callee_expr {
        let synth_k_id = LocalId(9_600_000 + callee.id.0);
        c_env.insert(synth_k_id, k_bv.clone());
    }
    if let Some(blk) = site.by_block {
        let saved_callee_this = pb.ctx.cur_this.take();
        let saved_callee_this_sort = pb.ctx.cur_this_sort.take();
        let saved_callee_tags = pb.ctx.active_type_param_tags.clone();
        let saved_callee_tys = pb.ctx.active_type_param_tys.clone();
        let saved_callee_focal = pb.ctx.focal_body_preds.take();
        pb.ctx.cur_this.clone_from(&prev_this);
        pb.ctx.cur_this_sort.clone_from(&prev_this_sort);
        pb.ctx.active_type_param_tags.clone_from(&prev_tp_tags);
        pb.ctx.active_type_param_tys.clone_from(&prev_tp_tys);
        pb.ctx.focal_body_preds.clone_from(&prev_focal_preds);
        let mut by_cmds = Vec::new();
        for s in blk {
            lower_stmt(pb, s, &mut by_cmds);
        }
        pb.ctx.cur_this = saved_callee_this;
        pb.ctx.cur_this_sort = saved_callee_this_sort;
        pb.ctx.active_type_param_tags = saved_callee_tags;
        pb.ctx.active_type_param_tys = saved_callee_tys;
        pb.ctx.focal_body_preds = saved_callee_focal;
        for req in &callee.requires {
            let eff_req = if callee.kind == bayleaf_syntax::MethodKind::LeastLemma
                && let Some((sk_expr, _)) = call_k_callee_expr
            {
                crate::lower::coinduction::rewrite_least_focal(pb.ctx, &req.expr, sk_expr)
            } else {
                req.expr.clone()
            };
            let cond = lower_assert_expr(pb.ctx, &eff_req, &c_env, Some(default_fuel()));
            let meta = pb.ctx.alloc_assert(
                site.span,
                Some(req.span),
                "a precondition for this call could not be proved",
                "precondition violation",
            );
            by_cmds.push(BoogieCmd::Assert(meta, cond));
        }
        by_cmds.push(BoogieCmd::Assume(BoogieExpr::BoolLit(false)));
        out.push(BoogieCmd::If {
            cond: None,
            then_cmds: by_cmds,
            else_cmds: Vec::new(),
        });
    } else {
        for req in &callee.requires {
            let eff_req = if callee.kind == bayleaf_syntax::MethodKind::LeastLemma
                && let Some((sk_expr, _)) = call_k_callee_expr
            {
                crate::lower::coinduction::rewrite_least_focal(pb.ctx, &req.expr, sk_expr)
            } else {
                req.expr.clone()
            };
            let cond = lower_assert_expr(pb.ctx, &eff_req, &c_env, Some(default_fuel()));
            let meta = pb.ctx.alloc_assert(
                site.span,
                Some(req.span),
                "a precondition for this call could not be proved",
                "precondition violation",
            );
            out.push(BoogieCmd::Assert(meta, cond));
        }
    }
    let saved = SavedCallState {
        this: prev_this,
        this_sort: prev_this_sort,
        tp_tags: prev_tp_tags,
        tp_tys: prev_tp_tys,
        focal_preds: prev_focal_preds,
    };
    check_recursive_call_decreases(
        pb,
        callee,
        &c_env,
        saved.this.as_ref(),
        saved.this_sort.as_ref(),
        call_k_callee_expr,
        site.span,
        out,
    );
    (c_env, saved)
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
    for me in &callee.modifies {
        let lme = lower_expr(pb.ctx, me, c_env, fuel.cloned());
        let callee_this = pb.ctx.cur_this.clone();
        let callee_this_sort = pb.ctx.cur_this_sort.clone();
        pb.ctx.cur_this.clone_from(&saved.this);
        pb.ctx.cur_this_sort.clone_from(&saved.this_sort);
        let cond = match me.ty.unwrap_subset_base() {
            Ty::Set(_) | Ty::ISet(_) => {
                let o = BoogieExpr::var("$o");
                let mem = BoogieExpr::Select(
                    Box::new(lme),
                    Box::new(BoogieExpr::app("Box_Ref", vec![o.clone()])),
                );
                let mod_o = obj_modifiable_in_method(pb, &o, fuel);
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
            Ty::Seq(_) => {
                let i = BoogieExpr::var("$i");
                let elem = BoogieExpr::app(
                    "Unbox_Ref",
                    vec![BoogieExpr::app("Seq#Index", vec![lme.clone(), i.clone()])],
                );
                let bounds = BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), i.clone()),
                    BoogieExpr::bin(BBinOp::Lt, i, BoogieExpr::app("Seq#Length", vec![lme])),
                );
                let mod_e = obj_modifiable_in_method(pb, &elem, fuel);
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
                let lref = pb.ctx.coerce_to_ref(lme, &me.ty);
                BoogieExpr::or(
                    BoogieExpr::eq(lref.clone(), BoogieExpr::var("null")),
                    obj_modifiable_in_method(pb, &lref, fuel),
                )
            }
        };
        pb.ctx.cur_this = callee_this;
        pb.ctx.cur_this_sort = callee_this_sort;
        let meta = pb.ctx.alloc_assert(
            sp,
            Some(me.span),
            "call might modify an object not in the enclosing context's modifies clause",
            "modifies violation",
        );
        out.push(BoogieCmd::Assert(meta, cond));
    }
}

fn prepare_and_havoc_call_heap(
    pb: &mut ProcBuilder<'_, '_>,
    callee: &MethodHir,
    c_env: &HashMap<LocalId, BoogieExpr>,
    saved: &SavedCallState,
    sp: Span,
    out: &mut Vec<BoogieCmd>,
) -> Option<BoogieExpr> {
    let this_uses_heap = method_uses_heap(pb.ctx, pb.method.id);
    let is_lemma = matches!(
        callee.kind,
        bayleaf_syntax::MethodKind::Lemma
            | bayleaf_syntax::MethodKind::TwostateLemma
            | bayleaf_syntax::MethodKind::LeastLemma
            | bayleaf_syntax::MethodKind::GreatestLemma
    );
    let advances_heap = !is_lemma && (method_uses_heap(pb.ctx, callee.id) || !callee.is_ghost);
    if !(this_uses_heap && advances_heap) {
        return None;
    }
    let fuel = Some(default_fuel());
    let pre_h = pb.ctx.fresh_var("call_h");
    pb.locals.push((pre_h.clone(), BoogieSort::Heap));
    let pre_h_e = BoogieExpr::var(&pre_h);
    out.push(BoogieCmd::Assign(vec![(pre_h, pb.ctx.cur_heap.clone())]));
    assert_callee_modifies(pb, callee, c_env, saved, fuel.as_ref(), sp, out);
    out.push(BoogieCmd::Havoc(vec!["$Heap".to_owned()]));
    out.push(BoogieCmd::Assume(BoogieExpr::and(
        BoogieExpr::app("$IsGoodHeap", vec![pb.ctx.cur_heap.clone()]),
        BoogieExpr::app("$HeapSucc", vec![pre_h_e.clone(), pb.ctx.cur_heap.clone()]),
    )));
    out.push(BoogieCmd::Assume(BoogieExpr::app(
        "$IsHeapAnchor",
        vec![pb.ctx.cur_heap.clone()],
    )));
    let skip = if callee.modifies.is_empty() {
        BoogieExpr::BoolLit(false)
    } else {
        obj_in_frame_expr(
            pb.ctx,
            &BoogieExpr::var("$o"),
            &callee.modifies,
            c_env,
            pre_h_e.clone(),
            fuel.as_ref(),
        )
    };
    let cur_h = pb.ctx.cur_heap.clone();
    emit_heap_frame_preservation(&pre_h_e, &cur_h, skip, out);
    Some(std::mem::replace(&mut pb.ctx.old_heap, pre_h_e))
}

fn bind_call_out_vars(
    pb: &mut ProcBuilder<'_, '_>,
    callee: &MethodHir,
    site: &MethodCallSite<'_>,
    prepared_outs: &[PreparedLhs],
    c_env: &mut HashMap<LocalId, BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) -> Vec<(String, PreparedLhs)> {
    let this_uses_heap = method_uses_heap(pb.ctx, pb.method.id);
    let mut out_vars = Vec::new();
    let mut heap_out_writes = Vec::new();
    for (idx, r) in callee.returns.iter().enumerate() {
        let (vname, concrete_ty) = match prepared_outs.get(idx) {
            Some(PreparedLhs::Local { vname, .. }) => {
                let lty = match site.outs.get(idx) {
                    Some(TypedAssignLhs::Local(_, _, ty, _)) => ty.clone(),
                    _ => r.ty.clone(),
                };
                (vname.clone(), lty)
            }
            Some(prep_lhs) => {
                let oty = match prep_lhs {
                    PreparedLhs::Field { ty, .. } => ty.clone(),
                    PreparedLhs::Index { elem, .. } => elem.clone(),
                    PreparedLhs::Local { .. } | PreparedLhs::Other => r.ty.clone(),
                };
                let tmp = pb.ctx.fresh_var("call_out");
                pb.locals.push((tmp.clone(), pb.ctx.sort_of_ty(&oty)));
                heap_out_writes.push((tmp.clone(), prep_lhs.clone()));
                (tmp, oty)
            }
            None => {
                let tmp = pb.ctx.fresh_var("call_out");
                pb.locals.push((tmp.clone(), pb.ctx.sort_of_ty(&r.ty)));
                (tmp, r.ty.clone())
            }
        };
        c_env.insert(
            r.id,
            pb.ctx
                .coerce_to_expected_sort(BoogieExpr::var(&vname), &concrete_ty, &r.ty),
        );
        out_vars.push((vname, concrete_ty));
    }
    if !out_vars.is_empty() {
        out.push(BoogieCmd::Havoc(
            out_vars.iter().map(|(n, _)| n.clone()).collect(),
        ));
        for (n, ty) in out_vars {
            assume_var_and_alloc_constraints(
                pb.ctx,
                this_uses_heap,
                &BoogieExpr::var(n),
                &ty,
                &pb.ctx.cur_heap,
                out,
            );
        }
    }
    heap_out_writes
}

fn write_call_heap_outs(
    pb: &mut ProcBuilder<'_, '_>,
    heap_out_writes: Vec<(String, PreparedLhs)>,
    sp: Span,
    fuel: &BoogieExpr,
    out: &mut Vec<BoogieCmd>,
) {
    for (tmp, prep_lhs) in heap_out_writes {
        let lv = BoogieExpr::var(tmp);
        match prep_lhs {
            PreparedLhs::Field {
                rec,
                field_bname,
                ty,
                rec_span,
            } => {
                emit_lowered_field_write(
                    pb,
                    rec,
                    field_bname,
                    &ty,
                    lv,
                    rec_span,
                    sp,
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
            } => {
                emit_lowered_array_write(
                    pb,
                    rec,
                    &indices,
                    &idx_spans,
                    dims,
                    &elem,
                    lv,
                    rec_span,
                    sp,
                    Some(fuel),
                    out,
                );
            }
            PreparedLhs::Local { .. } | PreparedLhs::Other => {}
        }
    }
}

fn lower_method_call_stmt(
    pb: &mut ProcBuilder<'_, '_>,
    site: &MethodCallSite<'_>,
    out: &mut Vec<BoogieCmd>,
) {
    let Some(callee) = pb.ctx.methods_by_id.get(&site.method).copied().cloned() else {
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
    let fuel = default_fuel();
    let call_k_callee_expr =
        resolve_call_prefix_k(pb, &callee, site.prefix_k, site.span, Some(&fuel), out);
    let (mut c_env, saved) = bind_method_call_inputs(
        pb,
        &callee,
        site,
        callee_is_ghost,
        call_k_callee_expr.as_ref(),
        out,
    );
    let prepared_outs = prepare_parallel_lhs(pb, site.outs, Some(&fuel), out);
    let pre_h_opt = prepare_and_havoc_call_heap(pb, &callee, &c_env, &saved, site.span, out);
    let prev_old_opt = pre_h_opt.or_else(|| {
        (callee.kind == bayleaf_syntax::MethodKind::TwostateLemma)
            .then(|| std::mem::replace(&mut pb.ctx.old_heap, pb.ctx.cur_heap.clone()))
    });
    let heap_out_writes = bind_call_out_vars(pb, &callee, site, &prepared_outs, &mut c_env, out);
    for ens in &callee.ensures {
        let eff_ens = if callee.kind == bayleaf_syntax::MethodKind::GreatestLemma
            && let Some((sk_expr, _)) = &call_k_callee_expr
        {
            crate::lower::coinduction::rewrite_greatest_focal(pb.ctx, &ens.expr, sk_expr, true)
        } else {
            ens.expr.clone()
        };
        out.push(BoogieCmd::Assume(lower_expr(
            pb.ctx,
            &eff_ens,
            &c_env,
            Some(fuel.clone()),
        )));
    }
    if let Some(prev_old) = prev_old_opt {
        pb.ctx.old_heap = prev_old;
    }
    pb.ctx.cur_this = saved.this;
    pb.ctx.cur_this_sort = saved.this_sort;
    pb.ctx.active_type_param_tags = saved.tp_tags;
    pb.ctx.active_type_param_tys = saved.tp_tys;
    pb.ctx.focal_body_preds = saved.focal_preds;
    write_call_heap_outs(pb, heap_out_writes, site.span, &fuel, out);
    if !callee_is_ghost {
        mark_lhs_defass(pb, site.outs, out);
    }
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
    let empty = HashSet::new();
    for (g, _, _) in cases {
        check_expr_defass(pb, g, &empty, out);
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
    ensures: &[bayleaf_resolve::SpecClauseHir],
    body: &[TypedStmt],
    out: &mut Vec<BoogieCmd>,
) {
    let fuel = default_fuel();
    let mut check_branch = Vec::new();
    for s in body {
        lower_stmt(pb, s, &mut check_branch);
    }
    let prev_ghost = pb.ctx.in_ghost_wf;
    pb.ctx.in_ghost_wf = true;
    for ens in ensures {
        pb.emit_wf(&ens.expr, &mut check_branch);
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
    for s in body {
        collect_modified_locals(s, &mut mod_locals);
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
        for (vname, vty) in assume_vars {
            assume_var_and_alloc_constraints(
                pb.ctx,
                uses_heap,
                &BoogieExpr::var(vname),
                &vty,
                &pb.ctx.cur_heap,
                out,
            );
        }
    }
    if uses_heap && stmts_mutate_heap(body) {
        let pre_h = pb.ctx.fresh_var("opaque_h");
        pb.locals.push((pre_h.clone(), BoogieSort::Heap));
        let pre_h_e = BoogieExpr::var(&pre_h);
        out.push(BoogieCmd::Assign(vec![(pre_h, pb.ctx.cur_heap.clone())]));
        out.push(BoogieCmd::Havoc(vec!["$Heap".to_owned()]));
        out.push(BoogieCmd::Assume(BoogieExpr::and(
            BoogieExpr::app("$IsGoodHeap", vec![pb.ctx.cur_heap.clone()]),
            BoogieExpr::app("$HeapSucc", vec![pre_h_e.clone(), pb.ctx.cur_heap.clone()]),
        )));
        let skip = method_default_frame_skip(pb, &pre_h_e, Some(&fuel));
        let cur_h = pb.ctx.cur_heap.clone();
        emit_heap_frame_preservation(&pre_h_e, &cur_h, skip, out);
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

#[allow(clippy::too_many_lines)]
fn lower_stmt_spec(pb: &mut ProcBuilder<'_, '_>, stmt: &TypedStmt, out: &mut Vec<BoogieCmd>) {
    let fuel = Some(default_fuel());
    let sp = stmt.span;
    match &stmt.kind {
        TypedStmtKind::Assert {
            expr,
            by_block,
            is_split_here,
            is_focus,
            ..
        } => {
            lower_stmt_assert(
                pb,
                expr,
                by_block.as_ref(),
                *is_split_here,
                *is_focus,
                sp,
                fuel.as_ref(),
                out,
            );
        }
        TypedStmtKind::Assume { expr, assume_wf } => {
            let is_synth_induction = matches!(
                &expr.kind,
                bayleaf_resolve::TypedExprKind::Quantifier { binders, .. }
                    if binders
                        .iter()
                        .any(|b| b.is_ghost && (b.name.starts_with("$ind_") || b.name.starts_with("_ind_")))
            );
            if !is_synth_induction {
                let empty = HashSet::new();
                check_expr_defass(pb, expr, &empty, out);
            }
            let prev_ghost = pb.ctx.in_ghost_wf;
            pb.ctx.in_ghost_wf = true;
            if *assume_wf {
                pb.emit_wf_assumed(expr, out);
            } else if !is_synth_induction {
                pb.emit_wf(expr, out);
            }
            let eff_fuel = if is_synth_induction {
                Some(BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]))
            } else if matches!(expr.kind, bayleaf_resolve::TypedExprKind::Quantifier { .. }) {
                Some(default_fuel())
            } else {
                Some(BoogieExpr::app("$LS", vec![default_fuel()]))
            };
            let le = lower_expr(pb.ctx, expr, &pb.env, eff_fuel);
            pb.ctx.in_ghost_wf = prev_ghost;
            out.push(BoogieCmd::Assume(le));
        }
        TypedStmtKind::AssumeWf { expr } => {
            let prev_ghost = pb.ctx.in_ghost_wf;
            pb.ctx.in_ghost_wf = true;
            pb.emit_wf_assumed(expr, out);
            pb.ctx.in_ghost_wf = prev_ghost;
        }
        TypedStmtKind::Expect { expr, msg } => {
            let empty = HashSet::new();
            check_expr_defass(pb, expr, &empty, out);
            if let Some(m) = msg {
                check_expr_defass(pb, m, &empty, out);
            }
            pb.emit_wf(expr, out);
            let cond = lower_expr(pb.ctx, expr, &pb.env, fuel);
            if let Some(m) = msg {
                let mut msg_cmds = Vec::new();
                pb.emit_wf(m, &mut msg_cmds);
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
            let empty = HashSet::new();
            for a in args {
                check_expr_defass(pb, a, &empty, out);
                pb.emit_wf(a, out);
            }
        }
        TypedStmtKind::Yield(values) => {
            let empty = HashSet::new();
            for v in values {
                check_expr_defass(pb, v, &empty, out);
                pb.emit_wf(v, out);
            }
            if let Some((cls, y_ensures)) = pb.yield_ensures {
                if let Some(this_e) = pb.ctx.cur_this.clone() {
                    for (idx, val_e) in values.iter().enumerate() {
                        if let Some(yname) = cls.iterator_yields.get(idx) {
                            let yty = cls
                                .fields
                                .iter()
                                .find(|f| f.name == *yname)
                                .map_or_else(|| val_e.ty.clone(), |f| f.ty.clone());
                            let lv = lower_expr(pb.ctx, val_e, &pb.env, fuel.clone());
                            let coerced = pb.ctx.coerce_to_expected_sort(lv, &val_e.ty, &yty);
                            let fname = format!("{}.{yname}", cls.boogie_name);
                            out.push(BoogieCmd::Assign(vec![(
                                "$Heap".to_owned(),
                                BoogieExpr::app(
                                    "update",
                                    vec![
                                        pb.ctx.cur_heap.clone(),
                                        this_e.clone(),
                                        BoogieExpr::var(fname),
                                        pb.ctx.box_expr(coerced, &yty),
                                    ],
                                ),
                            )]));
                        }
                    }
                    for yname in &cls.iterator_yields {
                        let hname = format!("{yname}s");
                        if cls.fields.iter().any(|f| f.name == hname) {
                            let y_fld = format!("{}.{yname}", cls.boogie_name);
                            let h_fld = format!("{}.{hname}", cls.boogie_name);
                            let cur_h = BoogieExpr::app(
                                "Unbox_Seq",
                                vec![BoogieExpr::app(
                                    "read",
                                    vec![
                                        pb.ctx.cur_heap.clone(),
                                        this_e.clone(),
                                        BoogieExpr::var(&h_fld),
                                    ],
                                )],
                            );
                            let cur_v = BoogieExpr::app(
                                "read",
                                vec![
                                    pb.ctx.cur_heap.clone(),
                                    this_e.clone(),
                                    BoogieExpr::var(y_fld),
                                ],
                            );
                            out.push(BoogieCmd::Assign(vec![(
                                "$Heap".to_owned(),
                                BoogieExpr::app(
                                    "update",
                                    vec![
                                        pb.ctx.cur_heap.clone(),
                                        this_e.clone(),
                                        BoogieExpr::var(h_fld),
                                        BoogieExpr::app(
                                            "Box_Seq",
                                            vec![BoogieExpr::app("Seq#Build", vec![cur_h, cur_v])],
                                        ),
                                    ],
                                ),
                            )]));
                        }
                    }
                    out.push(BoogieCmd::Assume(BoogieExpr::app(
                        "$IsGoodHeap",
                        vec![pb.ctx.cur_heap.clone()],
                    )));
                }
                let mut ye_env = pb.env.clone();
                if let Some(tp) = pb.method.this_param.as_ref()
                    && let Some(this_e) = pb.ctx.cur_this.clone()
                {
                    ye_env.insert(tp.id, this_e);
                }
                for ye in y_ensures {
                    let mut ye_expr = ye.expr.clone();
                    if let Some(mm) = cls
                        .methods
                        .iter()
                        .filter_map(|mid| pb.ctx.methods_by_id.get(mid).copied())
                        .find(|m| m.name == "MoveNext")
                        && let Some(mm_this) = &mm.this_param
                        && let Some(this_e) = pb.ctx.cur_this.clone()
                    {
                        ye_env.insert(mm_this.id, this_e);
                    }
                    let mut obs = Vec::new();
                    wf_expr(pb.ctx, &ye_expr, &ye_env, fuel.as_ref(), &mut obs);
                    emit_wf_cmds(pb.ctx, obs, out);
                    let lowered = lower_assert_expr(pb.ctx, &ye_expr, &ye_env, fuel.clone());
                    let _ = &mut ye_expr;
                    let meta = pb.ctx.alloc_assert(
                        stmt.span,
                        Some(ye.span),
                        "a yield ensures clause could not be proved at this yield statement",
                        "yield-ensures violation",
                    );
                    out.push(BoogieCmd::Assert(meta, lowered));
                }
            }
        }
        TypedStmtKind::ExprStmt(expr) => {
            check_expr_defass(pb, expr, &HashSet::new(), out);
            pb.emit_wf(expr, out);
        }
        TypedStmtKind::Reveal { targets, labels } => {
            for tid in targets {
                if let Some(f) = pb.ctx.functions_by_id.get(tid)
                    && pb.ctx.fn_is_reveal_guarded(f)
                {
                    out.push(BoogieCmd::Assume(BoogieExpr::var(format!(
                        "reveal_{}",
                        f.boogie_name
                    ))));
                } else if let Some(c) = pb.ctx.consts_by_id.get(tid)
                    && pb.ctx.const_is_reveal_guarded(c)
                {
                    out.push(BoogieCmd::Assume(BoogieExpr::var(format!(
                        "reveal_{}",
                        crate::lower::const_boogie_name(c)
                    ))));
                }
            }
            for lbl in labels {
                let rev_var = format!("$reveal_lbl_{lbl}");
                if !pb.locals.iter().any(|(n, _)| n == &rev_var) {
                    pb.locals.push((rev_var.clone(), BoogieSort::Bool));
                }
                out.push(BoogieCmd::Assume(BoogieExpr::var(rev_var)));
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_stmt_assert(
    pb: &mut ProcBuilder<'_, '_>,
    expr: &TypedExpr,
    by_block: Option<&Vec<TypedStmt>>,
    is_split_here: bool,
    is_focus: bool,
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
                sp,
                related: None,
                msg: "assertion might not hold",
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
    pb.emit_wf(expr, out);
    let le = lower_assert_expr(pb.ctx, expr, &pb.env, fuel.cloned());
    let meta = pb.ctx.alloc_assert_full(
        sp,
        None,
        "assertion might not hold",
        "assertion violation",
        is_split_here,
        is_focus,
    );
    out.push(BoogieCmd::Assert(meta, le));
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
            if count > 1 {
                pb.loop_labels
                    .len()
                    .checked_sub(count)
                    .and_then(|idx| pb.loop_labels.get(idx))
                    .cloned()
            } else {
                None
            }
        },
        |lbl| Some(lbl.clone()),
    )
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
                let empty = HashSet::new();
                for val in values {
                    check_expr_defass(pb, val, &empty, out);
                }
                let mut pairs = Vec::new();
                for (idx, val) in values.iter().enumerate() {
                    if let Some((rname, rty)) = pb.return_vars.get(idx).cloned() {
                        let lowered = lower_rhs_with_alloc(pb, val, fuel.clone(), out);
                        let coerced = pb.ctx.coerce_to_expected_sort(lowered, &val.ty, &rty);
                        emit_invariant_ref_assert(
                            pb.ctx, &coerced, &val.ty, &rty, val.span, None, out,
                        );
                        pairs.push((rname, coerced));
                    }
                }
                if !pairs.is_empty() {
                    out.push(BoogieCmd::Assign(pairs));
                }
            }
            pb.emit_postconditions(sp, out);
            out.push(BoogieCmd::Return);
        }
        TypedStmtKind::Break { label, count } => {
            out.push(BoogieCmd::Break(resolve_loop_target(
                pb,
                label.as_ref(),
                *count,
            )));
        }
        TypedStmtKind::Continue { label, count } => {
            out.push(BoogieCmd::Continue(resolve_loop_target(
                pb,
                label.as_ref(),
                *count,
            )));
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
            if let TypedStmtKind::While {
                cond,
                invariants,
                decreases,
                modifies,
                body,
            } = &inner.kind
            {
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
        Ty::Set(_) => Some(BoogieExpr::and(
            BoogieExpr::app("Set#Subset", vec![smaller.clone(), larger.clone()]),
            BoogieExpr::Unary(
                crate::ir::ast::BUnOp::Not,
                Box::new(BoogieExpr::app(
                    "Set#Equal",
                    vec![smaller.clone(), larger.clone()],
                )),
            ),
        )),
        Ty::MultiSet(_) => Some(BoogieExpr::and(
            BoogieExpr::app("MultiSet#Subset", vec![smaller.clone(), larger.clone()]),
            BoogieExpr::Unary(
                crate::ir::ast::BUnOp::Not,
                Box::new(BoogieExpr::app(
                    "MultiSet#Equal",
                    vec![smaller.clone(), larger.clone()],
                )),
            ),
        )),
        Ty::Map(_, _) => {
            let ds = BoogieExpr::app("Map#Domain", vec![smaller.clone()]);
            let dl = BoogieExpr::app("Map#Domain", vec![larger.clone()]);
            Some(BoogieExpr::and(
                BoogieExpr::app("Set#Subset", vec![ds.clone(), dl.clone()]),
                BoogieExpr::Unary(
                    crate::ir::ast::BUnOp::Not,
                    Box::new(BoogieExpr::app("Set#Equal", vec![ds, dl])),
                ),
            ))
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
        let goal = lower_expr(pb.ctx, body, &q_env, Some(fuel));
        let triggers = collect_ih_triggers(&goal, &qvars);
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
        msg,
        kind,
        emit_wf,
        assume_after,
        fuel,
    } = target;
    if emit_wf {
        pb.emit_wf(full_expr, out);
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
        build_multi_assert_forall_ih(pb, binders, &ind_indices, range, body, &sk_vars, &sk_env)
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
        let ih_fuel = Some(BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]));
        if let Some(r) = range {
            ih_guards.push(lower_expr(pb.ctx, r, &q_env, ih_fuel.clone()));
        }
        let ih_goal = lower_expr(pb.ctx, body, &q_env, ih_fuel);
        let qvars = vec![(qname, qsort)];
        let triggers = collect_ih_triggers(&ih_goal, &qvars);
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
    let meta = pb.ctx.alloc_assert(sp, related, msg, kind);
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

    let pre_h = pb.ctx.fresh_var("fa_h");
    pb.locals.push((pre_h.clone(), BoogieSort::Heap));
    let pre_h_e = BoogieExpr::var(&pre_h);
    out.push(BoogieCmd::Assign(vec![(pre_h, pb.ctx.cur_heap.clone())]));

    let saved_heap = std::mem::replace(&mut pb.ctx.cur_heap, pre_h_e.clone());
    let mut qvars = Vec::with_capacity(binders.len());
    let mut q_env = pb.env.clone();
    let mut guards = Vec::new();
    for b in binders {
        let qname = format!("fa_{}", b.id.0);
        let qsort = pb.ctx.sort_of_ty(&b.ty);
        let qe = BoogieExpr::var(&qname);
        if let Some(tc) = pb.ctx.type_constraint(&qe, &b.ty) {
            guards.push(tc);
        }
        if let Some(ac) = pb.ctx.binder_alloc_constraint(&qe, &b.ty, &pre_h_e) {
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

    let (write_obj, write_fld, rhs_boxed) = match &lhs[0] {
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
            let fld = crate::lower::expr::array_index_field(&idx_exprs);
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
        TypedAssignLhs::Local(..) => {
            pb.ctx.cur_heap = saved_heap;
            let _ = sp;
            return;
        }
    };
    let mut qvars2 = Vec::with_capacity(binders.len());
    let mut q_env2 = pb.env.clone();
    let mut guards2 = Vec::new();
    for b in binders {
        let qname = format!("fa2_{}", b.id.0);
        let qsort = pb.ctx.sort_of_ty(&b.ty);
        let qe = BoogieExpr::var(&qname);
        if let Some(tc) = pb.ctx.type_constraint(&qe, &b.ty) {
            guards2.push(tc);
        }
        if let Some(ac) = pb.ctx.binder_alloc_constraint(&qe, &b.ty, &pre_h_e) {
            guards2.push(ac);
        }
        qvars2.push((qname, qsort));
        q_env2.insert(b.id, qe);
    }
    if let Some(r) = range {
        guards2.push(lower_expr(pb.ctx, r, &q_env2, fuel.cloned()));
    }
    let guard_two = guards2
        .into_iter()
        .reduce(BoogieExpr::and)
        .unwrap_or(BoogieExpr::BoolLit(true));
    let (write_obj2, write_fld2, rhs_boxed2) = match &lhs[0] {
        TypedAssignLhs::Index {
            receiver,
            indices,
            ty: lhs_ty,
            ..
        } => {
            let obj = lower_expr(pb.ctx, receiver, &q_env2, fuel.cloned());
            let idx_exprs: Vec<BoogieExpr> = indices
                .iter()
                .map(|i| lower_expr(pb.ctx, i, &q_env2, fuel.cloned()))
                .collect();
            let fld = crate::lower::expr::array_index_field(&idx_exprs);
            let elem_ty = match receiver.ty.unwrap_subset_base() {
                Ty::Array { elem, .. } => (**elem).clone(),
                _ => lhs_ty.clone(),
            };
            let lv = lower_expr(pb.ctx, rhs_expr, &q_env2, fuel.cloned());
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
            let obj = lower_expr(pb.ctx, receiver, &q_env2, fuel.cloned());
            let fname = pb.ctx.field_boogie_name(*owner, &receiver.ty, field);
            let lv = lower_expr(pb.ctx, rhs_expr, &q_env2, fuel.cloned());
            let coerced = pb.ctx.coerce_to_expected_sort(lv, &rhs_expr.ty, ty);
            (obj, BoogieExpr::var(fname), pb.ctx.box_expr(coerced, ty))
        }
        TypedAssignLhs::Local(..) => {
            pb.ctx.cur_heap = saved_heap;
            return;
        }
    };
    let mut all_qvars = qvars.clone();
    all_qvars.extend(qvars2);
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
                    BoogieExpr::and(guard.clone(), guard_two),
                    BoogieExpr::and(
                        BoogieExpr::eq(write_obj.clone(), write_obj2),
                        BoogieExpr::eq(write_fld.clone(), write_fld2),
                    ),
                ),
                BoogieExpr::eq(rhs_boxed.clone(), rhs_boxed2),
            ),
        ),
    ));
    pb.ctx.cur_heap = saved_heap;
    out.push(BoogieCmd::Havoc(vec!["$Heap".to_owned()]));
    out.push(BoogieCmd::Assume(BoogieExpr::and(
        BoogieExpr::app("$IsGoodHeap", vec![pb.ctx.cur_heap.clone()]),
        BoogieExpr::app("$HeapSucc", vec![pre_h_e.clone(), pb.ctx.cur_heap.clone()]),
    )));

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

#[allow(clippy::too_many_lines, clippy::similar_names)]
fn lower_stmt(pb: &mut ProcBuilder<'_, '_>, stmt: &TypedStmt, out: &mut Vec<BoogieCmd>) {
    let fuel = Some(default_fuel());
    let sp = stmt.span;
    match &stmt.kind {
        TypedStmtKind::Block(stmts) => {
            for s in stmts {
                lower_stmt(pb, s, out);
            }
        }
        TypedStmtKind::VarDecl { vars, init } => {
            lower_var_decl_stmt(pb, vars, init.as_ref(), sp, out);
        }
        TypedStmtKind::Assign { lhs, rhs } => lower_assign_stmt(pb, lhs, rhs, sp, out),
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            lower_assign_such_that_stmt(pb, lhs, predicate, sp, out);
        }
        TypedStmtKind::MethodCall {
            method,
            type_args,
            receiver,
            prefix_k,
            args,
            outs,
            by_block,
        } => {
            let site = MethodCallSite {
                method: *method,
                type_args,
                receiver: receiver.as_ref(),
                prefix_k: prefix_k.as_deref(),
                args,
                outs,
                by_block: by_block.as_deref(),
                span: sp,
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
        TypedStmtKind::Opaque { ensures, body } => lower_opaque_stmt(pb, ensures, body, out),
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
                meta.is_split_here = true;
                return true;
            }
            BoogieCmd::Block(inner) => {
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
    let lcond = cond.map(|c| {
        check_expr_defass(pb, c, &HashSet::new(), out);
        pb.emit_wf(c, out);
        lower_expr(pb.ctx, c, &pb.env, fuel)
    });
    let mut t_cmds = Vec::new();
    for s in then_branch {
        lower_stmt(pb, s, &mut t_cmds);
    }
    let mut e_cmds = Vec::new();
    if let Some(el) = else_branch {
        lower_stmt(pb, el, &mut e_cmds);
    }
    if lcond.is_none() && !t_cmds.is_empty() && !e_cmds.is_empty() {
        mark_first_assert_split_here(&mut t_cmds);
        mark_first_assert_split_here(&mut e_cmds);
    }
    out.push(BoogieCmd::If {
        cond: lcond,
        then_cmds: t_cmds,
        else_cmds: e_cmds,
    });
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

fn collect_while_decreases(
    cond: Option<&TypedExpr>,
    decreases: &[TypedDecreases],
) -> Vec<(TypedExpr, bool)> {
    let mut dec_src_exprs: Vec<(TypedExpr, bool)> = Vec::new();
    for d in decreases {
        if let TypedDecreases::Expr(e) = d {
            dec_src_exprs.push((e.clone(), true));
        }
    }
    if decreases.is_empty()
        && let Some(c) = cond
        && let TypedExprKind::Binary { op, left, right } = &c.kind
        && matches!(left.ty.unwrap_subset_base(), Ty::Int | Ty::Nat)
        && matches!(right.ty.unwrap_subset_base(), Ty::Int | Ty::Nat)
    {
        let diff = match op {
            bayleaf_syntax::BinOp::Lt | bayleaf_syntax::BinOp::Le => Some((right, left)),
            bayleaf_syntax::BinOp::Gt | bayleaf_syntax::BinOp::Ge => Some((left, right)),
            _ => None,
        };
        if let Some((hi, lo)) = diff {
            dec_src_exprs.push((
                TypedExpr {
                    kind: TypedExprKind::Binary {
                        op: bayleaf_syntax::BinOp::Sub,
                        left: hi.clone(),
                        right: lo.clone(),
                    },
                    ty: Ty::Int,
                    span: c.span,
                },
                false,
            ));
        }
    }
    dec_src_exprs
}

fn havoc_while_heap(
    pb: &mut ProcBuilder<'_, '_>,
    spec: &WhileSpec<'_>,
    loop_h0: &str,
    out: &mut Vec<BoogieCmd>,
) {
    let fuel = Some(default_fuel());
    let lh0_e = BoogieExpr::var(loop_h0);
    out.push(BoogieCmd::Assume(BoogieExpr::and(
        BoogieExpr::app("$IsGoodHeap", vec![pb.ctx.cur_heap.clone()]),
        BoogieExpr::app("$HeapSucc", vec![lh0_e.clone(), pb.ctx.cur_heap.clone()]),
    )));
    out.push(BoogieCmd::Assume(BoogieExpr::app(
        "$IsHeapAnchor",
        vec![pb.ctx.cur_heap.clone()],
    )));
    let skip = if spec.modifies.is_empty() {
        method_default_frame_skip(pb, &lh0_e, fuel.as_ref())
    } else {
        obj_in_frame_expr(
            pb.ctx,
            &BoogieExpr::var("$o"),
            spec.modifies,
            &pb.env,
            lh0_e.clone(),
            fuel.as_ref(),
        )
    };
    let cur_h = pb.ctx.cur_heap.clone();
    emit_heap_frame_preservation(&lh0_e, &cur_h, skip, out);
}

struct MonoHavocSnapshot {
    mono_inits: Vec<(BoogieExpr, BoogieExpr, bool)>,
    mono_copy_inits: Vec<(BoogieExpr, BoogieExpr, BoogieExpr, bool)>,
    mono_slot_by_id: HashMap<LocalId, (String, bool)>,
    nonneg_countdown: Vec<LocalId>,
}

fn collect_mono_havoc_inits(
    pb: &mut ProcBuilder<'_, '_>,
    mono_info: LoopMonotonicInfo,
    out: &mut Vec<BoogieCmd>,
) -> MonoHavocSnapshot {
    let mut mono_inits = Vec::new();
    let mut mono_slot_by_id: HashMap<LocalId, (String, bool)> = HashMap::new();
    for (lid, is_inc) in mono_info.monotonic {
        if let Some(BoogieExpr::Var(vname)) = pb.env.get(&lid).cloned() {
            let init_slot = pb.ctx.fresh_var("mono_init");
            pb.locals.push((init_slot.clone(), BoogieSort::Int));
            out.push(BoogieCmd::Assign(vec![(
                init_slot.clone(),
                BoogieExpr::var(&vname),
            )]));
            mono_slot_by_id.insert(lid, (init_slot.clone(), is_inc));
            mono_inits.push((BoogieExpr::var(vname), BoogieExpr::var(init_slot), is_inc));
        }
    }
    let mut mono_copy_inits = Vec::new();
    for (lid, src_id, kind_filter) in mono_info.copy_from {
        if let Some((src_slot, src_is_inc)) = mono_slot_by_id.get(&src_id).cloned()
            && kind_filter.is_none_or(|want_inc| want_inc == src_is_inc)
            && let Some(BoogieExpr::Var(vname)) = pb.env.get(&lid).cloned()
        {
            let init_slot = pb.ctx.fresh_var("mono_init");
            pb.locals.push((init_slot.clone(), BoogieSort::Int));
            out.push(BoogieCmd::Assign(vec![(
                init_slot.clone(),
                BoogieExpr::var(&vname),
            )]));
            mono_copy_inits.push((
                BoogieExpr::var(vname),
                BoogieExpr::var(init_slot),
                BoogieExpr::var(src_slot),
                src_is_inc,
            ));
        }
    }
    MonoHavocSnapshot {
        mono_inits,
        mono_copy_inits,
        mono_slot_by_id,
        nonneg_countdown: mono_info.nonneg_countdown,
    }
}

fn emit_mono_havoc_assumes(
    pb: &mut ProcBuilder<'_, '_>,
    snap: MonoHavocSnapshot,
    out: &mut Vec<BoogieCmd>,
) {
    for (var_e, init_e, is_inc) in snap.mono_inits {
        let op = if is_inc { BBinOp::Ge } else { BBinOp::Le };
        out.push(BoogieCmd::Assume(BoogieExpr::bin(op, var_e, init_e)));
    }
    for (var_e, init_e, src_e, is_inc) in snap.mono_copy_inits {
        let op = if is_inc { BBinOp::Ge } else { BBinOp::Le };
        out.push(BoogieCmd::Assume(BoogieExpr::or(
            BoogieExpr::bin(op, var_e.clone(), init_e),
            BoogieExpr::bin(op, var_e, src_e),
        )));
    }
    for lid in snap.nonneg_countdown {
        if let Some(BoogieExpr::Var(vname)) = pb.env.get(&lid).cloned() {
            let init_slot = if let Some((slot, _)) = snap.mono_slot_by_id.get(&lid) {
                slot.clone()
            } else {
                let slot = pb.ctx.fresh_var("mono_init");
                pb.locals.push((slot.clone(), BoogieSort::Int));
                out.push(BoogieCmd::Assign(vec![(
                    slot.clone(),
                    BoogieExpr::var(&vname),
                )]));
                slot
            };
            out.push(BoogieCmd::Assume(BoogieExpr::implies(
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), BoogieExpr::var(init_slot)),
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), BoogieExpr::var(vname)),
            )));
        }
    }
}

fn havoc_while_state(
    pb: &mut ProcBuilder<'_, '_>,
    spec: &WhileSpec<'_>,
    modified_ids: &BTreeSet<LocalId>,
    mono_info: LoopMonotonicInfo,
    out: &mut Vec<BoogieCmd>,
) {
    let mono_snap = collect_mono_havoc_inits(pb, mono_info, out);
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
        if let Some((dvar, _)) = pb.tracked_defass.get(lid).cloned() {
            let pre = pb.ctx.fresh_var("defass_pre");
            pb.locals.push((pre.clone(), BoogieSort::Bool));
            out.push(BoogieCmd::Assign(vec![(
                pre.clone(),
                BoogieExpr::var(&dvar),
            )]));
            havoc_vars.push(dvar.clone());
            defass_preserves.push((pre, dvar));
        }
    }
    if !pb.ctor_defass_fields.is_empty()
        && let Some(stmts) = spec.body
    {
        let mut mod_fields = BTreeSet::new();
        collect_modified_this_fields(pb, stmts, &mut mod_fields);
        for fname in mod_fields {
            if let Some(dvar) = pb.ctor_defass_fields.get(&fname).cloned() {
                let pre = pb.ctx.fresh_var("defass_pre");
                pb.locals.push((pre.clone(), BoogieSort::Bool));
                out.push(BoogieCmd::Assign(vec![(
                    pre.clone(),
                    BoogieExpr::var(&dvar),
                )]));
                havoc_vars.push(dvar.clone());
                defass_preserves.push((pre, dvar));
            }
        }
    }
    let loop_mutates_heap =
        caller_uses_heap && (!spec.modifies.is_empty() || spec.body.is_some_and(stmts_mutate_heap));
    let loop_h0_opt = if loop_mutates_heap {
        let lh0 = pb.ctx.fresh_var("loop_h0");
        pb.locals.push((lh0.clone(), BoogieSort::Heap));
        out.push(BoogieCmd::Assign(vec![(
            lh0.clone(),
            pb.ctx.cur_heap.clone(),
        )]));
        havoc_vars.push("$Heap".to_owned());
        Some(lh0)
    } else {
        None
    };
    if !havoc_vars.is_empty() {
        out.push(BoogieCmd::Havoc(havoc_vars));
    }
    if let Some(lh0) = loop_h0_opt {
        havoc_while_heap(pb, spec, &lh0, out);
    }
    for (vname, ty) in mod_var_tys {
        assume_var_and_alloc_constraints(
            pb.ctx,
            caller_uses_heap,
            &BoogieExpr::var(vname),
            &ty,
            &pb.ctx.cur_heap,
            out,
        );
    }
    for (pre, dvar) in defass_preserves {
        out.push(BoogieCmd::Assume(BoogieExpr::implies(
            BoogieExpr::var(pre),
            BoogieExpr::var(dvar),
        )));
    }
    emit_mono_havoc_assumes(pb, mono_snap, out);
}

fn lower_while_iter_branch(
    pb: &mut ProcBuilder<'_, '_>,
    spec: &WhileSpec<'_>,
    eff_label: &str,
    dec_src_exprs: &[(TypedExpr, bool)],
    decr_inits: &[(TypedExpr, BoogieExpr)],
) -> Vec<BoogieCmd> {
    let fuel = Some(default_fuel());
    let mut iter_cmds = Vec::new();
    let mut dec_entry_vars = Vec::new();
    let mut dec_tys = Vec::new();
    for (e, explicit) in dec_src_exprs {
        if *explicit {
            let le = lower_expr(pb.ctx, e, &pb.env, fuel.clone());
            let tmp = pb.ctx.fresh_var("dec0");
            pb.locals.push((tmp.clone(), pb.ctx.sort_of_ty(&e.ty)));
            iter_cmds.push(BoogieCmd::Assign(vec![(tmp.clone(), le)]));
            dec_entry_vars.push((e.clone(), BoogieExpr::var(tmp)));
            dec_tys.push(e.ty.clone());
        }
    }

    pb.loop_labels.push(eff_label.to_owned());
    if let Some(stmts) = spec.body {
        for s in stmts {
            lower_stmt(pb, s, &mut iter_cmds);
        }
    }
    pb.loop_labels.pop();
    iter_cmds.push(BoogieCmd::ContinueTarget);

    for inv in spec.invariants {
        let li = lower_assert_expr(pb.ctx, &inv.expr, &pb.env, fuel.clone());
        if is_inherited_span(pb.refined_own_body_span, inv.span) {
            iter_cmds.push(BoogieCmd::Assume(li));
        } else {
            let meta = pb.ctx.alloc_assert(
                inv.span,
                None,
                "this invariant could not be proved to be maintained by the loop",
                "invariant violation",
            );
            iter_cmds.push(BoogieCmd::Assert(meta, li));
        }
    }

    for (de, init_v) in decr_inits {
        let post = lower_expr(pb.ctx, de, &pb.env, fuel.clone());
        let meta = pb.ctx.alloc_assert(
            spec.span,
            None,
            "loop measure upper bound could not be preserved",
            "invariant violation",
        );
        iter_cmds.push(BoogieCmd::Assert(
            meta,
            BoogieExpr::bin(BBinOp::Le, post, init_v.clone()),
        ));
    }

    if !dec_entry_vars.is_empty() {
        let new_decs: Vec<BoogieExpr> = dec_entry_vars
            .iter()
            .map(|(e, _)| lower_expr(pb.ctx, e, &pb.env, fuel.clone()))
            .collect();
        let old_decs: Vec<BoogieExpr> = dec_entry_vars.iter().map(|(_, v)| v.clone()).collect();
        let term = build_lex_decreases(pb.ctx, &new_decs, &dec_tys, &old_decs, &dec_tys);
        let meta = pb.ctx.alloc_assert(
            spec.span,
            None,
            "decreases expression might not decrease",
            "termination violation",
        );
        iter_cmds.push(BoogieCmd::Assert(meta, term));
    }
    iter_cmds.push(BoogieCmd::Assume(BoogieExpr::BoolLit(false)));
    iter_cmds
}

fn lower_while(pb: &mut ProcBuilder<'_, '_>, spec: &WhileSpec<'_>, out: &mut Vec<BoogieCmd>) {
    let fuel = Some(default_fuel());
    let prev_ghost = pb.ctx.in_ghost_wf;
    pb.ctx.in_ghost_wf = true;
    for inv in spec.invariants {
        pb.emit_wf(&inv.expr, out);
        let li = lower_assert_expr(pb.ctx, &inv.expr, &pb.env, fuel.clone());
        if is_inherited_span(pb.refined_own_body_span, inv.span) {
            out.push(BoogieCmd::Assume(li));
        } else {
            let meta = pb.ctx.alloc_assert(
                inv.span,
                None,
                "this loop invariant could not be proved on entry",
                "invariant violation",
            );
            out.push(BoogieCmd::Assert(meta, li));
        }
    }
    pb.ctx.in_ghost_wf = prev_ghost;

    let dec_src_exprs = collect_while_decreases(spec.cond, spec.decreases);
    let mut decr_inits = Vec::new();
    if let Some((de, _)) = dec_src_exprs.first()
        && matches!(de.ty.unwrap_subset_base(), Ty::Int | Ty::Nat)
    {
        let decr_expr = lower_expr(pb.ctx, de, &pb.env, fuel.clone());
        let decr_slot = pb.ctx.fresh_var("decr_init");
        pb.locals.push((decr_slot.clone(), BoogieSort::Int));
        out.push(BoogieCmd::Assign(vec![(decr_slot.clone(), decr_expr)]));
        decr_inits.push((de.clone(), BoogieExpr::var(decr_slot)));
    }

    let modified_ids = spec
        .body
        .map_or_else(BTreeSet::new, collect_loop_carried_modified);
    let mono_info = spec.body.map_or_else(LoopMonotonicInfo::default, |stmts| {
        collect_loop_monotonic_vars(stmts, &modified_ids, &pb.local_tys)
    });
    havoc_while_state(pb, spec, &modified_ids, mono_info, out);

    let one_step_fuel = Some(BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]));
    for inv in spec.invariants {
        let high = lower_expr(pb.ctx, &inv.expr, &pb.env, fuel.clone());
        let low = lower_expr(pb.ctx, &inv.expr, &pb.env, one_step_fuel.clone());
        out.push(BoogieCmd::Assume(high.clone()));
        if low != high {
            out.push(BoogieCmd::Assume(low));
        }
    }
    for (de, init_v) in &decr_inits {
        let cur = lower_expr(pb.ctx, de, &pb.env, fuel.clone());
        out.push(BoogieCmd::Assume(BoogieExpr::bin(
            BBinOp::Le,
            cur,
            init_v.clone(),
        )));
    }

    if let Some(c) = spec.cond {
        check_expr_defass(pb, c, &HashSet::new(), out);
        pb.emit_wf(c, out);
    }

    let eff_label = spec
        .loop_label
        .clone()
        .unwrap_or_else(|| pb.ctx.fresh_var("$loop"));
    let iter_cmds = lower_while_iter_branch(pb, spec, &eff_label, &dec_src_exprs, &decr_inits);

    let lcond = spec.cond.map(|c| lower_expr(pb.ctx, c, &pb.env, fuel));
    let mut else_cmds = Vec::new();
    if let Some(c) = &lcond {
        else_cmds.push(BoogieCmd::Assume(BoogieExpr::not(c.clone())));
    }
    out.push(BoogieCmd::LoopScope {
        label: Some(eff_label),
        body: vec![BoogieCmd::If {
            cond: lcond,
            then_cmds: iter_cmds,
            else_cmds,
        }],
    });
}

fn collect_loop_carried_modified(stmts: &[TypedStmt]) -> BTreeSet<LocalId> {
    let mut top_cur = BTreeSet::new();
    let mut carried = BTreeSet::new();
    if collect_loop_carried_seq(stmts, &mut top_cur, &mut carried) {
        carried.extend(top_cur);
    }
    carried
}

fn collect_loop_carried_seq(
    stmts: &[TypedStmt],
    cur: &mut BTreeSet<LocalId>,
    out_carried: &mut BTreeSet<LocalId>,
) -> bool {
    for stmt in stmts {
        if !collect_loop_carried_stmt(stmt, cur, out_carried) {
            return false;
        }
    }
    true
}

fn collect_loop_carried_branch(
    stmt: &TypedStmt,
    cur: &mut BTreeSet<LocalId>,
    out_carried: &mut BTreeSet<LocalId>,
) -> bool {
    match &stmt.kind {
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            let mut then_cur = cur.clone();
            let mut else_cur = cur.clone();
            let t_fall = collect_loop_carried_seq(then_branch, &mut then_cur, out_carried);
            let e_fall = else_branch
                .as_ref()
                .is_none_or(|el| collect_loop_carried_stmt(el, &mut else_cur, out_carried));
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
                if collect_loop_carried_seq(b, &mut b_cur, out_carried) {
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
                if collect_loop_carried_seq(&case.body, &mut c_cur, out_carried) {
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
    stmt: &TypedStmt,
    cur: &mut BTreeSet<LocalId>,
    out_carried: &mut BTreeSet<LocalId>,
) -> bool {
    match &stmt.kind {
        TypedStmtKind::Block(xs) | TypedStmtKind::Opaque { body: xs, .. } => {
            collect_loop_carried_seq(xs, cur, out_carried)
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
        TypedStmtKind::Continue { .. } => {
            out_carried.extend(cur.iter().copied());
            false
        }
        TypedStmtKind::If { .. } | TypedStmtKind::IfCase { .. } | TypedStmtKind::Match { .. } => {
            collect_loop_carried_branch(stmt, cur, out_carried)
        }
        TypedStmtKind::While { body: Some(b), .. }
        | TypedStmtKind::Forall { body: Some(b), .. } => {
            for s in b {
                collect_modified_locals(s, cur);
            }
            true
        }
        TypedStmtKind::For {
            var, body: Some(b), ..
        } => {
            cur.insert(var.id);
            for s in b {
                collect_modified_locals(s, cur);
            }
            true
        }
        TypedStmtKind::Assert { by_block, .. } => by_block
            .as_deref()
            .is_none_or(|b| collect_loop_carried_seq(b, cur, out_carried)),
        TypedStmtKind::Label { stmt: inner, .. } => {
            collect_loop_carried_stmt(inner, cur, out_carried)
        }
        TypedStmtKind::ExprStmt(_)
        | TypedStmtKind::While { body: None, .. }
        | TypedStmtKind::For { body: None, .. }
        | TypedStmtKind::Forall { body: None, .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Expect { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Print(_)
        | TypedStmtKind::Yield(_) => true,
    }
}

fn collect_modified_locals(stmt: &TypedStmt, out: &mut BTreeSet<LocalId>) {
    match &stmt.kind {
        TypedStmtKind::Block(xs) | TypedStmtKind::Opaque { body: xs, .. } => {
            for s in xs {
                collect_modified_locals(s, out);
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
                collect_modified_locals(s, out);
            }
            if let Some(el) = else_branch {
                collect_modified_locals(el, out);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (_, b, _) in cases {
                for s in b {
                    collect_modified_locals(s, out);
                }
            }
        }
        TypedStmtKind::While { body: Some(b), .. }
        | TypedStmtKind::Forall { body: Some(b), .. }
        | TypedStmtKind::Assert {
            by_block: Some(b), ..
        } => {
            for s in b {
                collect_modified_locals(s, out);
            }
        }
        TypedStmtKind::For {
            var, body: Some(b), ..
        } => {
            out.insert(var.id);
            for s in b {
                collect_modified_locals(s, out);
            }
        }
        TypedStmtKind::For {
            var, body: None, ..
        } => {
            out.insert(var.id);
        }
        TypedStmtKind::Match { cases, .. } => {
            for c in cases {
                for s in &c.body {
                    collect_modified_locals(s, out);
                }
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => collect_modified_locals(inner, out),
        TypedStmtKind::ExprStmt(_)
        | TypedStmtKind::While { body: None, .. }
        | TypedStmtKind::Forall { body: None, .. }
        | TypedStmtKind::Assert { by_block: None, .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::AssumeWf { .. }
        | TypedStmtKind::Expect { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Return { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. }
        | TypedStmtKind::Print(_)
        | TypedStmtKind::Yield(_) => {}
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MonoKind {
    Inc,
    Dec,
    CopyOnly(LocalId),
    IncOrCopy(LocalId),
    DecOrCopy(LocalId),
    NonMono,
}

fn combine_mono(cur: Option<MonoKind>, next: MonoKind) -> MonoKind {
    match (cur, next) {
        (None, n) => n,
        (Some(MonoKind::NonMono), _) | (_, MonoKind::NonMono) => MonoKind::NonMono,
        (Some(a), b) if a == b => a,
        (Some(MonoKind::Inc), MonoKind::CopyOnly(u) | MonoKind::IncOrCopy(u))
        | (Some(MonoKind::CopyOnly(u) | MonoKind::IncOrCopy(u)), MonoKind::Inc) => {
            MonoKind::IncOrCopy(u)
        }
        (Some(MonoKind::Dec), MonoKind::CopyOnly(u) | MonoKind::DecOrCopy(u))
        | (Some(MonoKind::CopyOnly(u) | MonoKind::DecOrCopy(u)), MonoKind::Dec) => {
            MonoKind::DecOrCopy(u)
        }
        (Some(MonoKind::CopyOnly(u1)), MonoKind::IncOrCopy(u2))
        | (Some(MonoKind::IncOrCopy(u1)), MonoKind::CopyOnly(u2))
            if u1 == u2 =>
        {
            MonoKind::IncOrCopy(u1)
        }
        (Some(MonoKind::CopyOnly(u1)), MonoKind::DecOrCopy(u2))
        | (Some(MonoKind::DecOrCopy(u1)), MonoKind::CopyOnly(u2))
            if u1 == u2 =>
        {
            MonoKind::DecOrCopy(u1)
        }
        _ => MonoKind::NonMono,
    }
}

fn is_nonneg_int_expr(expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::IntLit(s) => !s.trim().starts_with('-'),
        TypedExprKind::Cardinality(_) => true,
        TypedExprKind::Binary {
            op: bayleaf_syntax::BinOp::Add | bayleaf_syntax::BinOp::Mul,
            left,
            right,
        } => is_nonneg_int_expr(left) && is_nonneg_int_expr(right),
        _ => matches!(expr.ty.unwrap_subset_base(), Ty::Nat),
    }
}

fn classify_local_update(target: LocalId, rhs: &TypedExpr) -> MonoKind {
    let is_target = |e: &TypedExpr| matches!(&e.kind, TypedExprKind::Local(id, _) if *id == target);
    if is_target(rhs) {
        return MonoKind::NonMono;
    }
    if let TypedExprKind::Local(src, _) = &rhs.kind {
        return MonoKind::CopyOnly(*src);
    }
    if let TypedExprKind::Binary { op, left, right } = &rhs.kind {
        match op {
            bayleaf_syntax::BinOp::Add => {
                if is_target(left) && is_nonneg_int_expr(right) {
                    return MonoKind::Inc;
                }
                if is_target(right) && is_nonneg_int_expr(left) {
                    return MonoKind::Inc;
                }
            }
            bayleaf_syntax::BinOp::Sub if is_target(left) && is_nonneg_int_expr(right) => {
                return MonoKind::Dec;
            }
            _ => {}
        }
    }
    MonoKind::NonMono
}

fn is_unit_countdown_expr(target: LocalId, rhs: &TypedExpr) -> bool {
    let is_target = |e: &TypedExpr| matches!(&e.kind, TypedExprKind::Local(id, _) if *id == target);
    let is_one = |e: &TypedExpr| matches!(&e.kind, TypedExprKind::IntLit(n) if n == "1");
    let is_neg_one = |e: &TypedExpr| match &e.kind {
        TypedExprKind::IntLit(n) => n == "-1",
        TypedExprKind::Unary {
            op: bayleaf_syntax::UnOp::Neg,
            expr: inner,
        } => is_one(inner),
        _ => false,
    };
    match &rhs.kind {
        TypedExprKind::Binary {
            op: bayleaf_syntax::BinOp::Sub,
            left,
            right,
        } => is_target(left) && is_one(right),
        TypedExprKind::Binary {
            op: bayleaf_syntax::BinOp::Add,
            left,
            right,
        } => (is_target(left) && is_neg_one(right)) || (is_target(right) && is_neg_one(left)),
        _ => false,
    }
}

fn collect_strict_pos_locals(expr: &TypedExpr, out: &mut HashSet<LocalId>) {
    let is_zero = |e: &TypedExpr| matches!(&e.kind, TypedExprKind::IntLit(n) if n == "0");
    let is_one = |e: &TypedExpr| matches!(&e.kind, TypedExprKind::IntLit(n) if n == "1");
    match &expr.kind {
        TypedExprKind::Binary {
            op: bayleaf_syntax::BinOp::And,
            left,
            right,
        } => {
            collect_strict_pos_locals(left, out);
            collect_strict_pos_locals(right, out);
        }
        TypedExprKind::Binary { op, left, right } => match op {
            bayleaf_syntax::BinOp::Lt if is_zero(left) => {
                if let TypedExprKind::Local(id, _) = &right.kind {
                    out.insert(*id);
                }
            }
            bayleaf_syntax::BinOp::Gt if is_zero(right) => {
                if let TypedExprKind::Local(id, _) = &left.kind {
                    out.insert(*id);
                }
            }
            bayleaf_syntax::BinOp::Le if is_one(left) => {
                if let TypedExprKind::Local(id, _) = &right.kind {
                    out.insert(*id);
                }
            }
            bayleaf_syntax::BinOp::Ge if is_one(right) => {
                if let TypedExprKind::Local(id, _) = &left.kind {
                    out.insert(*id);
                }
            }
            _ => {}
        },
        _ => {}
    }
}

fn scan_mono_stmts(
    stmts: &[TypedStmt],
    state: &mut HashMap<LocalId, Option<MonoKind>>,
    countdown_ok: &mut HashMap<LocalId, Option<bool>>,
    pos_guards: &HashSet<LocalId>,
) {
    for stmt in stmts {
        scan_mono_stmt(stmt, state, countdown_ok, pos_guards);
    }
}

fn mark_non_countdown(countdown_ok: &mut HashMap<LocalId, Option<bool>>, id: LocalId) {
    if let Some(entry) = countdown_ok.get_mut(&id) {
        *entry = Some(false);
    }
}

fn scan_mono_assign(
    lhs: &[TypedAssignLhs],
    rhs: &[TypedAssignRhs],
    state: &mut HashMap<LocalId, Option<MonoKind>>,
    countdown_ok: &mut HashMap<LocalId, Option<bool>>,
    pos_guards: &HashSet<LocalId>,
) {
    if lhs.len() == rhs.len() {
        for (l, r) in lhs.iter().zip(rhs.iter()) {
            if let TypedAssignLhs::Local(id, _, _, _) = l
                && let Some(entry) = state.get_mut(id)
            {
                let next = match r {
                    TypedAssignRhs::Expr(e) => classify_local_update(*id, e),
                    TypedAssignRhs::Havoc(_) => MonoKind::NonMono,
                };
                *entry = Some(combine_mono(*entry, next));
                let step_ok = matches!(
                    r,
                    TypedAssignRhs::Expr(e)
                        if pos_guards.contains(id) && is_unit_countdown_expr(*id, e)
                );
                if let Some(cd) = countdown_ok.get_mut(id) {
                    *cd = Some(cd.unwrap_or(true) && step_ok);
                }
            }
        }
    } else {
        for l in lhs {
            if let TypedAssignLhs::Local(id, _, _, _) = l
                && let Some(entry) = state.get_mut(id)
            {
                *entry = Some(MonoKind::NonMono);
                mark_non_countdown(countdown_ok, *id);
            }
        }
    }
}

fn scan_mono_stmt(
    stmt: &TypedStmt,
    state: &mut HashMap<LocalId, Option<MonoKind>>,
    countdown_ok: &mut HashMap<LocalId, Option<bool>>,
    pos_guards: &HashSet<LocalId>,
) {
    match &stmt.kind {
        TypedStmtKind::Block(xs) | TypedStmtKind::Opaque { body: xs, .. } => {
            scan_mono_stmts(xs, state, countdown_ok, pos_guards);
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            scan_mono_assign(lhs, rhs, state, countdown_ok, pos_guards);
        }
        TypedStmtKind::AssignSuchThat { lhs, .. } => {
            for l in lhs {
                if let TypedAssignLhs::Local(id, _, _, _) = l
                    && let Some(entry) = state.get_mut(id)
                {
                    *entry = Some(MonoKind::NonMono);
                    mark_non_countdown(countdown_ok, *id);
                }
            }
        }
        TypedStmtKind::MethodCall { outs, .. } => {
            for o in outs {
                if let TypedAssignLhs::Local(id, _, _, _) = o
                    && let Some(entry) = state.get_mut(id)
                {
                    *entry = Some(MonoKind::NonMono);
                    mark_non_countdown(countdown_ok, *id);
                }
            }
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let mut then_pos = pos_guards.clone();
            if let Some(c) = cond {
                collect_strict_pos_locals(c, &mut then_pos);
            }
            scan_mono_stmts(then_branch, state, countdown_ok, &then_pos);
            if let Some(el) = else_branch {
                scan_mono_stmt(el, state, countdown_ok, pos_guards);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                let mut case_pos = pos_guards.clone();
                collect_strict_pos_locals(g, &mut case_pos);
                scan_mono_stmts(b, state, countdown_ok, &case_pos);
            }
        }
        TypedStmtKind::While { body: Some(b), .. }
        | TypedStmtKind::For { body: Some(b), .. }
        | TypedStmtKind::Forall { body: Some(b), .. }
        | TypedStmtKind::Assert {
            by_block: Some(b), ..
        } => scan_mono_stmts(b, state, countdown_ok, pos_guards),
        TypedStmtKind::Match { cases, .. } => {
            for c in cases {
                scan_mono_stmts(&c.body, state, countdown_ok, pos_guards);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            scan_mono_stmt(inner, state, countdown_ok, pos_guards);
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
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Return { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. }
        | TypedStmtKind::Print(_)
        | TypedStmtKind::Yield(_) => {}
    }
}

#[derive(Default)]
struct LoopMonotonicInfo {
    monotonic: Vec<(LocalId, bool)>,
    copy_from: Vec<(LocalId, LocalId, Option<bool>)>,
    nonneg_countdown: Vec<LocalId>,
}

fn collect_loop_monotonic_vars(
    stmts: &[TypedStmt],
    modified: &BTreeSet<LocalId>,
    local_tys: &HashMap<LocalId, Ty>,
) -> LoopMonotonicInfo {
    let mut state: HashMap<LocalId, Option<MonoKind>> = modified
        .iter()
        .copied()
        .filter(|id| {
            local_tys
                .get(id)
                .is_some_and(|t| matches!(t.unwrap_subset_base(), Ty::Int | Ty::Nat))
        })
        .map(|id| (id, None))
        .collect();
    if state.is_empty() {
        return LoopMonotonicInfo::default();
    }
    let mut countdown_ok: HashMap<LocalId, Option<bool>> =
        state.keys().copied().map(|id| (id, None)).collect();
    let pos_guards = HashSet::new();
    scan_mono_stmts(stmts, &mut state, &mut countdown_ok, &pos_guards);
    let mut monotonic = Vec::new();
    let mut copy_from = Vec::new();
    let mut nonneg_countdown = Vec::new();
    for id in modified {
        match state.get(id).copied().flatten() {
            Some(MonoKind::Inc) => monotonic.push((*id, true)),
            Some(MonoKind::Dec) => monotonic.push((*id, false)),
            Some(MonoKind::CopyOnly(src)) => copy_from.push((*id, src, None)),
            Some(MonoKind::IncOrCopy(src)) => copy_from.push((*id, src, Some(true))),
            Some(MonoKind::DecOrCopy(src)) => copy_from.push((*id, src, Some(false))),
            _ => {}
        }
        if countdown_ok.get(id).copied().flatten() == Some(true) {
            nonneg_countdown.push(*id);
        }
    }
    LoopMonotonicInfo {
        monotonic,
        copy_from,
        nonneg_countdown,
    }
}
