use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::hash::BuildHasher;

use bayleaf_core::Span;
use bayleaf_resolve::{
    DefId, FunctionHir, LocalId, MethodHir, Ty, TypedAssignLhs, TypedAssignRhs, TypedDecreases,
    TypedExpr, TypedExprKind, TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit, VarDeclHir,
};

use crate::ast::{BBinOp, BoogieCmd, BoogieExpr, BoogieProc, BoogieSort};
use crate::lower::LowerCtx;
use crate::lower::expr::{
    array_dim_length_fn, array_index_field, emit_wf_cmds, fold_isolated_wf_items,
    lower_decreases_pair_typed, lower_expr, obj_in_lowered_frames, wf_expr,
    wf_expr_with_callee_decreases,
};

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
    if let Some(rt) = ctx.box_roundtrip_assumption(var_expr, ty) {
        cmds.push(BoogieCmd::Assume(rt));
    }
    if ctx.heap_in_scope
        && let Ty::Class { id, nullable, .. } = ty.unwrap_newtype_and_subset_base()
        && ctx
            .classes_by_id
            .get(id)
            .is_some_and(|c| !c.extends.is_empty())
    {
        let eq = BoogieExpr::eq(
            BoogieExpr::app("dtype", vec![var_expr.clone()]),
            BoogieExpr::int(i64::from(id.0)),
        );
        let cond = if *nullable {
            BoogieExpr::implies(
                BoogieExpr::neq(var_expr.clone(), BoogieExpr::var("null")),
                eq,
            )
        } else {
            eq
        };
        cmds.push(BoogieCmd::Assume(cond));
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
        .or_else(|| ctx.datatypes_by_id.get(&owner).map(|d| &d.extends))?;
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
        .or_else(|| ctx.datatypes_by_id.get(&owner).map(|d| &d.extends))?;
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
    let lhs = obj_in_lowered_frames(&o_var, &child_frames);
    let rhs = obj_in_lowered_frames(&o_var, &parent_frames);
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
        let not_in = BoogieExpr::not(crate::lower::expr::obj_in_lowered_frames(&o, &frames));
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
            ctx.old_heap = BoogieExpr::var("$Heap_old");
        } else {
            params.push(("$Heap".to_owned(), BoogieSort::Heap));
            body.push(BoogieCmd::Assume(BoogieExpr::app(
                "$IsGoodHeap",
                vec![BoogieExpr::var("$Heap")],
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
    if uses_heap && !f.reads_star {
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

        if let Some(tc) = ctx.type_constraint(&BoogieExpr::var(&ret_var), &f.return_ty) {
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
        let mut ens_env = env;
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
            replace_exact_self_calls(&mut replaced, f.id, &expected_param_ids, self_var_id);
            let mut e_obs = Vec::new();
            wf_expr(ctx, &replaced, &ens_env, ls_lz.as_ref(), &mut e_obs);
            emit_wf_cmds(ctx, e_obs, &mut body);
            let e_cond = lower_expr(ctx, &replaced, &ens_env, ls_lz.clone());
            let meta = ctx.alloc_assert(
                ens.span,
                Some(f.span),
                "a postcondition could not be proved on this return path",
                "postcondition violation",
            );
            body.push(BoogieCmd::Assert(meta, e_cond.clone()));
            body.push(BoogieCmd::Assume(e_cond));
        }
    }

    if !body.is_empty() {
        ensure_reveal_lbl_locals(&body, &mut locals);
        ctx.procs.push(BoogieProc {
            name: format!("CheckWellformed$${}", f.boogie_name),
            verbose_name: format!("{} (well-formedness)", f.full_name),
            member_name: f.full_name.clone(),
            kind: "well-formedness",
            file_id: f.file_id,
            is_included: f.is_included,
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
        body: Some(stmts.clone()),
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
                && all_args.iter().zip(param_ids.iter()).all(|(a, pid)| {
                    matches!(&a.kind, bayleaf_resolve::TypedExprKind::Local(id, _) if *id == *pid)
                })
            {
                expr.kind = bayleaf_resolve::TypedExprKind::Local(rep_id, "$res".to_owned());
                return;
            }
            if let Some(r) = receiver {
                replace_exact_self_calls(r, fn_id, param_ids, rep_id);
            }
            for a in args {
                replace_exact_self_calls(a, fn_id, param_ids, rep_id);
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
            replace_exact_self_calls(e, fn_id, param_ids, rep_id);
        }
        bayleaf_resolve::TypedExprKind::Binary { left, right, .. } => {
            replace_exact_self_calls(left, fn_id, param_ids, rep_id);
            replace_exact_self_calls(right, fn_id, param_ids, rep_id);
        }
        bayleaf_resolve::TypedExprKind::Index { receiver, indices } => {
            replace_exact_self_calls(receiver, fn_id, param_ids, rep_id);
            for i in indices {
                replace_exact_self_calls(i, fn_id, param_ids, rep_id);
            }
        }
        bayleaf_resolve::TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            replace_exact_self_calls(receiver, fn_id, param_ids, rep_id);
            if let Some(s) = start {
                replace_exact_self_calls(s, fn_id, param_ids, rep_id);
            }
            if let Some(e) = end {
                replace_exact_self_calls(e, fn_id, param_ids, rep_id);
            }
        }
        bayleaf_resolve::TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            replace_exact_self_calls(receiver, fn_id, param_ids, rep_id);
            for (_, v) in updates {
                replace_exact_self_calls(v, fn_id, param_ids, rep_id);
            }
        }
        bayleaf_resolve::TypedExprKind::FunctionCall { receiver, args, .. } => {
            if let Some(r) = receiver {
                replace_exact_self_calls(r, fn_id, param_ids, rep_id);
            }
            for a in args {
                replace_exact_self_calls(a, fn_id, param_ids, rep_id);
            }
        }
        bayleaf_resolve::TypedExprKind::Apply { callee, args }
        | bayleaf_resolve::TypedExprKind::ArrowRequires { callee, args }
        | bayleaf_resolve::TypedExprKind::ArrowReads { callee, args } => {
            replace_exact_self_calls(callee, fn_id, param_ids, rep_id);
            for a in args {
                replace_exact_self_calls(a, fn_id, param_ids, rep_id);
            }
        }
        bayleaf_resolve::TypedExprKind::Tuple(xs)
        | bayleaf_resolve::TypedExprKind::SeqDisplay(xs)
        | bayleaf_resolve::TypedExprKind::SetDisplay { elems: xs, .. }
        | bayleaf_resolve::TypedExprKind::MultiSetDisplay(xs)
        | bayleaf_resolve::TypedExprKind::DatatypeCtor { args: xs, .. } => {
            for x in xs {
                replace_exact_self_calls(x, fn_id, param_ids, rep_id);
            }
        }
        bayleaf_resolve::TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            replace_exact_self_calls(cond, fn_id, param_ids, rep_id);
            replace_exact_self_calls(then_branch, fn_id, param_ids, rep_id);
            replace_exact_self_calls(else_branch, fn_id, param_ids, rep_id);
        }
        bayleaf_resolve::TypedExprKind::Let { rhs, body, .. } => {
            for r in rhs {
                replace_exact_self_calls(r, fn_id, param_ids, rep_id);
            }
            replace_exact_self_calls(body, fn_id, param_ids, rep_id);
        }
        bayleaf_resolve::TypedExprKind::Quantifier { range, body, .. } => {
            if let Some(r) = range {
                replace_exact_self_calls(r, fn_id, param_ids, rep_id);
            }
            replace_exact_self_calls(body, fn_id, param_ids, rep_id);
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
    ensures_list: Vec<(Span, BoogieExpr)>,
    return_vars: Vec<(String, Ty)>,
    tracked_defass: BTreeMap<LocalId, (String, String)>,
    ctor_defass_fields: BTreeMap<String, String>,
    loop_labels: Vec<String>,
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
        for (ens_span, cond) in &self.ensures_list {
            let meta = self.ctx.alloc_assert(
                return_span,
                Some(*ens_span),
                "a postcondition could not be proved on this return path",
                "postcondition violation",
            );
            out.push(BoogieCmd::Assert(meta, cond.clone()));
        }
        for (rname, rty) in &self.return_vars {
            if let Some(tc) = self.ctx.type_constraint(&BoogieExpr::var(rname), rty) {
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
    if !matches!(m.kind, bayleaf_syntax::MethodKind::Constructor)
        || !ctx.opts.enforce_determinism
        || m.is_ghost
    {
        return out;
    }
    let Some(owner_id) = m.enclosing_datatype else {
        return out;
    };
    let Some(cls) = ctx.classes_by_id.get(&owner_id) else {
        return out;
    };
    for f in &cls.fields {
        if !f.is_ghost {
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
            | TypedStmtKind::Expect { .. }
            | TypedStmtKind::Reveal { .. }
            | TypedStmtKind::Return { .. }
            | TypedStmtKind::Break { .. }
            | TypedStmtKind::Continue { .. }
            | TypedStmtKind::Print(_) => {}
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
        TypedExprKind::FunctionCall { receiver, args, .. } => {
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
        | TypedStmtKind::Assume { expr: e }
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
        TypedStmtKind::Return { values } | TypedStmtKind::Print(values) => {
            for v in values {
                collect_read_locals_expr(v, bound, out);
            }
        }
        TypedStmtKind::While { .. }
        | TypedStmtKind::For { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Block(_)
        | TypedStmtKind::Opaque { .. }
        | TypedStmtKind::VarDecl { .. }
        | TypedStmtKind::Assign { .. }
        | TypedStmtKind::AssignSuchThat { .. }
        | TypedStmtKind::MethodCall { .. }
        | TypedStmtKind::ExprStmt(_)
        | TypedStmtKind::Assert { .. }
        | TypedStmtKind::Assume { .. }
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
    let mut pre_cmds = Vec::new();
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
                BoogieExpr::app(
                    "Unbox_Bool",
                    vec![BoogieExpr::app(
                        "read",
                        vec![
                            ctx.cur_heap.clone(),
                            t_var.clone(),
                            BoogieExpr::var("alloc"),
                        ],
                    )],
                ),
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
    if ctx.opts.relax_definite_assignment {
        for (rname, rty) in &return_vars {
            if let Some(tc) = ctx.type_constraint(&BoogieExpr::var(rname), rty) {
                pre_cmds.push(BoogieCmd::Assume(tc));
            }
        }
    }
    declare_implicit_k_locals(ctx, m, &mut locals, &mut local_tys, &mut env, &mut pre_cmds);
    let mut seen_reveal_lbls = HashSet::new();
    for req in &m.requires {
        let mut req_obs = Vec::new();
        wf_expr(ctx, &req.expr, &env, fuel.as_ref(), &mut req_obs);
        emit_wf_cmds(ctx, req_obs, &mut pre_cmds);
        let req_expr = lower_expr(ctx, &req.expr, &env, fuel.clone());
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
    check_trait_override_modifies(ctx, m, &env, fuel.as_ref(), &mut pre_cmds);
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
            let mut ens_obs = Vec::new();
            wf_expr(ctx, &ens.expr, &env, fuel.as_ref(), &mut ens_obs);
            emit_wf_cmds(ctx, ens_obs, &mut wf_branch);
            wf_branch.push(BoogieCmd::Assume(lower_expr(
                ctx,
                &ens.expr,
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
            let lowered = lower_expr(ctx, &ens.expr, &env, fuel.clone());
            ensures_list.push((ens.span, lowered));
        }
    }

    let ctor_defass_fields = init_ctor_defass_fields(ctx, m, &mut locals, &mut pre_cmds);
    let mut pb = ProcBuilder {
        ctx,
        locals,
        local_tys,
        env,
        method: m,
        ensures_list,
        return_vars,
        tracked_defass: BTreeMap::new(),
        ctor_defass_fields,
        loop_labels: Vec::new(),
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
        for s in stmts {
            lower_stmt(&mut pb, s, &mut pre_cmds);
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

fn obj_in_frame_expr<S: BuildHasher + Clone>(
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
    crate::lower::expr::obj_in_lowered_frames(obj, &lowered)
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
            if let Some(cid) = class_id {
                out.push(BoogieCmd::Assume(BoogieExpr::eq(
                    BoogieExpr::app("dtype", vec![nw_e.clone()]),
                    BoogieExpr::int(i64::from(cid.0)),
                )));
            }

            if let Some(cid) = ctor_id
                && let Some(callee) = pb.ctx.methods_by_id.get(cid).copied().cloned()
            {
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
                    if let Some(tc) = pb.ctx.type_constraint(&la, &p.ty) {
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
                for req in &callee.requires {
                    let cond = lower_expr(pb.ctx, &req.expr, &c_env, fuel.clone());
                    let meta = pb.ctx.alloc_assert(
                        rhs_expr.span,
                        Some(req.span),
                        "a precondition for this constructor call could not be proved",
                        "precondition violation",
                    );
                    out.push(BoogieCmd::Assert(meta, cond));
                }
                let pre_h = pb.ctx.fresh_var("ctor_h");
                pb.locals.push((pre_h.clone(), BoogieSort::Heap));
                let pre_h_e = BoogieExpr::var(&pre_h);
                out.push(BoogieCmd::Assign(vec![(pre_h, pb.ctx.cur_heap.clone())]));
                out.push(BoogieCmd::Havoc(vec!["$Heap".to_owned()]));
                out.push(BoogieCmd::Assume(BoogieExpr::and(
                    BoogieExpr::app("$IsGoodHeap", vec![pb.ctx.cur_heap.clone()]),
                    BoogieExpr::app("$HeapSucc", vec![pre_h_e.clone(), pb.ctx.cur_heap.clone()]),
                )));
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
                && pb.ctx.opts.enforce_determinism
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
        | TypedStmtKind::Expect { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Return { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. }
        | TypedStmtKind::Print(_) => false,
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
        if let Some(tc) = pb.ctx.type_constraint(&coerced, &target_ty)
            && !matches!(prepared[idx], PreparedLhs::Other)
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

fn lower_var_decl_assign_init(
    pb: &mut ProcBuilder<'_, '_>,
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
                    if let Some(tc) = pb.ctx.type_constraint(&coerced, vty) {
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
                    out.push(BoogieCmd::Havoc(vec![vname.clone()]));
                    assume_var_and_alloc_constraints(
                        pb.ctx,
                        uses_heap,
                        &BoogieExpr::var(vname),
                        vty,
                        &pb.ctx.cur_heap,
                        out,
                    );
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
    if !has_assume {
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
    if !has_assume {
        let lp_q = lower_expr(pb.ctx, pred, &q_env, fuel.clone());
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
            lower_var_decl_assign_init(pb, &lhs_names, rhs_list, out);
        }
        Some(TypedVarInit::SuchThat {
            predicate: pred,
            has_assume,
        }) => {
            lower_var_decl_such_that(pb, vars, &lhs_names, pred, *has_assume, sp, out);
        }
        None => {
            let uses_heap = method_uses_heap(pb.ctx, pb.method.id);
            let track_uninit = (!pb.ctx.opts.relax_definite_assignment
                || pb.ctx.opts.enforce_determinism)
                && !pb.ctx.in_ghost_wf;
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
                    if track_uninit && !v.is_ghost && !v.is_assumption && !v.name.starts_with('$') {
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
    let (lv, rspan) = if let Some((tup_var, rhs_sp)) = unpack.tup {
        let proj = BoogieExpr::app(
            format!("_System.Tuple{}._{}", unpack.lhs_len, unpack.idx),
            vec![BoogieExpr::var(tup_var)],
        );
        (pb.ctx.unbox_expr(proj, ty), *rhs_sp)
    } else if let Some(TypedAssignRhs::Expr(e)) = rhs_item {
        (lower_rhs_with_alloc(pb, e, fuel, out), e.span)
    } else {
        let tmp = pb.ctx.fresh_var(prefix);
        pb.locals.push((tmp.clone(), pb.ctx.sort_of_ty(ty)));
        out.push(BoogieCmd::Havoc(vec![tmp.clone()]));
        (BoogieExpr::var(tmp), sp)
    };
    if let Some(tc) = pb.ctx.type_constraint(&lv, ty) {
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
        TypedStmtKind::MethodCall { receiver, args, .. } => {
            if let Some(r) = receiver {
                find_implicit_k_in_expr(r, out);
            }
            for a in args {
                find_implicit_k_in_expr(a, out);
            }
        }
        TypedStmtKind::ExprStmt(e) | TypedStmtKind::Assume { expr: e } => {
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
        TypedStmtKind::Return { values } | TypedStmtKind::Print(values) => {
            for v in values {
                find_implicit_k_in_expr(v, out);
            }
        }
        TypedStmtKind::VarDecl { init: None, .. }
        | TypedStmtKind::Reveal { .. }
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
        TypedExprKind::FunctionCall { receiver, args, .. } => {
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
        | TypedExprKind::ConstRef(_, _)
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
        if let Some(tc) = pb.ctx.type_constraint(&coerced, lty) {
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

    let type_guard = var_tcs.into_iter().reduce(BoogieExpr::and);
    pb.ctx.cur_heap = q_heap;
    emit_quantified_such_that_wf(pb, predicate, &q_env, &qvars, type_guard.as_ref(), out);
    let lp_q = lower_expr(pb.ctx, predicate, &q_env, Some(fuel.clone()));
    pb.ctx.cur_heap = prev_heap;

    let exists_body = if let Some(tg) = type_guard {
        BoogieExpr::and(tg, lp_q)
    } else {
        lp_q
    };
    emit_assign_such_that_exists_assert(pb, lhs, predicate, qvars, exists_body, &fuel, sp, out);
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

struct MethodCallSite<'a> {
    method: DefId,
    type_args: &'a [Ty],
    receiver: Option<&'a TypedExpr>,
    args: &'a [TypedExpr],
    outs: &'a [TypedAssignLhs],
    span: Span,
}

struct SavedCallState {
    this: Option<BoogieExpr>,
    this_sort: Option<BoogieSort>,
    tp_tags: HashMap<u32, BoogieExpr>,
    tp_tys: HashMap<u32, Ty>,
}

fn check_recursive_call_decreases(
    pb: &mut ProcBuilder<'_, '_>,
    callee: &MethodHir,
    c_env: &HashMap<LocalId, BoogieExpr>,
    prev_this: Option<&BoogieExpr>,
    prev_this_sort: Option<&BoogieSort>,
    sp: Span,
    out: &mut Vec<BoogieCmd>,
) {
    let is_scc = callee.id == pb.method.id
        || (callee.is_recursive && callee.scc_id.is_some() && callee.scc_id == pb.method.scc_id);
    if !is_scc
        || pb
            .method
            .decreases
            .iter()
            .any(|d| matches!(d, TypedDecreases::Star(_)))
        || (matches!(
            callee.kind,
            bayleaf_syntax::MethodKind::GreatestLemma | bayleaf_syntax::MethodKind::LeastLemma
        ) && callee.decreases.is_empty())
    {
        return;
    }
    let fuel = Some(default_fuel());
    let callee_this = pb.ctx.cur_this.clone();
    let callee_this_sort = pb.ctx.cur_this_sort.clone();
    pb.ctx.cur_this = prev_this.cloned();
    pb.ctx.cur_this_sort = prev_this_sort.cloned();
    let (old_decs, dec_tys) = if pb.method.decreases.is_empty() {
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
    let (new_decs, new_tys) = if callee.decreases.is_empty() {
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
            pb.ctx.cur_this = Some(BoogieExpr::var(this_tmp));
            pb.ctx.cur_this_sort = Some(this_sort);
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
        pb.ctx.cur_this = Some(coerced_t);
        pb.ctx.cur_this_sort = Some(pb.ctx.sort_of_ty(&tp.ty));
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
        if let Some(tc) = pb.ctx.type_constraint(&coerced, &p.ty) {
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

fn bind_method_call_inputs(
    pb: &mut ProcBuilder<'_, '_>,
    callee: &MethodHir,
    site: &MethodCallSite<'_>,
    callee_is_ghost: bool,
    out: &mut Vec<BoogieCmd>,
) -> (HashMap<LocalId, BoogieExpr>, SavedCallState) {
    let fuel = Some(default_fuel());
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
    let (c_env, prev_this, prev_this_sort) = bind_method_call_this_and_args(pb, callee, site, out);
    let prev_tp_tags = pb.ctx.active_type_param_tags.clone();
    let prev_tp_tys = pb.ctx.active_type_param_tys.clone();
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
    for req in &callee.requires {
        let cond = lower_expr(pb.ctx, &req.expr, &c_env, fuel.clone());
        let meta = pb.ctx.alloc_assert(
            site.span,
            Some(req.span),
            "a precondition for this call could not be proved",
            "precondition violation",
        );
        out.push(BoogieCmd::Assert(meta, cond));
    }
    let saved = SavedCallState {
        this: prev_this,
        this_sort: prev_this_sort,
        tp_tags: prev_tp_tags,
        tp_tys: prev_tp_tys,
    };
    check_recursive_call_decreases(
        pb,
        callee,
        &c_env,
        saved.this.as_ref(),
        saved.this_sort.as_ref(),
        site.span,
        out,
    );
    (c_env, saved)
}

fn prepare_and_havoc_call_heap(
    pb: &mut ProcBuilder<'_, '_>,
    callee: &MethodHir,
    c_env: &HashMap<LocalId, BoogieExpr>,
    sp: Span,
    out: &mut Vec<BoogieCmd>,
) -> Option<BoogieExpr> {
    let this_uses_heap = method_uses_heap(pb.ctx, pb.method.id);
    let target_uses_heap = method_uses_heap(pb.ctx, callee.id);
    let advances_heap = target_uses_heap
        || (!callee.is_ghost
            && !matches!(
                callee.kind,
                bayleaf_syntax::MethodKind::Lemma
                    | bayleaf_syntax::MethodKind::TwostateLemma
                    | bayleaf_syntax::MethodKind::LeastLemma
                    | bayleaf_syntax::MethodKind::GreatestLemma
            ));
    if !(this_uses_heap && advances_heap) {
        return None;
    }
    let fuel = Some(default_fuel());
    let pre_h = pb.ctx.fresh_var("call_h");
    pb.locals.push((pre_h.clone(), BoogieSort::Heap));
    let pre_h_e = BoogieExpr::var(&pre_h);
    out.push(BoogieCmd::Assign(vec![(pre_h, pb.ctx.cur_heap.clone())]));
    for me in &callee.modifies {
        let lme = lower_expr(pb.ctx, me, c_env, fuel.clone());
        let cond = match me.ty.unwrap_subset_base() {
            Ty::Set(_) | Ty::ISet(_) => {
                let o = BoogieExpr::var("$o");
                let mem = BoogieExpr::Select(
                    Box::new(lme),
                    Box::new(BoogieExpr::app("Box_Ref", vec![o.clone()])),
                );
                let mod_o = obj_modifiable_in_method(pb, &o, fuel.as_ref());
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
                let mod_e = obj_modifiable_in_method(pb, &elem, fuel.as_ref());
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
            _ => BoogieExpr::or(
                BoogieExpr::eq(lme.clone(), BoogieExpr::var("null")),
                obj_modifiable_in_method(pb, &lme, fuel.as_ref()),
            ),
        };
        let meta = pb.ctx.alloc_assert(
            sp,
            Some(me.span),
            "call might modify an object not in the enclosing context's modifies clause",
            "modifies violation",
        );
        out.push(BoogieCmd::Assert(meta, cond));
    }
    out.push(BoogieCmd::Havoc(vec!["$Heap".to_owned()]));
    out.push(BoogieCmd::Assume(BoogieExpr::and(
        BoogieExpr::app("$IsGoodHeap", vec![pb.ctx.cur_heap.clone()]),
        BoogieExpr::app("$HeapSucc", vec![pre_h_e.clone(), pb.ctx.cur_heap.clone()]),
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
    let (mut c_env, saved) = bind_method_call_inputs(pb, &callee, site, callee_is_ghost, out);
    let prepared_outs = prepare_parallel_lhs(pb, site.outs, Some(&fuel), out);
    let pre_h_opt = prepare_and_havoc_call_heap(pb, &callee, &c_env, site.span, out);
    let heap_out_writes = bind_call_out_vars(pb, &callee, site, &prepared_outs, &mut c_env, out);
    for ens in &callee.ensures {
        out.push(BoogieCmd::Assume(lower_expr(
            pb.ctx,
            &ens.expr,
            &c_env,
            Some(fuel.clone()),
        )));
    }
    if let Some(prev_old) = pre_h_opt {
        pb.ctx.old_heap = prev_old;
    }
    pb.ctx.cur_this = saved.this;
    pb.ctx.cur_this_sort = saved.this_sort;
    pb.ctx.active_type_param_tags = saved.tp_tags;
    pb.ctx.active_type_param_tys = saved.tp_tys;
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
                fuel,
                out,
            );
        }
        TypedStmtKind::Assume { expr } => {
            let prev_ghost = pb.ctx.in_ghost_wf;
            pb.ctx.in_ghost_wf = true;
            let is_synth_induction = matches!(
                &expr.kind,
                bayleaf_resolve::TypedExprKind::Quantifier { binders, .. }
                    if binders.iter().any(|b| b.is_ghost && b.name.starts_with("$ind_"))
            );
            if !is_synth_induction {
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
        TypedStmtKind::Expect { expr, msg } => {
            let empty = HashSet::new();
            check_expr_defass(pb, expr, &empty, out);
            if let Some(m) = msg {
                check_expr_defass(pb, m, &empty, out);
            }
            pb.emit_wf(expr, out);
            out.push(BoogieCmd::Assume(lower_expr(pb.ctx, expr, &pb.env, fuel)));
        }
        TypedStmtKind::Print(args) => {
            let empty = HashSet::new();
            for a in args {
                check_expr_defass(pb, a, &empty, out);
                pb.emit_wf(a, out);
            }
        }
        TypedStmtKind::ExprStmt(expr) => {
            check_expr_defass(pb, expr, &HashSet::new(), out);
            pb.emit_wf(expr, out);
        }
        TypedStmtKind::Reveal { targets, labels } => {
            for tid in targets {
                if let Some(f) = pb.ctx.functions_by_id.get(tid) {
                    out.push(BoogieCmd::Assume(BoogieExpr::var(format!(
                        "reveal_{}",
                        f.boogie_name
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
    fuel: Option<BoogieExpr>,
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
            has_induction: true,
            ..
        } = &expr.kind
        && let Some(ind_idx) = binders.iter().position(|b| is_quant_inductive_ty(&b.ty))
    {
        lower_assert_forall_induction(
            pb,
            expr,
            binders,
            range.as_deref(),
            body,
            ind_idx,
            sp,
            fuel.as_ref(),
            out,
        );
        pb.ctx.in_ghost_wf = prev_ghost;
        return;
    }
    pb.emit_wf(expr, out);
    let le = lower_expr(pb.ctx, expr, &pb.env, fuel);
    pb.ctx.in_ghost_wf = prev_ghost;
    let meta = pb.ctx.alloc_assert_full(
        sp,
        None,
        "assertion might not hold",
        "assertion violation",
        is_split_here,
        is_focus,
    );
    out.push(BoogieCmd::Assert(meta, le));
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
            let target = if label.is_some() {
                label.clone()
            } else if *count > 1 {
                pb.loop_labels
                    .len()
                    .checked_sub(*count)
                    .and_then(|idx| pb.loop_labels.get(idx))
                    .cloned()
            } else {
                None
            };
            out.push(BoogieCmd::Break(target));
        }
        TypedStmtKind::Continue { label } => out.push(BoogieCmd::Continue(label.clone())),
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
                crate::ast::BUnOp::Not,
                Box::new(BoogieExpr::app(
                    "Set#Equal",
                    vec![smaller.clone(), larger.clone()],
                )),
            ),
        )),
        Ty::MultiSet(_) => Some(BoogieExpr::and(
            BoogieExpr::app("MultiSet#Subset", vec![smaller.clone(), larger.clone()]),
            BoogieExpr::Unary(
                crate::ast::BUnOp::Not,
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
                    crate::ast::BUnOp::Not,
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

#[allow(clippy::too_many_arguments)]
fn lower_assert_forall_induction(
    pb: &mut ProcBuilder<'_, '_>,
    full_expr: &TypedExpr,
    binders: &[bayleaf_resolve::VarDeclHir],
    range: Option<&TypedExpr>,
    body: &TypedExpr,
    ind_idx: usize,
    sp: Span,
    fuel: Option<&BoogieExpr>,
    out: &mut Vec<BoogieCmd>,
) {
    pb.emit_wf(full_expr, out);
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

    let ind_b = &binders[ind_idx];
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
    if let Some(lt) = build_quant_ind_lt(&qe, &sk_vars[ind_idx], &ind_b.ty) {
        ih_guards.push(lt);
    }
    let ih_fuel = Some(BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]));
    if let Some(r) = range {
        ih_guards.push(lower_expr(pb.ctx, r, &q_env, ih_fuel.clone()));
    }
    let ih_goal = lower_expr(pb.ctx, body, &q_env, ih_fuel);
    let ih_body = if let Some(g) = ih_guards.into_iter().reduce(BoogieExpr::and) {
        BoogieExpr::implies(g, ih_goal)
    } else {
        ih_goal
    };
    then_cmds.push(BoogieCmd::Assume(BoogieExpr::Quant {
        is_forall: true,
        vars: vec![(qname, qsort)],
        triggers: Vec::new(),
        weight: None,
        body: Box::new(ih_body),
    }));

    let sk_goal = lower_expr(pb.ctx, body, &sk_env, fuel.cloned());
    let meta = pb
        .ctx
        .alloc_assert(sp, None, "assertion might not hold", "assertion violation");
    then_cmds.push(BoogieCmd::Assert(meta, sk_goal));
    then_cmds.push(BoogieCmd::Assume(BoogieExpr::BoolLit(false)));

    out.push(BoogieCmd::If {
        cond: None,
        then_cmds,
        else_cmds: Vec::new(),
    });
    out.push(BoogieCmd::Assume(lower_expr(
        pb.ctx,
        full_expr,
        &pb.env,
        fuel.cloned(),
    )));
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
            BoogieExpr::Unary(crate::ast::BUnOp::Not, Box::new(written)),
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
            args,
            outs,
        } => {
            let site = MethodCallSite {
                method: *method,
                type_args,
                receiver: receiver.as_ref(),
                args,
                outs,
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
        | TypedStmtKind::Expect { .. }
        | TypedStmtKind::Print(_)
        | TypedStmtKind::ExprStmt(_)
        | TypedStmtKind::Reveal { .. } => lower_stmt_spec(pb, stmt, out),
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

fn havoc_while_state(
    pb: &mut ProcBuilder<'_, '_>,
    spec: &WhileSpec<'_>,
    modified_ids: &BTreeSet<LocalId>,
    mono_vars: Vec<(LocalId, bool)>,
    out: &mut Vec<BoogieCmd>,
) {
    let mut mono_inits = Vec::new();
    for (lid, is_inc) in mono_vars {
        if let Some(BoogieExpr::Var(vname)) = pb.env.get(&lid).cloned() {
            let init_slot = pb.ctx.fresh_var("mono_init");
            pb.locals.push((init_slot.clone(), BoogieSort::Int));
            out.push(BoogieCmd::Assign(vec![(
                init_slot.clone(),
                BoogieExpr::var(&vname),
            )]));
            mono_inits.push((BoogieExpr::var(vname), BoogieExpr::var(init_slot), is_inc));
        }
    }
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
    let caller_uses_heap = method_uses_heap(pb.ctx, pb.method.id);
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
    for (var_e, init_e, is_inc) in mono_inits {
        let op = if is_inc { BBinOp::Ge } else { BBinOp::Le };
        out.push(BoogieCmd::Assume(BoogieExpr::bin(op, var_e, init_e)));
    }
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

    for inv in spec.invariants {
        let li = lower_expr(pb.ctx, &inv.expr, &pb.env, fuel.clone());
        let meta = pb.ctx.alloc_assert(
            inv.span,
            None,
            "this invariant could not be proved to be maintained by the loop",
            "invariant violation",
        );
        iter_cmds.push(BoogieCmd::Assert(meta, li));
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
        let li = lower_expr(pb.ctx, &inv.expr, &pb.env, fuel.clone());
        let meta = pb.ctx.alloc_assert(
            inv.span,
            None,
            "this loop invariant could not be proved on entry",
            "invariant violation",
        );
        out.push(BoogieCmd::Assert(meta, li));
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
    let mono_vars = spec.body.map_or_else(Vec::new, |stmts| {
        collect_loop_monotonic_vars(stmts, &modified_ids, &pb.local_tys)
    });
    havoc_while_state(pb, spec, &modified_ids, mono_vars, out);

    let one_step_fuel = Some(BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]));
    for inv in spec.invariants {
        out.push(BoogieCmd::Assume(lower_expr(
            pb.ctx,
            &inv.expr,
            &pb.env,
            fuel.clone(),
        )));
        out.push(BoogieCmd::Assume(lower_expr(
            pb.ctx,
            &inv.expr,
            &pb.env,
            one_step_fuel.clone(),
        )));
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
        | TypedStmtKind::Expect { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Print(_) => true,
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
        | TypedStmtKind::Expect { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Return { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. }
        | TypedStmtKind::Print(_) => {}
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MonoKind {
    Inc,
    Dec,
    NonMono,
}

fn combine_mono(cur: Option<MonoKind>, next: MonoKind) -> MonoKind {
    match (cur, next) {
        (None, n) => n,
        (Some(MonoKind::NonMono), _) | (_, MonoKind::NonMono) => MonoKind::NonMono,
        (Some(a), b) if a == b => a,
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
        // Self-assignment `x := x` preserves both monotonicity directions cleanly; treat as NonMono
        // only when combined inconsistently? Better: wait — no self-assign changes value, so ignore if
        // paired, or only accept explicit `+ k` / `- k`? Let's treat `+ 0` via Binary below.
        return MonoKind::NonMono;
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

fn scan_mono_stmts(stmts: &[TypedStmt], state: &mut HashMap<LocalId, Option<MonoKind>>) {
    for stmt in stmts {
        scan_mono_stmt(stmt, state);
    }
}

fn scan_mono_stmt(stmt: &TypedStmt, state: &mut HashMap<LocalId, Option<MonoKind>>) {
    match &stmt.kind {
        TypedStmtKind::Block(xs) | TypedStmtKind::Opaque { body: xs, .. } => {
            scan_mono_stmts(xs, state);
        }
        TypedStmtKind::Assign { lhs, rhs } => {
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
                    }
                }
            } else {
                for l in lhs {
                    if let TypedAssignLhs::Local(id, _, _, _) = l
                        && let Some(entry) = state.get_mut(id)
                    {
                        *entry = Some(MonoKind::NonMono);
                    }
                }
            }
        }
        TypedStmtKind::AssignSuchThat { lhs, .. } => {
            for l in lhs {
                if let TypedAssignLhs::Local(id, _, _, _) = l
                    && let Some(entry) = state.get_mut(id)
                {
                    *entry = Some(MonoKind::NonMono);
                }
            }
        }
        TypedStmtKind::MethodCall { outs, .. } => {
            for o in outs {
                if let TypedAssignLhs::Local(id, _, _, _) = o
                    && let Some(entry) = state.get_mut(id)
                {
                    *entry = Some(MonoKind::NonMono);
                }
            }
        }
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            scan_mono_stmts(then_branch, state);
            if let Some(el) = else_branch {
                scan_mono_stmt(el, state);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (_, b, _) in cases {
                scan_mono_stmts(b, state);
            }
        }
        TypedStmtKind::While { body: Some(b), .. }
        | TypedStmtKind::For { body: Some(b), .. }
        | TypedStmtKind::Forall { body: Some(b), .. }
        | TypedStmtKind::Assert {
            by_block: Some(b), ..
        } => scan_mono_stmts(b, state),
        TypedStmtKind::Match { cases, .. } => {
            for c in cases {
                scan_mono_stmts(&c.body, state);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => scan_mono_stmt(inner, state),
        TypedStmtKind::VarDecl { .. }
        | TypedStmtKind::ExprStmt(_)
        | TypedStmtKind::While { body: None, .. }
        | TypedStmtKind::For { body: None, .. }
        | TypedStmtKind::Forall { body: None, .. }
        | TypedStmtKind::Assert { by_block: None, .. }
        | TypedStmtKind::Assume { .. }
        | TypedStmtKind::Expect { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Return { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. }
        | TypedStmtKind::Print(_) => {}
    }
}

fn collect_loop_monotonic_vars(
    stmts: &[TypedStmt],
    modified: &BTreeSet<LocalId>,
    local_tys: &HashMap<LocalId, Ty>,
) -> Vec<(LocalId, bool)> {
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
        return Vec::new();
    }
    scan_mono_stmts(stmts, &mut state);
    let mut res = Vec::new();
    for id in modified {
        match state.get(id).copied().flatten() {
            Some(MonoKind::Inc) => res.push((*id, true)),
            Some(MonoKind::Dec) => res.push((*id, false)),
            _ => {}
        }
    }
    res
}
