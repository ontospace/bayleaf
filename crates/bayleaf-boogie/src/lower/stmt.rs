use std::collections::{BTreeSet, HashMap};
use std::hash::BuildHasher;

use bayleaf_core::Span;
use bayleaf_resolve::{
    FunctionHir, LocalId, MethodHir, Ty, TypedAssignLhs, TypedAssignRhs, TypedDecreases, TypedExpr,
    TypedStmt, TypedStmtKind, TypedVarInit,
};

use crate::ast::{BBinOp, BoogieCmd, BoogieExpr, BoogieProc, BoogieSort};
use crate::lower::LowerCtx;
use crate::lower::expr::{
    emit_wf_cmds, lower_decreases_pair, lower_expr, wf_expr, wf_expr_with_callee_decreases,
};

fn default_fuel() -> BoogieExpr {
    BoogieExpr::app(
        "$LS",
        vec![BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")])],
    )
}

#[must_use]
pub fn default_decreases_for_params<S: BuildHasher>(
    params: &[bayleaf_resolve::VarDeclHir],
    env: &HashMap<LocalId, BoogieExpr, S>,
) -> (Vec<BoogieExpr>, Vec<Ty>) {
    let mut exprs = Vec::new();
    let mut tys = Vec::new();
    for p in params {
        if matches!(
            p.ty.unwrap_subset_base(),
            Ty::Int | Ty::Nat | Ty::Seq(_) | Ty::Set(_) | Ty::Map(_, _) | Ty::Datatype { .. }
        ) {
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
    args: &[TypedExpr],
    env: &HashMap<LocalId, BoogieExpr, S>,
) -> Vec<BoogieExpr> {
    let mut c_env = HashMap::new();
    for (p, a) in callee.params.iter().zip(args.iter()) {
        let la = lower_expr(ctx, a, env, None);
        c_env.insert(p.id, ctx.coerce_to_expected_sort(la, &a.ty, &p.ty));
    }
    if callee.decreases.is_empty() {
        default_decreases_for_params(&callee.params, &c_env).0
    } else {
        callee
            .decreases
            .iter()
            .filter_map(|d| match d {
                TypedDecreases::Expr(e) => Some(lower_expr(ctx, e, &c_env, None)),
                TypedDecreases::Star(_) => None,
            })
            .collect()
    }
}

#[must_use]
pub fn build_lex_decreases(
    new_decs: &[BoogieExpr],
    old_decs: &[BoogieExpr],
    tys: &[Ty],
) -> BoogieExpr {
    if new_decs.is_empty() || new_decs.len() != old_decs.len() {
        return BoogieExpr::BoolLit(true);
    }
    let mut acc = BoogieExpr::BoolLit(false);
    for idx in (0..new_decs.len()).rev() {
        let ty = tys.get(idx).unwrap_or(&Ty::Int);
        let lt = lower_decreases_pair(&new_decs[idx], &old_decs[idx], ty);
        let eq = BoogieExpr::eq(new_decs[idx].clone(), old_decs[idx].clone());
        acc = BoogieExpr::or(lt, BoogieExpr::and(eq, acc));
    }
    acc
}

#[allow(clippy::too_many_lines)]
pub fn emit_proc_wf(ctx: &mut LowerCtx<'_>, f: &FunctionHir) {
    let mut params = Vec::new();
    let mut env = HashMap::new();
    if let Some(tp) = &f.this_param {
        let v = format!("v_{}", tp.id.0);
        params.push((v.clone(), ctx.sort_of_ty(&tp.ty)));
        env.insert(tp.id, BoogieExpr::var(v));
    }
    for p in &f.params {
        let v = format!("v_{}", p.id.0);
        params.push((v.clone(), ctx.sort_of_ty(&p.ty)));
        env.insert(p.id, BoogieExpr::var(v));
    }

    let mut body = Vec::new();
    let mut locals = Vec::new();
    for p in &f.params {
        if let Some(tc) = ctx.type_constraint(&BoogieExpr::var(format!("v_{}", p.id.0)), &p.ty) {
            body.push(BoogieCmd::Assume(tc));
        }
    }
    for req in &f.requires {
        let mut req_obs = Vec::new();
        wf_expr(ctx, &req.expr, &env, None, &mut req_obs);
        emit_wf_cmds(ctx, req_obs, &mut body);
        body.push(BoogieCmd::Assume(lower_expr(ctx, &req.expr, &env, None)));
    }

    // Determine effective decreases tuple for recursive calls
    let (dec_exprs, dec_tys): (Vec<BoogieExpr>, Vec<Ty>) = if f.decreases.is_empty() {
        default_decreases_for_params(&f.params, &env)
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

    if let Some(fbody) = &f.body {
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
        let lowered_body = lower_expr(ctx, fbody, &env, fuel);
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
        is_opaque: f.is_opaque,
        is_axiom: false,
        verify_disabled: f.verify_disabled,
        is_recursive: f.is_recursive,
        scc_id: f.scc_id,
        induction_disabled: true,
        induction_vars: Vec::new(),
        type_params: f.type_params.clone(),
        this_param: f.this_param.clone(),
        params: f.params.clone(),
        returns: f.return_var.iter().cloned().collect(),
        requires: f.requires.clone(),
        ensures: f.ensures.clone(),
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
        | bayleaf_resolve::TypedExprKind::Fresh { expr: e, .. } => {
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

#[allow(clippy::too_many_lines)]
pub fn lower_method_impl(ctx: &mut LowerCtx<'_>, m: &MethodHir) {
    let mut params = Vec::new();
    let mut locals = Vec::new();
    let mut local_tys = HashMap::new();
    let mut env = HashMap::new();

    if let Some(tp) = &m.this_param {
        let v = format!("v_{}", tp.id.0);
        params.push((v.clone(), ctx.sort_of_ty(&tp.ty)));
        local_tys.insert(tp.id, tp.ty.clone());
        env.insert(tp.id, BoogieExpr::var(v));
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
    let mut pre_cmds = Vec::new();
    for p in &m.params {
        if let Some(tc) = ctx.type_constraint(&BoogieExpr::var(format!("v_{}", p.id.0)), &p.ty) {
            pre_cmds.push(BoogieCmd::Assume(tc));
        }
    }
    for req in &m.requires {
        let mut req_obs = Vec::new();
        wf_expr(ctx, &req.expr, &env, fuel.as_ref(), &mut req_obs);
        emit_wf_cmds(ctx, req_obs, &mut pre_cmds);
        pre_cmds.push(BoogieCmd::Assume(lower_expr(
            ctx,
            &req.expr,
            &env,
            fuel.clone(),
        )));
    }

    let mut ensures_list = Vec::with_capacity(m.ensures.len());
    if !m.ensures.is_empty() {
        let mut wf_branch = Vec::new();
        for r in &m.returns {
            if let Some(tc) = ctx.type_constraint(&BoogieExpr::var(format!("v_{}", r.id.0)), &r.ty)
            {
                wf_branch.push(BoogieCmd::Assume(tc));
            }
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

    let mut pb = ProcBuilder {
        ctx,
        locals,
        local_tys,
        env,
        method: m,
        ensures_list,
        return_vars,
    };

    if let Some(stmts) = &m.body {
        for s in stmts {
            lower_stmt(&mut pb, s, &mut pre_cmds);
        }
        if !m.ensures.is_empty() || !m.returns.is_empty() {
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
    }
}

#[allow(clippy::too_many_lines)]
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
            let mut lhs_names = Vec::with_capacity(vars.len());
            for v in vars {
                lhs_names.push((pb.register_local(v.id, &v.ty), v.ty.clone(), v.span));
            }
            match init {
                Some(TypedVarInit::Assign(rhs_list)) => {
                    let mut pairs = Vec::new();
                    for (idx, r) in rhs_list.iter().enumerate() {
                        if let Some((vname, vty, vsp)) = lhs_names.get(idx) {
                            match r {
                                TypedAssignRhs::Expr(e) => {
                                    pb.emit_wf(e, out);
                                    let le = lower_expr(pb.ctx, e, &pb.env, fuel.clone());
                                    if let Some(tc) = pb.ctx.type_constraint(&le, vty) {
                                        let meta = pb.ctx.alloc_assert(
                                            e.span,
                                            Some(*vsp),
                                            format!("value might not satisfy type '{vty}'"),
                                            "well-formedness",
                                        );
                                        out.push(BoogieCmd::Assert(meta, tc));
                                    }
                                    pairs.push((vname.clone(), le));
                                }
                                TypedAssignRhs::Havoc(_) => {
                                    out.push(BoogieCmd::Havoc(vec![vname.clone()]));
                                    if let Some(tc) =
                                        pb.ctx.type_constraint(&BoogieExpr::var(vname), vty)
                                    {
                                        out.push(BoogieCmd::Assume(tc));
                                    }
                                }
                            }
                        }
                    }
                    if !pairs.is_empty() {
                        out.push(BoogieCmd::Assign(pairs));
                    }
                }
                Some(TypedVarInit::SuchThat(pred)) => {
                    let bvars: Vec<(String, BoogieSort)> = lhs_names
                        .iter()
                        .map(|(n, ty, _)| (n.clone(), pb.ctx.sort_of_ty(ty)))
                        .collect();
                    let lp = lower_expr(pb.ctx, pred, &pb.env, fuel);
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
                            vars: bvars,
                            triggers: Vec::new(),
                            weight: None,
                            body: Box::new(lp.clone()),
                        },
                    ));
                    out.push(BoogieCmd::Havoc(
                        lhs_names.iter().map(|(n, _, _)| n.clone()).collect(),
                    ));
                    for (vname, vty, _) in &lhs_names {
                        if let Some(tc) = pb.ctx.type_constraint(&BoogieExpr::var(vname), vty) {
                            out.push(BoogieCmd::Assume(tc));
                        }
                    }
                    out.push(BoogieCmd::Assume(lp));
                }
                None => {
                    for (vname, vty, _) in &lhs_names {
                        if let Some(tc) = pb.ctx.type_constraint(&BoogieExpr::var(vname), vty) {
                            out.push(BoogieCmd::Assume(tc));
                        }
                    }
                }
            }
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            let mut pairs = Vec::new();
            let mut havocs = Vec::new();
            for (idx, l) in lhs.iter().enumerate() {
                match l {
                    TypedAssignLhs::Local(lid, _, lty, lsp) => {
                        let vname = pb.register_local(*lid, lty);
                        match rhs.get(idx) {
                            Some(TypedAssignRhs::Expr(e)) => {
                                pb.emit_wf(e, out);
                                let le = lower_expr(pb.ctx, e, &pb.env, fuel.clone());
                                if let Some(tc) = pb.ctx.type_constraint(&le, lty) {
                                    let meta = pb.ctx.alloc_assert(
                                        e.span,
                                        Some(*lsp),
                                        format!("value might not satisfy type '{lty}'"),
                                        "well-formedness",
                                    );
                                    out.push(BoogieCmd::Assert(meta, tc));
                                }
                                pairs.push((vname, le));
                            }
                            _ => havocs.push(vname),
                        }
                    }
                    TypedAssignLhs::Field { receiver, .. } => {
                        pb.emit_wf(receiver, out);
                        if let Some(TypedAssignRhs::Expr(e)) = rhs.get(idx) {
                            pb.emit_wf(e, out);
                        }
                    }
                    TypedAssignLhs::Index {
                        receiver, indices, ..
                    } => {
                        pb.emit_wf(receiver, out);
                        for i in indices {
                            pb.emit_wf(i, out);
                        }
                        if let Some(TypedAssignRhs::Expr(e)) = rhs.get(idx) {
                            pb.emit_wf(e, out);
                        }
                    }
                }
            }
            if !pairs.is_empty() {
                out.push(BoogieCmd::Assign(pairs));
            }
            if !havocs.is_empty() {
                out.push(BoogieCmd::Havoc(havocs));
            }
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            let vars: Vec<(String, BoogieSort, Ty)> = lhs
                .iter()
                .filter_map(|l| match l {
                    TypedAssignLhs::Local(id, _, ty, _) => Some((
                        pb.register_local(*id, ty),
                        pb.ctx.sort_of_ty(ty),
                        ty.clone(),
                    )),
                    TypedAssignLhs::Field { .. } | TypedAssignLhs::Index { .. } => None,
                })
                .collect();
            let lp = lower_expr(pb.ctx, predicate, &pb.env, fuel);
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
                    vars: vars
                        .iter()
                        .map(|(n, s, _)| (n.clone(), s.clone()))
                        .collect(),
                    triggers: Vec::new(),
                    weight: None,
                    body: Box::new(lp.clone()),
                },
            ));
            out.push(BoogieCmd::Havoc(
                vars.iter().map(|(n, _, _)| n.clone()).collect(),
            ));
            for (n, _, ty) in vars {
                if let Some(tc) = pb.ctx.type_constraint(&BoogieExpr::var(&n), &ty) {
                    out.push(BoogieCmd::Assume(tc));
                }
            }
            out.push(BoogieCmd::Assume(lp));
        }
        TypedStmtKind::MethodCall {
            method,
            receiver,
            args,
            outs,
            ..
        } => {
            let Some(callee) = pb.ctx.methods_by_id.get(method).copied().cloned() else {
                return;
            };
            if let Some(r) = receiver {
                pb.emit_wf(r, out);
            }
            for a in args {
                pb.emit_wf(a, out);
            }
            let mut c_env = HashMap::new();
            let mut arg_binds = Vec::new();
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
                let in_tmp = pb.ctx.fresh_var("call_arg");
                pb.locals.push((in_tmp.clone(), pb.ctx.sort_of_ty(&p.ty)));
                arg_binds.push((in_tmp.clone(), coerced));
                c_env.insert(p.id, BoogieExpr::var(in_tmp));
            }
            if !arg_binds.is_empty() {
                out.push(BoogieCmd::Assign(arg_binds));
            }
            for req in &callee.requires {
                let cond = lower_expr(pb.ctx, &req.expr, &c_env, fuel.clone());
                let meta = pb.ctx.alloc_assert(
                    sp,
                    Some(req.span),
                    "a precondition for this call could not be proved",
                    "precondition violation",
                );
                out.push(BoogieCmd::Assert(meta, cond));
            }
            // If recursive call to self, check termination!
            if callee.id == pb.method.id {
                let (old_decs, dec_tys) = if pb.method.decreases.is_empty() {
                    default_decreases_for_params(&pb.method.params, &pb.env)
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
                let new_decs = if callee.decreases.is_empty() {
                    default_decreases_for_params(&callee.params, &c_env).0
                } else {
                    callee
                        .decreases
                        .iter()
                        .filter_map(|d| match d {
                            TypedDecreases::Expr(e) => {
                                Some(lower_expr(pb.ctx, e, &c_env, fuel.clone()))
                            }
                            TypedDecreases::Star(_) => None,
                        })
                        .collect()
                };
                if !old_decs.is_empty() && new_decs.len() == old_decs.len() {
                    let term = build_lex_decreases(&new_decs, &old_decs, &dec_tys);
                    let meta = pb.ctx.alloc_assert(
                        sp,
                        None,
                        "cannot prove termination; try supplying a decreases clause",
                        "termination violation",
                    );
                    out.push(BoogieCmd::Assert(meta, term));
                }
            }
            // Havoc & bind outs, then assume ensures
            let mut out_vars = Vec::new();
            for (idx, r) in callee.returns.iter().enumerate() {
                let (vname, concrete_ty) =
                    if let Some(TypedAssignLhs::Local(lid, _, lty, _)) = outs.get(idx) {
                        (pb.register_local(*lid, lty), lty.clone())
                    } else {
                        let tmp = pb.ctx.fresh_var("call_out");
                        pb.locals.push((tmp.clone(), pb.ctx.sort_of_ty(&r.ty)));
                        (tmp, r.ty.clone())
                    };
                c_env.insert(
                    r.id,
                    pb.ctx
                        .coerce_to_expected_sort(BoogieExpr::var(&vname), &concrete_ty, &r.ty),
                );
                out_vars.push((vname, concrete_ty));
            }
            out.push(BoogieCmd::Havoc(
                out_vars.iter().map(|(n, _)| n.clone()).collect(),
            ));
            for (n, ty) in out_vars {
                if let Some(tc) = pb.ctx.type_constraint(&BoogieExpr::var(&n), &ty) {
                    out.push(BoogieCmd::Assume(tc));
                }
            }
            for ens in &callee.ensures {
                out.push(BoogieCmd::Assume(lower_expr(
                    pb.ctx,
                    &ens.expr,
                    &c_env,
                    fuel.clone(),
                )));
            }
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let lcond = cond.as_ref().map(|c| {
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
        TypedStmtKind::IfCase { cases } => {
            let mut any_guard = BoogieExpr::BoolLit(false);
            let mut guards = Vec::with_capacity(cases.len());
            for (g, _, _) in cases {
                pb.emit_wf(g, out);
                let lg = lower_expr(pb.ctx, g, &pb.env, fuel.clone());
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
                let mut b_cmds = Vec::new();
                for s in branch {
                    lower_stmt(pb, s, &mut b_cmds);
                }
                chain = Some(match chain {
                    None => BoogieCmd::Block(b_cmds),
                    Some(else_c) => BoogieCmd::If {
                        cond: Some(guards[idx].clone()),
                        then_cmds: b_cmds,
                        else_cmds: vec![else_c],
                    },
                });
            }
            if let Some(c) = chain {
                out.push(c);
            }
        }
        TypedStmtKind::While {
            cond,
            invariants,
            decreases,
            body,
        } => {
            lower_while(
                pb,
                None,
                cond.as_ref(),
                invariants,
                decreases,
                body.as_deref(),
                sp,
                out,
            );
        }
        TypedStmtKind::Assert { expr, .. } => {
            pb.emit_wf(expr, out);
            let le = lower_expr(pb.ctx, expr, &pb.env, fuel);
            let meta =
                pb.ctx
                    .alloc_assert(sp, None, "assertion might not hold", "assertion violation");
            out.push(BoogieCmd::Assert(meta, le));
        }
        TypedStmtKind::Assume { expr } => {
            let eff_fuel = if let bayleaf_resolve::TypedExprKind::Quantifier { binders, .. } =
                &expr.kind
                && binders.iter().any(|b| b.id.0 >= 2_000_000)
            {
                Some(BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]))
            } else {
                fuel
            };
            out.push(BoogieCmd::Assume(lower_expr(
                pb.ctx, expr, &pb.env, eff_fuel,
            )));
        }
        TypedStmtKind::Expect { expr, .. } => {
            pb.emit_wf(expr, out);
            out.push(BoogieCmd::Assume(lower_expr(pb.ctx, expr, &pb.env, fuel)));
        }
        TypedStmtKind::Reveal { targets } => {
            for tid in targets {
                if let Some(f) = pb.ctx.functions_by_id.get(tid) {
                    out.push(BoogieCmd::Assume(BoogieExpr::var(format!(
                        "reveal_{}",
                        f.boogie_name
                    ))));
                }
            }
        }
        TypedStmtKind::Return { values } => {
            if !values.is_empty() {
                let mut pairs = Vec::new();
                for (idx, val) in values.iter().enumerate() {
                    if let Some(rname) = pb.return_vars.get(idx).map(|(r, _)| r.clone()) {
                        pb.emit_wf(val, out);
                        pairs.push((rname, lower_expr(pb.ctx, val, &pb.env, fuel.clone())));
                    }
                }
                if !pairs.is_empty() {
                    out.push(BoogieCmd::Assign(pairs));
                }
            }
            pb.emit_postconditions(sp, out);
            out.push(BoogieCmd::Return);
        }
        TypedStmtKind::Break { label, .. } => out.push(BoogieCmd::Break(label.clone())),
        TypedStmtKind::Continue { label } => out.push(BoogieCmd::Continue(label.clone())),
        TypedStmtKind::Label { label, stmt: inner } => {
            if let TypedStmtKind::While {
                cond,
                invariants,
                decreases,
                body,
            } = &inner.kind
            {
                lower_while(
                    pb,
                    Some(label.clone()),
                    cond.as_ref(),
                    invariants,
                    decreases,
                    body.as_deref(),
                    inner.span,
                    out,
                );
            } else {
                let mut inner_cmds = Vec::new();
                lower_stmt(pb, inner, &mut inner_cmds);
                out.push(BoogieCmd::Label(
                    label.clone(),
                    Box::new(BoogieCmd::Block(inner_cmds)),
                ));
            }
        }
        TypedStmtKind::Opaque { ensures, body } => {
            let mut check_branch = Vec::new();
            for s in body {
                lower_stmt(pb, s, &mut check_branch);
            }
            for ens in ensures {
                let cond = lower_expr(pb.ctx, &ens.expr, &pb.env, fuel.clone());
                let meta = pb.ctx.alloc_assert(
                    ens.span,
                    None,
                    "a postcondition could not be proved",
                    "postcondition violation",
                );
                check_branch.push(BoogieCmd::Assert(meta, cond));
            }
            check_branch.push(BoogieCmd::Assume(BoogieExpr::BoolLit(false)));
            out.push(BoogieCmd::If {
                cond: None,
                then_cmds: check_branch,
                else_cmds: Vec::new(),
            });
            for ens in ensures {
                out.push(BoogieCmd::Assume(lower_expr(
                    pb.ctx,
                    &ens.expr,
                    &pb.env,
                    fuel.clone(),
                )));
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
fn lower_while(
    pb: &mut ProcBuilder<'_, '_>,
    loop_label: Option<String>,
    cond: Option<&TypedExpr>,
    invariants: &[bayleaf_resolve::SpecClauseHir],
    decreases: &[TypedDecreases],
    body: Option<&[TypedStmt]>,
    sp: Span,
    out: &mut Vec<BoogieCmd>,
) {
    let fuel = Some(default_fuel());
    // 1. Check invariant WF and assert invariants hold on entry.
    for inv in invariants {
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

    // Determine decreases expressions (explicit, or synthesized `b - a` for `while a < b`).
    let mut dec_src_exprs: Vec<(TypedExpr, bool)> = Vec::new();
    for d in decreases {
        if let TypedDecreases::Expr(e) = d {
            dec_src_exprs.push((e.clone(), true));
        }
    }
    if decreases.is_empty()
        && let Some(c) = cond
        && let bayleaf_resolve::TypedExprKind::Binary { op, left, right } = &c.kind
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
                    kind: bayleaf_resolve::TypedExprKind::Binary {
                        op: bayleaf_syntax::BinOp::Sub,
                        left: hi.clone(),
                        right: lo.clone(),
                    },
                    ty: bayleaf_resolve::Ty::Int,
                    span: c.span,
                },
                false,
            ));
        }
    }

    let mut decr_inits = Vec::new();
    for (de, _) in &dec_src_exprs {
        if matches!(de.ty.unwrap_subset_base(), Ty::Int | Ty::Nat) {
            let decr_expr = lower_expr(pb.ctx, de, &pb.env, fuel.clone());
            let decr_slot = pb.ctx.fresh_var("decr_init");
            pb.locals.push((decr_slot.clone(), BoogieSort::Int));
            out.push(BoogieCmd::Assign(vec![(decr_slot.clone(), decr_expr)]));
            decr_inits.push((de.clone(), BoogieExpr::var(decr_slot)));
        }
    }

    // 2. Collect all variables modified along paths that can continue/loop back to the loop header.
    let modified_ids = body.map_or_else(BTreeSet::new, collect_loop_carried_modified);
    let mut havoc_vars = Vec::new();
    let mut mod_constraints = Vec::new();
    for lid in modified_ids {
        if let Some(BoogieExpr::Var(vname)) = pb.env.get(&lid).cloned() {
            havoc_vars.push(vname.clone());
            if let Some(ty) = pb.local_tys.get(&lid)
                && let Some(tc) = pb.ctx.type_constraint(&BoogieExpr::var(&vname), ty)
            {
                mod_constraints.push(tc);
            }
        }
    }
    if !havoc_vars.is_empty() {
        out.push(BoogieCmd::Havoc(havoc_vars));
    }
    for c in mod_constraints {
        out.push(BoogieCmd::Assume(c));
    }

    // 3. Assume all invariants (and bounded initial-decreases invariant) at loop head.
    for inv in invariants {
        out.push(BoogieCmd::Assume(lower_expr(
            pb.ctx,
            &inv.expr,
            &pb.env,
            fuel.clone(),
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

    // 4. Loop guard WF
    if let Some(c) = cond {
        pb.emit_wf(c, out);
    }

    // 5. Inductive step branch (`if (cond) { body; assert decreases; assert inv_maintained; assume false; }`)
    let mut iter_cmds = Vec::new();
    let mut dec_entry_vars = Vec::new();
    let mut dec_tys = Vec::new();
    for (e, explicit) in &dec_src_exprs {
        if *explicit {
            let le = lower_expr(pb.ctx, e, &pb.env, fuel.clone());
            let tmp = pb.ctx.fresh_var("dec0");
            pb.locals.push((tmp.clone(), pb.ctx.sort_of_ty(&e.ty)));
            iter_cmds.push(BoogieCmd::Assign(vec![(tmp.clone(), le)]));
            dec_entry_vars.push((e.clone(), BoogieExpr::var(tmp)));
            dec_tys.push(e.ty.clone());
        }
    }

    if let Some(stmts) = body {
        for s in stmts {
            lower_stmt(pb, s, &mut iter_cmds);
        }
    }

    for (de, init_v) in &decr_inits {
        let post = lower_expr(pb.ctx, de, &pb.env, fuel.clone());
        let meta = pb.ctx.alloc_assert(
            sp,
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
        let term = build_lex_decreases(&new_decs, &old_decs, &dec_tys);
        let meta = pb.ctx.alloc_assert(
            sp,
            None,
            "decreases expression might not decrease",
            "termination violation",
        );
        iter_cmds.push(BoogieCmd::Assert(meta, term));
    }

    for inv in invariants {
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

    let lcond = cond.map(|c| lower_expr(pb.ctx, c, &pb.env, fuel));
    let mut else_cmds = Vec::new();
    if let Some(c) = &lcond {
        else_cmds.push(BoogieCmd::Assume(BoogieExpr::not(c.clone())));
    }
    out.push(BoogieCmd::LoopScope {
        label: loop_label,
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
        TypedStmtKind::While { body: Some(b), .. } => {
            for s in b {
                collect_modified_locals(s, cur);
            }
            true
        }
        TypedStmtKind::Label { stmt: inner, .. } => {
            collect_loop_carried_stmt(inner, cur, out_carried)
        }
        _ => true,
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
        TypedStmtKind::While { body: Some(b), .. } => {
            for s in b {
                collect_modified_locals(s, out);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => collect_modified_locals(inner, out),
        _ => {}
    }
}
