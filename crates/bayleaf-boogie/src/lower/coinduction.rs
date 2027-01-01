use std::collections::HashSet;

use bayleaf_resolve::{DatatypeHir, DefId, FunctionHir, LocalId, Ty, TypedExpr, TypedExprKind};
use bayleaf_syntax::{BinOp, FunctionKind, UnOp};

use crate::ir::ast::{BBinOp, BoogieDecl, BoogieExpr, BoogieSort};
use crate::lower::decls::is_twostate_fn;
use crate::lower::expr::lower_expr;
use crate::lower::{LowerCtx, conjunction};

/// Returns true if an unguarded call from `caller_id` to `target_id` lies on an
/// unguarded cycle within `caller_id`'s SCC without decreasing termination guarantees.
#[must_use]
pub fn has_unguarded_co_cycle(ctx: &LowerCtx<'_>, caller_id: DefId, target_id: DefId) -> bool {
    if caller_id == target_id {
        return true;
    }
    let Some(caller_scc) = ctx.functions_by_id.get(&caller_id).and_then(|f| f.scc_id) else {
        return true;
    };
    let mut visited = HashSet::new();
    let mut stack = vec![target_id];
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        let Some(f) = ctx.functions_by_id.get(&cur) else {
            continue;
        };
        if f.scc_id != Some(caller_scc) {
            continue;
        }
        if let Some(body) = &f.body {
            let mut next_unguarded = Vec::new();
            collect_unguarded_calls(ctx, body, false, caller_scc, &mut next_unguarded);
            for nxt in next_unguarded {
                if nxt == caller_id {
                    return true;
                }
                stack.push(nxt);
            }
        }
    }
    false
}

#[allow(clippy::too_many_lines)]
fn collect_unguarded_calls(
    ctx: &LowerCtx<'_>,
    expr: &TypedExpr,
    was_co: bool,
    target_scc: usize,
    out: &mut Vec<DefId>,
) {
    match &expr.kind {
        TypedExprKind::DatatypeCtor { datatype, args, .. } => {
            let is_co = ctx
                .datatypes_by_id
                .get(datatype)
                .is_some_and(|d| d.is_codatatype);
            for a in args {
                collect_unguarded_calls(ctx, a, is_co, target_scc, out);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_unguarded_calls(ctx, cond, false, target_scc, out);
            collect_unguarded_calls(ctx, then_branch, was_co, target_scc, out);
            collect_unguarded_calls(ctx, else_branch, was_co, target_scc, out);
        }
        TypedExprKind::Let {
            is_such_that: false,
            rhs,
            body,
            ..
        } => {
            for r in rhs {
                collect_unguarded_calls(ctx, r, false, target_scc, out);
            }
            collect_unguarded_calls(ctx, body, was_co, target_scc, out);
        }
        TypedExprKind::StmtExpr { expr: inner, .. } => {
            collect_unguarded_calls(ctx, inner, was_co, target_scc, out);
        }
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            ..
        } => {
            if let Some(r) = receiver {
                collect_unguarded_calls(ctx, r, false, target_scc, out);
            }
            let callee = ctx.functions_by_id.get(func).copied();
            let abstemious = callee.is_some_and(|c| c.is_abstemious);
            for a in args {
                collect_unguarded_calls(ctx, a, was_co && abstemious, target_scc, out);
            }
            if let Some(c) = callee
                && c.scc_id == Some(target_scc)
            {
                let guarded = was_co && returns_codatatype_ty(ctx, &c.return_ty);
                if !guarded {
                    out.push(*func);
                }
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
        | TypedExprKind::Allocated(e)
        | TypedExprKind::Assigned(e)
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::ConstRef(_, _, Some(e), _)
        | TypedExprKind::ArrayLength { receiver: e, .. } => {
            collect_unguarded_calls(ctx, e, false, target_scc, out);
        }
        TypedExprKind::Binary { left, right, .. } => {
            collect_unguarded_calls(ctx, left, false, target_scc, out);
            collect_unguarded_calls(ctx, right, false, target_scc, out);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            collect_unguarded_calls(ctx, k, false, target_scc, out);
            collect_unguarded_calls(ctx, left, false, target_scc, out);
            collect_unguarded_calls(ctx, right, false, target_scc, out);
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::Unchanged { exprs: xs, .. }
        | TypedExprKind::NewObject { args: xs, .. } => {
            for x in xs {
                collect_unguarded_calls(ctx, x, false, target_scc, out);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            collect_unguarded_calls(ctx, callee, false, target_scc, out);
            for a in args {
                collect_unguarded_calls(ctx, a, false, target_scc, out);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            collect_unguarded_calls(ctx, receiver, false, target_scc, out);
            for i in indices {
                collect_unguarded_calls(ctx, i, false, target_scc, out);
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            collect_unguarded_calls(ctx, receiver, false, target_scc, out);
            for (_, v) in updates {
                collect_unguarded_calls(ctx, v, false, target_scc, out);
            }
        }
        _ => {}
    }
}

fn returns_codatatype_ty(ctx: &LowerCtx<'_>, ty: &Ty) -> bool {
    matches!(
        ty.unwrap_subset_base(),
        Ty::Datatype { id, .. }
            if ctx.datatypes_by_id.get(id).is_some_and(|d| d.is_codatatype)
    )
}

/// Emits `C#EqualPrefix($ly, $k, a, b)` and `C#Equal(a, b)` declarations and axioms for a codatatype.
#[allow(clippy::too_many_lines)]
pub fn emit_codatatype_eq_decls(ctx: &mut LowerCtx<'_>, dt: &DatatypeHir, dt_uses: &[String]) {
    if !dt.is_codatatype {
        return;
    }
    let eq_prefix = format!("{}#EqualPrefix", dt.boogie_name);
    let eq_full = format!("{}#Equal", dt.boogie_name);
    let mut uses = dt_uses.to_vec();
    uses.push(eq_prefix.clone());
    uses.push(eq_full.clone());

    let ab_vars = vec![
        ("a".to_owned(), BoogieSort::Datatype),
        ("b".to_owned(), BoogieSort::Datatype),
    ];
    let mut ly_k_ab_vars = vec![
        ("$ly".to_owned(), BoogieSort::LayerType),
        ("$k".to_owned(), BoogieSort::Int),
    ];
    ly_k_ab_vars.extend(ab_vars.iter().cloned());

    ctx.decls.push(BoogieDecl::Function {
        name: eq_prefix.clone(),
        params: ly_k_ab_vars.clone(),
        ret: BoogieSort::Bool,
        body: None,
        uses: uses.clone(),
    });
    ctx.decls.push(BoogieDecl::Function {
        name: eq_full.clone(),
        params: ab_vars.clone(),
        ret: BoogieSort::Bool,
        body: None,
        uses: uses.clone(),
    });

    let ly = BoogieExpr::var("$ly");
    let ls_ly = BoogieExpr::app("$LS", vec![ly.clone()]);
    let k = BoogieExpr::var("$k");
    let a = BoogieExpr::var("a");
    let b = BoogieExpr::var("b");

    // Fuel synonym axiom for C#EqualPrefix
    let step_app = BoogieExpr::app(&eq_prefix, vec![ls_ly, k.clone(), a.clone(), b.clone()]);
    let base_app = BoogieExpr::app(
        &eq_prefix,
        vec![ly.clone(), k.clone(), a.clone(), b.clone()],
    );
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            ly_k_ab_vars.clone(),
            vec![vec![step_app.clone()]],
            None,
            BoogieExpr::eq(step_app.clone(), base_app.clone()),
        ),
        uses: uses.clone(),
    });

    // Base axiom: k <= 0 ==> C#EqualPrefix(ly, k, a, b)
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            ly_k_ab_vars.clone(),
            vec![vec![base_app.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::bin(BBinOp::Le, k.clone(), BoogieExpr::int(0)),
                base_app.clone(),
            ),
        ),
        uses: uses.clone(),
    });

    // Reflexivity axiom: C#EqualPrefix(ly, k, a, a)
    let refl_app = BoogieExpr::app(
        &eq_prefix,
        vec![ly.clone(), k.clone(), a.clone(), a.clone()],
    );
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("$ly".to_owned(), BoogieSort::LayerType),
                ("$k".to_owned(), BoogieSort::Int),
                ("a".to_owned(), BoogieSort::Datatype),
            ],
            vec![vec![refl_app.clone()]],
            None,
            refl_app,
        ),
        uses: uses.clone(),
    });

    // Step axiom (0 < k && !ORD#IsLimit(k)) and limit structural axiom (0 < k && ORD#IsLimit(k)):
    // C#EqualPrefix($LS($ly), k, a, b) <==> disjunction over ctors. At a positive limit ordinal,
    // recursive codatatype fields stay at `k` while fuel strictly decreases (`$LS($ly) -> $ly`).
    let k_minus_1 = BoogieExpr::bin(BBinOp::Sub, k.clone(), BoogieExpr::int(1));
    let build_ctor_rhs = |ctx: &mut LowerCtx<'_>, field_k: &BoogieExpr| {
        let mut ctor_disj = Vec::with_capacity(dt.ctors.len());
        for ctor in &dt.ctors {
            let disc = format!("is#{}.{}", dt.boogie_name, ctor.name);
            let mut conj = vec![
                BoogieExpr::app(&disc, vec![a.clone()]),
                BoogieExpr::app(&disc, vec![b.clone()]),
            ];
            for field in &ctor.params {
                let dest = super::dt_destructor_name(dt, &field.name);
                let fa = BoogieExpr::app(&dest, vec![a.clone()]);
                let fb = BoogieExpr::app(&dest, vec![b.clone()]);
                let field_eq = if let Ty::Datatype { id: fid, .. } = field.ty.unwrap_subset_base()
                    && let Some(fdt) = ctx.datatypes_by_id.get(fid)
                    && fdt.is_codatatype
                {
                    BoogieExpr::app(
                        format!("{}#EqualPrefix", fdt.boogie_name),
                        vec![ly.clone(), field_k.clone(), fa, fb],
                    )
                } else {
                    ctx.eq_expr(fa, fb, &field.ty)
                };
                conj.push(field_eq);
            }
            ctor_disj.push(conjunction(conj));
        }
        ctor_disj
            .into_iter()
            .reduce(BoogieExpr::or)
            .unwrap_or(BoogieExpr::BoolLit(false))
    };
    let rhs = build_ctor_rhs(ctx, &k_minus_1);
    let rhs_at_k = build_ctor_rhs(ctx, &k);
    let k_pos = BoogieExpr::bin(BBinOp::Lt, BoogieExpr::int(0), k.clone());
    let k_is_lim = BoogieExpr::app("ORD#IsLimit", vec![k.clone()]);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            ly_k_ab_vars.clone(),
            vec![vec![step_app.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(k_pos.clone(), BoogieExpr::not(k_is_lim.clone())),
                BoogieExpr::bin(BBinOp::Equiv, step_app.clone(), rhs),
            ),
        ),
        uses: uses.clone(),
    });
    let m_var = BoogieExpr::var("$m");
    let eq_m = BoogieExpr::app(
        &eq_prefix,
        vec![ly.clone(), m_var.clone(), a.clone(), b.clone()],
    );
    let m_bounds = BoogieExpr::and(
        BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), m_var.clone()),
        BoogieExpr::bin(BBinOp::Lt, m_var, k.clone()),
    );
    let limit_rhs = BoogieExpr::forall(
        vec![("$m".to_owned(), BoogieSort::Int)],
        vec![vec![eq_m.clone()]],
        None,
        BoogieExpr::implies(m_bounds, eq_m),
    );
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            ly_k_ab_vars.clone(),
            vec![vec![step_app.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(k_pos.clone(), k_is_lim.clone()),
                BoogieExpr::bin(BBinOp::Equiv, step_app.clone(), limit_rhs),
            ),
        ),
        uses: uses.clone(),
    });
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            ly_k_ab_vars.clone(),
            vec![vec![step_app.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(k_pos, k_is_lim),
                BoogieExpr::bin(BBinOp::Equiv, step_app, rhs_at_k),
            ),
        ),
        uses: uses.clone(),
    });

    // Limit & extensionality axioms connecting C#Equal and C#EqualPrefix
    // Monotonicity at $LZ: k1 <= k2 && C#EqualPrefix($LZ, k2, a, b) ==> C#EqualPrefix($LZ, k1, a, b)
    let lz = BoogieExpr::var("$LZ");
    let k1 = BoogieExpr::var("$k1");
    let k2 = BoogieExpr::var("$k2");
    let mono_k1 = BoogieExpr::app(
        &eq_prefix,
        vec![lz.clone(), k1.clone(), a.clone(), b.clone()],
    );
    let mono_k2 = BoogieExpr::app(&eq_prefix, vec![lz, k2.clone(), a.clone(), b.clone()]);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![
                ("$k1".to_owned(), BoogieSort::Int),
                ("$k2".to_owned(), BoogieSort::Int),
                ("a".to_owned(), BoogieSort::Datatype),
                ("b".to_owned(), BoogieSort::Datatype),
            ],
            vec![vec![mono_k1.clone(), mono_k2.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(BoogieExpr::bin(BBinOp::Le, k1, k2), mono_k2),
                mono_k1,
            ),
        ),
        uses: uses.clone(),
    });

    let refl_eq = BoogieExpr::app(&eq_full, vec![a.clone(), a.clone()]);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            vec![("a".to_owned(), BoogieSort::Datatype)],
            vec![vec![refl_eq.clone()]],
            None,
            refl_eq,
        ),
        uses: uses.clone(),
    });

    let ext_eq = BoogieExpr::app(&eq_full, vec![a.clone(), b.clone()]);
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            ab_vars.clone(),
            vec![vec![ext_eq.clone()]],
            None,
            BoogieExpr::implies(ext_eq.clone(), BoogieExpr::eq(a.clone(), b.clone())),
        ),
        uses: uses.clone(),
    });

    let step_lz = BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]);
    let pref_base_lz = BoogieExpr::app(&eq_prefix, vec![step_lz, k.clone(), a, b]);
    let all_k = BoogieExpr::forall(
        vec![("$k".to_owned(), BoogieSort::Int)],
        vec![vec![pref_base_lz.clone()]],
        None,
        BoogieExpr::implies(
            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), k),
            pref_base_lz,
        ),
    );
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            ab_vars,
            vec![vec![ext_eq.clone()]],
            None,
            BoogieExpr::implies(all_k, ext_eq.clone()),
        ),
        uses: uses.clone(),
    });

    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            ly_k_ab_vars,
            vec![vec![base_app.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::and(
                    BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), BoogieExpr::var("$k")),
                    ext_eq,
                ),
                base_app,
            ),
        ),
        uses,
    });
}

/// Emits prefix predicate `P#($ly, $k, ...)` declarations and base/step/limit axioms
/// for a `least predicate` or `greatest predicate`.
#[allow(clippy::too_many_lines, clippy::too_many_arguments)]
pub fn emit_extreme_predicate_prefix<S: std::hash::BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    f: &FunctionHir,
    uses_heap: bool,
    type_tag_vars: &[(String, BoogieExpr)],
    req_params: &[(String, BoogieSort)],
    val_args: &[BoogieExpr],
    can_call: &str,
    env: &std::collections::HashMap<LocalId, BoogieExpr, S>,
) {
    if !matches!(
        f.kind,
        FunctionKind::GreatestPredicate | FunctionKind::LeastPredicate
    ) {
        return;
    }
    let is_greatest = f.kind == FunctionKind::GreatestPredicate;
    let is_twostate = is_twostate_fn(f);
    let prefix_name = format!("{}#", f.boogie_name);
    let uses = vec![f.boogie_name.clone(), prefix_name.clone()];

    let mut params = vec![
        ("$ly".to_owned(), BoogieSort::LayerType),
        ("$k".to_owned(), BoogieSort::Int),
    ];
    params.extend(req_params.iter().cloned());
    ctx.decls.push(BoogieDecl::Function {
        name: prefix_name.clone(),
        params: params.clone(),
        ret: BoogieSort::Bool,
        body: None,
        uses: uses.clone(),
    });

    // Arguments shared by every call to `P` and `P#`, after any fuel / depth arguments.
    let mut call_args = Vec::new();
    if is_twostate {
        call_args.push(BoogieExpr::var("$Heap_old"));
    }
    if uses_heap {
        call_args.push(BoogieExpr::var("$Heap"));
    }
    call_args.extend(type_tag_vars.iter().map(|(_, tv)| tv.clone()));
    call_args.extend(val_args.iter().cloned());

    let p_call_with_ly = |ly: Option<BoogieExpr>| -> BoogieExpr {
        let full = ly.into_iter().chain(call_args.iter().cloned()).collect();
        BoogieExpr::app(&f.boogie_name, full)
    };

    let p_prefix_call = |ly: BoogieExpr, k_expr: BoogieExpr| -> BoogieExpr {
        let full = [ly, k_expr]
            .into_iter()
            .chain(call_args.iter().cloned())
            .collect();
        BoogieExpr::app(&prefix_name, full)
    };

    let ly_var = BoogieExpr::var("$ly");
    let ls_ly = BoogieExpr::app("$LS", vec![ly_var.clone()]);
    let k_var = BoogieExpr::var("$k");
    let p_step = p_prefix_call(ls_ly, k_var.clone());
    let p_layer = p_prefix_call(ly_var.clone(), k_var.clone());

    // 1. Fuel synonym axiom
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            params.clone(),
            vec![vec![p_step.clone()]],
            None,
            BoogieExpr::eq(p_step.clone(), p_layer.clone()),
        ),
        uses: uses.clone(),
    });

    // 2. Base axiom: k <= 0
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(
            params.clone(),
            vec![vec![p_layer.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::bin(BBinOp::Le, k_var.clone(), BoogieExpr::int(0)),
                BoogieExpr::eq(p_layer.clone(), BoogieExpr::BoolLit(is_greatest)),
            ),
        ),
        uses: uses.clone(),
    });

    // 3. Step axiom (0 < k)
    let req_args: Vec<BoogieExpr> = req_params.iter().map(|(n, _)| BoogieExpr::var(n)).collect();
    let can_call_app = BoogieExpr::app(can_call, req_args);

    if let Some(body) = &f.body {
        let k_minus_1 = BoogieExpr::bin(BBinOp::Sub, k_var.clone(), BoogieExpr::int(1));
        let prev_prefix_ctx = ctx.prefix_pred_ctx.replace((f.scc_id, f.id, k_minus_1));
        let prev_def_rec = std::mem::replace(
            &mut ctx.def_rec_scc,
            f.is_recursive.then_some((f.scc_id, f.id)),
        );
        let raw_body = lower_expr(ctx, body, env, Some(ly_var.clone()));
        let step_body = ctx.coerce_to_expected_sort(raw_body, &body.ty, &f.return_ty);
        ctx.def_rec_scc = prev_def_rec;
        ctx.prefix_pred_ctx = prev_prefix_ctx;

        let reveal_guard = if ctx.fn_is_reveal_guarded(f) {
            BoogieExpr::var(format!("reveal_{}", f.boogie_name))
        } else {
            BoogieExpr::BoolLit(true)
        };
        let step_fact = ctx.can_call.with_assumption_of(
            &step_body,
            BoogieExpr::bin(BBinOp::Equiv, p_step.clone(), step_body.clone()),
        );
        let k_pos = BoogieExpr::bin(BBinOp::Lt, BoogieExpr::int(0), k_var.clone());
        let k_is_lim = BoogieExpr::app("ORD#IsLimit", vec![k_var.clone()]);
        let guard = BoogieExpr::and(
            BoogieExpr::and(
                reveal_guard.clone(),
                BoogieExpr::and(k_pos.clone(), BoogieExpr::not(k_is_lim.clone())),
            ),
            can_call_app.clone(),
        );
        ctx.decls.push(BoogieDecl::Definition {
            expr: BoogieExpr::forall(
                params.clone(),
                vec![vec![p_step.clone()]],
                None,
                BoogieExpr::implies(guard, step_fact),
            ),
            name: prefix_name.clone(),
            uses: uses.clone(),
            track_id: None,
        });

        let m_var = BoogieExpr::var("$m");
        let p_m = p_prefix_call(ly_var, m_var.clone());
        let m_bounds = BoogieExpr::and(
            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), m_var.clone()),
            BoogieExpr::bin(BBinOp::Lt, m_var, k_var.clone()),
        );
        let limit_rhs = if is_greatest {
            BoogieExpr::forall(
                vec![("$m".to_owned(), BoogieSort::Int)],
                vec![vec![p_m.clone()]],
                None,
                BoogieExpr::implies(m_bounds, p_m),
            )
        } else {
            BoogieExpr::Quant {
                is_forall: false,
                vars: vec![("$m".to_owned(), BoogieSort::Int)],
                triggers: vec![vec![p_m.clone()]],
                weight: None,
                body: Box::new(BoogieExpr::and(m_bounds, p_m)),
            }
        };
        let limit_guard = BoogieExpr::and(
            BoogieExpr::and(reveal_guard, BoogieExpr::and(k_pos, k_is_lim)),
            can_call_app,
        );
        ctx.decls.push(BoogieDecl::Definition {
            expr: BoogieExpr::forall(
                params.clone(),
                vec![vec![p_step.clone()]],
                None,
                BoogieExpr::implies(
                    limit_guard,
                    BoogieExpr::bin(BBinOp::Equiv, p_step, limit_rhs),
                ),
            ),
            name: prefix_name.clone(),
            uses: uses.clone(),
            track_id: None,
        });
    }

    // 4. Monotonicity & Limit axioms linking P and P#
    let mono_p1 = p_prefix_call(BoogieExpr::var("$LZ"), BoogieExpr::var("$k1"));
    let mono_p2 = p_prefix_call(BoogieExpr::var("$LZ"), BoogieExpr::var("$k2"));
    let mut mono_qvars = vec![
        ("$k1".to_owned(), BoogieSort::Int),
        ("$k2".to_owned(), BoogieSort::Int),
    ];
    mono_qvars.extend(req_params.iter().cloned());
    let k1_le_k2 = BoogieExpr::bin(BBinOp::Le, BoogieExpr::var("$k1"), BoogieExpr::var("$k2"));
    let mono_body = if is_greatest {
        BoogieExpr::implies(BoogieExpr::and(k1_le_k2, mono_p2.clone()), mono_p1.clone())
    } else {
        BoogieExpr::implies(BoogieExpr::and(k1_le_k2, mono_p1.clone()), mono_p2.clone())
    };
    ctx.decls.push(BoogieDecl::Axiom {
        expr: BoogieExpr::forall(mono_qvars, vec![vec![mono_p1, mono_p2]], None, mono_body),
        uses: uses.clone(),
    });

    let p_lz = p_call_with_ly(f.is_recursive.then(|| BoogieExpr::var("$LZ")));
    let step_lz = BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]);
    let p_pref_ls_lz = p_prefix_call(step_lz, k_var.clone());
    let head_qvars: Vec<(String, BoogieSort)> = f
        .is_recursive
        .then(|| ("$ly".to_owned(), BoogieSort::LayerType))
        .into_iter()
        .chain(req_params.iter().cloned())
        .collect();

    if is_greatest {
        let p_intro_head = p_call_with_ly(
            f.is_recursive
                .then(|| BoogieExpr::app("$LS", vec![BoogieExpr::var("$ly")])),
        );
        let all_k = BoogieExpr::forall(
            vec![("$k".to_owned(), BoogieSort::Int)],
            vec![vec![p_pref_ls_lz.clone()]],
            None,
            BoogieExpr::implies(
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), k_var.clone()),
                p_pref_ls_lz,
            ),
        );
        let intro_expr = if head_qvars.is_empty() {
            BoogieExpr::implies(all_k, p_intro_head)
        } else {
            BoogieExpr::forall(
                head_qvars,
                vec![vec![p_intro_head.clone()]],
                None,
                BoogieExpr::implies(all_k, p_intro_head),
            )
        };
        ctx.decls.push(BoogieDecl::Axiom {
            expr: intro_expr,
            uses: uses.clone(),
        });

        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                params,
                vec![vec![p_layer.clone()]],
                None,
                BoogieExpr::implies(
                    BoogieExpr::and(BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), k_var), p_lz),
                    p_layer,
                ),
            ),
            uses,
        });
    } else {
        ctx.decls.push(BoogieDecl::Axiom {
            expr: BoogieExpr::forall(
                params,
                vec![vec![p_layer.clone()]],
                None,
                BoogieExpr::implies(
                    BoogieExpr::and(
                        BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), k_var.clone()),
                        p_layer,
                    ),
                    p_lz,
                ),
            ),
            uses: uses.clone(),
        });

        let p_elim_head = p_call_with_ly(
            f.is_recursive
                .then(|| BoogieExpr::app("$LS", vec![BoogieExpr::var("$ly")])),
        );
        let exists_k = BoogieExpr::Quant {
            is_forall: false,
            vars: vec![("$k".to_owned(), BoogieSort::Int)],
            triggers: vec![vec![p_pref_ls_lz.clone()]],
            weight: None,
            body: Box::new(BoogieExpr::and(
                BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), k_var),
                p_pref_ls_lz,
            )),
        };
        let elim_expr = if head_qvars.is_empty() {
            BoogieExpr::implies(p_elim_head, exists_k)
        } else {
            BoogieExpr::forall(
                head_qvars,
                vec![vec![p_elim_head.clone()]],
                None,
                BoogieExpr::implies(p_elim_head, exists_k),
            )
        };
        ctx.decls.push(BoogieDecl::Axiom {
            expr: elim_expr,
            uses,
        });
    }
}

/// Rewrites positive focal `GreatestPredicate` calls and (optionally) codatatype `==`
/// to prefix depth `k_expr`.
#[must_use]
pub fn rewrite_greatest_focal(
    ctx: &LowerCtx<'_>,
    expr: &TypedExpr,
    k_expr: &TypedExpr,
    rewrite_codatatype_eq: bool,
) -> TypedExpr {
    rewrite_focal_pos(ctx, expr, k_expr, true, true, rewrite_codatatype_eq)
}

/// Rewrites positive focal `LeastPredicate` calls to prefix depth `k_expr`.
#[must_use]
pub fn rewrite_least_focal(ctx: &LowerCtx<'_>, expr: &TypedExpr, k_expr: &TypedExpr) -> TypedExpr {
    rewrite_focal_pos(ctx, expr, k_expr, true, false, false)
}

#[allow(clippy::too_many_lines)]
fn rewrite_focal_pos(
    ctx: &LowerCtx<'_>,
    expr: &TypedExpr,
    k_expr: &TypedExpr,
    pos: bool,
    is_greatest: bool,
    rewrite_codatatype_eq: bool,
) -> TypedExpr {
    let rewrite = |e: &TypedExpr, pos: bool| {
        rewrite_focal_pos(ctx, e, k_expr, pos, is_greatest, rewrite_codatatype_eq)
    };
    let mut out = expr.clone();
    match &mut out.kind {
        TypedExprKind::Binary { op, left, right } => match op {
            BinOp::And | BinOp::Or => {
                **left = rewrite(left, pos);
                **right = rewrite(right, pos);
            }
            BinOp::Implies => {
                **left = rewrite(left, !pos);
                **right = rewrite(right, pos);
            }
            BinOp::Explies => {
                **left = rewrite(left, pos);
                **right = rewrite(right, !pos);
            }
            BinOp::Eq | BinOp::Neq
                if rewrite_codatatype_eq
                    && pos == (*op == BinOp::Eq)
                    && is_codatatype_expr(ctx, left) =>
            {
                let is_neq = *op == BinOp::Neq;
                out.kind = TypedExprKind::PrefixEq {
                    k: Box::new(k_expr.clone()),
                    left: left.clone(),
                    right: right.clone(),
                    is_neq,
                };
            }
            _ => {}
        },
        TypedExprKind::Unary {
            op: UnOp::Not,
            expr: inner,
        } => {
            **inner = rewrite(inner, !pos);
        }
        TypedExprKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            **then_branch = rewrite(then_branch, pos);
            **else_branch = rewrite(else_branch, pos);
        }
        TypedExprKind::Let { body, .. } => {
            **body = rewrite(body, pos);
        }
        TypedExprKind::Quantifier {
            kind, range, body, ..
        } => {
            if let Some(r) = range {
                let range_pos = if *kind == bayleaf_syntax::QuantKind::Forall {
                    !pos
                } else {
                    pos
                };
                **r = rewrite(r, range_pos);
            }
            **body = rewrite(body, pos);
        }
        TypedExprKind::FunctionCall { func, prefix_k, .. } if pos && prefix_k.is_none() => {
            let matches_kind = ctx.functions_by_id.get(func).is_some_and(|f| {
                if is_greatest {
                    f.kind == FunctionKind::GreatestPredicate
                } else {
                    f.kind == FunctionKind::LeastPredicate
                }
            });
            if matches_kind {
                *prefix_k = Some(Box::new(k_expr.clone()));
            }
        }
        _ => {}
    }
    out
}

/// Collects SCC-closed `GreatestPredicate` or `LeastPredicate` IDs that appear positively
/// as focal predicates in `clauses`.
#[must_use]
pub fn collect_focal_preds(
    ctx: &LowerCtx<'_>,
    clauses: &[bayleaf_resolve::SpecClauseHir],
    is_greatest: bool,
) -> HashSet<DefId> {
    let target_kind = if is_greatest {
        FunctionKind::GreatestPredicate
    } else {
        FunctionKind::LeastPredicate
    };
    let mut out = HashSet::new();
    for clause in clauses {
        collect_focal_walk(ctx, &clause.expr, true, target_kind, &mut out);
    }
    let focal_sccs: HashSet<usize> = out
        .iter()
        .filter_map(|id| ctx.functions_by_id.get(id).and_then(|f| f.scc_id))
        .collect();
    if !focal_sccs.is_empty() {
        for f in &ctx.prog.program.functions {
            if f.kind == target_kind && f.scc_id.is_some_and(|sid| focal_sccs.contains(&sid)) {
                out.insert(f.id);
            }
        }
    }
    out
}

fn collect_focal_walk(
    ctx: &LowerCtx<'_>,
    expr: &TypedExpr,
    pos: bool,
    target_kind: FunctionKind,
    out: &mut HashSet<DefId>,
) {
    match &expr.kind {
        TypedExprKind::FunctionCall {
            func,
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if pos
                && prefix_k.is_none()
                && ctx
                    .functions_by_id
                    .get(func)
                    .is_some_and(|f| f.kind == target_kind)
            {
                out.insert(*func);
            }
            if let Some(r) = receiver {
                collect_focal_walk(ctx, r, pos, target_kind, out);
            }
            for a in args {
                collect_focal_walk(ctx, a, pos, target_kind, out);
            }
        }
        TypedExprKind::Binary { op, left, right } => match op {
            BinOp::Implies => {
                collect_focal_walk(ctx, left, !pos, target_kind, out);
                collect_focal_walk(ctx, right, pos, target_kind, out);
            }
            BinOp::Explies => {
                collect_focal_walk(ctx, left, pos, target_kind, out);
                collect_focal_walk(ctx, right, !pos, target_kind, out);
            }
            BinOp::And | BinOp::Or => {
                collect_focal_walk(ctx, left, pos, target_kind, out);
                collect_focal_walk(ctx, right, pos, target_kind, out);
            }
            _ => {}
        },
        TypedExprKind::Unary {
            op: UnOp::Not,
            expr: e,
        } => collect_focal_walk(ctx, e, !pos, target_kind, out),
        TypedExprKind::Unary { expr: e, .. } | TypedExprKind::StmtExpr { expr: e, .. } => {
            collect_focal_walk(ctx, e, pos, target_kind, out);
        }
        TypedExprKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            collect_focal_walk(ctx, then_branch, pos, target_kind, out);
            collect_focal_walk(ctx, else_branch, pos, target_kind, out);
        }
        TypedExprKind::Let { body, .. } => collect_focal_walk(ctx, body, pos, target_kind, out),
        TypedExprKind::Quantifier {
            kind, range, body, ..
        } => {
            if let Some(r) = range {
                let r_pos = if *kind == bayleaf_syntax::QuantKind::Forall {
                    !pos
                } else {
                    pos
                };
                collect_focal_walk(ctx, r, r_pos, target_kind, out);
            }
            collect_focal_walk(ctx, body, pos, target_kind, out);
        }
        _ => {}
    }
}

fn is_codatatype_expr(ctx: &LowerCtx<'_>, expr: &TypedExpr) -> bool {
    returns_codatatype_ty(ctx, &expr.ty)
}

/// Emits the limit-ordinal coinduction hypothesis (`forall 0 <= $coind_k < _k`) for a
/// non-`[nat]` `greatest lemma`.
///
/// Matches upstream Dafny: `{:induction false}` only disables the successor-step auto-IH,
/// not the limit-ordinal continuity hypothesis, and lemma parameters stay fixed at their
/// entry values.
pub fn emit_coinduction_limit_ih<S: std::hash::BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    m: &bayleaf_resolve::MethodHir,
    k_ref: &TypedExpr,
    _uses_heap: bool,
    base_env: &std::collections::HashMap<LocalId, BoogieExpr, S>,
    out: &mut Vec<crate::ir::ast::BoogieCmd>,
) {
    if m.ensures.is_empty()
        || !m.modifies.is_empty()
        || m.kind != bayleaf_syntax::MethodKind::GreatestLemma
    {
        return;
    }
    let coind_k_id = LocalId(9_650_000 + m.id.0);
    let coind_k_name = "$coind_k".to_owned();
    let coind_k_var = BoogieExpr::var(&coind_k_name);
    let coind_k_typed = TypedExpr {
        kind: TypedExprKind::Local(coind_k_id, coind_k_name.clone()),
        ty: k_ref.ty.clone(),
        span: m.span,
    };
    let mut ih_env = base_env.clone();
    ih_env.insert(coind_k_id, coind_k_var.clone());
    let lz = BoogieExpr::var("$LZ");
    let outer_k = lower_expr(ctx, k_ref, base_env, Some(lz.clone()));
    let k_guard = BoogieExpr::and(
        BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), coind_k_var.clone()),
        BoogieExpr::bin(BBinOp::Lt, coind_k_var, outer_k),
    );
    let ens_terms: Vec<BoogieExpr> = m
        .ensures
        .iter()
        .map(|e| {
            let rw = rewrite_greatest_focal(ctx, &e.expr, &coind_k_typed, true);
            lower_expr(ctx, &rw, &ih_env, Some(lz.clone()))
        })
        .collect();
    let ens_conj = conjunction(ens_terms);
    let formula = BoogieExpr::implies(k_guard, ens_conj.clone());
    let bound: HashSet<String> = std::iter::once(coind_k_name.clone()).collect();
    let mut triggers = synthesize_boogie_triggers(&ens_conj, &bound);
    if triggers.is_empty() {
        triggers = synthesize_boogie_triggers(&formula, &bound);
    }
    out.push(crate::ir::ast::BoogieCmd::Assume(BoogieExpr::forall(
        vec![(coind_k_name, BoogieSort::Int)],
        triggers,
        None,
        formula,
    )));
}

/// Emits the automatic coinduction hypothesis (at `_k - 1`, plus optional `_k` with explicit decreases)
/// for a `greatest lemma` or `least lemma`.
#[allow(clippy::too_many_lines)]
pub fn emit_coinduction_ih<S: std::hash::BuildHasher + Clone>(
    ctx: &mut LowerCtx<'_>,
    m: &bayleaf_resolve::MethodHir,
    k_ref: &TypedExpr,
    uses_heap: bool,
    base_env: &std::collections::HashMap<LocalId, BoogieExpr, S>,
    out: &mut Vec<crate::ir::ast::BoogieCmd>,
) {
    if m.induction_disabled || m.ensures.is_empty() || !m.modifies.is_empty() {
        return;
    }
    let is_greatest = m.kind == bayleaf_syntax::MethodKind::GreatestLemma;
    let is_least = m.kind == bayleaf_syntax::MethodKind::LeastLemma;
    if !is_greatest && !is_least {
        return;
    }
    if m.decreases
        .iter()
        .any(|d| matches!(d, bayleaf_resolve::TypedDecreases::Star(_)))
    {
        return;
    }

    let k_minus_1 = TypedExpr {
        kind: TypedExprKind::Binary {
            op: BinOp::Sub,
            left: Box::new(k_ref.clone()),
            right: Box::new(TypedExpr {
                kind: TypedExprKind::IntLit("1".to_owned()),
                ty: Ty::Int,
                span: m.span,
            }),
        },
        ty: Ty::Int,
        span: m.span,
    };

    let mut qvars = Vec::new();
    let mut bound_names = HashSet::new();
    let mut type_guards = Vec::new();
    let mut ih_env = base_env.clone();

    let params = m
        .this_param
        .iter()
        .map(|p| ("$coind_this_", p))
        .chain(m.params.iter().map(|p| ("$coind_p_", p)));
    for (prefix, p) in params {
        let qn = format!("{prefix}{}", p.id.0);
        let qs = ctx.sort_of_ty(&p.ty);
        let qv = BoogieExpr::var(&qn);
        if let Some(tc) = ctx.type_constraint(&qv, &p.ty) {
            type_guards.push(tc);
        }
        if let Some(ag) = ctx.assumption_only_type_guard(&qv, &p.ty) {
            type_guards.push(ag);
        }
        if uses_heap && let Some(ac) = ctx.alloc_constraint(&qv, &p.ty, &ctx.cur_heap) {
            type_guards.push(ac);
        }
        qvars.push((qn.clone(), qs));
        bound_names.insert(qn);
        ih_env.insert(p.id, qv);
    }

    let ls_lz = BoogieExpr::app("$LS", vec![BoogieExpr::var("$LZ")]);
    let prev_this = ctx.cur_this.clone();
    if let Some(tp) = &m.this_param
        && let Some(qt) = ih_env.get(&tp.id).cloned()
    {
        ctx.cur_this = Some(qt);
    }

    let mut primary_qvars = qvars.clone();
    let mut primary_bound = bound_names.clone();
    let mut primary_triggers = None;
    let ih_formula = if is_greatest {
        let req_terms: Vec<BoogieExpr> = m
            .requires
            .iter()
            .map(|r| lower_expr(ctx, &r.expr, &ih_env, Some(ls_lz.clone())))
            .collect();
        let ens_terms: Vec<BoogieExpr> = m
            .ensures
            .iter()
            .map(|e| {
                let rw = rewrite_greatest_focal(ctx, &e.expr, &k_minus_1, true);
                lower_expr(ctx, &rw, &ih_env, Some(ls_lz.clone()))
            })
            .collect();
        let mut ant = type_guards.clone();
        ant.extend(req_terms);
        BoogieExpr::implies(conjunction(ant), conjunction(ens_terms))
    } else {
        let coind_k_id = LocalId(9_650_000 + m.id.0);
        let coind_k_name = "$coind_k".to_owned();
        let coind_k_var = BoogieExpr::var(&coind_k_name);
        let coind_k_typed = TypedExpr {
            kind: TypedExprKind::Local(coind_k_id, coind_k_name.clone()),
            ty: k_ref.ty.clone(),
            span: m.span,
        };
        primary_qvars.insert(0, (coind_k_name.clone(), BoogieSort::Int));
        primary_bound.insert(coind_k_name);
        ih_env.insert(coind_k_id, coind_k_var.clone());
        let outer_k = lower_expr(ctx, k_ref, base_env, Some(ls_lz.clone()));
        let k_guard = BoogieExpr::and(
            BoogieExpr::bin(BBinOp::Le, BoogieExpr::int(0), coind_k_var.clone()),
            BoogieExpr::bin(BBinOp::Lt, coind_k_var, outer_k),
        );
        let req_terms: Vec<BoogieExpr> = m
            .requires
            .iter()
            .map(|r| {
                let rw = rewrite_least_focal(ctx, &r.expr, &coind_k_typed);
                lower_expr(ctx, &rw, &ih_env, Some(ls_lz.clone()))
            })
            .collect();
        let ens_terms: Vec<BoogieExpr> = m
            .ensures
            .iter()
            .map(|e| lower_expr(ctx, &e.expr, &ih_env, Some(ls_lz.clone())))
            .collect();
        let mut ant = type_guards.clone();
        ant.push(k_guard);
        ant.extend(req_terms);
        let lhs = conjunction(ant);
        let formula = BoogieExpr::implies(lhs.clone(), conjunction(ens_terms));
        let mut tr = synthesize_boogie_triggers(&lhs, &primary_bound);
        if tr.is_empty() {
            tr = synthesize_boogie_triggers(&formula, &primary_bound);
        }
        primary_triggers = Some(tr);
        formula
    };

    if primary_qvars.is_empty() {
        out.push(crate::ir::ast::BoogieCmd::Assume(ih_formula));
    } else {
        let triggers = primary_triggers
            .unwrap_or_else(|| synthesize_boogie_triggers(&ih_formula, &primary_bound));
        out.push(crate::ir::ast::BoogieCmd::Assume(BoogieExpr::forall(
            primary_qvars,
            triggers,
            None,
            ih_formula,
        )));

        if m.has_explicit_decreases {
            let mut new_decs = Vec::new();
            let mut new_tys = Vec::new();
            let mut old_decs = Vec::new();
            let mut old_tys = Vec::new();
            for d in &m.decreases {
                if let bayleaf_resolve::TypedDecreases::Expr(de) = d {
                    new_decs.push(lower_expr(ctx, de, &ih_env, Some(ls_lz.clone())));
                    new_tys.push(de.ty.clone());
                    ctx.cur_this = prev_this.clone();
                    old_decs.push(lower_expr(ctx, de, base_env, Some(ls_lz.clone())));
                    old_tys.push(de.ty.clone());
                    if let Some(tp) = &m.this_param
                        && let Some(qt) = ih_env.get(&tp.id).cloned()
                    {
                        ctx.cur_this = Some(qt);
                    }
                }
            }
            if !new_decs.is_empty() {
                let dec_lt = crate::lower::stmt::build_lex_decreases(
                    ctx, &new_decs, &new_tys, &old_decs, &old_tys,
                );
                let mut ant = type_guards;
                ant.push(dec_lt);
                for r in &m.requires {
                    let eff_req = if is_least {
                        rewrite_least_focal(ctx, &r.expr, k_ref)
                    } else {
                        r.expr.clone()
                    };
                    ant.push(lower_expr(ctx, &eff_req, &ih_env, Some(ls_lz.clone())));
                }
                let mut conseq = Vec::new();
                for e in &m.ensures {
                    let eff_ens = if is_greatest {
                        rewrite_greatest_focal(ctx, &e.expr, k_ref, true)
                    } else {
                        e.expr.clone()
                    };
                    conseq.push(lower_expr(ctx, &eff_ens, &ih_env, Some(ls_lz.clone())));
                }
                let sec_formula = BoogieExpr::implies(conjunction(ant), conjunction(conseq));
                let sec_triggers = synthesize_boogie_triggers(&sec_formula, &bound_names);
                out.push(crate::ir::ast::BoogieCmd::Assume(BoogieExpr::forall(
                    qvars,
                    sec_triggers,
                    None,
                    sec_formula,
                )));
            }
        }
    }
    ctx.cur_this = prev_this;
}

fn synthesize_boogie_triggers(expr: &BoogieExpr, bound: &HashSet<String>) -> Vec<Vec<BoogieExpr>> {
    let mut cands: Vec<(BoogieExpr, HashSet<String>)> = Vec::new();
    collect_boogie_trigger_cands(expr, bound, &mut cands);
    let mut groups: Vec<Vec<BoogieExpr>> = Vec::new();

    // Pick up to 3 distinct single-term full-coverage triggers first, in traversal order
    for (term, cov) in &cands {
        if cov.len() == bound.len() && groups.len() < 3 {
            let key = format!("{term:?}");
            if !groups
                .iter()
                .any(|g| g.len() == 1 && format!("{:?}", g[0]) == key)
            {
                groups.push(vec![term.clone()]);
            }
        }
    }
    if !groups.is_empty() {
        return groups;
    }

    // Fallback: greedy multi-trigger set cover
    let mut covered = HashSet::new();
    let mut multi = Vec::new();
    while covered.len() < bound.len() {
        let best = cands
            .iter()
            .filter(|(_, cov)| cov.iter().any(|v| !covered.contains(v)))
            .max_by_key(|(t, cov)| {
                let new_cnt = cov.iter().filter(|v| !covered.contains(*v)).count();
                let is_pred_bonus = usize::from(is_preferred_trigger_app(t));
                (new_cnt, is_pred_bonus)
            });
        let Some((term, cov)) = best else {
            return Vec::new();
        };
        multi.push(term.clone());
        covered.extend(cov.iter().cloned());
    }
    if multi.is_empty() {
        Vec::new()
    } else {
        vec![multi]
    }
}

fn is_preferred_trigger_app(expr: &BoogieExpr) -> bool {
    matches!(expr, BoogieExpr::App(name, _) if !name.contains('.'))
}

fn is_trigger_wrapper(name: &str) -> bool {
    name.starts_with("Box_")
        || name.starts_with("Unbox_")
        || name.starts_with("Lit")
        || name == "$LS"
        || name == "$LZ"
        || name == "AsFuelBottom"
        || name.starts_with("$Is")
        || name == "ORD#IsNat"
        || name == "ORD#FromNat"
        || name.starts_with("$Alloc#")
        || name == "$IsGoodHeap"
        || name == "read"
}

fn collect_boogie_trigger_cands(
    expr: &BoogieExpr,
    bound: &HashSet<String>,
    out: &mut Vec<(BoogieExpr, HashSet<String>)>,
) {
    match expr {
        BoogieExpr::App(name, args) => {
            if !is_trigger_wrapper(name) {
                let mut cov = HashSet::new();
                collect_boogie_vars(expr, bound, &mut cov);
                if !cov.is_empty() {
                    out.push((expr.clone(), cov));
                }
            }
            for a in args {
                collect_boogie_trigger_cands(a, bound, out);
            }
        }
        BoogieExpr::Binary(_, l, r) => {
            collect_boogie_trigger_cands(l, bound, out);
            collect_boogie_trigger_cands(r, bound, out);
        }
        BoogieExpr::Unary(_, e) => collect_boogie_trigger_cands(e, bound, out),
        BoogieExpr::Ite(c, t, e) => {
            collect_boogie_trigger_cands(c, bound, out);
            collect_boogie_trigger_cands(t, bound, out);
            collect_boogie_trigger_cands(e, bound, out);
        }
        BoogieExpr::Select(a, b) => {
            collect_boogie_trigger_cands(a, bound, out);
            collect_boogie_trigger_cands(b, bound, out);
        }
        _ => {}
    }
}

fn collect_boogie_vars(expr: &BoogieExpr, target: &HashSet<String>, out: &mut HashSet<String>) {
    match expr {
        BoogieExpr::Var(v) => {
            if target.contains(v) {
                out.insert(v.clone());
            }
        }
        BoogieExpr::App(_, args) => {
            for a in args {
                collect_boogie_vars(a, target, out);
            }
        }
        BoogieExpr::Binary(_, l, r) | BoogieExpr::Select(l, r) => {
            collect_boogie_vars(l, target, out);
            collect_boogie_vars(r, target, out);
        }
        BoogieExpr::Unary(_, e) => collect_boogie_vars(e, target, out),
        BoogieExpr::Ite(c, t, e) => {
            collect_boogie_vars(c, target, out);
            collect_boogie_vars(t, target, out);
            collect_boogie_vars(e, target, out);
        }
        BoogieExpr::Store(a, b, c) => {
            collect_boogie_vars(a, target, out);
            collect_boogie_vars(b, target, out);
            collect_boogie_vars(c, target, out);
        }
        _ => {}
    }
}
