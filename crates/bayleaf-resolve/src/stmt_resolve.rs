use bayleaf_syntax::{
    AssignRhs, BinOp, BlockStmt, DecreasesItem, Expr, SpecClause, Stmt, TypeSynonymRhs, VarInit,
};

use crate::decl_resolve::{PendingUnits, make_local_scope_for_callable, resolve_type_expr};
use crate::expr_resolve::{
    resolve_bound_vars, resolve_expr, resolve_pattern, try_extract_module_path,
};
use crate::hir::{
    SpecClauseHir, SpecKind, TypedAssignLhs, TypedAssignRhs, TypedCalcLine, TypedDecreases,
    TypedExpr, TypedMatchCaseStmt, TypedStmt, TypedStmtKind, TypedVarInit, VarDeclHir,
};
use crate::scope::{LocalBinding, LocalScope, ResolverCtx, ValueDef};
use crate::types::{DefId, Ty};

pub fn resolve_all_bodies(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    resolve_subset_constraints(ctx, pending);
    resolve_const_inits(ctx, pending);
    resolve_function_bodies(ctx, pending);
    resolve_method_bodies(ctx, pending);
}

fn resolve_subset_constraints(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for ps in &pending.subsets {
        let Some(TypeSynonymRhs::Subset { constraint, .. }) = &ps.decl.rhs else {
            continue;
        };
        let Some(sub) = ctx.subset(ps.id).cloned() else {
            continue;
        };
        let mut scope = LocalScope::new(ps.mod_idx, ps.decl.span.file, false);
        scope.type_params.clone_from(&ps.type_param_map);
        scope.insert(
            sub.binder.name.clone(),
            LocalBinding {
                id: sub.binder.id,
                ty: sub.base,
                is_ghost: false,
            },
        );
        let r_constraint = resolve_expr(ctx, &mut scope, constraint, Some(&Ty::Bool));
        if let Some(target) = ctx.program.subsets.iter_mut().find(|s| s.id == ps.id) {
            target.constraint = r_constraint;
        }
    }
}

fn resolve_const_inits(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for pc in &pending.consts {
        let Some(init) = &pc.decl.init else {
            continue;
        };
        let Some(c_hir) = ctx.const_decl(pc.id).cloned() else {
            continue;
        };
        let mut scope = LocalScope::new(pc.mod_idx, pc.decl.span.file, false);
        let r_init = resolve_expr(ctx, &mut scope, init, Some(&c_hir.ty));
        let final_ty = ctx.unifier.resolve(&r_init.ty);
        if let Some(target) = ctx.program.consts.iter_mut().find(|c| c.id == pc.id) {
            target.ty = final_ty;
            target.init = Some(r_init);
        }
    }
}

fn resolve_function_bodies(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for pf in &pending.functions {
        let Some(f) = ctx.function(pf.id).cloned() else {
            continue;
        };
        let mut ret_slice = Vec::new();
        if let Some(rv) = &f.return_var {
            ret_slice.push(rv.clone());
        }
        let mut scope = make_local_scope_for_callable(
            ctx,
            pf.mod_idx,
            f.file_id,
            f.is_included,
            &f.type_params,
            f.this_param.as_ref(),
            &f.params,
            &ret_slice,
            pf.enclosing_datatype,
        );

        let (requires, ensures, decreases, has_explicit_decreases) =
            resolve_specs(ctx, &mut scope, &pf.decl.specs, Some(&f.return_ty));

        let body = pf
            .decl
            .body
            .as_ref()
            .map(|b| resolve_expr(ctx, &mut scope, b, Some(&f.return_ty)));

        let by_method = pf.decl.by_method.as_ref().map(|blk| {
            if f.return_var.is_none() {
                let id = ctx.alloc_local();
                scope.return_vars.push(LocalBinding {
                    id,
                    ty: f.return_ty.clone(),
                    is_ghost: false,
                });
            }
            resolve_block(ctx, &mut scope, blk)
        });

        if let Some(target) = ctx.function_mut(pf.id) {
            target.requires = requires;
            target.ensures = ensures;
            target.decreases = decreases;
            target.has_explicit_decreases = has_explicit_decreases;
            target.body = body;
            target.by_method = by_method;
        }
    }
}

fn resolve_method_bodies(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for pm in &pending.methods {
        let Some(m) = ctx.method(pm.id).cloned() else {
            continue;
        };
        let mut scope = make_local_scope_for_callable(
            ctx,
            pm.mod_idx,
            m.file_id,
            m.is_included,
            &m.type_params,
            m.this_param.as_ref(),
            &m.params,
            &m.returns,
            pm.enclosing_datatype,
        );

        let (requires, ensures, decreases, has_explicit_decreases) =
            resolve_specs(ctx, &mut scope, &pm.decl.specs, None);

        let body = pm
            .decl
            .body
            .as_ref()
            .map(|blk| resolve_block(ctx, &mut scope, blk));

        if let Some(target) = ctx.method_mut(pm.id) {
            target.requires = requires;
            target.ensures = ensures;
            target.decreases = decreases;
            target.has_explicit_decreases = has_explicit_decreases;
            target.body = body;
        }
    }
}

pub fn resolve_specs(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    specs: &[SpecClause],
    _ret_ty: Option<&Ty>,
) -> (
    Vec<SpecClauseHir>,
    Vec<SpecClauseHir>,
    Vec<TypedDecreases>,
    bool,
) {
    let mut requires = Vec::new();
    let mut ensures = Vec::new();
    let mut decreases = Vec::new();
    let mut has_explicit_decreases = false;

    for sp in specs {
        match sp {
            SpecClause::Requires {
                is_free,
                label,
                expr,
                span,
                ..
            } => {
                let re = resolve_expr(ctx, scope, expr, Some(&Ty::Bool));
                requires.push(SpecClauseHir {
                    kind: SpecKind::Requires,
                    is_free: *is_free,
                    label: label.as_ref().map(|i| i.name.clone()),
                    expr: re,
                    span: *span,
                });
            }
            SpecClause::Ensures {
                is_free,
                expr,
                span,
                ..
            } => {
                let re = resolve_expr(ctx, scope, expr, Some(&Ty::Bool));
                ensures.push(SpecClauseHir {
                    kind: SpecKind::Ensures,
                    is_free: *is_free,
                    label: None,
                    expr: re,
                    span: *span,
                });
            }
            SpecClause::Decreases { items, .. } => {
                has_explicit_decreases = true;
                for item in items {
                    match item {
                        DecreasesItem::Star(s) => decreases.push(TypedDecreases::Star(*s)),
                        DecreasesItem::Expr(e) => {
                            let re = resolve_expr(ctx, scope, e, None);
                            decreases.push(TypedDecreases::Expr(re));
                        }
                    }
                }
            }
            SpecClause::Invariant { expr, span, .. } => {
                let re = resolve_expr(ctx, scope, expr, Some(&Ty::Bool));
                ensures.push(SpecClauseHir {
                    kind: SpecKind::Invariant,
                    is_free: false,
                    label: None,
                    expr: re,
                    span: *span,
                });
            }
            SpecClause::Reads { .. } | SpecClause::Modifies { .. } => {}
        }
    }

    (requires, ensures, decreases, has_explicit_decreases)
}

pub fn resolve_block(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    block: &BlockStmt,
) -> Vec<TypedStmt> {
    scope.push_frame();
    let mut out = Vec::with_capacity(block.stmts.len());
    for s in &block.stmts {
        out.push(resolve_stmt(ctx, scope, s));
    }
    scope.pop_frame();
    out
}

#[allow(clippy::too_many_lines)]
pub fn resolve_stmt(ctx: &mut ResolverCtx, scope: &mut LocalScope, stmt: &Stmt) -> TypedStmt {
    match stmt {
        Stmt::Block(blk) => TypedStmt {
            kind: TypedStmtKind::Block(resolve_block(ctx, scope, blk)),
            span: blk.span,
        },
        Stmt::VarDecl {
            is_ghost,
            vars,
            init,
            span,
            ..
        } => {
            // If init is a call to a method with multiple returns, handle that smoothly.
            if let Some(VarInit::Assign(rhs_list)) = init
                && rhs_list.len() == 1
                && let AssignRhs::Expr(call_expr) = &rhs_list[0]
                && let Some((m_id, targs, r_args)) = try_resolve_method_call(ctx, scope, call_expr)
            {
                let mut r_vars = Vec::with_capacity(vars.len());
                let m_returns = ctx
                    .method(m_id)
                    .map_or_else(Vec::new, |m| m.returns.clone());
                let mut outs = Vec::with_capacity(vars.len());
                for (idx, bv) in vars.iter().enumerate() {
                    let id = ctx.alloc_local();
                    let ty = match &bv.ty {
                        Some(t) => resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t),
                        None => m_returns
                            .get(idx)
                            .map_or_else(|| ctx.unifier.fresh_proxy(), |r| r.ty.clone()),
                    };
                    scope.insert(
                        bv.name.name.clone(),
                        LocalBinding {
                            id,
                            ty: ty.clone(),
                            is_ghost: *is_ghost,
                        },
                    );
                    outs.push(TypedAssignLhs::Local(
                        id,
                        bv.name.name.clone(),
                        ty.clone(),
                        bv.span,
                    ));
                    r_vars.push(VarDeclHir {
                        id,
                        name: bv.name.name.clone(),
                        ty,
                        is_ghost: *is_ghost,
                        span: bv.span,
                    });
                }
                return TypedStmt {
                    kind: TypedStmtKind::Block(vec![
                        TypedStmt {
                            kind: TypedStmtKind::VarDecl {
                                vars: r_vars,
                                init: None,
                            },
                            span: *span,
                        },
                        TypedStmt {
                            kind: TypedStmtKind::MethodCall {
                                method: m_id,
                                type_args: targs,
                                receiver: None,
                                args: r_args,
                                outs,
                            },
                            span: *span,
                        },
                    ]),
                    span: *span,
                };
            }

            let mut pre_rhs = Vec::new();
            if let Some(VarInit::Assign(rhs_list)) = init {
                for (idx, r) in rhs_list.iter().enumerate() {
                    let exp = vars
                        .get(idx)
                        .and_then(|bv| bv.ty.as_ref())
                        .map(|t| resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t));
                    pre_rhs.push(resolve_assign_rhs(ctx, scope, r, exp.as_ref()));
                }
            }

            let mut r_vars = Vec::with_capacity(vars.len());
            for (idx, bv) in vars.iter().enumerate() {
                let id = ctx.alloc_local();
                let ty = match &bv.ty {
                    Some(te) => resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, te),
                    None => pre_rhs
                        .get(idx)
                        .and_then(|r| match r {
                            TypedAssignRhs::Expr(e) => {
                                let resolved = ctx.unifier.resolve(&e.ty);
                                Some(if matches!(resolved, Ty::Nat) {
                                    Ty::Int
                                } else {
                                    resolved
                                })
                            }
                            TypedAssignRhs::Havoc(_) => None,
                        })
                        .unwrap_or_else(|| ctx.unifier.fresh_proxy()),
                };
                scope.insert(
                    bv.name.name.clone(),
                    LocalBinding {
                        id,
                        ty: ty.clone(),
                        is_ghost: *is_ghost,
                    },
                );
                r_vars.push(VarDeclHir {
                    id,
                    name: bv.name.name.clone(),
                    ty,
                    is_ghost: *is_ghost,
                    span: bv.span,
                });
            }

            let r_init = init.as_ref().map(|vi| match vi {
                VarInit::Assign(_) => TypedVarInit::Assign(pre_rhs),
                VarInit::SuchThat { pred, .. } => {
                    TypedVarInit::SuchThat(resolve_expr(ctx, scope, pred, Some(&Ty::Bool)))
                }
            });

            TypedStmt {
                kind: TypedStmtKind::VarDecl {
                    vars: r_vars,
                    init: r_init,
                },
                span: *span,
            }
        }
        Stmt::Assign { lhs, rhs, span } => {
            if rhs.len() == 1
                && let AssignRhs::Expr(call_expr) = &rhs[0]
                && let Some((m_id, targs, r_args)) = try_resolve_method_call(ctx, scope, call_expr)
            {
                let outs: Vec<TypedAssignLhs> = lhs
                    .iter()
                    .filter_map(|l| resolve_assign_lhs(ctx, scope, l))
                    .collect();
                return TypedStmt {
                    kind: TypedStmtKind::MethodCall {
                        method: m_id,
                        type_args: targs,
                        receiver: None,
                        args: r_args,
                        outs,
                    },
                    span: *span,
                };
            }

            let r_lhs: Vec<TypedAssignLhs> = lhs
                .iter()
                .filter_map(|l| resolve_assign_lhs(ctx, scope, l))
                .collect();
            let mut r_rhs = Vec::with_capacity(rhs.len());
            for (idx, r) in rhs.iter().enumerate() {
                let exp = r_lhs.get(idx).map(|TypedAssignLhs::Local(_, _, ty, _)| ty);
                r_rhs.push(resolve_assign_rhs(ctx, scope, r, exp));
            }
            TypedStmt {
                kind: TypedStmtKind::Assign {
                    lhs: r_lhs,
                    rhs: r_rhs,
                },
                span: *span,
            }
        }
        Stmt::AssignSuchThat {
            lhs,
            predicate,
            span,
            ..
        } => {
            let r_lhs: Vec<TypedAssignLhs> = lhs
                .iter()
                .filter_map(|l| resolve_assign_lhs(ctx, scope, l))
                .collect();
            let pred = resolve_expr(ctx, scope, predicate, Some(&Ty::Bool));
            TypedStmt {
                kind: TypedStmtKind::AssignSuchThat {
                    lhs: r_lhs,
                    predicate: pred,
                },
                span: *span,
            }
        }
        Stmt::CallOrExpr {
            expr,
            by_block,
            span,
        } => {
            if let Some((m_id, targs, r_args)) = try_resolve_method_call(ctx, scope, expr) {
                let _ = by_block;
                return TypedStmt {
                    kind: TypedStmtKind::MethodCall {
                        method: m_id,
                        type_args: targs,
                        receiver: None,
                        args: r_args,
                        outs: Vec::new(),
                    },
                    span: *span,
                };
            }
            let re = resolve_expr(ctx, scope, expr, None);
            TypedStmt {
                kind: TypedStmtKind::ExprStmt(re),
                span: *span,
            }
        }
        Stmt::If {
            cond,
            then_branch,
            else_branch,
            span,
            ..
        } => {
            let r_cond = cond
                .as_ref()
                .map(|c| resolve_expr(ctx, scope, c, Some(&Ty::Bool)));
            let r_then = resolve_block(ctx, scope, then_branch);
            let r_else = else_branch
                .as_ref()
                .map(|el| Box::new(resolve_stmt(ctx, scope, el)));
            TypedStmt {
                kind: TypedStmtKind::If {
                    cond: r_cond,
                    then_branch: r_then,
                    else_branch: r_else,
                },
                span: *span,
            }
        }
        Stmt::IfCase { cases, span } => {
            let mut r_cases = Vec::with_capacity(cases.len());
            for (g, b, sp) in cases {
                let rg = resolve_expr(ctx, scope, g, Some(&Ty::Bool));
                scope.push_frame();
                let rb: Vec<TypedStmt> = b.iter().map(|s| resolve_stmt(ctx, scope, s)).collect();
                scope.pop_frame();
                r_cases.push((rg, rb, *sp));
            }
            TypedStmt {
                kind: TypedStmtKind::IfCase { cases: r_cases },
                span: *span,
            }
        }
        Stmt::While {
            cond,
            specs,
            body,
            span,
        } => {
            let r_cond = cond
                .as_ref()
                .map(|c| resolve_expr(ctx, scope, c, Some(&Ty::Bool)));
            let (_, invs, decs, _) = resolve_specs(ctx, scope, specs, None);
            let r_body = body.as_ref().map(|b| resolve_block(ctx, scope, b));
            TypedStmt {
                kind: TypedStmtKind::While {
                    cond: r_cond,
                    invariants: invs,
                    decreases: decs,
                    body: r_body,
                },
                span: *span,
            }
        }
        Stmt::For {
            var,
            start,
            dir,
            end,
            specs,
            body,
            span,
        } => {
            let r_start = resolve_expr(ctx, scope, start, Some(&Ty::Int));
            let r_end = end
                .as_ref()
                .map(|e| resolve_expr(ctx, scope, e, Some(&Ty::Int)));
            scope.push_frame();
            let id = ctx.alloc_local();
            let ty = var.ty.as_ref().map_or(Ty::Int, |t| {
                resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t)
            });
            scope.insert(
                var.name.name.clone(),
                LocalBinding {
                    id,
                    ty: ty.clone(),
                    is_ghost: false,
                },
            );
            let var_hir = VarDeclHir {
                id,
                name: var.name.name.clone(),
                ty,
                is_ghost: false,
                span: var.span,
            };
            let (_, invs, decs, _) = resolve_specs(ctx, scope, specs, None);
            let r_body = body.as_ref().map(|b| resolve_block(ctx, scope, b));
            scope.pop_frame();
            TypedStmt {
                kind: TypedStmtKind::For {
                    var: var_hir,
                    start: r_start,
                    dir: *dir,
                    end: r_end,
                    invariants: invs,
                    decreases: decs,
                    body: r_body,
                },
                span: *span,
            }
        }
        Stmt::Match {
            scrutinee,
            cases,
            span,
        } => {
            let r_scrut = resolve_expr(ctx, scope, scrutinee, None);
            let scrut_ty = ctx.unifier.resolve(&r_scrut.ty);
            let mut r_cases = Vec::with_capacity(cases.len());
            for c in cases {
                scope.push_frame();
                let pat = resolve_pattern(ctx, scope, &c.pattern, &scrut_ty);
                let body: Vec<TypedStmt> =
                    c.body.iter().map(|s| resolve_stmt(ctx, scope, s)).collect();
                scope.pop_frame();
                r_cases.push(TypedMatchCaseStmt {
                    pattern: pat,
                    body,
                    span: c.span,
                });
            }
            TypedStmt {
                kind: TypedStmtKind::Match {
                    scrutinee: r_scrut,
                    cases: r_cases,
                },
                span: *span,
            }
        }
        Stmt::Assert {
            label,
            expr,
            by_block,
            span,
            ..
        } => {
            let re = resolve_expr(ctx, scope, expr, Some(&Ty::Bool));
            let r_by = by_block.as_ref().map(|b| resolve_block(ctx, scope, b));
            TypedStmt {
                kind: TypedStmtKind::Assert {
                    label: label.as_ref().map(|i| i.name.clone()),
                    expr: re,
                    by_block: r_by,
                },
                span: *span,
            }
        }
        Stmt::Assume { expr, span, .. } => TypedStmt {
            kind: TypedStmtKind::Assume {
                expr: resolve_expr(ctx, scope, expr, Some(&Ty::Bool)),
            },
            span: *span,
        },
        Stmt::Expect {
            expr, msg, span, ..
        } => {
            let re = resolve_expr(ctx, scope, expr, Some(&Ty::Bool));
            let rm = msg.as_ref().map(|m| resolve_expr(ctx, scope, m, None));
            TypedStmt {
                kind: TypedStmtKind::Expect { expr: re, msg: rm },
                span: *span,
            }
        }
        Stmt::Reveal { targets, span } => {
            let mut ids = Vec::new();
            for t in targets {
                if let Some(id) = resolve_reveal_target(ctx, scope, t) {
                    ids.push(id);
                }
            }
            TypedStmt {
                kind: TypedStmtKind::Reveal { targets: ids },
                span: *span,
            }
        }
        Stmt::Calc { op, lines, span } => {
            let default_op = parse_calc_op(op.as_deref().unwrap_or("=="));
            let mut r_lines = Vec::with_capacity(lines.len());
            let mut prev_ty = None;
            for line in lines {
                let re = resolve_expr(ctx, scope, &line.expr, prev_ty.as_ref());
                if prev_ty.is_none() {
                    prev_ty = Some(re.ty.clone());
                }
                let line_op = line.op.as_deref().map(parse_calc_op);
                let r_hints = line
                    .hints
                    .iter()
                    .map(|h| resolve_block(ctx, scope, h))
                    .collect();
                r_lines.push(TypedCalcLine {
                    expr: re,
                    op: line_op,
                    hints: r_hints,
                });
            }
            TypedStmt {
                kind: TypedStmtKind::Calc {
                    default_op,
                    lines: r_lines,
                },
                span: *span,
            }
        }
        Stmt::Forall {
            binders,
            range,
            ensures,
            body,
            span,
            ..
        } => {
            scope.push_frame();
            let r_binders = resolve_bound_vars(ctx, scope, binders);
            let r_range = range
                .as_ref()
                .map(|r| resolve_expr(ctx, scope, r, Some(&Ty::Bool)));
            let r_ensures: Vec<TypedExpr> = ensures
                .iter()
                .map(|(_, e)| resolve_expr(ctx, scope, e, Some(&Ty::Bool)))
                .collect();
            let r_body = body.as_ref().map(|b| resolve_block(ctx, scope, b));
            scope.pop_frame();
            TypedStmt {
                kind: TypedStmtKind::Forall {
                    binders: r_binders,
                    range: r_range,
                    ensures: r_ensures,
                    body: r_body,
                },
                span: *span,
            }
        }
        Stmt::Return { values, span } => {
            let mut r_vals = Vec::with_capacity(values.len());
            let ret_tys: Vec<Ty> = scope.return_vars.iter().map(|r| r.ty.clone()).collect();
            for (idx, v) in values.iter().enumerate() {
                r_vals.push(resolve_expr(ctx, scope, v, ret_tys.get(idx)));
            }
            TypedStmt {
                kind: TypedStmtKind::Return { values: r_vals },
                span: *span,
            }
        }
        Stmt::Break { label, count, span } => TypedStmt {
            kind: TypedStmtKind::Break {
                label: label.as_ref().map(|i| i.name.clone()),
                count: *count,
            },
            span: *span,
        },
        Stmt::Continue { label, span } => TypedStmt {
            kind: TypedStmtKind::Continue {
                label: label.as_ref().map(|i| i.name.clone()),
            },
            span: *span,
        },
        Stmt::Label { label, stmt, span } => TypedStmt {
            kind: TypedStmtKind::Label {
                label: label.name.clone(),
                stmt: Box::new(resolve_stmt(ctx, scope, stmt)),
            },
            span: *span,
        },
        Stmt::Print { args, span } => {
            for a in args {
                let _ = resolve_expr(ctx, scope, a, None);
            }
            TypedStmt {
                kind: TypedStmtKind::Print,
                span: *span,
            }
        }
        Stmt::Opaque { specs, body, span } => {
            let (_, ens, _, _) = resolve_specs(ctx, scope, specs, None);
            let r_body = resolve_block(ctx, scope, body);
            TypedStmt {
                kind: TypedStmtKind::Opaque {
                    ensures: ens,
                    body: r_body,
                },
                span: *span,
            }
        }
        Stmt::Modify { body, span, .. } => TypedStmt {
            kind: TypedStmtKind::Block(
                body.as_ref()
                    .map_or_else(Vec::new, |b| resolve_block(ctx, scope, b)),
            ),
            span: *span,
        },
        Stmt::Yield { values, span } => {
            for v in values {
                let _ = resolve_expr(ctx, scope, v, None);
            }
            TypedStmt {
                kind: TypedStmtKind::Print,
                span: *span,
            }
        }
        Stmt::New(span) => TypedStmt {
            kind: TypedStmtKind::Print,
            span: *span,
        },
    }
}

fn resolve_assign_lhs(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    expr: &Expr,
) -> Option<TypedAssignLhs> {
    match expr {
        Expr::Ident(id) => {
            if let Some(b) = scope.lookup(&id.name) {
                return Some(TypedAssignLhs::Local(
                    b.id,
                    id.name.clone(),
                    b.ty.clone(),
                    id.span,
                ));
            }
            ctx.error(
                id.span,
                format!("unresolved assignment target '{}'", id.name),
            );
            None
        }
        _ => None,
    }
}

fn resolve_assign_rhs(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    rhs: &AssignRhs,
    expected: Option<&Ty>,
) -> TypedAssignRhs {
    match rhs {
        AssignRhs::Expr(e) => TypedAssignRhs::Expr(resolve_expr(ctx, scope, e, expected)),
        AssignRhs::Havoc(sp) | AssignRhs::New { span: sp, .. } => TypedAssignRhs::Havoc(*sp),
    }
}

fn try_resolve_method_call(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    expr: &Expr,
) -> Option<(DefId, Vec<Ty>, Vec<TypedExpr>)> {
    let (callee, type_args, args) = match expr {
        Expr::Call {
            callee,
            type_args,
            args,
            ..
        } => (callee.as_ref(), type_args.as_slice(), args.as_slice()),
        Expr::Apply { callee, args, .. } => (callee.as_ref(), &[][..], args.as_slice()),
        _ => return None,
    };

    let (target_mod, method_name) = match callee {
        Expr::Ident(id) => (scope.mod_idx, id.name.as_str()),
        Expr::Member {
            receiver, member, ..
        } => {
            let mod_path = try_extract_module_path(receiver)?;
            let target_mod = ctx.lookup_module_path(scope.mod_idx, &mod_path)?;
            (target_mod, member.name.as_str())
        }
        _ => return None,
    };

    let m_id = match ctx.lookup_value_in_mod(target_mod, method_name)? {
        ValueDef::Method(id) => id,
        ValueDef::Overloaded(candidates) => candidates.into_iter().find_map(|v| match v {
            ValueDef::Method(id) => Some(id),
            _ => None,
        })?,
        _ => return None,
    };
    let m = ctx.method(m_id)?.clone();
    let targs: Vec<Ty> = if type_args.is_empty() {
        m.type_params
            .iter()
            .map(|_| ctx.unifier.fresh_proxy())
            .collect()
    } else {
        type_args
            .iter()
            .map(|t| resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t))
            .collect()
    };
    let mapping: Vec<(u32, Ty)> = m
        .type_params
        .iter()
        .map(|tp| tp.id)
        .zip(targs.clone())
        .collect();
    let mut r_args = Vec::with_capacity(args.len());
    for (idx, a) in args.iter().enumerate() {
        let exp = m.params.get(idx).map(|p| p.ty.substitute_params(&mapping));
        r_args.push(resolve_expr(ctx, scope, a, exp.as_ref()));
    }
    Some((
        m_id,
        targs.into_iter().map(|t| ctx.unifier.resolve(&t)).collect(),
        r_args,
    ))
}

fn resolve_reveal_target(ctx: &ResolverCtx, scope: &LocalScope, expr: &Expr) -> Option<DefId> {
    let segs = try_extract_module_path(expr)?;
    let last = segs.last()?;
    let target_mod = if segs.len() == 1 {
        scope.mod_idx
    } else {
        ctx.lookup_module_path(scope.mod_idx, &segs[..segs.len() - 1])?
    };
    match ctx.lookup_value_in_mod(target_mod, last)? {
        ValueDef::Function(fid) | ValueDef::Const(fid) | ValueDef::Method(fid) => Some(fid),
        ValueDef::Overloaded(candidates) => candidates.into_iter().find_map(|v| match v {
            ValueDef::Function(fid) | ValueDef::Const(fid) | ValueDef::Method(fid) => Some(fid),
            _ => None,
        }),
        ValueDef::DatatypeCtor { .. } | ValueDef::Module(_) => None,
    }
}

fn parse_calc_op(op: &str) -> BinOp {
    match op {
        "<" => BinOp::Lt,
        "<=" => BinOp::Le,
        ">" => BinOp::Gt,
        ">=" => BinOp::Ge,
        "==>" => BinOp::Implies,
        "<==" => BinOp::Explies,
        "<==>" => BinOp::Equiv,
        "!=" => BinOp::Neq,
        _ => BinOp::Eq,
    }
}
