use std::collections::{HashMap, HashSet};

use bayleaf_core::{DafnyOptions, Span};
use bayleaf_syntax::{
    AssignRhs, Attribute, BinOp, BlockStmt, BoundVar, CalcLine, DecreasesItem, ExpectKind, Expr,
    ForDir, FrameExpr, Ident, MatchCaseStmt, MethodKind, QuantKind, SpecClause, Stmt, TypeExpr,
    TypeSynonymRhs, UnOp, VarInit,
};

use crate::model::hir::{
    ResolvedProgram, SpecClauseHir, SpecKind, TypeParamHir, TypedAssignLhs, TypedAssignRhs,
    TypedCalcLine, TypedDecreases, TypedExpr, TypedExprKind, TypedMatchCaseStmt, TypedStmt,
    TypedStmtKind, TypedVarInit, VarDeclHir,
};
use crate::model::scope::{
    DeferredMemberCheck, LocalBinding, LocalScope, ResolverCtx, TypeDef, ValueDef,
};
use crate::model::types::{DefId, LocalId, Ty};
use crate::passes::decl_resolve::{
    PendingUnits, attr_bool, has_attr, make_local_scope_for_callable, resolve_type_expr,
};
use crate::passes::expr_resolve::{
    conjoin_binder_ranges, fill_default_arg_slots, resolve_bound_vars,
    resolve_bound_vars_with_domains, resolve_expr, resolve_new_expr, resolve_pattern,
    try_extract_module_path,
};

pub fn resolve_all_bodies(ctx: &mut ResolverCtx, pending: &PendingUnits, _opts: &DafnyOptions) {
    resolve_newtype_constraints(ctx, pending);
    resolve_subset_constraints(ctx, pending);
    resolve_const_inits(ctx, pending);
    resolve_param_defaults(ctx, pending);
    resolve_iterator_specs(ctx, pending);
    let autocontracts = collect_autocontracts_owners(pending);
    resolve_function_bodies(ctx, pending, &autocontracts);
    resolve_method_bodies(ctx, pending, &autocontracts);
}

#[allow(clippy::too_many_lines)]
fn resolve_iterator_specs(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for it in &pending.iterators {
        let Some(cls) = ctx.class_decl(it.class_id).cloned() else {
            continue;
        };
        let Some(ctor_m) = ctx.method(it.ctor_id).cloned() else {
            continue;
        };
        let Some(mn_m) = ctx.method(it.move_next_id).cloned() else {
            continue;
        };
        let Some(more_var) = mn_m.returns.first().cloned() else {
            continue;
        };
        let sp = it.decl.span;
        let tp_tys: Vec<Ty> = cls
            .type_params
            .iter()
            .map(|tp| Ty::TypeParam {
                id: tp.id,
                name: tp.name.clone(),
            })
            .collect();
        let this_ty = Ty::Class {
            id: it.class_id,
            name: cls.name.clone(),
            args: tp_tys,
            nullable: false,
        };
        let this_expr = TypedExpr {
            kind: TypedExprKind::This,
            ty: this_ty,
            span: sp,
        };
        let field_ty = |name: &str| {
            cls.fields
                .iter()
                .find(|f| f.name == name)
                .map_or(Ty::Error, |f| f.ty.clone())
        };
        let mk_field = |name: &str, ty: Ty| TypedExpr {
            kind: TypedExprKind::FieldRead {
                receiver: Box::new(this_expr.clone()),
                owner: Some(it.class_id),
                field: name.to_owned(),
            },
            ty,
            span: sp,
        };
        let mk_bin = |op: BinOp, left: TypedExpr, right: TypedExpr| TypedExpr {
            kind: TypedExprKind::Binary {
                op,
                left: Box::new(left),
                right: Box::new(right),
            },
            ty: Ty::Bool,
            span: sp,
        };
        let valid_call = TypedExpr {
            kind: TypedExprKind::FunctionCall {
                func: it.valid_fn_id,
                type_args: Vec::new(),
                receiver: Some(Box::new(this_expr.clone())),
                prefix_k: None,
                args: Vec::new(),
            },
            ty: Ty::Bool,
            span: sp,
        };

        // 1. Constructor requires + ensures
        let mut ctor_scope = make_local_scope_for_callable(
            ctx,
            it.mod_idx,
            it.file_id,
            it.is_included,
            &[],
            None,
            &ctor_m.params,
            &[],
            Some(it.class_id),
        );
        ctor_scope.in_ghost_or_spec = true;
        ctor_scope.in_method = true;
        ctor_scope.current_method_id = Some(it.ctor_id);

        let mut ctor_requires = Vec::new();
        for spec in &it.decl.specs {
            if let SpecClause::Requires {
                is_free,
                is_yield: false,
                label,
                expr,
                span,
                ..
            } = spec
            {
                ctor_scope.in_requires = true;
                let re = resolve_expr(ctx, &mut ctor_scope, expr, Some(&Ty::Bool));
                ctor_scope.in_requires = false;
                ctor_requires.push(SpecClauseHir {
                    kind: SpecKind::Requires,
                    is_free: *is_free,
                    label: label.as_ref().map(|i| i.name.clone()),
                    expr: re,
                    span: *span,
                });
            }
        }
        let mut ctor_ensures = vec![SpecClauseHir {
            kind: SpecKind::Ensures,
            is_free: false,
            label: None,
            expr: valid_call.clone(),
            span: sp,
        }];
        for p in &ctor_m.params {
            let f_expr = mk_field(&p.name, p.ty.clone());
            let p_expr = TypedExpr {
                kind: TypedExprKind::Local(p.id, p.name.clone()),
                ty: p.ty.clone(),
                span: p.span,
            };
            ctor_ensures.push(SpecClauseHir {
                kind: SpecKind::Ensures,
                is_free: false,
                label: None,
                expr: mk_bin(BinOp::Eq, f_expr, p_expr),
                span: sp,
            });
        }
        for y in &it.decl.yields {
            if let Some(yn) = &y.name {
                let hist = format!("{}s", yn.name);
                let h_ty = field_ty(&hist);
                let h_expr = mk_field(&hist, h_ty.clone());
                let empty_seq = TypedExpr {
                    kind: TypedExprKind::SeqDisplay(Vec::new()),
                    ty: h_ty,
                    span: sp,
                };
                ctor_ensures.push(SpecClauseHir {
                    kind: SpecKind::Ensures,
                    is_free: false,
                    label: None,
                    expr: mk_bin(BinOp::Eq, h_expr, empty_seq),
                    span: sp,
                });
            }
        }
        let new_ty = Ty::Set(Box::new(Ty::Object { nullable: true }));
        let new_field = mk_field("_new", new_ty.clone());
        let empty_set = TypedExpr {
            kind: TypedExprKind::SetDisplay {
                is_iset: false,
                elems: Vec::new(),
            },
            ty: new_ty.clone(),
            span: sp,
        };
        ctor_ensures.push(SpecClauseHir {
            kind: SpecKind::Ensures,
            is_free: false,
            label: None,
            expr: mk_bin(BinOp::Eq, new_field.clone(), empty_set),
            span: sp,
        });
        if let Some(cm) = ctx.method_mut(it.ctor_id) {
            cm.requires = ctor_requires;
            cm.ensures = ctor_ensures;
        }

        // 2. MoveNext() requires + modifies + ensures
        let ret_slice = [more_var.clone()];
        let mut mn_scope = make_local_scope_for_callable(
            ctx,
            it.mod_idx,
            it.file_id,
            it.is_included,
            &[],
            mn_m.this_param.as_ref(),
            &[],
            &ret_slice,
            Some(it.class_id),
        );
        mn_scope.in_ghost_or_spec = true;
        mn_scope.in_method = true;
        mn_scope.current_method_id = Some(it.move_next_id);

        let mut mn_requires = vec![SpecClauseHir {
            kind: SpecKind::Requires,
            is_free: false,
            label: None,
            expr: valid_call.clone(),
            span: sp,
        }];
        let more_expr = TypedExpr {
            kind: TypedExprKind::Local(more_var.id, more_var.name),
            ty: Ty::Bool,
            span: sp,
        };
        let not_more = TypedExpr {
            kind: TypedExprKind::Unary {
                op: bayleaf_syntax::UnOp::Not,
                expr: Box::new(more_expr.clone()),
            },
            ty: Ty::Bool,
            span: sp,
        };
        let mut mn_ensures = vec![SpecClauseHir {
            kind: SpecKind::Ensures,
            is_free: false,
            label: None,
            expr: mk_bin(BinOp::Implies, more_expr.clone(), valid_call),
            span: sp,
        }];
        for y in &it.decl.yields {
            if let Some(yn) = &y.name {
                let hist = format!("{}s", yn.name);
                let y_ty = field_ty(&yn.name);
                let h_ty = field_ty(&hist);
                let cur_h = mk_field(&hist, h_ty.clone());
                let old_h = TypedExpr {
                    kind: TypedExprKind::Old {
                        at_label: None,
                        expr: Box::new(cur_h.clone()),
                    },
                    ty: h_ty.clone(),
                    span: sp,
                };
                let cur_y = mk_field(&yn.name, y_ty);
                let singleton = TypedExpr {
                    kind: TypedExprKind::SeqDisplay(vec![cur_y]),
                    ty: h_ty.clone(),
                    span: sp,
                };
                let appended = TypedExpr {
                    kind: TypedExprKind::Binary {
                        op: BinOp::Add,
                        left: Box::new(old_h.clone()),
                        right: Box::new(singleton),
                    },
                    ty: h_ty,
                    span: sp,
                };
                mn_ensures.push(SpecClauseHir {
                    kind: SpecKind::Ensures,
                    is_free: false,
                    label: None,
                    expr: mk_bin(
                        BinOp::Implies,
                        more_expr.clone(),
                        mk_bin(BinOp::Eq, cur_h.clone(), appended),
                    ),
                    span: sp,
                });
                mn_ensures.push(SpecClauseHir {
                    kind: SpecKind::Ensures,
                    is_free: false,
                    label: None,
                    expr: mk_bin(
                        BinOp::Implies,
                        not_more.clone(),
                        mk_bin(BinOp::Eq, cur_h, old_h),
                    ),
                    span: sp,
                });
            }
        }
        let old_new = TypedExpr {
            kind: TypedExprKind::Old {
                at_label: None,
                expr: Box::new(new_field.clone()),
            },
            ty: new_ty.clone(),
            span: sp,
        };
        let new_diff = TypedExpr {
            kind: TypedExprKind::Binary {
                op: BinOp::Sub,
                left: Box::new(new_field),
                right: Box::new(old_new),
            },
            ty: new_ty,
            span: sp,
        };
        let fresh_new = TypedExpr {
            kind: TypedExprKind::Fresh {
                at_label: None,
                expr: Box::new(new_diff),
            },
            ty: Ty::Bool,
            span: sp,
        };
        mn_ensures.push(SpecClauseHir {
            kind: SpecKind::Ensures,
            is_free: false,
            label: None,
            expr: fresh_new,
            span: sp,
        });

        let mut yield_ensures_raw = Vec::new();
        for spec in &it.decl.specs {
            match spec {
                SpecClause::Requires {
                    is_free,
                    is_yield: true,
                    label,
                    expr,
                    span,
                    ..
                } => {
                    mn_scope.in_requires = true;
                    let re = resolve_expr(ctx, &mut mn_scope, expr, Some(&Ty::Bool));
                    mn_scope.in_requires = false;
                    mn_requires.push(SpecClauseHir {
                        kind: SpecKind::Requires,
                        is_free: *is_free,
                        label: label.as_ref().map(|i| i.name.clone()),
                        expr: re,
                        span: *span,
                    });
                }
                SpecClause::Ensures {
                    is_free,
                    is_yield,
                    expr,
                    span,
                    ..
                } => {
                    let re = resolve_expr(ctx, &mut mn_scope, expr, Some(&Ty::Bool));
                    if *is_yield {
                        yield_ensures_raw.push(SpecClauseHir {
                            kind: SpecKind::Ensures,
                            is_free: *is_free,
                            label: None,
                            expr: re.clone(),
                            span: *span,
                        });
                    }
                    let guard = if *is_yield {
                        more_expr.clone()
                    } else {
                        not_more.clone()
                    };
                    mn_ensures.push(SpecClauseHir {
                        kind: SpecKind::Ensures,
                        is_free: *is_free,
                        label: None,
                        expr: mk_bin(BinOp::Implies, guard, re),
                        span: *span,
                    });
                }
                _ => {}
            }
        }
        let mut mn_modifies = vec![this_expr];
        mn_modifies.extend(resolve_modifies_clauses(ctx, &mut mn_scope, &it.decl.specs));
        if let Some(mm) = ctx.method_mut(it.move_next_id) {
            mm.requires = mn_requires;
            mm.ensures = mn_ensures;
            mm.modifies = mn_modifies;
        }
        if let Some(ch) = ctx.program.classes.iter_mut().find(|c| c.id == it.class_id) {
            ch.yield_ensures = yield_ensures_raw;
        }
        resolve_iterator_body(ctx, it);
    }
}

fn resolve_iterator_body(ctx: &mut ResolverCtx, it: &crate::passes::decl_resolve::PendingIterator) {
    let body_this = ctx
        .method(it.move_next_id)
        .and_then(|m| m.this_param.clone());
    let cls_type_params = ctx
        .program
        .classes
        .iter()
        .find(|c| c.id == it.class_id)
        .map_or_default(|c| c.type_params.clone());
    let mut body_scope = make_local_scope_for_callable(
        ctx,
        it.mod_idx,
        it.file_id,
        it.is_included,
        &cls_type_params,
        body_this.as_ref(),
        &[],
        &[],
        Some(it.class_id),
    );
    body_scope.in_method = true;
    body_scope.current_method_id = Some(it.move_next_id);
    for spec in &it.decl.specs {
        if let SpecClause::Requires { label: Some(l), .. } = spec {
            body_scope.assert_labels.insert(l.name.clone());
        }
    }
    let has_explicit_decreases = it
        .decl
        .specs
        .iter()
        .any(|s| matches!(s, SpecClause::Decreases { .. }));
    let decreases_tys: Vec<Ty> = if has_explicit_decreases {
        body_scope.in_ghost_or_spec = true;
        let mut tys = Vec::new();
        for spec in &it.decl.specs {
            if let SpecClause::Decreases { items, .. } = spec {
                for item in items {
                    if let DecreasesItem::Expr(e) = item {
                        let re = resolve_expr(ctx, &mut body_scope, e, None);
                        tys.push(ctx.unifier.resolve(&re.ty));
                    }
                }
            }
        }
        tys
    } else {
        ctx.method(it.ctor_id)
            .map_or_default(|m| m.params.iter().map(|p| p.ty.clone()).collect())
    };
    for (idx, ty) in decreases_tys.into_iter().enumerate() {
        let id = ctx.alloc_local();
        body_scope.insert(
            format!("_decreases{idx}"),
            LocalBinding {
                id,
                ty,
                is_ghost: true,
                is_mutable: false,
            },
        );
    }
    body_scope.in_ghost_or_spec = false;
    let iter_body = it.decl.body.as_ref().map(|blk| {
        blk.stmts
            .iter()
            .map(|s| resolve_stmt(ctx, &mut body_scope, s))
            .collect()
    });
    let iter_yields: Vec<String> = it
        .decl
        .yields
        .iter()
        .filter(|y| !y.is_ghost)
        .filter_map(|y| y.name.as_ref().map(|n| n.name.clone()))
        .collect();
    if let Some(ch) = ctx.program.classes.iter_mut().find(|c| c.id == it.class_id) {
        ch.iterator_body = iter_body;
        ch.iterator_yields = iter_yields;
    }
}

fn collect_autocontracts_owners(pending: &PendingUnits) -> HashSet<DefId> {
    let mut owners = HashSet::new();
    for pc in &pending.classes {
        if has_attr(&pc.decl.attrs, "autocontracts") {
            owners.insert(pc.id);
        }
    }
    for pt in &pending.traits {
        if has_attr(&pt.decl.attrs, "autocontracts") {
            owners.insert(pt.id);
        }
    }
    owners
}

fn synthesized_autocontract_frame(
    ctx: &ResolverCtx,
    scope: &LocalScope,
    owner: DefId,
    span: Span,
) -> Option<Vec<TypedExpr>> {
    let (this_ty, _) = scope.this_binding.as_ref()?;
    let repr_ty = ctx
        .program
        .classes
        .iter()
        .find(|c| c.id == owner)
        .and_then(|c| c.fields.iter().find(|f| f.name == "Repr"))
        .or_else(|| {
            ctx.program
                .traits
                .iter()
                .find(|t| t.id == owner)
                .and_then(|t| t.fields.iter().find(|f| f.name == "Repr"))
        })
        .map_or_else(
            || Ty::Set(Box::new(Ty::Object { nullable: true })),
            |f| f.ty.clone(),
        );
    let this_expr = TypedExpr {
        kind: TypedExprKind::This,
        ty: this_ty.clone(),
        span,
    };
    let repr_expr = TypedExpr {
        kind: TypedExprKind::FieldRead {
            receiver: Box::new(this_expr.clone()),
            owner: Some(owner),
            field: "Repr".to_owned(),
        },
        ty: repr_ty,
        span,
    };
    Some(vec![this_expr, repr_expr])
}

fn has_autocontracts_false(attrs: &[bayleaf_syntax::Attribute]) -> bool {
    attr_bool(attrs, "autocontracts") == Some(false)
}

fn find_owner_valid_fn(ctx: &ResolverCtx, owner: DefId) -> Option<DefId> {
    let fns = ctx
        .class_decl(owner)
        .map(|c| &c.functions)
        .or_else(|| ctx.trait_decl(owner).map(|t| &t.functions))?;
    fns.iter().copied().find(|&fid| {
        ctx.function(fid)
            .is_some_and(|f| !f.is_static && f.name == "Valid" && f.params.is_empty())
    })
}

fn owner_fields(ctx: &ResolverCtx, owner: DefId) -> Vec<crate::model::hir::FieldHir> {
    ctx.class_decl(owner)
        .map(|c| c.fields.clone())
        .or_else(|| ctx.trait_decl(owner).map(|t| t.fields.clone()))
        .unwrap_or_default()
}

fn resolve_trait_is_ref(ctx: &ResolverCtx, id: DefId) -> bool {
    let mut visited = HashSet::new();
    let mut stack = vec![id];
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        if let Some(tr) = ctx.trait_decl(cur) {
            for ext in &tr.extends {
                match ext.unwrap_newtype_and_subset_base() {
                    Ty::Object { .. } => return true,
                    Ty::Trait { id: pid, .. } => stack.push(*pid),
                    _ => {}
                }
            }
        }
    }
    false
}

fn autocontracts_ref_owner(
    ty: &Ty,
    ctx: &ResolverCtx,
    autocontracts: &HashSet<DefId>,
) -> Option<(DefId, bool)> {
    match ty.unwrap_subset_base() {
        Ty::Class { id, nullable, .. } | Ty::Trait { id, nullable, .. }
            if autocontracts.contains(id) && find_owner_valid_fn(ctx, *id).is_some() =>
        {
            Some((*id, *nullable))
        }
        _ => None,
    }
}

fn is_other_ref_ty(ty: &Ty, ctx: &ResolverCtx) -> Option<bool> {
    match ty.unwrap_subset_base() {
        Ty::Class { nullable, .. } | Ty::Array { nullable, .. } | Ty::Object { nullable } => {
            Some(*nullable)
        }
        Ty::Trait { id, nullable, .. } if resolve_trait_is_ref(ctx, *id) => Some(*nullable),
        _ => None,
    }
}

fn make_this_and_repr(
    ctx: &ResolverCtx,
    this_ty: &Ty,
    owner: DefId,
    span: Span,
) -> (TypedExpr, TypedExpr) {
    let repr_ty = owner_fields(ctx, owner)
        .into_iter()
        .find(|f| f.name == "Repr")
        .map_or_else(
            || Ty::Set(Box::new(Ty::Object { nullable: true })),
            |f| f.ty,
        );
    let this_expr = TypedExpr {
        kind: TypedExprKind::This,
        ty: this_ty.clone(),
        span,
    };
    let repr_expr = TypedExpr {
        kind: TypedExprKind::FieldRead {
            receiver: Box::new(this_expr.clone()),
            owner: Some(owner),
            field: "Repr".to_owned(),
        },
        ty: repr_ty,
        span,
    };
    (this_expr, repr_expr)
}

fn make_bin_bool(op: BinOp, left: TypedExpr, right: TypedExpr, span: Span) -> TypedExpr {
    TypedExpr {
        kind: TypedExprKind::Binary {
            op,
            left: Box::new(left),
            right: Box::new(right),
        },
        ty: Ty::Bool,
        span,
    }
}

fn make_valid_call_expr(valid_id: DefId, receiver: TypedExpr, span: Span) -> TypedExpr {
    TypedExpr {
        kind: TypedExprKind::FunctionCall {
            func: valid_id,
            type_args: Vec::new(),
            receiver: Some(Box::new(receiver)),
            prefix_k: None,
            args: Vec::new(),
        },
        ty: Ty::Bool,
        span,
    }
}

fn build_valid_field_conjunct(
    ctx: &ResolverCtx,
    autocontracts: &HashSet<DefId>,
    owner: DefId,
    this_expr: &TypedExpr,
    this_repr: &TypedExpr,
    fld: &crate::model::hir::FieldHir,
    span: Span,
) -> Option<TypedExpr> {
    let f_expr = TypedExpr {
        kind: TypedExprKind::FieldRead {
            receiver: Box::new(this_expr.clone()),
            owner: Some(owner),
            field: fld.name.clone(),
        },
        ty: fld.ty.clone(),
        span,
    };
    let (inner, nullable) =
        if let Some((fc_id, nullable)) = autocontracts_ref_owner(&fld.ty, ctx, autocontracts) {
            let fc_valid_id = find_owner_valid_fn(ctx, fc_id);
            let (_, f_repr) = make_this_and_repr(ctx, &fld.ty, fc_id, span);
            let f_repr_expr = match f_repr.kind {
                TypedExprKind::FieldRead { owner, field, .. } => TypedExpr {
                    kind: TypedExprKind::FieldRead {
                        receiver: Box::new(f_expr.clone()),
                        owner,
                        field,
                    },
                    ty: f_repr.ty,
                    span,
                },
                _ => f_repr,
            };
            let f_in_repr = make_bin_bool(BinOp::In, f_expr.clone(), this_repr.clone(), span);
            let frepr_sub = make_bin_bool(BinOp::Le, f_repr_expr.clone(), this_repr.clone(), span);
            let this_in_frepr = make_bin_bool(BinOp::In, this_expr.clone(), f_repr_expr, span);
            let this_not_in_frepr = TypedExpr {
                kind: TypedExprKind::Unary {
                    op: UnOp::Not,
                    expr: Box::new(this_in_frepr),
                },
                ty: Ty::Bool,
                span,
            };
            let mut inner = make_bin_bool(
                BinOp::And,
                make_bin_bool(BinOp::And, f_in_repr, frepr_sub, span),
                this_not_in_frepr,
                span,
            );
            if let Some(vid) = fc_valid_id {
                inner = make_bin_bool(
                    BinOp::And,
                    inner,
                    make_valid_call_expr(vid, f_expr.clone(), span),
                    span,
                );
            }
            (inner, nullable)
        } else {
            let nullable = is_other_ref_ty(&fld.ty, ctx)?;
            (
                make_bin_bool(BinOp::In, f_expr.clone(), this_repr.clone(), span),
                nullable,
            )
        };

    if nullable {
        let neq_null = make_bin_bool(
            BinOp::Neq,
            f_expr,
            TypedExpr {
                kind: TypedExprKind::Null,
                ty: fld.ty.clone(),
                span,
            },
            span,
        );
        Some(make_bin_bool(BinOp::Implies, neq_null, inner, span))
    } else {
        Some(inner)
    }
}

fn build_autocontracts_valid_prefix(
    ctx: &ResolverCtx,
    autocontracts: &HashSet<DefId>,
    owner: DefId,
    this_ty: &Ty,
    span: Span,
) -> TypedExpr {
    let (this_expr, this_repr) = make_this_and_repr(ctx, this_ty, owner, span);
    let mut conjs = Vec::new();
    conjs.push(make_bin_bool(
        BinOp::In,
        this_expr.clone(),
        this_repr.clone(),
        span,
    ));
    let null_in_repr = make_bin_bool(
        BinOp::In,
        TypedExpr {
            kind: TypedExprKind::Null,
            ty: Ty::Object { nullable: true },
            span,
        },
        this_repr.clone(),
        span,
    );
    conjs.push(TypedExpr {
        kind: TypedExprKind::Unary {
            op: UnOp::Not,
            expr: Box::new(null_in_repr),
        },
        ty: Ty::Bool,
        span,
    });

    for fld in owner_fields(ctx, owner) {
        if fld.name != "Repr"
            && let Some(conj) = build_valid_field_conjunct(
                ctx,
                autocontracts,
                owner,
                &this_expr,
                &this_repr,
                &fld,
                span,
            )
        {
            conjs.push(conj);
        }
    }

    conjs
        .into_iter()
        .reduce(|a, b| make_bin_bool(BinOp::And, a, b, span))
        .expect("non-empty prefix")
}

fn wrap_nullable_guard(
    nullable: bool,
    f_expr: TypedExpr,
    cond: TypedExpr,
    span: Span,
) -> TypedExpr {
    if nullable {
        let f_ty = f_expr.ty.clone();
        let neq_null = make_bin_bool(
            BinOp::Neq,
            f_expr,
            TypedExpr {
                kind: TypedExprKind::Null,
                ty: f_ty,
                span,
            },
            span,
        );
        make_bin_bool(BinOp::And, neq_null, cond, span)
    } else {
        cond
    }
}

fn make_guarded_repr_add(
    field_lhs: &TypedAssignLhs,
    cond: TypedExpr,
    new_repr: TypedExpr,
    span: Span,
) -> TypedStmt {
    let assign = TypedStmt {
        kind: TypedStmtKind::Assign {
            lhs: vec![field_lhs.clone()],
            rhs: vec![TypedAssignRhs::Expr(new_repr)],
        },
        span,
    };
    TypedStmt {
        kind: TypedStmtKind::If {
            cond: Some(cond),
            then_branch: vec![assign],
            else_branch: None,
        },
        span,
    }
}

fn build_autocontracts_repr_maintenance(
    ctx: &ResolverCtx,
    autocontracts: &HashSet<DefId>,
    owner: DefId,
    this_ty: &Ty,
    span: Span,
) -> Vec<TypedStmt> {
    let (this_expr, this_repr) = make_this_and_repr(ctx, this_ty, owner, span);
    let repr_ty = this_repr.ty.clone();
    let field_lhs = TypedAssignLhs::Field {
        receiver: Box::new(this_expr.clone()),
        owner: Some(owner),
        field: "Repr".to_owned(),
        ty: repr_ty.clone(),
        span,
    };
    let mut out = Vec::new();
    for fld in owner_fields(ctx, owner) {
        if fld.name == "Repr" {
            continue;
        }
        let f_expr = TypedExpr {
            kind: TypedExprKind::FieldRead {
                receiver: Box::new(this_expr.clone()),
                owner: Some(owner),
                field: fld.name,
            },
            ty: fld.ty.clone(),
            span,
        };
        let f_singleton = TypedExpr {
            kind: TypedExprKind::SetDisplay {
                is_iset: false,
                elems: vec![f_expr.clone()],
            },
            ty: repr_ty.clone(),
            span,
        };
        let f_in_repr = make_bin_bool(BinOp::In, f_expr.clone(), this_repr.clone(), span);
        let f_not_in_repr = TypedExpr {
            kind: TypedExprKind::Unary {
                op: UnOp::Not,
                expr: Box::new(f_in_repr),
            },
            ty: Ty::Bool,
            span,
        };
        let plus_f = TypedExpr {
            kind: TypedExprKind::Binary {
                op: BinOp::Add,
                left: Box::new(this_repr.clone()),
                right: Box::new(f_singleton),
            },
            ty: repr_ty.clone(),
            span,
        };

        if let Some((fc_id, nullable)) = autocontracts_ref_owner(&fld.ty, ctx, autocontracts) {
            let f_repr = TypedExpr {
                kind: TypedExprKind::FieldRead {
                    receiver: Box::new(f_expr.clone()),
                    owner: Some(fc_id),
                    field: "Repr".to_owned(),
                },
                ty: repr_ty.clone(),
                span,
            };
            let frepr_sub = make_bin_bool(BinOp::Le, f_repr.clone(), this_repr.clone(), span);
            let frepr_not_sub = TypedExpr {
                kind: TypedExprKind::Unary {
                    op: UnOp::Not,
                    expr: Box::new(frepr_sub),
                },
                ty: Ty::Bool,
                span,
            };
            let need_add = make_bin_bool(BinOp::Or, f_not_in_repr, frepr_not_sub, span);
            let cond = wrap_nullable_guard(nullable, f_expr, need_add, span);
            let new_repr = TypedExpr {
                kind: TypedExprKind::Binary {
                    op: BinOp::Add,
                    left: Box::new(plus_f),
                    right: Box::new(f_repr),
                },
                ty: repr_ty.clone(),
                span,
            };
            out.push(make_guarded_repr_add(&field_lhs, cond, new_repr, span));
        } else if let Some(nullable) = is_other_ref_ty(&fld.ty, ctx) {
            let cond = wrap_nullable_guard(nullable, f_expr, f_not_in_repr, span);
            out.push(make_guarded_repr_add(&field_lhs, cond, plus_f, span));
        }
    }
    out
}

fn resolve_subset_constraints(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for ps in &pending.subsets {
        let Some(TypeSynonymRhs::Subset {
            constraint,
            witness,
            ..
        }) = &ps.decl.rhs
        else {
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
                ty: sub.base.clone(),
                is_ghost: false,
                is_mutable: false,
            },
        );
        let r_constraint = resolve_expr(ctx, &mut scope, constraint, Some(&Ty::Bool));
        let r_witness = match witness.as_ref() {
            Some(bayleaf_syntax::Witness::Star) => crate::model::hir::TypedWitness::Star,
            Some(bayleaf_syntax::Witness::Expr { expr: w_expr, .. }) => {
                let rw = resolve_expr(ctx, &mut scope, w_expr, Some(&sub.base));
                let _ = ctx.unifier.unify(&sub.base, &rw.ty);
                crate::model::hir::TypedWitness::Expr(rw)
            }
            None => crate::model::hir::TypedWitness::Default,
        };
        let resolved_base = ctx.unifier.resolve(&sub.base);
        let _ = ctx.unifier.unify(&sub.base, &resolved_base);
        if let Some(target) = ctx.program.subsets.iter_mut().find(|s| s.id == ps.id) {
            target.base = resolved_base.clone();
            target.binder.ty = resolved_base;
            target.constraint = r_constraint;
            target.witness = r_witness;
        }
    }
}

fn resolve_newtype_constraints(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for pn in &pending.newtypes {
        let Some(nt) = ctx.newtype(pn.id).cloned() else {
            continue;
        };
        let mut scope = LocalScope::new(pn.mod_idx, pn.decl.span.file, false);
        scope.in_ghost_or_spec = true;
        scope.type_params.clone_from(&pn.type_param_map);
        if let Some(binder) = &nt.binder {
            scope.insert(
                binder.name.clone(),
                LocalBinding {
                    id: binder.id,
                    ty: nt.base.clone(),
                    is_ghost: false,
                    is_mutable: false,
                },
            );
        }
        let r_constraint = pn
            .decl
            .constraint
            .as_ref()
            .map(|c| resolve_expr(ctx, &mut scope, c, Some(&Ty::Bool)));
        let r_witness = match &pn.decl.witness {
            Some(bayleaf_syntax::Witness::Star) => crate::model::hir::TypedWitness::Star,
            Some(bayleaf_syntax::Witness::Expr { expr: w_expr, .. }) => {
                let rw = resolve_expr(ctx, &mut scope, w_expr, Some(&nt.base));
                let _ = ctx.unifier.unify(&nt.base, &rw.ty);
                crate::model::hir::TypedWitness::Expr(rw)
            }
            None => crate::model::hir::TypedWitness::Default,
        };
        let unresolved_base = pn.decl.base.is_none()
            && !pn.decl.is_refining
            && !ctx.included_files.contains(&pn.decl.span.file)
            && matches!(
                ctx.unifier.resolve(&nt.base),
                Ty::Proxy(id) if !ctx.unifier.is_numeric_proxy(id)
            );
        if unresolved_base {
            ctx.error(
                pn.decl.span,
                format!(
                    "base type of newtype '{}' is not fully determined; add an explicit type for bound variable",
                    nt.name
                ),
            );
        }
        let resolved_base = match ctx.unifier.resolve(&nt.base) {
            Ty::Proxy(_) => Ty::Int,
            other => other,
        };
        let _ = ctx.unifier.unify(&nt.base, &resolved_base);
        if let Some(target) = ctx.program.newtypes.iter_mut().find(|n| n.id == pn.id) {
            target.base = resolved_base.clone();
            if let Some(ref mut b) = target.binder {
                b.ty = resolved_base.clone();
            }
            if let Some(rc) = r_constraint {
                target.constraint = Some(rc);
            }
            target.witness = r_witness;
        }
        ctx.modules[pn.mod_idx].types.insert(
            pn.decl.name.name.clone(),
            TypeDef::Newtype {
                id: pn.id,
                name: pn.decl.name.name.clone(),
                base: resolved_base,
            },
        );
    }
}

pub(crate) fn owner_self_ty_public(program: &ResolvedProgram, owner: DefId) -> Option<Ty> {
    if let Some(cl) = program.classes.iter().find(|c| c.id == owner) {
        let args = cl
            .type_params
            .iter()
            .map(|tp| Ty::TypeParam {
                id: tp.id,
                name: tp.name.clone(),
            })
            .collect();
        return Some(Ty::Class {
            id: cl.id,
            name: cl.name.clone(),
            args,
            nullable: false,
        });
    }
    if let Some(tr) = program.traits.iter().find(|t| t.id == owner) {
        let args = tr
            .type_params
            .iter()
            .map(|tp| Ty::TypeParam {
                id: tp.id,
                name: tp.name.clone(),
            })
            .collect();
        return Some(Ty::Trait {
            id: tr.id,
            name: tr.name.clone(),
            args,
            nullable: false,
        });
    }
    None
}

fn owner_type_info(ctx: &ResolverCtx, owner: DefId) -> Option<(Vec<TypeParamHir>, Ty)> {
    if let Some(dt) = ctx.datatype(owner) {
        let args = dt
            .type_params
            .iter()
            .map(|tp| Ty::TypeParam {
                id: tp.id,
                name: tp.name.clone(),
            })
            .collect();
        return Some((
            dt.type_params.clone(),
            Ty::Datatype {
                id: dt.id,
                name: dt.name.clone(),
                args,
            },
        ));
    }
    if let Some(cl) = ctx.class_decl(owner) {
        let args = cl
            .type_params
            .iter()
            .map(|tp| Ty::TypeParam {
                id: tp.id,
                name: tp.name.clone(),
            })
            .collect();
        return Some((
            cl.type_params.clone(),
            Ty::Class {
                id: cl.id,
                name: cl.name.clone(),
                args,
                nullable: false,
            },
        ));
    }
    if let Some(tr) = ctx.trait_decl(owner) {
        let args = tr
            .type_params
            .iter()
            .map(|tp| Ty::TypeParam {
                id: tp.id,
                name: tp.name.clone(),
            })
            .collect();
        return Some((
            tr.type_params.clone(),
            Ty::Trait {
                id: tr.id,
                name: tr.name.clone(),
                args,
                nullable: false,
            },
        ));
    }
    if let Some(nt) = ctx.newtype(owner) {
        return Some((
            Vec::new(),
            Ty::Newtype {
                id: nt.id,
                name: nt.name.clone(),
                base: Box::new(nt.base.clone()),
            },
        ));
    }
    ctx.opaque(owner).map(|op| {
        let args = op
            .type_params
            .iter()
            .map(|tp| Ty::TypeParam {
                id: tp.id,
                name: tp.name.clone(),
            })
            .collect();
        (
            op.type_params.clone(),
            Ty::Opaque {
                id: op.id,
                name: op.name.clone(),
                args,
            },
        )
    })
}

fn resolve_const_inits(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for pc in &pending.consts {
        let Some(init) = &pc.decl.init else {
            continue;
        };
        let Some(c_hir) = ctx.const_decl(pc.id).cloned() else {
            continue;
        };
        let mut scope = LocalScope::new(pc.mod_idx, pc.decl.span.file, c_hir.is_included);
        if let Some(owner) = c_hir.enclosing_type
            && let Some((tps, this_ty)) = owner_type_info(ctx, owner)
        {
            for tp in tps {
                scope.type_params.insert(tp.name, tp.id);
            }
            scope.enclosing_datatype = Some(owner);
            if !c_hir.is_static {
                scope.this_binding = Some((this_ty, pc.decl.span));
            }
        }
        let r_init = resolve_expr(ctx, &mut scope, init, Some(&c_hir.ty));
        let final_ty = ctx.unifier.resolve(&r_init.ty);
        if let Some(target) = ctx.program.consts.iter_mut().find(|c| c.id == pc.id) {
            target.ty = final_ty;
            target.init = Some(r_init);
        }
    }
}

fn resolve_datatype_param_defaults(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for pdt in &pending.datatypes {
        let Some(dt) = ctx.datatype(pdt.id).cloned() else {
            continue;
        };
        let is_included = ctx.included_files.contains(&pdt.decl.span.file);
        for (ci, ctor) in pdt.decl.ctors.iter().enumerate() {
            let Some(ctor_hir) = dt.ctors.get(ci) else {
                continue;
            };
            for (pi, param) in ctor.params.iter().enumerate() {
                let Some(def_ast) = &param.default else {
                    continue;
                };
                let Some(p_hir) = ctor_hir.params.get(pi) else {
                    continue;
                };
                let mut scope = LocalScope::new(pdt.mod_idx, pdt.decl.span.file, is_included);
                scope.enclosing_datatype = Some(pdt.id);
                scope.in_ghost_or_spec = true;
                for tp in &dt.type_params {
                    scope.type_params.insert(tp.name.clone(), tp.id);
                }
                for (j, sib) in ctor_hir.params.iter().enumerate() {
                    if j == pi {
                        continue;
                    }
                    scope.insert(
                        sib.name.clone(),
                        LocalBinding {
                            id: sib.id,
                            ty: sib.ty.clone(),
                            is_ghost: sib.is_ghost,
                            is_mutable: false,
                        },
                    );
                }
                let def_hir = resolve_expr(ctx, &mut scope, def_ast, Some(&p_hir.ty));
                if let Some(target_dt) = ctx.program.datatypes.iter_mut().find(|d| d.id == pdt.id)
                    && let Some(tc) = target_dt.ctors.get_mut(ci)
                    && let Some(tp) = tc.params.get_mut(pi)
                {
                    tp.default = Some(Box::new(def_hir));
                }
            }
        }
    }
}

fn resolve_param_defaults(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    resolve_datatype_param_defaults(ctx, pending);
    for pf in &pending.functions {
        let Some(f) = ctx.function(pf.id).cloned() else {
            continue;
        };
        for (pi, param) in pf.decl.params.iter().enumerate() {
            let Some(def_ast) = &param.default else {
                continue;
            };
            let Some(p_hir) = f.params.get(pi) else {
                continue;
            };
            let sib_params: Vec<VarDeclHir> = f
                .params
                .iter()
                .enumerate()
                .filter(|(j, _)| *j != pi)
                .map(|(_, p)| p.clone())
                .collect();
            let mut scope = make_local_scope_for_callable(
                ctx,
                pf.mod_idx,
                f.file_id,
                f.is_included,
                &f.type_params,
                f.this_param.as_ref(),
                &sib_params,
                &[],
                pf.enclosing_datatype,
            );
            scope.in_ghost_or_spec = true;
            let def_hir = resolve_expr(ctx, &mut scope, def_ast, Some(&p_hir.ty));
            if let Some(target_f) = ctx.function_mut(pf.id)
                && let Some(tp) = target_f.params.get_mut(pi)
            {
                tp.default = Some(Box::new(def_hir));
            }
        }
    }
    for pm in &pending.methods {
        let Some(m) = ctx.method(pm.id).cloned() else {
            continue;
        };
        for (pi, param) in pm.decl.params.iter().enumerate() {
            let Some(def_ast) = &param.default else {
                continue;
            };
            let Some(p_hir) = m.params.get(pi) else {
                continue;
            };
            let sib_params: Vec<VarDeclHir> = m
                .params
                .iter()
                .enumerate()
                .filter(|(j, _)| *j != pi)
                .map(|(_, p)| p.clone())
                .collect();
            let mut scope = make_local_scope_for_callable(
                ctx,
                pm.mod_idx,
                m.file_id,
                m.is_included,
                &m.type_params,
                m.this_param.as_ref(),
                &sib_params,
                &[],
                pm.enclosing_datatype,
            );
            scope.in_ghost_or_spec = p_hir.is_ghost
                || matches!(
                    m.kind,
                    MethodKind::Lemma
                        | MethodKind::LeastLemma
                        | MethodKind::GreatestLemma
                        | MethodKind::TwostateLemma
                );
            let def_hir = resolve_expr(ctx, &mut scope, def_ast, Some(&p_hir.ty));
            if let Some(target_m) = ctx.method_mut(pm.id)
                && let Some(tp) = target_m.params.get_mut(pi)
            {
                tp.default = Some(Box::new(def_hir));
            }
        }
    }
}

fn resolve_function_bodies(
    ctx: &mut ResolverCtx,
    pending: &PendingUnits,
    autocontracts: &HashSet<DefId>,
) {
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
        let mut fn_k_param = None;
        if matches!(
            f.kind,
            bayleaf_syntax::FunctionKind::LeastPredicate
                | bayleaf_syntax::FunctionKind::GreatestPredicate
        ) {
            let k_ty = pf.decl.k_type.as_ref().map_or(Ty::Ordinal, |kt| {
                resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, kt)
            });
            let k_id = ctx.alloc_local();
            fn_k_param = Some(k_id);
            scope.insert(
                "_k".to_owned(),
                LocalBinding {
                    id: k_id,
                    ty: k_ty,
                    is_ghost: true,
                    is_mutable: false,
                },
            );
        }

        let prev_ghost = scope.in_ghost_or_spec;
        scope.in_ghost_or_spec = true;
        let (mut requires, ensures, mut decreases, has_explicit_decreases) =
            resolve_specs(ctx, &mut scope, &pf.decl.specs, Some(&f.return_ty));
        let (mut reads, reads_star) = resolve_reads_clauses(ctx, &mut scope, &pf.decl.specs);
        let mut body = pf
            .decl
            .body
            .as_ref()
            .map(|b| resolve_expr(ctx, &mut scope, b, Some(&f.return_ty)));
        apply_autocontracts_to_fn(
            ctx,
            &scope,
            autocontracts,
            pf,
            &f.name,
            f.is_static,
            reads_star,
            has_explicit_decreases,
            &mut requires,
            &mut reads,
            &mut decreases,
            &mut body,
        );
        scope.in_ghost_or_spec = prev_ghost;

        let by_method = pf.decl.by_method.as_ref().map(|blk| {
            if f.return_var.is_none() {
                let id = ctx.alloc_local();
                scope.return_vars.push(LocalBinding {
                    id,
                    ty: f.return_ty.clone(),
                    is_ghost: false,
                    is_mutable: true,
                });
            }
            resolve_block(ctx, &mut scope, blk)
        });

        if let Some(target) = ctx.function_mut(pf.id) {
            target.k_param = fn_k_param;
            target.requires = requires;
            target.ensures = ensures;
            target.reads = reads;
            target.reads_star = reads_star;
            target.decreases = decreases;
            target.has_explicit_decreases = has_explicit_decreases;
            target.body = body;
            target.by_method = by_method;
        }
        generalize_fn_signature_proxies(ctx, pf.id);
    }
}

fn collect_free_non_numeric_proxies(ctx: &ResolverCtx, ty: &Ty, out: &mut Vec<u32>) {
    let resolved = ctx.unifier.resolve(ty);
    match resolved {
        Ty::Proxy(id) => {
            if !ctx.unifier.is_numeric_proxy(id) && !out.contains(&id) {
                out.push(id);
            }
        }
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) => {
            collect_free_non_numeric_proxies(ctx, &t, out);
        }
        Ty::Map(k, v) | Ty::IMap(k, v) => {
            collect_free_non_numeric_proxies(ctx, &k, out);
            collect_free_non_numeric_proxies(ctx, &v, out);
        }
        Ty::Tuple(ts) => {
            for t in ts {
                collect_free_non_numeric_proxies(ctx, &t, out);
            }
        }
        Ty::Arrow { params, ret, .. } => {
            for p in params {
                collect_free_non_numeric_proxies(ctx, &p, out);
            }
            collect_free_non_numeric_proxies(ctx, &ret, out);
        }
        Ty::Array { elem, .. } => collect_free_non_numeric_proxies(ctx, &elem, out),
        Ty::Datatype { args, .. }
        | Ty::Class { args, .. }
        | Ty::Trait { args, .. }
        | Ty::Subset { args, .. }
        | Ty::Opaque { args, .. } => {
            for a in args {
                collect_free_non_numeric_proxies(ctx, &a, out);
            }
        }
        _ => {}
    }
}

fn generalize_fn_signature_proxies(ctx: &mut ResolverCtx, fid: DefId) {
    let Some((params, ret)) = ctx
        .function(fid)
        .map(|f| (f.params.clone(), f.return_ty.clone()))
    else {
        return;
    };
    let mut free = Vec::new();
    for p in &params {
        collect_free_non_numeric_proxies(ctx, &p.ty, &mut free);
    }
    collect_free_non_numeric_proxies(ctx, &ret, &mut free);
    if free.is_empty() {
        return;
    }
    let mut added_tps = Vec::with_capacity(free.len());
    for pid in free {
        let tp_id = ctx.alloc_type_param();
        let name = format!("_T{pid}");
        let tp_ty = Ty::TypeParam {
            id: tp_id,
            name: name.clone(),
        };
        if ctx.unifier.unify(&Ty::Proxy(pid), &tp_ty) {
            added_tps.push(TypeParamHir {
                id: tp_id,
                name,
                is_no_ref: false,
                is_auto_init: false,
            });
        }
    }
    if added_tps.is_empty() {
        return;
    }
    let resolved_params: Vec<Ty> = params.iter().map(|p| ctx.unifier.resolve(&p.ty)).collect();
    let resolved_ret = ctx.unifier.resolve(&ret);
    if let Some(f) = ctx.function_mut(fid) {
        f.type_params.extend(added_tps);
        for (p, nt) in f.params.iter_mut().zip(resolved_params) {
            p.ty = nt;
        }
        f.return_ty = resolved_ret.clone();
        if let Some(ref mut rv) = f.return_var {
            rv.ty = resolved_ret;
        }
    }
}

fn resolve_method_bodies(
    ctx: &mut ResolverCtx,
    pending: &PendingUnits,
    autocontracts: &HashSet<DefId>,
) {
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
        scope.in_method = true;
        scope.current_method_id = Some(pm.id);

        let prev_ghost = scope.in_ghost_or_spec;
        if matches!(
            m.kind,
            MethodKind::Lemma
                | MethodKind::LeastLemma
                | MethodKind::GreatestLemma
                | MethodKind::TwostateLemma
        ) {
            scope.in_ghost_or_spec = true;
        }
        let mut m_k_param = None;
        if matches!(m.kind, MethodKind::LeastLemma | MethodKind::GreatestLemma) {
            let k_ty = pm.decl.k_type.as_ref().map_or(Ty::Ordinal, |kt| {
                resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, kt)
            });
            let k_id = ctx.alloc_local();
            m_k_param = Some(k_id);
            scope.insert(
                "_k".to_owned(),
                LocalBinding {
                    id: k_id,
                    ty: k_ty,
                    is_ghost: true,
                    is_mutable: false,
                },
            );
        }
        let (requires, ensures, decreases, has_explicit_decreases) =
            resolve_specs(ctx, &mut scope, &pm.decl.specs, None);
        let has_explicit_reads = pm
            .decl
            .specs
            .iter()
            .any(|sp| matches!(sp, SpecClause::Reads { .. }));
        let (reads, reads_star) = resolve_reads_clauses(ctx, &mut scope, &pm.decl.specs);
        let modifies = resolve_modifies_clauses(ctx, &mut scope, &pm.decl.specs);

        let body = pm
            .decl
            .body
            .as_ref()
            .map(|blk| resolve_block(ctx, &mut scope, blk));
        scope.in_ghost_or_spec = prev_ghost;

        if let Some(target) = ctx.method_mut(pm.id) {
            target.k_param = m_k_param;
            target.requires = requires;
            target.ensures = ensures;
            target.reads = reads;
            target.has_explicit_reads = has_explicit_reads;
            target.reads_star = reads_star;
            target.modifies = modifies;
            target.decreases = decreases;
            target.has_explicit_decreases = has_explicit_decreases;
            target.body = body;
        }
    }
    apply_autocontracts_to_methods(ctx, pending, autocontracts);
}

fn expr_contains_alloc(expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::NewObject { .. } | TypedExprKind::NewArray { .. } => true,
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
        | TypedExprKind::Allocated(e) => expr_contains_alloc(e),
        TypedExprKind::Binary { left, right, .. } => {
            expr_contains_alloc(left) || expr_contains_alloc(right)
        }
        TypedExprKind::ChainedRel { first, ops } => {
            expr_contains_alloc(first) || ops.iter().any(|(_, r)| expr_contains_alloc(r))
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. } => xs.iter().any(expr_contains_alloc),
        TypedExprKind::SeqComprehension { len, init } => {
            expr_contains_alloc(len) || expr_contains_alloc(init)
        }
        TypedExprKind::MapDisplay { entries, .. } => entries
            .iter()
            .any(|(k, v)| expr_contains_alloc(k) || expr_contains_alloc(v)),
        TypedExprKind::FunctionCall { receiver, args, .. } => {
            receiver.as_deref().is_some_and(expr_contains_alloc)
                || args.iter().any(expr_contains_alloc)
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            expr_contains_alloc(callee) || args.iter().any(expr_contains_alloc)
        }
        TypedExprKind::Index { receiver, indices } => {
            expr_contains_alloc(receiver) || indices.iter().any(expr_contains_alloc)
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            expr_contains_alloc(receiver)
                || start.as_deref().is_some_and(expr_contains_alloc)
                || end.as_deref().is_some_and(expr_contains_alloc)
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_contains_alloc(cond)
                || expr_contains_alloc(then_branch)
                || expr_contains_alloc(else_branch)
        }
        TypedExprKind::Let { rhs, body, .. } => {
            rhs.iter().any(expr_contains_alloc) || expr_contains_alloc(body)
        }
        TypedExprKind::Match { scrutinee, cases } => {
            expr_contains_alloc(scrutinee) || cases.iter().any(|c| expr_contains_alloc(&c.body))
        }
        TypedExprKind::StmtExpr { stmt, expr } => {
            stmt_is_mutating(stmt, &HashSet::new()) || expr_contains_alloc(expr)
        }
        _ => false,
    }
}

fn stmt_is_mutating(stmt: &TypedStmt, read_only: &HashSet<DefId>) -> bool {
    match &stmt.kind {
        TypedStmtKind::Block(xs) | TypedStmtKind::Opaque { body: xs, .. } => {
            xs.iter().any(|s| stmt_is_mutating(s, read_only))
        }
        TypedStmtKind::VarDecl {
            init: Some(TypedVarInit::Assign(rhs)),
            ..
        } => rhs
            .iter()
            .any(|r| matches!(r, TypedAssignRhs::Expr(e) if expr_contains_alloc(e))),
        TypedStmtKind::VarDecl {
            init: Some(TypedVarInit::SuchThat { predicate, .. }),
            ..
        } => expr_contains_alloc(predicate),
        TypedStmtKind::Assign { lhs, rhs } => {
            lhs.iter().any(|l| {
                matches!(
                    l,
                    TypedAssignLhs::Field { .. } | TypedAssignLhs::Index { .. }
                )
            }) || rhs
                .iter()
                .any(|r| matches!(r, TypedAssignRhs::Expr(e) if expr_contains_alloc(e)))
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            lhs.iter().any(|l| {
                matches!(
                    l,
                    TypedAssignLhs::Field { .. } | TypedAssignLhs::Index { .. }
                )
            }) || expr_contains_alloc(predicate)
        }
        TypedStmtKind::MethodCall {
            method,
            receiver,
            args,
            outs,
            ..
        } => {
            !read_only.contains(method)
                || outs.iter().any(|l| {
                    matches!(
                        l,
                        TypedAssignLhs::Field { .. } | TypedAssignLhs::Index { .. }
                    )
                })
                || receiver.as_ref().is_some_and(expr_contains_alloc)
                || args.iter().any(expr_contains_alloc)
        }
        TypedStmtKind::ExprStmt(e) => expr_contains_alloc(e),
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            cond.as_ref().is_some_and(expr_contains_alloc)
                || then_branch.iter().any(|s| stmt_is_mutating(s, read_only))
                || else_branch
                    .as_deref()
                    .is_some_and(|s| stmt_is_mutating(s, read_only))
        }
        TypedStmtKind::IfCase { cases } => cases.iter().any(|(c, body, _)| {
            expr_contains_alloc(c) || body.iter().any(|s| stmt_is_mutating(s, read_only))
        }),
        TypedStmtKind::While { body, .. } | TypedStmtKind::For { body, .. } => body
            .as_ref()
            .is_some_and(|xs| xs.iter().any(|s| stmt_is_mutating(s, read_only))),
        TypedStmtKind::Match { cases, .. } => cases
            .iter()
            .any(|c| c.body.iter().any(|s| stmt_is_mutating(s, read_only))),
        TypedStmtKind::Label { stmt: inner, .. } => stmt_is_mutating(inner, read_only),
        TypedStmtKind::Forall { body, .. } => body
            .as_ref()
            .is_some_and(|xs| xs.iter().any(|s| stmt_is_mutating(s, read_only))),
        _ => false,
    }
}

fn insert_repr_maintenance_in_block(stmts: &mut Vec<TypedStmt>, maintenance: &[TypedStmt]) {
    if maintenance.is_empty() {
        return;
    }
    let mut out = Vec::with_capacity(stmts.len());
    for mut st in std::mem::take(stmts) {
        match &mut st.kind {
            TypedStmtKind::Return { .. } => {
                out.extend(maintenance.iter().cloned());
                out.push(st);
            }
            TypedStmtKind::Block(xs)
            | TypedStmtKind::Opaque { body: xs, .. }
            | TypedStmtKind::While { body: Some(xs), .. }
            | TypedStmtKind::For { body: Some(xs), .. } => {
                insert_repr_maintenance_in_block(xs, maintenance);
                out.push(st);
            }
            TypedStmtKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                insert_repr_maintenance_in_block(then_branch, maintenance);
                if let Some(eb) = else_branch {
                    if matches!(eb.kind, TypedStmtKind::Return { .. }) {
                        let ret_stmt = (**eb).clone();
                        let mut blk = maintenance.to_vec();
                        blk.push(ret_stmt.clone());
                        **eb = TypedStmt {
                            kind: TypedStmtKind::Block(blk),
                            span: ret_stmt.span,
                        };
                    } else {
                        let mut tmp = vec![(**eb).clone()];
                        insert_repr_maintenance_in_block(&mut tmp, maintenance);
                        if tmp.len() == 1 {
                            **eb = tmp.into_iter().next().expect("len 1");
                        } else {
                            let span = eb.span;
                            **eb = TypedStmt {
                                kind: TypedStmtKind::Block(tmp),
                                span,
                            };
                        }
                    }
                }
                out.push(st);
            }
            TypedStmtKind::IfCase { cases } => {
                for (_, body, _) in cases {
                    insert_repr_maintenance_in_block(body, maintenance);
                }
                out.push(st);
            }
            TypedStmtKind::Match { cases, .. } => {
                for c in cases {
                    insert_repr_maintenance_in_block(&mut c.body, maintenance);
                }
                out.push(st);
            }
            TypedStmtKind::Label { stmt: inner, .. } => {
                let mut tmp = vec![(**inner).clone()];
                insert_repr_maintenance_in_block(&mut tmp, maintenance);
                if tmp.len() == 1 {
                    **inner = tmp.into_iter().next().expect("len 1");
                } else {
                    let span = inner.span;
                    **inner = TypedStmt {
                        kind: TypedStmtKind::Block(tmp),
                        span,
                    };
                }
                out.push(st);
            }
            _ => out.push(st),
        }
    }
    *stmts = out;
}

fn apply_autocontracts_to_methods(
    ctx: &mut ResolverCtx,
    pending: &PendingUnits,
    autocontracts: &HashSet<DefId>,
) {
    let mut read_only: HashSet<DefId> = pending
        .methods
        .iter()
        .filter_map(|pm| {
            let m = ctx.method(pm.id)?;
            (!m.is_static
                && m.kind == MethodKind::Method
                && m.body.is_some()
                && m.modifies.is_empty()
                && matches!(
                    pm.enclosing_datatype,
                    Some(owner) if autocontracts.contains(&owner)
                ))
            .then_some(pm.id)
        })
        .collect();
    loop {
        let mut to_remove = Vec::new();
        for &mid in &read_only {
            let Some(m) = ctx.method(mid) else {
                continue;
            };
            if let Some(body) = &m.body
                && body.iter().any(|s| stmt_is_mutating(s, &read_only))
            {
                to_remove.push(mid);
            }
        }
        if to_remove.is_empty() {
            break;
        }
        for mid in to_remove {
            read_only.remove(&mid);
        }
    }

    for pm in &pending.methods {
        apply_autocontracts_to_one_method(ctx, autocontracts, &read_only, pm);
    }
}

#[allow(clippy::too_many_arguments)]
fn apply_autocontracts_to_fn(
    ctx: &ResolverCtx,
    scope: &LocalScope,
    autocontracts: &HashSet<DefId>,
    pf: &crate::passes::decl_resolve::PendingFunction,
    fn_name: &str,
    is_static: bool,
    reads_star: bool,
    has_explicit_decreases: bool,
    requires: &mut Vec<SpecClauseHir>,
    reads: &mut Vec<TypedExpr>,
    decreases: &mut Vec<TypedDecreases>,
    body: &mut Option<TypedExpr>,
) {
    if is_static || has_autocontracts_false(&pf.decl.attrs) {
        return;
    }
    let Some(owner) = pf.enclosing_datatype else {
        return;
    };
    if !autocontracts.contains(&owner) {
        return;
    }
    let span = pf.decl.span;
    if !reads_star
        && reads.is_empty()
        && let Some(frames) = synthesized_autocontract_frame(ctx, scope, owner, span)
    {
        *reads = frames;
    }
    let Some((this_ty, _)) = scope.this_binding.as_ref() else {
        return;
    };
    if fn_name == "Valid" {
        if !has_explicit_decreases && decreases.is_empty() {
            let (_, this_repr) = make_this_and_repr(ctx, this_ty, owner, span);
            *decreases = vec![TypedDecreases::Expr(this_repr)];
        }
        if let Some(user_body) = body.take() {
            let prefix = build_autocontracts_valid_prefix(ctx, autocontracts, owner, this_ty, span);
            *body = Some(make_bin_bool(BinOp::And, prefix, user_body, span));
        }
    } else if fn_name != "Valid'"
        && let Some(valid_id) = find_owner_valid_fn(ctx, owner)
    {
        let (this_expr, _) = make_this_and_repr(ctx, this_ty, owner, span);
        requires.insert(
            0,
            SpecClauseHir {
                kind: SpecKind::Requires,
                label: None,
                is_free: false,
                expr: make_valid_call_expr(valid_id, this_expr, span),
                span,
            },
        );
    }
}

fn append_repr_maintenance_to_body(stmts: &mut Vec<TypedStmt>, maintenance: &[TypedStmt]) {
    insert_repr_maintenance_in_block(stmts, maintenance);
    if !matches!(
        stmts.last().map(|s| &s.kind),
        Some(TypedStmtKind::Return { .. })
    ) {
        stmts.extend(maintenance.iter().cloned());
    }
}

fn make_fresh_clause(expr: TypedExpr, span: Span) -> SpecClauseHir {
    SpecClauseHir {
        kind: SpecKind::Ensures,
        label: None,
        is_free: false,
        expr: TypedExpr {
            kind: TypedExprKind::Fresh {
                at_label: None,
                expr: Box::new(expr),
            },
            ty: Ty::Bool,
            span,
        },
        span,
    }
}

fn make_valid_spec(
    kind: SpecKind,
    valid_id: DefId,
    this_expr: TypedExpr,
    span: Span,
) -> SpecClauseHir {
    SpecClauseHir {
        kind,
        label: None,
        is_free: false,
        expr: make_valid_call_expr(valid_id, this_expr, span),
        span,
    }
}

fn apply_autocontracts_to_one_method(
    ctx: &mut ResolverCtx,
    autocontracts: &HashSet<DefId>,
    read_only: &HashSet<DefId>,
    pm: &crate::passes::decl_resolve::PendingMethod,
) {
    if pm.decl.is_ghost || has_autocontracts_false(&pm.decl.attrs) {
        return;
    }
    let Some(owner) = pm.enclosing_datatype else {
        return;
    };
    if !autocontracts.contains(&owner) {
        return;
    }
    let Some(m) = ctx.method(pm.id).cloned() else {
        return;
    };
    if m.is_static
        || !matches!(m.kind, MethodKind::Method | MethodKind::Constructor)
        || m.name == "Valid"
    {
        return;
    }
    let Some(this_tp) = &m.this_param else {
        return;
    };
    let Some(valid_id) = find_owner_valid_fn(ctx, owner) else {
        return;
    };
    let span = pm.decl.span;
    let (this_expr, this_repr) = make_this_and_repr(ctx, &this_tp.ty, owner, span);
    let valid_req_clause = make_valid_spec(SpecKind::Requires, valid_id, this_expr.clone(), span);
    let valid_ens_clause = make_valid_spec(SpecKind::Ensures, valid_id, this_expr.clone(), span);
    let maintenance =
        build_autocontracts_repr_maintenance(ctx, autocontracts, owner, &this_tp.ty, span);

    if m.kind == MethodKind::Constructor {
        let fresh_repr = make_fresh_clause(this_repr.clone(), span);
        let init_repr = TypedStmt {
            kind: TypedStmtKind::Assign {
                lhs: vec![TypedAssignLhs::Field {
                    receiver: Box::new(this_expr.clone()),
                    owner: Some(owner),
                    field: "Repr".to_owned(),
                    ty: this_repr.ty.clone(),
                    span,
                }],
                rhs: vec![TypedAssignRhs::Expr(TypedExpr {
                    kind: TypedExprKind::SetDisplay {
                        is_iset: false,
                        elems: vec![this_expr],
                    },
                    ty: this_repr.ty,
                    span,
                })],
            },
            span,
        };
        if let Some(target) = ctx.method_mut(pm.id) {
            target.ensures.push(valid_ens_clause);
            target.ensures.push(fresh_repr);
            if let Some(stmts) = &mut target.body {
                append_repr_maintenance_to_body(stmts, &maintenance);
                stmts.insert(0, init_repr);
            }
        }
    } else {
        let old_repr = TypedExpr {
            kind: TypedExprKind::Old {
                at_label: None,
                expr: Box::new(this_repr.clone()),
            },
            ty: this_repr.ty.clone(),
            span,
        };
        let repr_diff = TypedExpr {
            kind: TypedExprKind::Binary {
                op: BinOp::Sub,
                left: Box::new(this_repr.clone()),
                right: Box::new(old_repr),
            },
            ty: this_repr.ty.clone(),
            span,
        };
        let fresh_new_repr = make_fresh_clause(repr_diff, span);
        if let Some(target) = ctx.method_mut(pm.id) {
            target.requires.insert(0, valid_req_clause);
            if !read_only.contains(&pm.id) {
                if target.modifies.is_empty() {
                    target.modifies = vec![this_repr];
                }
                target.ensures.push(valid_ens_clause);
                target.ensures.push(fresh_new_repr);
                if let Some(stmts) = &mut target.body {
                    append_repr_maintenance_to_body(stmts, &maintenance);
                }
            }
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
    let prev_ghost = scope.in_ghost_or_spec;
    scope.in_ghost_or_spec = true;

    for sp in specs {
        match sp {
            SpecClause::Requires {
                is_free,
                label,
                expr,
                span,
                ..
            } => {
                let prev_req = scope.in_requires;
                scope.in_requires = true;
                let re = resolve_expr(ctx, scope, expr, Some(&Ty::Bool));
                scope.in_requires = prev_req;
                if let Some(l) = label {
                    scope.assert_labels.insert(l.name.clone());
                }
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

    scope.in_ghost_or_spec = prev_ghost;
    (requires, ensures, decreases, has_explicit_decreases)
}

#[must_use]
pub fn resolve_reads_clauses(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    specs: &[SpecClause],
) -> (Vec<TypedExpr>, bool) {
    let mut reads = Vec::new();
    let mut reads_star = false;
    let prev_ghost = scope.in_ghost_or_spec;
    scope.in_ghost_or_spec = true;
    for sp in specs {
        if let SpecClause::Reads { frames, .. } = sp {
            for fr in frames {
                match fr {
                    FrameExpr::Expr(e) => {
                        let re = resolve_expr(ctx, scope, e, None);
                        let resolved_ty = ctx.unifier.resolve(&re.ty);
                        if matches!(
                            resolved_ty.unwrap_newtype_and_subset_base(),
                            Ty::Arrow { .. }
                        ) {
                            bind_arrow_read_elem_proxies(ctx, &resolved_ty);
                        }
                        reads.push(re);
                    }
                    FrameExpr::Star(_) => reads_star = true,
                    FrameExpr::Backtick(id) => {
                        if let Some((this_ty, _)) = &scope.this_binding {
                            reads.push(TypedExpr {
                                kind: TypedExprKind::This,
                                ty: this_ty.clone(),
                                span: id.span,
                            });
                        }
                    }
                }
            }
        }
    }
    scope.in_ghost_or_spec = prev_ghost;
    (reads, reads_star)
}

fn bind_arrow_read_elem_proxies(ctx: &mut ResolverCtx, ty: &Ty) {
    if let Ty::Arrow { ret, .. } = ty.unwrap_newtype_and_subset_base() {
        let base = ret.unwrap_newtype_and_subset_base();
        let elem = match base {
            Ty::Set(e) | Ty::ISet(e) | Ty::Seq(e) | Ty::MultiSet(e) => Some(e.as_ref()),
            _ => None,
        };
        if let Some(e) = elem
            && matches!(ctx.unifier.resolve(e), Ty::Proxy(_))
        {
            let _ = ctx.unifier.unify(e, &Ty::Object { nullable: true });
        }
    }
}

pub fn resolve_modifies_clauses(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    specs: &[SpecClause],
) -> Vec<TypedExpr> {
    let mut modifies = Vec::new();
    let prev_ghost = scope.in_ghost_or_spec;
    scope.in_ghost_or_spec = true;
    for sp in specs {
        if let SpecClause::Modifies { frames, .. } = sp {
            for fr in frames {
                match fr {
                    FrameExpr::Expr(e) => modifies.push(resolve_expr(ctx, scope, e, None)),
                    FrameExpr::Star(_) | FrameExpr::Backtick(_) => {}
                }
            }
        }
    }
    scope.in_ghost_or_spec = prev_ghost;
    modifies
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
    if !scope.widened_locals.is_empty() {
        apply_widened_local_tys_stmts(&mut out, &scope.widened_locals);
    }
    scope.pop_frame();
    out
}

fn apply_widened_local_tys_lhs(lhs: &mut [TypedAssignLhs], widened: &HashMap<LocalId, Ty>) {
    for l in lhs {
        match l {
            TypedAssignLhs::Local(id, _, ty, _) => {
                if let Some(wt) = widened.get(id) {
                    *ty = wt.clone();
                }
            }
            TypedAssignLhs::Field { receiver, .. } => {
                apply_widened_local_tys_expr(receiver, widened);
            }
            TypedAssignLhs::Index {
                receiver, indices, ..
            } => {
                apply_widened_local_tys_expr(receiver, widened);
                for i in indices {
                    apply_widened_local_tys_expr(i, widened);
                }
            }
        }
    }
}

#[allow(clippy::too_many_lines)]
fn apply_widened_local_tys_expr(expr: &mut TypedExpr, widened: &HashMap<LocalId, Ty>) {
    if let TypedExprKind::Local(id, _) = &expr.kind {
        if let Some(wt) = widened.get(id) {
            expr.ty = wt.clone();
        }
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
        | TypedExprKind::Allocated(e) => apply_widened_local_tys_expr(e, widened),
        TypedExprKind::Binary {
            left: a, right: b, ..
        }
        | TypedExprKind::SeqComprehension { len: a, init: b } => {
            apply_widened_local_tys_expr(a, widened);
            apply_widened_local_tys_expr(b, widened);
        }
        TypedExprKind::StmtExpr { stmt, expr: b } => {
            apply_widened_local_tys_stmts(std::slice::from_mut(stmt.as_mut()), widened);
            apply_widened_local_tys_expr(b, widened);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            apply_widened_local_tys_expr(first, widened);
            for (_, r) in ops {
                apply_widened_local_tys_expr(r, widened);
            }
        }
        TypedExprKind::PrefixEq {
            k: a,
            left: b,
            right: c,
            ..
        }
        | TypedExprKind::IndexUpdate {
            receiver: a,
            index: b,
            value: c,
        }
        | TypedExprKind::If {
            cond: a,
            then_branch: b,
            else_branch: c,
        } => {
            apply_widened_local_tys_expr(a, widened);
            apply_widened_local_tys_expr(b, widened);
            apply_widened_local_tys_expr(c, widened);
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. } => {
            for x in xs {
                apply_widened_local_tys_expr(x, widened);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                apply_widened_local_tys_expr(k, widened);
                apply_widened_local_tys_expr(v, widened);
            }
        }
        TypedExprKind::SetComprehension {
            range,
            term,
            map_val,
            triggers,
            ..
        } => {
            if let Some(r) = range {
                apply_widened_local_tys_expr(r, widened);
            }
            if let Some(t) = term {
                apply_widened_local_tys_expr(t, widened);
            }
            if let Some(v) = map_val {
                apply_widened_local_tys_expr(v, widened);
            }
            for tg in triggers {
                for t in tg {
                    apply_widened_local_tys_expr(t, widened);
                }
            }
        }
        TypedExprKind::FieldRead { receiver, .. } => {
            apply_widened_local_tys_expr(receiver, widened);
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            apply_widened_local_tys_expr(receiver, widened);
            for (_, v) in updates {
                apply_widened_local_tys_expr(v, widened);
            }
        }
        TypedExprKind::FunctionCall {
            receiver,
            prefix_k,
            args,
            ..
        } => {
            if let Some(r) = receiver {
                apply_widened_local_tys_expr(r, widened);
            }
            if let Some(k) = prefix_k {
                apply_widened_local_tys_expr(k, widened);
            }
            for a in args {
                apply_widened_local_tys_expr(a, widened);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args }
        | TypedExprKind::Index {
            receiver: callee,
            indices: args,
        } => {
            apply_widened_local_tys_expr(callee, widened);
            for a in args {
                apply_widened_local_tys_expr(a, widened);
            }
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            apply_widened_local_tys_expr(receiver, widened);
            if let Some(s) = start {
                apply_widened_local_tys_expr(s, widened);
            }
            if let Some(e) = end {
                apply_widened_local_tys_expr(e, widened);
            }
        }
        TypedExprKind::Let { rhs, body, .. } => {
            for r in rhs {
                apply_widened_local_tys_expr(r, widened);
            }
            apply_widened_local_tys_expr(body, widened);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            apply_widened_local_tys_expr(scrutinee, widened);
            for c in cases {
                apply_widened_local_tys_expr(&mut c.body, widened);
            }
        }
        TypedExprKind::Quantifier {
            range,
            body,
            triggers,
            ..
        } => {
            if let Some(r) = range {
                apply_widened_local_tys_expr(r, widened);
            }
            apply_widened_local_tys_expr(body, widened);
            for tg in triggers {
                for t in tg {
                    apply_widened_local_tys_expr(t, widened);
                }
            }
        }
        TypedExprKind::Lambda {
            requires,
            reads,
            body,
            ..
        } => {
            for r in requires {
                apply_widened_local_tys_expr(r, widened);
            }
            for r in reads {
                apply_widened_local_tys_expr(r, widened);
            }
            apply_widened_local_tys_expr(body, widened);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_lines)]
fn apply_widened_local_tys_stmts(stmts: &mut [TypedStmt], widened: &HashMap<LocalId, Ty>) {
    for stmt in stmts {
        match &mut stmt.kind {
            TypedStmtKind::Block(xs) => {
                apply_widened_local_tys_stmts(xs, widened);
            }
            TypedStmtKind::Opaque { ensures, body } => {
                for s in ensures {
                    apply_widened_local_tys_expr(&mut s.expr, widened);
                }
                apply_widened_local_tys_stmts(body, widened);
            }
            TypedStmtKind::VarDecl { vars, init } => {
                for v in vars {
                    if let Some(wt) = widened.get(&v.id) {
                        v.ty = wt.clone();
                    }
                }
                match init {
                    Some(TypedVarInit::Assign(rhs)) => {
                        for r in rhs {
                            if let TypedAssignRhs::Expr(e) = r {
                                apply_widened_local_tys_expr(e, widened);
                            }
                        }
                    }
                    Some(TypedVarInit::SuchThat { predicate, .. }) => {
                        apply_widened_local_tys_expr(predicate, widened);
                    }
                    None => {}
                }
            }
            TypedStmtKind::Assign { lhs, rhs } => {
                apply_widened_local_tys_lhs(lhs, widened);
                for r in rhs {
                    if let TypedAssignRhs::Expr(e) = r {
                        apply_widened_local_tys_expr(e, widened);
                    }
                }
            }
            TypedStmtKind::AssignSuchThat { lhs, predicate } => {
                apply_widened_local_tys_lhs(lhs, widened);
                apply_widened_local_tys_expr(predicate, widened);
            }
            TypedStmtKind::MethodCall {
                receiver,
                prefix_k,
                args,
                outs,
                ..
            } => {
                if let Some(r) = receiver {
                    apply_widened_local_tys_expr(r, widened);
                }
                if let Some(k) = prefix_k {
                    apply_widened_local_tys_expr(k, widened);
                }
                for a in args {
                    apply_widened_local_tys_expr(a, widened);
                }
                apply_widened_local_tys_lhs(outs, widened);
            }
            TypedStmtKind::ExprStmt(e)
            | TypedStmtKind::Assume { expr: e, .. }
            | TypedStmtKind::AssumeWf { expr: e } => {
                apply_widened_local_tys_expr(e, widened);
            }
            TypedStmtKind::Expect { expr, msg } => {
                apply_widened_local_tys_expr(expr, widened);
                if let Some(m) = msg {
                    apply_widened_local_tys_expr(m, widened);
                }
            }
            TypedStmtKind::Assert { expr, by_block, .. } => {
                apply_widened_local_tys_expr(expr, widened);
                if let Some(b) = by_block {
                    apply_widened_local_tys_stmts(b, widened);
                }
            }
            TypedStmtKind::If {
                cond,
                then_branch,
                else_branch,
            } => {
                if let Some(c) = cond {
                    apply_widened_local_tys_expr(c, widened);
                }
                apply_widened_local_tys_stmts(then_branch, widened);
                if let Some(eb) = else_branch {
                    apply_widened_local_tys_stmts(std::slice::from_mut(eb.as_mut()), widened);
                }
            }
            TypedStmtKind::IfCase { cases } => {
                for (c, body, _) in cases {
                    apply_widened_local_tys_expr(c, widened);
                    apply_widened_local_tys_stmts(body, widened);
                }
            }
            TypedStmtKind::While {
                cond,
                invariants,
                modifies,
                body,
                ..
            } => {
                if let Some(c) = cond {
                    apply_widened_local_tys_expr(c, widened);
                }
                for inv in invariants {
                    apply_widened_local_tys_expr(&mut inv.expr, widened);
                }
                for m in modifies {
                    apply_widened_local_tys_expr(m, widened);
                }
                if let Some(b) = body {
                    apply_widened_local_tys_stmts(b, widened);
                }
            }
            TypedStmtKind::For {
                start,
                end,
                invariants,
                modifies,
                body,
                ..
            } => {
                apply_widened_local_tys_expr(start, widened);
                if let Some(e) = end {
                    apply_widened_local_tys_expr(e, widened);
                }
                for inv in invariants {
                    apply_widened_local_tys_expr(&mut inv.expr, widened);
                }
                for m in modifies {
                    apply_widened_local_tys_expr(m, widened);
                }
                if let Some(b) = body {
                    apply_widened_local_tys_stmts(b, widened);
                }
            }
            TypedStmtKind::Match { scrutinee, cases } => {
                apply_widened_local_tys_expr(scrutinee, widened);
                for c in cases {
                    apply_widened_local_tys_stmts(&mut c.body, widened);
                }
            }
            TypedStmtKind::Forall {
                range,
                ensures,
                body,
                ..
            } => {
                if let Some(r) = range {
                    apply_widened_local_tys_expr(r, widened);
                }
                for e in ensures {
                    apply_widened_local_tys_expr(e, widened);
                }
                if let Some(b) = body {
                    apply_widened_local_tys_stmts(b, widened);
                }
            }
            TypedStmtKind::Calc {
                default_op_k,
                lines,
                ..
            } => {
                if let Some(k) = default_op_k {
                    apply_widened_local_tys_expr(k, widened);
                }
                for l in lines {
                    apply_widened_local_tys_expr(&mut l.expr, widened);
                    if let Some(k) = &mut l.op_k {
                        apply_widened_local_tys_expr(k, widened);
                    }
                    for h in &mut l.hints {
                        apply_widened_local_tys_stmts(h, widened);
                    }
                }
            }
            TypedStmtKind::Return { values }
            | TypedStmtKind::Print(values)
            | TypedStmtKind::Yield(values) => {
                for v in values {
                    apply_widened_local_tys_expr(v, widened);
                }
            }
            TypedStmtKind::Label { stmt: inner, .. } => {
                apply_widened_local_tys_stmts(std::slice::from_mut(inner.as_mut()), widened);
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_lines)]
pub fn resolve_stmt(ctx: &mut ResolverCtx, scope: &mut LocalScope, stmt: &Stmt) -> TypedStmt {
    match stmt {
        Stmt::Block(blk) => TypedStmt {
            kind: TypedStmtKind::Block(resolve_block(ctx, scope, blk)),
            span: blk.span,
        },
        Stmt::VarDecl {
            attrs,
            is_ghost,
            vars,
            init,
            span,
        } => resolve_var_decl_stmt(ctx, scope, attrs, *is_ghost, vars, init.as_ref(), *span),
        Stmt::Assign { lhs, rhs, span } => resolve_assign_stmt(ctx, scope, lhs, rhs, *span),
        Stmt::AssignSuchThat {
            lhs,
            has_assume,
            predicate,
            span,
            ..
        } => resolve_assign_such_that_stmt(ctx, scope, lhs, *has_assume, predicate, *span),
        Stmt::CallOrExpr {
            expr,
            by_block,
            span,
        } => resolve_call_or_expr_stmt(ctx, scope, expr, by_block.as_ref(), *span),
        Stmt::If {
            guard_vars,
            cond,
            then_branch,
            else_branch,
            span,
            ..
        } => resolve_if_stmt(
            ctx,
            scope,
            guard_vars,
            cond.as_ref(),
            then_branch,
            else_branch.as_deref(),
            *span,
        ),
        Stmt::IfCase { cases, span } => resolve_if_case_stmt(ctx, scope, cases, *span),
        Stmt::While {
            cond,
            specs,
            body,
            span,
        } => resolve_while_stmt(ctx, scope, cond.as_ref(), specs, body.as_ref(), *span),
        Stmt::For {
            var,
            start,
            dir,
            end,
            specs,
            body,
            span,
        } => resolve_for_stmt(
            ctx,
            scope,
            var,
            (start.as_ref(), *dir, end.as_deref()),
            specs,
            body.as_ref(),
            *span,
        ),
        Stmt::Match {
            scrutinee,
            cases,
            span,
        } => resolve_match_stmt(ctx, scope, scrutinee, cases, *span),
        Stmt::Assert { .. }
        | Stmt::Hide { .. }
        | Stmt::Reveal { .. }
        | Stmt::Calc { .. }
        | Stmt::Forall { .. }
        | Stmt::Modify { .. } => resolve_spec_stmt(ctx, scope, stmt),
        Stmt::Assume { .. }
        | Stmt::Expect { .. }
        | Stmt::Return { .. }
        | Stmt::Break { .. }
        | Stmt::Continue { .. }
        | Stmt::Label { .. }
        | Stmt::Print { .. }
        | Stmt::Opaque { .. }
        | Stmt::Yield { .. }
        | Stmt::New(_)
        | Stmt::Skeleton(_) => resolve_leaf_stmt(ctx, scope, stmt),
    }
}

fn resolve_spec_stmt(ctx: &mut ResolverCtx, scope: &mut LocalScope, stmt: &Stmt) -> TypedStmt {
    match stmt {
        Stmt::Assert {
            attrs,
            label,
            expr,
            by_block,
            span,
        } => resolve_assert_stmt(
            ctx,
            scope,
            attrs,
            label.as_ref(),
            expr,
            by_block.as_ref(),
            *span,
        ),
        Stmt::Hide { targets, span } => {
            resolve_hide_or_reveal_stmt(ctx, scope, targets, false, *span)
        }
        Stmt::Reveal { targets, span } => {
            resolve_hide_or_reveal_stmt(ctx, scope, targets, true, *span)
        }
        Stmt::Calc {
            op,
            op_k,
            lines,
            span,
        } => resolve_calc_stmt(ctx, scope, op.as_deref(), op_k.as_ref(), lines, *span),
        Stmt::Forall {
            binders,
            range,
            ensures,
            body,
            span,
            ..
        } => resolve_forall_stmt(
            ctx,
            scope,
            binders,
            range.as_ref(),
            ensures,
            body.as_ref(),
            *span,
        ),
        Stmt::Modify {
            frames, body, span, ..
        } => resolve_modify_stmt(ctx, scope, frames, body.as_ref(), *span),
        _ => TypedStmt {
            kind: TypedStmtKind::Block(Vec::new()),
            span: stmt.span(),
        },
    }
}

#[allow(clippy::too_many_lines)]
fn resolve_leaf_stmt(ctx: &mut ResolverCtx, scope: &mut LocalScope, stmt: &Stmt) -> TypedStmt {
    match stmt {
        Stmt::Assume {
            attrs, expr, span, ..
        } => {
            if !ctx.allow_axioms && !attrs.iter().any(|a| !a.is_at_attr && a.name == "axiom") {
                #[allow(clippy::literal_string_with_formatting_args)]
                ctx.warning(*span, "assume statement has no {:axiom} annotation");
            }
            let prev_ghost = scope.in_ghost_or_spec;
            scope.in_ghost_or_spec = true;
            let re = resolve_expr(ctx, scope, expr, Some(&Ty::Bool));
            scope.in_ghost_or_spec = prev_ghost;
            TypedStmt {
                kind: TypedStmtKind::Assume {
                    expr: re,
                    assume_wf: false,
                },
                span: *span,
            }
        }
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
        Stmt::Return { values, span } => {
            let ret_tys: Vec<Ty> = scope.return_vars.iter().map(|r| r.ty.clone()).collect();
            let r_vals = values
                .iter()
                .enumerate()
                .map(|(idx, v)| resolve_expr(ctx, scope, v, ret_tys.get(idx)))
                .collect();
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
        Stmt::Continue { label, count, span } => TypedStmt {
            kind: TypedStmtKind::Continue {
                label: label.as_ref().map(|i| i.name.clone()),
                count: *count,
            },
            span: *span,
        },
        Stmt::Label { label, stmt, span } => {
            scope.assert_labels.insert(label.name.clone());
            TypedStmt {
                kind: TypedStmtKind::Label {
                    label: label.name.clone(),
                    stmt: Box::new(resolve_stmt(ctx, scope, stmt)),
                },
                span: *span,
            }
        }
        Stmt::Print { args, span } => {
            let r_args = args
                .iter()
                .map(|a| resolve_expr(ctx, scope, a, None))
                .collect();
            TypedStmt {
                kind: TypedStmtKind::Print(r_args),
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
        Stmt::Yield { values, span } => {
            let r_vals = values
                .iter()
                .map(|v| resolve_expr(ctx, scope, v, None))
                .collect();
            TypedStmt {
                kind: TypedStmtKind::Yield(r_vals),
                span: *span,
            }
        }
        Stmt::New(span) | Stmt::Skeleton(span) => TypedStmt {
            kind: TypedStmtKind::Block(Vec::new()),
            span: *span,
        },
        _ => TypedStmt {
            kind: TypedStmtKind::Block(Vec::new()),
            span: stmt.span(),
        },
    }
}

fn resolve_assign_such_that_stmt(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    lhs: &[Expr],
    has_assume: bool,
    predicate: &Expr,
    span: Span,
) -> TypedStmt {
    if has_assume {
        ctx.assume_such_that_spans.insert(span);
    }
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
        span,
    }
}

fn expect_info(rhs: &AssignRhs) -> (Option<ExpectKind>, Option<&Expr>) {
    match rhs {
        AssignRhs::Expect { kind, msg, .. } => (Some(*kind), msg.as_ref()),
        _ => (None, None),
    }
}

fn resolve_var_decl_stmt(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    attrs: &[Attribute],
    is_ghost: bool,
    vars: &[BoundVar],
    init: Option<&VarInit>,
    span: Span,
) -> TypedStmt {
    if let Some(VarInit::Assign(rhs_list)) = init
        && rhs_list.len() == 1
        && let Some(resolved) =
            resolve_var_decl_method_call(ctx, scope, is_ghost, vars, &rhs_list[0], span)
    {
        return resolved;
    }
    resolve_var_decl_exprs(ctx, scope, attrs, is_ghost, vars, init, span)
}

fn ty_has_proxy(ty: &Ty) -> bool {
    if matches!(ty, Ty::Proxy(_)) {
        return true;
    }
    let mut found = false;
    let _ = ty.map_children(&mut |c| {
        if !found && ty_has_proxy(c) {
            found = true;
        }
        c.clone()
    });
    found
}

fn build_var_decl_method_outs(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    is_ghost: bool,
    vars: &[BoundVar],
    m_returns: &[Ty],
    first_extracted: Option<&Option<Ty>>,
    shift_void: bool,
) -> (Vec<VarDeclHir>, Vec<TypedAssignLhs>) {
    let mut r_vars = Vec::with_capacity(vars.len());
    let mut outs = Vec::with_capacity(vars.len());
    for (idx, bv) in vars.iter().enumerate() {
        let id = ctx.alloc_local();
        let ret_idx = if shift_void { idx + 1 } else { idx };
        let inferred_ret = if idx == 0 && !shift_void {
            first_extracted
                .cloned()
                .flatten()
                .or_else(|| m_returns.get(ret_idx).cloned())
        } else {
            m_returns.get(ret_idx).cloned()
        };
        let ty = if let Some(t) = bv.ty.as_ref() {
            let resolved_ty = resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t);
            if let Some(rt) = inferred_ret {
                let rt_r = ctx.unifier.resolve(&rt);
                if ty_has_proxy(&rt_r) {
                    let _ = ctx.unifier.unify(&rt_r, &resolved_ty);
                }
            }
            resolved_ty
        } else {
            inferred_ret.unwrap_or_else(|| ctx.unifier.fresh_proxy())
        };
        scope.insert(
            bv.name.name.clone(),
            LocalBinding {
                id,
                ty: ty.clone(),
                is_ghost,
                is_mutable: true,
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
            is_ghost,
            is_assumption: false,
            is_new: false,
            is_older: false,
            default: None,
            span: bv.span,
        });
    }
    (r_vars, outs)
}

fn resolve_var_decl_method_call(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    is_ghost: bool,
    vars: &[BoundVar],
    rhs0: &AssignRhs,
    span: Span,
) -> Option<TypedStmt> {
    let (call_expr, is_bind) = match rhs0 {
        AssignRhs::Expr(e) => (e, false),
        AssignRhs::BindOrReturn(e) | AssignRhs::Expect { expr: e, .. } => (e, true),
        AssignRhs::Havoc(_) | AssignRhs::New { .. } => return None,
    };
    let call = try_resolve_method_call(ctx, scope, call_expr)?;
    let (m_id, targs, rec, prefix_k, r_args, m_returns) = (
        call.method,
        call.type_args,
        call.receiver,
        call.prefix_k.map(Box::new),
        call.args,
        call.returns,
    );
    if matches!(rhs0, AssignRhs::BindOrReturn(_))
        && let Some(rhs0_ty) = m_returns.first()
    {
        let resolved_rhs0 = ctx.unifier.resolve(rhs0_ty);
        check_bind_or_return_stmt(
            ctx,
            scope,
            vars.len(),
            &resolved_rhs0,
            m_returns.len().max(1),
            true,
            span,
        );
    }
    let first_extracted =
        is_bind.then(|| m_returns.first().and_then(|rt| resolve_extract_ty(ctx, rt)));
    let shift_void = is_bind && matches!(first_extracted, Some(None));
    let (r_vars, outs) = build_var_decl_method_outs(
        ctx,
        scope,
        is_ghost,
        vars,
        &m_returns,
        first_extracted.as_ref(),
        shift_void,
    );
    if is_bind && let Some(rhs0_ty) = m_returns.first() {
        let (expect_kind, expect_msg) = expect_info(rhs0);
        let spec = BindCheckSpec {
            is_ghost,
            expect_kind,
            expect_msg,
            span,
        };
        let call = MethodBindCall {
            method: m_id,
            type_args: targs.clone(),
            receiver: rec.clone(),
            prefix_k: prefix_k.clone(),
            args: r_args.clone(),
            rhs0_ty,
            shift_void,
        };
        if let Some(stmts) =
            build_bind_or_return_method_stmts(ctx, scope, Some(r_vars.clone()), call, &outs, spec)
        {
            return Some(TypedStmt {
                kind: TypedStmtKind::Block(stmts),
                span,
            });
        }
    }
    Some(TypedStmt {
        kind: TypedStmtKind::Block(vec![
            TypedStmt {
                kind: TypedStmtKind::VarDecl {
                    vars: r_vars,
                    init: None,
                },
                span,
            },
            TypedStmt {
                kind: TypedStmtKind::MethodCall {
                    method: m_id,
                    type_args: targs,
                    receiver: rec,
                    prefix_k,
                    args: r_args,
                    outs,
                    by_block: None,
                },
                span,
            },
        ]),
        span,
    })
}

fn infer_var_decl_ty(
    ctx: &mut ResolverCtx,
    bv: &BoundVar,
    idx: usize,
    vars_len: usize,
    pre_rhs: &[TypedAssignRhs],
    is_bind0: bool,
    shift_void: bool,
) -> Ty {
    let rhs_extracted = |ridx: usize| -> Option<Ty> {
        pre_rhs.get(ridx).and_then(|r| match r {
            TypedAssignRhs::Expr(e) => {
                let resolved = ctx.unifier.resolve(&e.ty);
                if ridx == 0
                    && is_bind0
                    && let Some(ext_val) = resolve_extract_ty(ctx, &resolved)
                {
                    return Some(ext_val);
                }
                Some(resolved)
            }
            TypedAssignRhs::Havoc(_) => None,
        })
    };
    if let Some((rhs_idx, path)) = &bv.destruct_path {
        let eff_idx = if shift_void { *rhs_idx + 1 } else { *rhs_idx };
        rhs_extracted(eff_idx)
            .and_then(|t| resolve_destructured_ty(ctx, &t, path))
            .unwrap_or_else(|| ctx.unifier.fresh_proxy())
    } else {
        let eff_idx = if shift_void { idx + 1 } else { idx };
        if let Some(resolved) = rhs_extracted(eff_idx) {
            if matches!(resolved, Ty::Nat) {
                Ty::Int
            } else {
                resolved
            }
        } else if vars_len > 1 && pre_rhs.len() == 1 && !shift_void {
            rhs_extracted(0)
                .and_then(|bt| resolve_destructured_ty(ctx, &bt, &[(None, idx)]))
                .unwrap_or_else(|| ctx.unifier.fresh_proxy())
        } else {
            ctx.unifier.fresh_proxy()
        }
    }
}

fn resolve_var_decl_rhs_list(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    vars_len: usize,
    pre_exps: &[Option<Ty>],
    init: Option<&VarInit>,
    span: Span,
) -> (Vec<TypedAssignRhs>, bool, bool) {
    let mut pre_rhs = Vec::new();
    let mut is_bind0 = false;
    if let Some(VarInit::Assign(rhs_list)) = init {
        for (idx, r) in rhs_list.iter().enumerate() {
            if idx == 0 {
                is_bind0 = matches!(r, AssignRhs::BindOrReturn(_) | AssignRhs::Expect { .. });
            }
            let exp = pre_exps.get(idx).and_then(Option::as_ref);
            pre_rhs.push(resolve_assign_rhs(ctx, scope, r, exp));
        }
        if let Some(AssignRhs::BindOrReturn(_)) = rhs_list.first()
            && let Some(TypedAssignRhs::Expr(e0)) = pre_rhs.first()
        {
            let resolved_rhs0 = ctx.unifier.resolve(&e0.ty);
            check_bind_or_return_stmt(
                ctx,
                scope,
                vars_len,
                &resolved_rhs0,
                rhs_list.len(),
                true,
                span,
            );
        }
    }
    let shift_void = is_bind0
        && pre_rhs.first().is_some_and(|r| match r {
            TypedAssignRhs::Expr(e) => {
                let t = ctx.unifier.resolve(&e.ty);
                let ext_opt = resolve_extract_ty(ctx, &t);
                has_failure_member(ctx, &t, "IsFailure")
                    && (ext_opt.is_none()
                        || matches!(ext_opt, Some(Ty::Tuple(ref ts)) if ts.is_empty()))
            }
            TypedAssignRhs::Havoc(_) => false,
        });
    (pre_rhs, is_bind0, shift_void)
}

struct VarDeclRhsState<'a> {
    pre_exps: &'a [Option<Ty>],
    pre_rhs: &'a [TypedAssignRhs],
    is_bind0: bool,
    shift_void: bool,
    is_assign: bool,
}

fn build_var_decl_bindings(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    attrs: &[Attribute],
    is_ghost: bool,
    vars: &[BoundVar],
    rhs_state: &VarDeclRhsState<'_>,
) -> Vec<VarDeclHir> {
    let mut r_vars = Vec::with_capacity(vars.len());
    for (idx, bv) in vars.iter().enumerate() {
        let id = ctx.alloc_local();
        let final_ty = if let Some(cached) = rhs_state.pre_exps.get(idx).and_then(Option::as_ref) {
            cached.clone()
        } else if let Some(te) = &bv.ty {
            resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, te)
        } else {
            infer_var_decl_ty(
                ctx,
                bv,
                idx,
                vars.len(),
                rhs_state.pre_rhs,
                rhs_state.is_bind0,
                rhs_state.shift_void,
            )
        };
        let is_zero_ctor = rhs_state.is_assign
            && bv.destruct_path.is_some()
            && bv.ty.is_none()
            && is_zero_arg_destruct_ctor(ctx, &ctx.unifier.resolve(&final_ty), &bv.name.name)
                .is_some();
        if bv.ty.is_none() {
            scope.unannotated_locals.insert(id);
        }
        if !is_zero_ctor {
            scope.insert(
                bv.name.name.clone(),
                LocalBinding {
                    id,
                    ty: final_ty.clone(),
                    is_ghost,
                    is_mutable: true,
                },
            );
        }
        r_vars.push(VarDeclHir {
            id,
            name: bv.name.name.clone(),
            ty: final_ty,
            is_ghost,
            is_assumption: (idx == 0 && has_attr(attrs, "assumption"))
                || has_attr(&bv.attrs, "assumption"),
            is_new: false,
            is_older: false,
            default: None,
            span: bv.span,
        });
    }
    r_vars
}

fn resolve_var_decl_exprs(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    attrs: &[Attribute],
    is_ghost: bool,
    vars: &[BoundVar],
    init: Option<&VarInit>,
    span: Span,
) -> TypedStmt {
    let prev_ghost = scope.in_ghost_or_spec;
    if is_ghost {
        scope.in_ghost_or_spec = true;
    }
    let pre_exps: Vec<Option<Ty>> = vars
        .iter()
        .map(|bv| {
            bv.ty
                .as_ref()
                .filter(|_| bv.destruct_path.is_none())
                .map(|t| resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t))
        })
        .collect();
    let (pre_rhs, is_bind0, shift_void) =
        resolve_var_decl_rhs_list(ctx, scope, vars.len(), &pre_exps, init, span);

    let rhs_state = VarDeclRhsState {
        pre_exps: &pre_exps,
        pre_rhs: &pre_rhs,
        is_bind0,
        shift_void,
        is_assign: matches!(init, Some(VarInit::Assign(_))),
    };
    let mut r_vars = build_var_decl_bindings(ctx, scope, attrs, is_ghost, vars, &rhs_state);

    let in_start = ctx.deferred_in_bounds.len();
    let r_init = init.map(|vi| match vi {
        VarInit::Assign(_) => TypedVarInit::Assign(pre_rhs),
        VarInit::SuchThat {
            pred, has_assume, ..
        } => {
            if *has_assume {
                ctx.assume_such_that_spans.insert(span);
            }
            TypedVarInit::SuchThat {
                predicate: resolve_expr(ctx, scope, pred, Some(&Ty::Bool)),
                has_assume: *has_assume,
            }
        }
    });
    crate::passes::expr_resolve::flush_deferred_in_bounds(ctx, in_start);
    for v in &mut r_vars {
        v.ty = ctx.unifier.resolve(&v.ty);
    }
    if let Some(VarInit::Assign(rhs_list)) = init
        && let Some(first_rhs) = rhs_list.first()
        && matches!(
            first_rhs,
            AssignRhs::BindOrReturn(_) | AssignRhs::Expect { .. }
        )
        && let Some(TypedVarInit::Assign(mut resolved_rhs_vec)) = r_init.clone()
        && let Some(TypedAssignRhs::Expr(rhs0_expr)) = resolved_rhs_vec.first().cloned()
    {
        let (expect_kind, expect_msg) = expect_info(first_rhs);
        let spec = BindCheckSpec {
            is_ghost,
            expect_kind,
            expect_msg,
            span,
        };
        if let Some(stmts) = build_bind_or_return_vardecl_expr_stmts(
            ctx,
            scope,
            r_vars.clone(),
            rhs0_expr,
            &mut resolved_rhs_vec,
            spec,
        ) {
            scope.in_ghost_or_spec = prev_ghost;
            return TypedStmt {
                kind: TypedStmtKind::Block(stmts),
                span,
            };
        }
    }
    scope.in_ghost_or_spec = prev_ghost;

    let destruct_rhs_exprs = if let Some(TypedVarInit::Assign(rhs_vec)) = &r_init
        && vars.iter().any(|bv| bv.destruct_path.is_some())
        && rhs_vec.iter().all(|r| matches!(r, TypedAssignRhs::Expr(_)))
    {
        Some(
            rhs_vec
                .iter()
                .filter_map(|r| match r {
                    TypedAssignRhs::Expr(e) => Some(e.clone()),
                    TypedAssignRhs::Havoc(_) => None,
                })
                .collect::<Vec<_>>(),
        )
    } else {
        None
    };
    if let Some(rhs_exprs) = destruct_rhs_exprs {
        return wrap_destructured_var_decl(ctx, vars, r_vars, &rhs_exprs, r_init, is_ghost, span);
    }

    TypedStmt {
        kind: TypedStmtKind::VarDecl {
            vars: r_vars,
            init: r_init,
        },
        span,
    }
}

fn wrap_destructured_var_decl(
    ctx: &mut ResolverCtx,
    vars: &[BoundVar],
    r_vars: Vec<VarDeclHir>,
    rhs_exprs: &[TypedExpr],
    r_init: Option<TypedVarInit>,
    is_ghost: bool,
    span: Span,
) -> TypedStmt {
    let destruct = crate::passes::expr_resolve::build_destruct_bindings(
        ctx,
        vars,
        r_vars,
        rhs_exprs,
        "_var_pat_",
        is_ghost,
    );
    let mut block_stmts = vec![TypedStmt {
        kind: TypedStmtKind::VarDecl {
            vars: destruct.tmp_vars,
            init: r_init,
        },
        span,
    }];
    block_stmts.extend(destruct.ctor_asserts);
    if !destruct.kept_vars.is_empty() {
        let destruct_rhs = destruct
            .extracted_rhs
            .into_iter()
            .map(TypedAssignRhs::Expr)
            .collect();
        block_stmts.push(TypedStmt {
            kind: TypedStmtKind::VarDecl {
                vars: destruct.kept_vars,
                init: Some(TypedVarInit::Assign(destruct_rhs)),
            },
            span,
        });
    }
    TypedStmt {
        kind: TypedStmtKind::Block(block_stmts),
        span,
    }
}

fn resolve_assign_stmt(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    lhs: &[Expr],
    rhs: &[AssignRhs],
    span: Span,
) -> TypedStmt {
    if rhs.len() == 1
        && let Some(resolved) = resolve_assign_method_call(ctx, scope, lhs, &rhs[0], span)
    {
        return resolved;
    }
    resolve_assign_exprs(ctx, scope, lhs, rhs, span)
}

fn unify_method_assign_outs(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    outs: &[TypedAssignLhs],
    m_returns: &[Ty],
    first_extracted: Option<&Option<Ty>>,
    is_bind: bool,
    shift_void: bool,
) {
    for (idx, out) in outs.iter().enumerate() {
        let lhs_ty = match out {
            TypedAssignLhs::Local(_, _, ty, _)
            | TypedAssignLhs::Field { ty, .. }
            | TypedAssignLhs::Index { ty, .. } => ty,
        };
        let is_unannotated_local = matches!(
            out,
            TypedAssignLhs::Local(lid, _, _, _) if scope.unannotated_locals.contains(lid)
        );
        let lhs_resolved = ctx.unifier.resolve(lhs_ty);
        let ret_idx = if shift_void { idx + 1 } else { idx };
        let ret_ty = if is_bind && idx == 0 && !shift_void {
            first_extracted
                .cloned()
                .flatten()
                .or_else(|| m_returns.get(ret_idx).cloned())
        } else {
            m_returns.get(ret_idx).cloned()
        };
        if let Some(rt) = ret_ty {
            let rhs_resolved = ctx.unifier.resolve(&rt);
            if is_unannotated_local
                || matches!(lhs_resolved, Ty::Proxy(_))
                || ty_has_proxy(&rhs_resolved)
            {
                if let Ty::Proxy(pid) = lhs_resolved
                    && ctx.unifier.is_numeric_proxy(pid)
                    && matches!(rhs_resolved, Ty::Nat)
                {
                    let _ = ctx.unifier.unify(lhs_ty, &Ty::Int);
                } else {
                    let _ = ctx.unifier.unify(lhs_ty, &rhs_resolved);
                }
            }
        }
    }
}

fn resolve_assign_method_call(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    lhs: &[Expr],
    rhs0: &AssignRhs,
    span: Span,
) -> Option<TypedStmt> {
    let call_expr = match rhs0 {
        AssignRhs::Expr(e) | AssignRhs::BindOrReturn(e) | AssignRhs::Expect { expr: e, .. } => e,
        AssignRhs::Havoc(_) | AssignRhs::New { .. } => return None,
    };
    let call = try_resolve_method_call(ctx, scope, call_expr)?;
    let (m_id, targs, rec, prefix_k, r_args, m_returns) = (
        call.method,
        call.type_args,
        call.receiver,
        call.prefix_k.map(Box::new),
        call.args,
        call.returns,
    );
    if matches!(rhs0, AssignRhs::BindOrReturn(_))
        && let Some(rhs0_ty) = m_returns.first()
    {
        let resolved_rhs0 = ctx.unifier.resolve(rhs0_ty);
        check_bind_or_return_stmt(
            ctx,
            scope,
            lhs.len(),
            &resolved_rhs0,
            m_returns.len().max(1),
            false,
            span,
        );
    }
    let outs: Vec<TypedAssignLhs> = lhs
        .iter()
        .filter_map(|l| resolve_assign_lhs(ctx, scope, l))
        .collect();
    let is_bind = matches!(rhs0, AssignRhs::BindOrReturn(_) | AssignRhs::Expect { .. });
    let first_extracted =
        is_bind.then(|| m_returns.first().and_then(|rt| resolve_extract_ty(ctx, rt)));
    let shift_void = is_bind && matches!(first_extracted, Some(None));
    unify_method_assign_outs(
        ctx,
        scope,
        &outs,
        &m_returns,
        first_extracted.as_ref(),
        is_bind,
        shift_void,
    );
    if is_bind && let Some(rhs0_ty) = m_returns.first() {
        let (expect_kind, expect_msg) = expect_info(rhs0);
        let spec = BindCheckSpec {
            is_ghost: scope.in_ghost_or_spec,
            expect_kind,
            expect_msg,
            span,
        };
        let call = MethodBindCall {
            method: m_id,
            type_args: targs.clone(),
            receiver: rec.clone(),
            prefix_k: prefix_k.clone(),
            args: r_args.clone(),
            rhs0_ty,
            shift_void,
        };
        if let Some(stmts) = build_bind_or_return_method_stmts(ctx, scope, None, call, &outs, spec)
        {
            return Some(TypedStmt {
                kind: TypedStmtKind::Block(stmts),
                span,
            });
        }
    }
    Some(TypedStmt {
        kind: TypedStmtKind::MethodCall {
            method: m_id,
            type_args: targs,
            receiver: rec,
            prefix_k,
            args: r_args,
            outs,
            by_block: None,
        },
        span,
    })
}

fn try_resolve_unannotated_local_rhs(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    lhs: Option<&mut TypedAssignLhs>,
    rhs: &AssignRhs,
) -> Option<TypedAssignRhs> {
    let TypedAssignLhs::Local(lid, _, lhs_ty, _) = lhs? else {
        return None;
    };
    if !scope.unannotated_locals.contains(lid) {
        return None;
    }
    let AssignRhs::Expr(e) = rhs else {
        return None;
    };
    if matches!(
        e,
        Expr::IntLit(_, _)
            | Expr::RealLit(_, _)
            | Expr::BoolLit(_, _)
            | Expr::CharLit(..)
            | Expr::Null(_)
            | Expr::Lambda { .. }
            | Expr::SeqDisplay(_, _)
            | Expr::SetDisplay { .. }
            | Expr::MapDisplay { .. }
            | Expr::MultisetDisplay { .. }
    ) {
        return None;
    }
    let rr = resolve_expr(ctx, scope, e, None);
    let mut lt = ctx.unifier.resolve(lhs_ty);
    let rt = ctx.unifier.resolve(&rr.ty);
    let widened = if matches!(lt, Ty::Object { nullable: true }) {
        match &rt {
            Ty::Class { id, name, args, .. } => Some(Ty::Class {
                id: *id,
                name: name.clone(),
                args: args.clone(),
                nullable: true,
            }),
            Ty::Trait { id, name, args, .. } => Some(Ty::Trait {
                id: *id,
                name: name.clone(),
                args: args.clone(),
                nullable: true,
            }),
            Ty::Array { dims, elem, .. } => Some(Ty::Array {
                dims: *dims,
                elem: elem.clone(),
                nullable: true,
            }),
            _ => None,
        }
    } else if matches!(
        (&lt, &rt),
        (Ty::Proxy(id), Ty::Nat) if ctx.unifier.is_numeric_proxy(*id)
    ) {
        let _ = ctx.unifier.unify(&lt, &Ty::Int);
        None
    } else if is_nullable_ref(&rt) && !matches!(lt, Ty::Proxy(_)) && {
        if ctx.unifier.unify(&lt, &rt) {
            lt = ctx.unifier.resolve(lhs_ty);
            true
        } else {
            false
        }
    } {
        widen_nullable_ref(&ctx.program, &lt, &rt)
    } else if let Some(w) = widen_nullable_ref(&ctx.program, &lt, &rt) {
        Some(w)
    } else if !ctx.unifier.unify(&lt, &rt)
        && !crate::passes::expr_resolve::is_assignable_subtype(&ctx.program, &rt, &lt)
    {
        crate::passes::expr_resolve::common_supertype(&ctx.program, &lt, &rt)
    } else {
        None
    };
    if let Some(sup) = widened {
        update_widened_local_binding(scope, *lid, &sup);
        *lhs_ty = sup;
    }
    Some(TypedAssignRhs::Expr(rr))
}

fn resolve_assign_exprs(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    lhs: &[Expr],
    rhs: &[AssignRhs],
    span: Span,
) -> TypedStmt {
    let mut r_lhs: Vec<TypedAssignLhs> = lhs
        .iter()
        .filter_map(|l| resolve_assign_lhs(ctx, scope, l))
        .collect();
    let mut r_rhs = Vec::with_capacity(rhs.len());
    for (idx, r) in rhs.iter().enumerate() {
        if let Some(resolved) = try_resolve_unannotated_local_rhs(ctx, scope, r_lhs.get_mut(idx), r)
        {
            r_rhs.push(resolved);
            continue;
        }
        if let Some(TypedAssignLhs::Local(lid, _, lhs_ty, _)) = r_lhs.get_mut(idx)
            && scope.unannotated_locals.contains(lid)
            && let AssignRhs::Expr(Expr::Null(_)) = r
        {
            let lt = ctx.unifier.resolve(lhs_ty);
            if let Some(sup) = widen_nullable_ref(&ctx.program, &lt, &Ty::Object { nullable: true })
            {
                update_widened_local_binding(scope, *lid, &sup);
                *lhs_ty = sup;
            }
        }
        let exp = r_lhs.get(idx).map(TypedAssignLhs::ty);
        if !ctx.type_system_refresh
            && let AssignRhs::Expr(e @ Expr::Ident(rid)) = r
            && let Some(lhs_ty) = exp
            && let Ty::Array {
                dims: d1, elem: e1, ..
            } = ctx.unifier.resolve(lhs_ty)
            && let Some(rb) = scope.lookup(&rid.name)
            && scope.unannotated_locals.contains(&rb.id)
            && let Ty::Array {
                dims: d2, elem: e2, ..
            } = ctx.unifier.resolve(&rb.ty)
            && d1 == d2
            && crate::passes::expr_resolve::is_assignable_subtype(&ctx.program, &e2, &e1)
            && crate::passes::expr_resolve::is_assignable_subtype(&ctx.program, &e1, &e2)
        {
            r_rhs.push(TypedAssignRhs::Expr(resolve_expr(ctx, scope, e, None)));
            continue;
        }
        r_rhs.push(resolve_assign_rhs(ctx, scope, r, exp));
    }
    if let Some(AssignRhs::BindOrReturn(_)) = rhs.first()
        && let Some(TypedAssignRhs::Expr(e0)) = r_rhs.first()
    {
        let resolved_rhs0 = ctx.unifier.resolve(&e0.ty);
        check_bind_or_return_stmt(
            ctx,
            scope,
            r_lhs.len(),
            &resolved_rhs0,
            rhs.len(),
            false,
            span,
        );
    }
    if let Some(first_rhs) = rhs.first()
        && matches!(
            first_rhs,
            AssignRhs::BindOrReturn(_) | AssignRhs::Expect { .. }
        )
        && let Some(TypedAssignRhs::Expr(rhs0_expr)) = r_rhs.first().cloned()
    {
        let (expect_kind, expect_msg) = expect_info(first_rhs);
        let spec = BindCheckSpec {
            is_ghost: scope.in_ghost_or_spec,
            expect_kind,
            expect_msg,
            span,
        };
        if let Some(stmts) =
            build_bind_or_return_assign_expr_stmts(ctx, scope, &r_lhs, rhs0_expr, &mut r_rhs, spec)
        {
            return TypedStmt {
                kind: TypedStmtKind::Block(stmts),
                span,
            };
        }
    }
    TypedStmt {
        kind: TypedStmtKind::Assign {
            lhs: r_lhs,
            rhs: r_rhs,
        },
        span,
    }
}

fn resolve_call_or_expr_stmt(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    expr: &Expr,
    by_block: Option<&BlockStmt>,
    span: Span,
) -> TypedStmt {
    if let Some(call) = try_resolve_method_call(ctx, scope, expr) {
        let r_by = by_block.map(|b| resolve_block(ctx, scope, b));
        return TypedStmt {
            kind: TypedStmtKind::MethodCall {
                method: call.method,
                type_args: call.type_args,
                receiver: call.receiver,
                prefix_k: call.prefix_k.map(Box::new),
                args: call.args,
                outs: Vec::new(),
                by_block: r_by,
            },
            span,
        };
    }
    if let Expr::Call { callee, args, .. } | Expr::Apply { callee, args, .. } = expr
        && args.is_empty()
        && let Some(reveal_expr) = strip_reveal_prefix_expr(callee)
    {
        if let RevealLookup::Def(id) = resolve_reveal_target(ctx, scope, &reveal_expr) {
            return TypedStmt {
                kind: TypedStmtKind::Reveal {
                    targets: vec![id],
                    labels: Vec::new(),
                },
                span,
            };
        }
        if let Expr::Ident(id) = &reveal_expr
            && scope.assert_labels.contains(&id.name)
        {
            return TypedStmt {
                kind: TypedStmtKind::Reveal {
                    targets: Vec::new(),
                    labels: vec![id.name.clone()],
                },
                span,
            };
        }
    }
    let re = resolve_expr(ctx, scope, expr, None);
    TypedStmt {
        kind: TypedStmtKind::ExprStmt(re),
        span,
    }
}

fn resolve_if_stmt(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    guard_vars: &[BoundVar],
    cond: Option<&Expr>,
    then_branch: &BlockStmt,
    else_branch: Option<&Stmt>,
    span: Span,
) -> TypedStmt {
    let in_start = ctx.deferred_in_bounds.len();
    let r_binders = resolve_guard_vars(ctx, scope, guard_vars);
    let r_cond = cond.map(|c| resolve_expr(ctx, scope, c, Some(&Ty::Bool)));
    crate::passes::expr_resolve::flush_deferred_in_bounds(ctx, in_start);
    let mut r_then = resolve_block(ctx, scope, then_branch);
    if !r_binders.is_empty() {
        scope.pop_frame();
    }
    let r_else = else_branch.map(|el| Box::new(resolve_stmt(ctx, scope, el)));
    let final_cond = r_cond.map(|c| wrap_guard_vars_branch(ctx, r_binders, c, &mut r_then, span));
    TypedStmt {
        kind: TypedStmtKind::If {
            cond: final_cond,
            then_branch: r_then,
            else_branch: r_else,
        },
        span,
    }
}

fn resolve_if_case_stmt(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    cases: &[(Vec<BoundVar>, Expr, Vec<Stmt>, Span)],
    span: Span,
) -> TypedStmt {
    let mut r_cases = Vec::with_capacity(cases.len());
    for (guard_vars, g, b, sp) in cases {
        let r_binders = resolve_guard_vars(ctx, scope, guard_vars);
        let rg = resolve_expr(ctx, scope, g, Some(&Ty::Bool));
        let mut rb: Vec<TypedStmt> = b.iter().map(|s| resolve_stmt(ctx, scope, s)).collect();
        if !r_binders.is_empty() {
            scope.pop_frame();
        }
        let final_g = wrap_guard_vars_branch(ctx, r_binders, rg, &mut rb, *sp);
        r_cases.push((final_g, rb, *sp));
    }
    TypedStmt {
        kind: TypedStmtKind::IfCase { cases: r_cases },
        span,
    }
}

fn resolve_while_stmt(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    cond: Option<&Expr>,
    specs: &[SpecClause],
    body: Option<&BlockStmt>,
    span: Span,
) -> TypedStmt {
    let r_cond = cond.map(|c| resolve_expr(ctx, scope, c, Some(&Ty::Bool)));
    let (_, invs, decs, _) = resolve_specs(ctx, scope, specs, None);
    let modifies = resolve_modifies_clauses(ctx, scope, specs);
    let r_body = body.map(|b| resolve_block(ctx, scope, b));
    TypedStmt {
        kind: TypedStmtKind::While {
            cond: r_cond,
            invariants: invs,
            decreases: decs,
            modifies,
            body: r_body,
        },
        span,
    }
}

fn resolve_for_stmt(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    var: &BoundVar,
    range: (&Expr, ForDir, Option<&Expr>),
    specs: &[SpecClause],
    body: Option<&BlockStmt>,
    span: Span,
) -> TypedStmt {
    let (start, dir, end) = range;
    let explicit_ty = var
        .ty
        .as_ref()
        .map(|t| resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t));
    let (r_start, r_end, inferred_ty) = match (&explicit_ty, end) {
        (Some(et), _) => {
            let rs = resolve_expr(ctx, scope, start, Some(et));
            let re = end.map(|e| resolve_expr(ctx, scope, e, Some(et)));
            (rs, re, et.clone())
        }
        (None, Some(end_e)) => {
            let re = resolve_expr(ctx, scope, end_e, None);
            let end_ty = ctx.unifier.resolve(&re.ty);
            let hint = if matches!(end_ty, Ty::Int | Ty::Nat) || !end_ty.is_int_family() {
                ctx.unifier.fresh_int_proxy()
            } else {
                end_ty
            };
            let rs = resolve_expr(ctx, scope, start, Some(&hint));
            let _ = ctx.unifier.unify(&rs.ty, &hint);
            let _ = ctx.unifier.unify(&re.ty, &hint);
            (rs, Some(re), hint)
        }
        (None, None) => {
            let hint = ctx.unifier.fresh_int_proxy();
            let rs = resolve_expr(ctx, scope, start, Some(&hint));
            let _ = ctx.unifier.unify(&rs.ty, &hint);
            (rs, None, hint)
        }
    };
    scope.push_frame();
    let id = ctx.alloc_local();
    let ty = explicit_ty.unwrap_or(inferred_ty);
    scope.insert(
        var.name.name.clone(),
        LocalBinding {
            id,
            ty: ty.clone(),
            is_ghost: false,
            is_mutable: false,
        },
    );
    let (_, invs, decs, _) = resolve_specs(ctx, scope, specs, None);
    let modifies = resolve_modifies_clauses(ctx, scope, specs);
    let r_body = body.map(|b| resolve_block(ctx, scope, b));
    scope.pop_frame();
    let final_ty = match ctx.unifier.resolve(&ty) {
        Ty::Proxy(_) => Ty::Int,
        other => other,
    };
    let var_hir = VarDeclHir {
        id,
        name: var.name.name.clone(),
        ty: final_ty,
        is_ghost: false,
        is_assumption: false,
        is_new: false,
        is_older: false,
        default: None,
        span: var.span,
    };
    TypedStmt {
        kind: TypedStmtKind::For {
            var: var_hir,
            start: r_start,
            dir,
            end: r_end,
            invariants: invs,
            decreases: decs,
            modifies,
            body: r_body,
        },
        span,
    }
}

fn resolve_match_stmt(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    scrutinee: &Expr,
    cases: &[MatchCaseStmt],
    span: Span,
) -> TypedStmt {
    let r_scrut = resolve_expr(ctx, scope, scrutinee, None);
    let scrut_ty = ctx.unifier.resolve(&r_scrut.ty);
    if !ctx.type_system_refresh
        && matches!(scrut_ty, Ty::Proxy(_))
        && matches!(
            r_scrut.kind,
            TypedExprKind::Local(id, _) if scope.unannotated_locals.contains(&id)
        )
        && !ctx.included_files.contains(&span.file)
    {
        ctx.error(
            r_scrut.span,
            "the type of the match statement scrutinee is underspecified",
        );
    }
    let mut r_cases = Vec::with_capacity(cases.len());
    for c in cases {
        scope.push_frame();
        let pat = resolve_pattern(ctx, scope, &c.pattern, &scrut_ty);
        let body: Vec<TypedStmt> = c.body.iter().map(|s| resolve_stmt(ctx, scope, s)).collect();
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
        span,
    }
}

fn resolve_assert_stmt(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    attrs: &[Attribute],
    label: Option<&Ident>,
    expr: &Expr,
    by_block: Option<&BlockStmt>,
    span: Span,
) -> TypedStmt {
    let prev_ghost = scope.in_ghost_or_spec;
    scope.in_ghost_or_spec = true;
    if let Some(l) = label {
        scope.assert_labels.insert(l.name.clone());
    }
    let is_split_here = attrs.iter().any(|a| a.name == "split_here");
    let is_focus = attrs.iter().any(|a| a.name == "focus");
    let re = resolve_expr(ctx, scope, expr, Some(&Ty::Bool));
    let r_by = by_block.map(|b| resolve_block(ctx, scope, b));
    scope.in_ghost_or_spec = prev_ghost;
    TypedStmt {
        kind: TypedStmtKind::Assert {
            label: label.map(|i| i.name.clone()),
            expr: re,
            by_block: r_by,
            is_split_here,
            is_focus,
        },
        span,
    }
}

fn resolve_hide_or_reveal_stmt(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    targets: &[Expr],
    is_reveal: bool,
    span: Span,
) -> TypedStmt {
    let mut ids = Vec::new();
    let mut labels = Vec::new();
    let mut hide_all = false;
    let err_msg = if is_reveal {
        "only functions and constants can be revealed"
    } else {
        "only functions and constants can be hidden"
    };
    for t in targets {
        if matches!(t, Expr::Wildcard(_)) {
            if !is_reveal {
                hide_all = true;
            }
            continue;
        }
        match resolve_reveal_target(ctx, scope, t) {
            RevealLookup::Def(id) => {
                ids.push(id);
            }
            RevealLookup::MethodError(sp) => ctx.error(sp, err_msg),
            RevealLookup::Missing => {
                if let Expr::Ident(id) = t {
                    if scope.assert_labels.contains(&id.name) {
                        if is_reveal {
                            labels.push(id.name.clone());
                        }
                    } else if id.name == "*" {
                        if !is_reveal {
                            hide_all = true;
                        }
                    } else if !ctx.included_files.contains(&span.file) {
                        ctx.error(id.span, format!("unresolved identifier: {}", id.name));
                    }
                }
            }
        }
    }
    let kind = if is_reveal {
        TypedStmtKind::Reveal {
            targets: ids,
            labels,
        }
    } else {
        TypedStmtKind::Hide {
            targets: ids,
            hide_all,
        }
    };
    TypedStmt { kind, span }
}

fn resolve_calc_stmt(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    op: Option<&str>,
    op_k: Option<&Expr>,
    lines: &[CalcLine],
    span: Span,
) -> TypedStmt {
    let default_op = parse_calc_op(op.unwrap_or("=="));
    let default_op_k = op_k.map(|k| resolve_expr(ctx, scope, k, Some(&Ty::Ordinal)));
    let mut r_lines = Vec::with_capacity(lines.len());
    let mut prev_ty = None;
    for line in lines {
        let re = resolve_expr(ctx, scope, &line.expr, prev_ty.as_ref());
        if prev_ty.is_none() {
            prev_ty = Some(re.ty.clone());
        }
        let line_op = line.op.as_deref().map(parse_calc_op);
        let line_op_k = line
            .op_k
            .as_ref()
            .map(|k| resolve_expr(ctx, scope, k, Some(&Ty::Ordinal)));
        let r_hints = line
            .hints
            .iter()
            .map(|h| resolve_block(ctx, scope, h))
            .collect();
        r_lines.push(TypedCalcLine {
            expr: re,
            op: line_op,
            op_k: line_op_k,
            hints: r_hints,
        });
    }
    TypedStmt {
        kind: TypedStmtKind::Calc {
            default_op,
            default_op_k,
            lines: r_lines,
        },
        span,
    }
}

fn resolve_forall_stmt(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    binders: &[BoundVar],
    range: Option<&Expr>,
    ensures: &[(Vec<Attribute>, Expr)],
    body: Option<&BlockStmt>,
    span: Span,
) -> TypedStmt {
    scope.push_frame();
    let (r_binders, dom_preds) = resolve_bound_vars_with_domains(ctx, scope, binders);
    let r_range = conjoin_binder_ranges(ctx, scope, binders, dom_preds, range, span);
    let r_ensures: Vec<TypedExpr> = ensures
        .iter()
        .map(|(_, e)| resolve_expr(ctx, scope, e, Some(&Ty::Bool)))
        .collect();
    let r_body = body.map(|b| resolve_block(ctx, scope, b));
    scope.pop_frame();
    TypedStmt {
        kind: TypedStmtKind::Forall {
            binders: r_binders,
            range: r_range,
            ensures: r_ensures,
            body: r_body,
        },
        span,
    }
}

fn resolve_modify_stmt(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    frames: &[FrameExpr],
    body: Option<&BlockStmt>,
    span: Span,
) -> TypedStmt {
    let prev_ghost = scope.in_ghost_or_spec;
    scope.in_ghost_or_spec = true;
    for fr in frames {
        if let FrameExpr::Expr(e) = fr {
            let _ = resolve_expr(ctx, scope, e, None);
        }
    }
    scope.in_ghost_or_spec = prev_ghost;
    let stmts = body.map_or_else(Vec::new, |b| {
        b.stmts
            .iter()
            .map(|s| resolve_stmt(ctx, scope, s))
            .collect()
    });
    TypedStmt {
        kind: TypedStmtKind::Block(stmts),
        span,
    }
}

#[allow(clippy::too_many_lines)]
fn resolve_assign_lhs(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    expr: &Expr,
) -> Option<TypedAssignLhs> {
    match expr {
        Expr::Ident(id) => {
            if let Some(b) = scope.lookup(&id.name).cloned() {
                if !b.is_mutable {
                    ctx.error(
                        id.span,
                        format!(
                            "LHS of assignment must denote a mutable variable ('{}' is immutable)",
                            id.name
                        ),
                    );
                    return None;
                }
                return Some(TypedAssignLhs::Local(b.id, id.name.clone(), b.ty, id.span));
            }
            if let Some((this_ty, _)) = scope.this_binding.clone()
                && let Some(field_ty) = crate::passes::pretype::lookup_member_type_on_ty(
                    &ctx.program,
                    &this_ty,
                    &id.name,
                )
            {
                let owner =
                    crate::passes::expr_resolve::lookup_field_owner_on_ty(ctx, &this_ty, &id.name);
                return Some(TypedAssignLhs::Field {
                    receiver: Box::new(TypedExpr {
                        kind: TypedExprKind::This,
                        ty: this_ty,
                        span: id.span,
                    }),
                    owner,
                    field: id.name.clone(),
                    ty: field_ty,
                    span: id.span,
                });
            }
            ctx.error(
                id.span,
                format!("unresolved assignment target '{}'", id.name),
            );
            None
        }
        Expr::Member {
            receiver,
            member,
            span,
            ..
        } => resolve_assign_field_lhs(ctx, scope, receiver, &member.name, *span),
        Expr::TupleIndex {
            receiver,
            index,
            span,
        } => resolve_assign_field_lhs(ctx, scope, receiver, index, *span),
        Expr::Index {
            receiver,
            indices,
            span,
        } => {
            let rec = resolve_expr(ctx, scope, receiver, None);
            let r_indices: Vec<TypedExpr> = indices
                .iter()
                .map(|i| {
                    let ri = resolve_expr(ctx, scope, i, None);
                    if !ri.ty.is_int_family()
                        && !matches!(ri.ty, Ty::Proxy(_) | Ty::Error | Ty::TypeParam { .. })
                    {
                        let _ = ctx.unifier.unify(&ri.ty, &Ty::Int);
                    }
                    ri
                })
                .collect();
            let rec_ty = ctx.unifier.resolve(&rec.ty);
            let elem_ty = match rec_ty.unwrap_newtype_and_subset_base() {
                Ty::Array { elem, .. } | Ty::Seq(elem) => (**elem).clone(),
                Ty::Map(_, val) | Ty::IMap(_, val) => (**val).clone(),
                Ty::Proxy(_) | Ty::Error => ctx.unifier.fresh_proxy(),
                _ => {
                    ctx.error(*span, format!("cannot index-assign into '{rec_ty}'"));
                    return None;
                }
            };
            Some(TypedAssignLhs::Index {
                receiver: Box::new(rec),
                indices: r_indices,
                ty: elem_ty,
                span: *span,
            })
        }
        Expr::Slice { span, .. } => {
            if !scope.is_included {
                ctx.error(
                    *span,
                    "cannot assign to a range of array elements (try the 'forall' statement)",
                );
            }
            None
        }
        _ => None,
    }
}

fn resolve_assign_field_lhs(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    receiver: &Expr,
    field_name: &str,
    span: Span,
) -> Option<TypedAssignLhs> {
    let rec = resolve_expr(ctx, scope, receiver, None);
    let rec_ty = ctx.unifier.resolve(&rec.ty);
    let owner = crate::passes::expr_resolve::lookup_field_owner_on_ty(ctx, &rec_ty, field_name);
    let ty = if matches!(rec_ty, Ty::Proxy(_) | Ty::Error) {
        let res = ctx.unifier.fresh_proxy();
        if matches!(rec_ty, Ty::Proxy(_)) {
            ctx.deferred_members.push(DeferredMemberCheck {
                rec_ty,
                member: field_name.to_owned(),
                result_ty: res.clone(),
                is_call: false,
                span,
            });
        }
        res
    } else if let Some(ft) =
        crate::passes::pretype::lookup_member_type_on_ty(&ctx.program, &rec_ty, field_name)
    {
        ft
    } else {
        ctx.error(
            span,
            format!("unresolved assignable field '{field_name}' on '{rec_ty}'"),
        );
        return None;
    };
    Some(TypedAssignLhs::Field {
        receiver: Box::new(rec),
        owner,
        field: field_name.to_owned(),
        ty,
        span,
    })
}

fn resolve_assign_rhs(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    rhs: &AssignRhs,
    expected: Option<&Ty>,
) -> TypedAssignRhs {
    match rhs {
        AssignRhs::Expr(e) => TypedAssignRhs::Expr(resolve_expr(ctx, scope, e, expected)),
        AssignRhs::Havoc(sp) => TypedAssignRhs::Havoc(*sp),
        AssignRhs::New {
            ty,
            ctor,
            dims,
            init,
            span,
            ..
        } => TypedAssignRhs::Expr(resolve_new_expr(
            ctx,
            scope,
            ty.as_ref(),
            ctor.as_ref(),
            dims,
            init.as_ref(),
            expected,
            *span,
        )),
        AssignRhs::Expect { expr, msg, .. } => {
            let re = resolve_expr(ctx, scope, expr, None);
            let rhs_ty = ctx.unifier.resolve(&re.ty);
            if let Some(exp) = expected
                && let Some(val_ty) = resolve_extract_ty(ctx, &rhs_ty)
            {
                let _ = ctx.unifier.unify(&val_ty, exp);
            }
            if let Some(m) = msg {
                let _ = resolve_expr(ctx, scope, m, Some(&Ty::string()));
            }
            TypedAssignRhs::Expr(re)
        }
        AssignRhs::BindOrReturn(e) => {
            let re = resolve_expr(ctx, scope, e, None);
            let rhs_ty = ctx.unifier.resolve(&re.ty);
            if let Some(exp) = expected
                && let Some(val_ty) = resolve_extract_ty(ctx, &rhs_ty)
            {
                let _ = ctx.unifier.unify(&val_ty, exp);
            }
            TypedAssignRhs::Expr(re)
        }
    }
}

fn owner_type_param_ids(ctx: &ResolverCtx, owner_id: DefId) -> Vec<u32> {
    ctx.datatype(owner_id)
        .map(|d| &d.type_params)
        .or_else(|| ctx.class_decl(owner_id).map(|c| &c.type_params))
        .or_else(|| ctx.trait_decl(owner_id).map(|t| &t.type_params))
        .or_else(|| ctx.newtype(owner_id).map(|n| &n.type_params))
        .or_else(|| ctx.opaque(owner_id).map(|o| &o.type_params))
        .map_or_else(Vec::new, |tps| tps.iter().map(|tp| tp.id).collect())
}

fn resolve_extract_ty(ctx: &ResolverCtx, rhs_ty: &Ty) -> Option<Ty> {
    let resolved = ctx.unifier.resolve(rhs_ty);
    let ext_ty = if let Some(ext_ty) =
        crate::passes::pretype::lookup_member_type_on_ty(&ctx.program, &resolved, "Extract")
    {
        match ext_ty {
            Ty::Arrow { ret, .. } => *ret,
            other => other,
        }
    } else {
        let mut visited = HashSet::new();
        let (mid, rec_args) = lookup_method_on_ty(ctx, &resolved, "Extract", &mut visited)?;
        let m = ctx.method(mid)?;
        let r0 = m.returns.first()?;
        if let Some(owner_id) = m.enclosing_datatype
            && !rec_args.is_empty()
        {
            let owner_tps = owner_type_param_ids(ctx, owner_id);
            let mapping: Vec<(u32, Ty)> = owner_tps.into_iter().zip(rec_args).collect();
            r0.ty.substitute_params(&mapping)
        } else {
            r0.ty.clone()
        }
    };
    let resolved_ext = ctx.unifier.resolve(&ext_ty);
    (!matches!(resolved_ext, Ty::Tuple(ref ts) if ts.is_empty())).then_some(resolved_ext)
}

fn check_bind_or_return_stmt(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    lhs_len: usize,
    rhs0_ty: &Ty,
    rhs_len: usize,
    is_var_decl: bool,
    span: bayleaf_core::Span,
) {
    ctx.bind_or_return_info
        .insert(span, (rhs0_ty.clone(), is_var_decl));
    if scope.is_included {
        return;
    }
    let resolved = rhs0_ty.unwrap_subset_base();
    if matches!(resolved, Ty::Proxy(_) | Ty::Error | Ty::TypeParam { .. }) {
        return;
    }
    if crate::passes::pretype::lookup_member_type_on_ty(&ctx.program, resolved, "IsFailure")
        .is_none()
    {
        ctx.error(
            span,
            format!("member 'IsFailure' does not exist in type '{rhs0_ty}'"),
        );
        return;
    }
    let ext_val_count = usize::from(resolve_extract_ty(ctx, resolved).is_some());
    let expected_lhs = ext_val_count + rhs_len.saturating_sub(1);
    if lhs_len != expected_lhs {
        ctx.error(
            span,
            format!(
                "number of lhs ({lhs_len}) must match number of rhs ({expected_lhs}) for a rhs type ({rhs0_ty}) with :-"
            ),
        );
    }
}

pub(crate) enum TmpMemberResolved {
    Expr(TypedExpr),
    Method(DefId, Vec<Ty>, Option<TypedExpr>, Vec<TypedExpr>),
}

pub(crate) fn has_failure_member(ctx: &ResolverCtx, ty: &Ty, member: &str) -> bool {
    let base = ty.unwrap_subset_base();
    if crate::passes::pretype::lookup_member_type_on_ty(&ctx.program, base, member).is_some() {
        return true;
    }
    let mut visited = HashSet::new();
    lookup_method_on_ty(ctx, base, member, &mut visited).is_some()
}

pub(crate) fn resolve_tmp_member(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    tmp_name: &str,
    tmp_ty: &Ty,
    member: &str,
    expected: Option<&Ty>,
    span: Span,
) -> TmpMemberResolved {
    let tmp_ident = Expr::Ident(Ident {
        name: tmp_name.to_owned(),
        span,
    });
    let member_ast = Expr::Member {
        receiver: Box::new(tmp_ident),
        member: Ident {
            name: member.to_owned(),
            span,
        },
        type_args: Vec::new(),
        span,
    };
    let call_ast = Expr::Call {
        callee: Box::new(member_ast.clone()),
        type_args: Vec::new(),
        args: Vec::new(),
        span,
    };
    let mut visited = HashSet::new();
    if lookup_method_on_ty(ctx, tmp_ty.unwrap_subset_base(), member, &mut visited).is_some()
        && let Some(call) = try_resolve_method_call(ctx, scope, &call_ast)
    {
        return TmpMemberResolved::Method(call.method, call.type_args, call.receiver, call.args);
    }
    if matches!(
        crate::passes::pretype::lookup_member_type_on_ty(
            &ctx.program,
            tmp_ty.unwrap_subset_base(),
            member
        ),
        Some(Ty::Arrow { .. })
    ) {
        TmpMemberResolved::Expr(resolve_expr(ctx, scope, &call_ast, expected))
    } else {
        TmpMemberResolved::Expr(resolve_expr(ctx, scope, &member_ast, expected))
    }
}

#[derive(Clone, Copy)]
struct BindTmp<'a> {
    name: &'a str,
    ty: &'a Ty,
    is_ghost: bool,
    span: Span,
}

fn resolve_is_failure_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    tmp: BindTmp<'_>,
    stmts: &mut Vec<TypedStmt>,
) -> TypedExpr {
    match resolve_tmp_member(
        ctx,
        scope,
        tmp.name,
        tmp.ty,
        "IsFailure",
        Some(&Ty::Bool),
        tmp.span,
    ) {
        TmpMemberResolved::Expr(e) => e,
        TmpMemberResolved::Method(mid, targs, rec, args) => {
            let fid = ctx.alloc_local();
            let fname = format!("$bind_fail_{}", fid.0);
            stmts.push(TypedStmt {
                kind: TypedStmtKind::VarDecl {
                    vars: vec![VarDeclHir {
                        id: fid,
                        name: fname.clone(),
                        ty: Ty::Bool,
                        is_ghost: tmp.is_ghost,
                        is_assumption: false,
                        is_new: false,
                        is_older: false,
                        default: None,
                        span: tmp.span,
                    }],
                    init: None,
                },
                span: tmp.span,
            });
            stmts.push(TypedStmt {
                kind: TypedStmtKind::MethodCall {
                    method: mid,
                    type_args: targs,
                    receiver: rec,
                    prefix_k: None,
                    args,
                    outs: vec![TypedAssignLhs::Local(
                        fid,
                        fname.clone(),
                        Ty::Bool,
                        tmp.span,
                    )],
                    by_block: None,
                },
                span: tmp.span,
            });
            TypedExpr {
                kind: TypedExprKind::Local(fid, fname),
                ty: Ty::Bool,
                span: tmp.span,
            }
        }
    }
}

fn append_bind_check_stmts(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    tmp: BindTmp<'_>,
    expect_kind: Option<bayleaf_syntax::ExpectKind>,
    expect_msg: Option<&Expr>,
    stmts: &mut Vec<TypedStmt>,
) {
    let fail_expr = resolve_is_failure_expr(ctx, scope, tmp, stmts);
    if let Some(kind) = expect_kind {
        let rm = expect_msg.map(|m| resolve_expr(ctx, scope, m, Some(&Ty::string())));
        let ok_expr = TypedExpr {
            kind: TypedExprKind::Unary {
                op: UnOp::Not,
                expr: Box::new(fail_expr),
            },
            ty: Ty::Bool,
            span: tmp.span,
        };
        let stmt_kind = match kind {
            bayleaf_syntax::ExpectKind::Expect => TypedStmtKind::Expect {
                expr: ok_expr,
                msg: rm,
            },
            bayleaf_syntax::ExpectKind::Assert => TypedStmtKind::Assert {
                label: None,
                expr: ok_expr,
                by_block: None,
                is_split_here: false,
                is_focus: false,
            },
            bayleaf_syntax::ExpectKind::Assume => TypedStmtKind::Assume {
                expr: ok_expr,
                assume_wf: false,
            },
        };
        stmts.push(TypedStmt {
            kind: stmt_kind,
            span: tmp.span,
        });
        return;
    }
    let mut then_branch = Vec::new();
    if let Some(ret0) = scope.return_vars.first().cloned()
        && has_failure_member(ctx, tmp.ty, "PropagateFailure")
    {
        let ret0_name = scope
            .frames
            .iter()
            .rev()
            .flat_map(|f| f.iter())
            .find_map(|(n, b)| (b.id == ret0.id).then(|| n.clone()))
            .unwrap_or_default();
        let ret0_lhs = TypedAssignLhs::Local(ret0.id, ret0_name, ret0.ty.clone(), tmp.span);
        match resolve_tmp_member(
            ctx,
            scope,
            tmp.name,
            tmp.ty,
            "PropagateFailure",
            Some(&ret0.ty),
            tmp.span,
        ) {
            TmpMemberResolved::Expr(e) => then_branch.push(TypedStmt {
                kind: TypedStmtKind::Assign {
                    lhs: vec![ret0_lhs],
                    rhs: vec![TypedAssignRhs::Expr(e)],
                },
                span: tmp.span,
            }),
            TmpMemberResolved::Method(mid, targs, rec, args) => then_branch.push(TypedStmt {
                kind: TypedStmtKind::MethodCall {
                    method: mid,
                    type_args: targs,
                    receiver: rec,
                    prefix_k: None,
                    args,
                    outs: vec![ret0_lhs],
                    by_block: None,
                },
                span: tmp.span,
            }),
        }
    }
    then_branch.push(TypedStmt {
        kind: TypedStmtKind::Return { values: Vec::new() },
        span: tmp.span,
    });
    stmts.push(TypedStmt {
        kind: TypedStmtKind::If {
            cond: Some(fail_expr),
            then_branch,
            else_branch: None,
        },
        span: tmp.span,
    });
}

fn resolve_extract_into_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    tmp: BindTmp<'_>,
    expected: Option<&Ty>,
    stmts: &mut Vec<TypedStmt>,
) -> TypedExpr {
    match resolve_tmp_member(ctx, scope, tmp.name, tmp.ty, "Extract", expected, tmp.span) {
        TmpMemberResolved::Expr(e) => e,
        TmpMemberResolved::Method(mid, targs, rec, args) => {
            let eid = ctx.alloc_local();
            let ename = format!("$bind_ext_{}", eid.0);
            let ety = expected
                .cloned()
                .unwrap_or_else(|| ctx.unifier.fresh_proxy());
            stmts.push(TypedStmt {
                kind: TypedStmtKind::VarDecl {
                    vars: vec![VarDeclHir {
                        id: eid,
                        name: ename.clone(),
                        ty: ety.clone(),
                        is_ghost: tmp.is_ghost,
                        is_assumption: false,
                        is_new: false,
                        is_older: false,
                        default: None,
                        span: tmp.span,
                    }],
                    init: None,
                },
                span: tmp.span,
            });
            stmts.push(TypedStmt {
                kind: TypedStmtKind::MethodCall {
                    method: mid,
                    type_args: targs,
                    receiver: rec,
                    prefix_k: None,
                    args,
                    outs: vec![TypedAssignLhs::Local(
                        eid,
                        ename.clone(),
                        ety.clone(),
                        tmp.span,
                    )],
                    by_block: None,
                },
                span: tmp.span,
            });
            TypedExpr {
                kind: TypedExprKind::Local(eid, ename),
                ty: ety,
                span: tmp.span,
            }
        }
    }
}

fn hoist_expr_to_local(
    ctx: &mut ResolverCtx,
    expr: TypedExpr,
    prefix: &str,
    is_ghost: bool,
    stmts: &mut Vec<TypedStmt>,
) -> TypedExpr {
    let lid = ctx.alloc_local();
    let lname = format!("{prefix}_{}", lid.0);
    let ty = expr.ty.clone();
    let sp = expr.span;
    stmts.push(TypedStmt {
        kind: TypedStmtKind::VarDecl {
            vars: vec![VarDeclHir {
                id: lid,
                name: lname.clone(),
                ty: ty.clone(),
                is_ghost,
                is_assumption: false,
                is_new: false,
                is_older: false,
                default: None,
                span: sp,
            }],
            init: Some(TypedVarInit::Assign(vec![TypedAssignRhs::Expr(expr)])),
        },
        span: sp,
    });
    TypedExpr {
        kind: TypedExprKind::Local(lid, lname),
        ty,
        span: sp,
    }
}

fn hoist_bind_lhs(
    ctx: &mut ResolverCtx,
    outs: &[TypedAssignLhs],
    is_ghost: bool,
    stmts: &mut Vec<TypedStmt>,
) -> Vec<TypedAssignLhs> {
    outs.iter()
        .map(|lhs| match lhs {
            TypedAssignLhs::Local(..) => lhs.clone(),
            TypedAssignLhs::Field {
                receiver,
                owner,
                field,
                ty,
                span,
            } => {
                if matches!(receiver.kind, TypedExprKind::This) {
                    lhs.clone()
                } else {
                    let rec = hoist_expr_to_local(
                        ctx,
                        receiver.as_ref().clone(),
                        "$lhs_rec",
                        is_ghost,
                        stmts,
                    );
                    TypedAssignLhs::Field {
                        receiver: Box::new(rec),
                        owner: *owner,
                        field: field.clone(),
                        ty: ty.clone(),
                        span: *span,
                    }
                }
            }
            TypedAssignLhs::Index {
                receiver,
                indices,
                ty,
                span,
            } => {
                let rec = hoist_expr_to_local(
                    ctx,
                    receiver.as_ref().clone(),
                    "$lhs_rec",
                    is_ghost,
                    stmts,
                );
                let hoisted_idxs = indices
                    .iter()
                    .map(|idx| hoist_expr_to_local(ctx, idx.clone(), "$lhs_idx", is_ghost, stmts))
                    .collect();
                TypedAssignLhs::Index {
                    receiver: Box::new(rec),
                    indices: hoisted_idxs,
                    ty: ty.clone(),
                    span: *span,
                }
            }
        })
        .collect()
}

#[derive(Clone, Copy)]
struct BindCheckSpec<'a> {
    is_ghost: bool,
    expect_kind: Option<ExpectKind>,
    expect_msg: Option<&'a Expr>,
    span: Span,
}

struct MethodBindCall<'a> {
    method: DefId,
    type_args: Vec<Ty>,
    receiver: Option<TypedExpr>,
    prefix_k: Option<Box<TypedExpr>>,
    args: Vec<TypedExpr>,
    rhs0_ty: &'a Ty,
    shift_void: bool,
}

struct OwnedBindTmp {
    id: LocalId,
    name: String,
    ty: Ty,
    is_ghost: bool,
    span: Span,
}

impl OwnedBindTmp {
    fn as_bind_tmp(&self) -> BindTmp<'_> {
        BindTmp {
            name: &self.name,
            ty: &self.ty,
            is_ghost: self.is_ghost,
            span: self.span,
        }
    }

    fn as_lhs(&self) -> TypedAssignLhs {
        TypedAssignLhs::Local(self.id, self.name.clone(), self.ty.clone(), self.span)
    }
}

fn alloc_bind_tmp(
    ctx: &mut ResolverCtx,
    tmp_ty: Ty,
    is_ghost: bool,
    init: Option<TypedVarInit>,
    span: Span,
    stmts: &mut Vec<TypedStmt>,
) -> OwnedBindTmp {
    let id = ctx.alloc_local();
    let name = format!("$bind_tmp_{}", id.0);
    let tmp_var = VarDeclHir {
        id,
        name: name.clone(),
        ty: tmp_ty.clone(),
        is_ghost,
        is_assumption: false,
        is_new: false,
        is_older: false,
        default: None,
        span,
    };
    stmts.push(TypedStmt {
        kind: TypedStmtKind::VarDecl {
            vars: vec![tmp_var],
            init,
        },
        span,
    });
    OwnedBindTmp {
        id,
        name,
        ty: tmp_ty,
        is_ghost,
        span,
    }
}

fn push_bind_tmp_check(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    tmp: &OwnedBindTmp,
    spec: BindCheckSpec<'_>,
    stmts: &mut Vec<TypedStmt>,
) {
    scope.push_frame();
    scope.insert(
        tmp.name.clone(),
        LocalBinding {
            id: tmp.id,
            ty: tmp.ty.clone(),
            is_ghost: tmp.is_ghost,
            is_mutable: false,
        },
    );
    append_bind_check_stmts(
        ctx,
        scope,
        tmp.as_bind_tmp(),
        spec.expect_kind,
        spec.expect_msg,
        stmts,
    );
}

fn captured_outs_to_rhs(
    captured_outs: Vec<(LocalId, String, Ty)>,
    span: Span,
) -> Vec<TypedAssignRhs> {
    captured_outs
        .into_iter()
        .map(|(oid, oname, oty)| {
            TypedAssignRhs::Expr(TypedExpr {
                kind: TypedExprKind::Local(oid, oname),
                ty: oty,
                span,
            })
        })
        .collect()
}

fn append_bind_method_assign_stmts(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    tmp: &OwnedBindTmp,
    hoisted_outs: Vec<TypedAssignLhs>,
    captured_outs: Vec<(LocalId, String, Ty)>,
    shift_void: bool,
    stmts: &mut Vec<TypedStmt>,
) {
    let span = tmp.span;
    if !captured_outs.is_empty() {
        if shift_void {
            stmts.push(TypedStmt {
                kind: TypedStmtKind::Assign {
                    lhs: hoisted_outs,
                    rhs: captured_outs_to_rhs(captured_outs, span),
                },
                span,
            });
            return;
        }
        let exp0 = hoisted_outs.first().map(|lhs0| lhs0.ty().clone());
        if has_failure_member(ctx, &tmp.ty, "Extract") {
            let ext_expr =
                resolve_extract_into_expr(ctx, scope, tmp.as_bind_tmp(), exp0.as_ref(), stmts);
            let mut rhs_all = Vec::with_capacity(hoisted_outs.len());
            rhs_all.push(TypedAssignRhs::Expr(ext_expr));
            rhs_all.extend(captured_outs_to_rhs(captured_outs, span));
            stmts.push(TypedStmt {
                kind: TypedStmtKind::Assign {
                    lhs: hoisted_outs,
                    rhs: rhs_all,
                },
                span,
            });
        } else {
            stmts.push(TypedStmt {
                kind: TypedStmtKind::Assign {
                    lhs: hoisted_outs[1..].to_vec(),
                    rhs: captured_outs_to_rhs(captured_outs, span),
                },
                span,
            });
        }
        return;
    }
    if !shift_void
        && let Some(lhs0) = hoisted_outs.first().cloned()
        && has_failure_member(ctx, &tmp.ty, "Extract")
    {
        let exp0 = lhs0.ty().clone();
        match resolve_tmp_member(ctx, scope, &tmp.name, &tmp.ty, "Extract", Some(&exp0), span) {
            TmpMemberResolved::Expr(e) => stmts.push(TypedStmt {
                kind: TypedStmtKind::Assign {
                    lhs: vec![lhs0],
                    rhs: vec![TypedAssignRhs::Expr(e)],
                },
                span,
            }),
            TmpMemberResolved::Method(mid, targs, rec, args) => stmts.push(TypedStmt {
                kind: TypedStmtKind::MethodCall {
                    method: mid,
                    type_args: targs,
                    receiver: rec,
                    prefix_k: None,
                    args,
                    outs: vec![lhs0],
                    by_block: None,
                },
                span,
            }),
        }
    }
}

fn build_bind_or_return_method_stmts(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    r_vars: Option<Vec<VarDeclHir>>,
    call: MethodBindCall<'_>,
    outs: &[TypedAssignLhs],
    spec: BindCheckSpec<'_>,
) -> Option<Vec<TypedStmt>> {
    let tmp_ty = ctx.unifier.resolve(call.rhs0_ty);
    if !has_failure_member(ctx, &tmp_ty, "IsFailure") {
        return None;
    }
    let span = spec.span;
    let mut stmts = Vec::new();
    if let Some(vars) = r_vars {
        stmts.push(TypedStmt {
            kind: TypedStmtKind::VarDecl { vars, init: None },
            span,
        });
    }
    let hoisted_outs = hoist_bind_lhs(ctx, outs, spec.is_ghost, &mut stmts);
    let tmp = alloc_bind_tmp(ctx, tmp_ty, spec.is_ghost, None, span, &mut stmts);

    let use_parallel = hoisted_outs.len() >= 2 || (call.shift_void && !hoisted_outs.is_empty());
    let mut mc_outs = Vec::with_capacity(hoisted_outs.len() + 1);
    mc_outs.push(tmp.as_lhs());
    let mut captured_outs: Vec<(LocalId, String, Ty)> = Vec::new();
    let start_idx = usize::from(!call.shift_void);
    if use_parallel {
        for lhs_i in hoisted_outs.iter().skip(start_idx) {
            let oid = ctx.alloc_local();
            let oname = format!("$bind_out_{}", oid.0);
            let oty = lhs_i.ty().clone();
            stmts.push(TypedStmt {
                kind: TypedStmtKind::VarDecl {
                    vars: vec![VarDeclHir {
                        id: oid,
                        name: oname.clone(),
                        ty: oty.clone(),
                        is_ghost: spec.is_ghost,
                        is_assumption: false,
                        is_new: false,
                        is_older: false,
                        default: None,
                        span,
                    }],
                    init: None,
                },
                span,
            });
            mc_outs.push(TypedAssignLhs::Local(oid, oname.clone(), oty.clone(), span));
            captured_outs.push((oid, oname, oty));
        }
    } else {
        mc_outs.extend(hoisted_outs.iter().skip(start_idx).cloned());
    }

    stmts.push(TypedStmt {
        kind: TypedStmtKind::MethodCall {
            method: call.method,
            type_args: call.type_args,
            receiver: call.receiver,
            prefix_k: call.prefix_k,
            args: call.args,
            outs: mc_outs,
            by_block: None,
        },
        span,
    });

    push_bind_tmp_check(ctx, scope, &tmp, spec, &mut stmts);
    append_bind_method_assign_stmts(
        ctx,
        scope,
        &tmp,
        hoisted_outs,
        captured_outs,
        call.shift_void,
        &mut stmts,
    );
    scope.pop_frame();
    Some(stmts)
}

fn build_bind_or_return_vardecl_expr_stmts(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    r_vars: Vec<VarDeclHir>,
    rhs0_expr: TypedExpr,
    resolved_rhs_vec: &mut [TypedAssignRhs],
    spec: BindCheckSpec<'_>,
) -> Option<Vec<TypedStmt>> {
    let tmp_ty = ctx.unifier.resolve(&rhs0_expr.ty);
    if !has_failure_member(ctx, &tmp_ty, "IsFailure") {
        return None;
    }
    let ext_opt = resolve_extract_ty(ctx, &tmp_ty);
    let shift_void =
        ext_opt.is_none() || matches!(ext_opt, Some(Ty::Tuple(ref ts)) if ts.is_empty());
    let mut stmts = Vec::new();
    let tmp = alloc_bind_tmp(
        ctx,
        tmp_ty,
        spec.is_ghost,
        Some(TypedVarInit::Assign(vec![TypedAssignRhs::Expr(rhs0_expr)])),
        spec.span,
        &mut stmts,
    );
    push_bind_tmp_check(ctx, scope, &tmp, spec, &mut stmts);
    if shift_void {
        let rest_init = (resolved_rhs_vec.len() > 1)
            .then(|| TypedVarInit::Assign(resolved_rhs_vec[1..].to_vec()));
        stmts.push(TypedStmt {
            kind: TypedStmtKind::VarDecl {
                vars: r_vars,
                init: rest_init,
            },
            span: spec.span,
        });
    } else {
        let exp0 = if r_vars.len() == 1 || resolved_rhs_vec.len() > 1 {
            r_vars.first().map(|v| v.ty.clone())
        } else {
            ext_opt
        };
        let ext_expr =
            resolve_extract_into_expr(ctx, scope, tmp.as_bind_tmp(), exp0.as_ref(), &mut stmts);
        resolved_rhs_vec[0] = TypedAssignRhs::Expr(ext_expr);
        stmts.push(TypedStmt {
            kind: TypedStmtKind::VarDecl {
                vars: r_vars,
                init: Some(TypedVarInit::Assign(resolved_rhs_vec.to_vec())),
            },
            span: spec.span,
        });
    }
    scope.pop_frame();
    Some(stmts)
}

fn build_bind_or_return_assign_expr_stmts(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    r_lhs: &[TypedAssignLhs],
    rhs0_expr: TypedExpr,
    r_rhs: &mut [TypedAssignRhs],
    spec: BindCheckSpec<'_>,
) -> Option<Vec<TypedStmt>> {
    let tmp_ty = ctx.unifier.resolve(&rhs0_expr.ty);
    if !has_failure_member(ctx, &tmp_ty, "IsFailure") {
        return None;
    }
    let ext_opt = resolve_extract_ty(ctx, &tmp_ty);
    let shift_void =
        ext_opt.is_none() || matches!(ext_opt, Some(Ty::Tuple(ref ts)) if ts.is_empty());
    let mut stmts = Vec::new();
    let hoisted_lhs = hoist_bind_lhs(ctx, r_lhs, spec.is_ghost, &mut stmts);
    let tmp = alloc_bind_tmp(
        ctx,
        tmp_ty,
        spec.is_ghost,
        Some(TypedVarInit::Assign(vec![TypedAssignRhs::Expr(rhs0_expr)])),
        spec.span,
        &mut stmts,
    );
    push_bind_tmp_check(ctx, scope, &tmp, spec, &mut stmts);
    if shift_void {
        if !hoisted_lhs.is_empty() && r_rhs.len() > 1 {
            stmts.push(TypedStmt {
                kind: TypedStmtKind::Assign {
                    lhs: hoisted_lhs,
                    rhs: r_rhs[1..].to_vec(),
                },
                span: spec.span,
            });
        }
    } else {
        let exp0 = hoisted_lhs.first().map(|l| l.ty().clone());
        let ext_expr =
            resolve_extract_into_expr(ctx, scope, tmp.as_bind_tmp(), exp0.as_ref(), &mut stmts);
        r_rhs[0] = TypedAssignRhs::Expr(ext_expr);
        if !hoisted_lhs.is_empty() {
            stmts.push(TypedStmt {
                kind: TypedStmtKind::Assign {
                    lhs: hoisted_lhs,
                    rhs: r_rhs.to_vec(),
                },
                span: spec.span,
            });
        }
    }
    scope.pop_frame();
    Some(stmts)
}

fn lookup_method_on_ty(
    ctx: &ResolverCtx,
    ty: &Ty,
    name: &str,
    visited: &mut HashSet<DefId>,
) -> Option<(DefId, Vec<Ty>)> {
    match ty.unwrap_subset_base() {
        Ty::Class { id, args, .. } => {
            let cl = ctx.class_decl(*id)?;
            for mid in &cl.methods {
                if let Some(m) = ctx.method(*mid)
                    && m.name == name
                {
                    return Some((*mid, args.clone()));
                }
            }
            for ext in &cl.extends {
                let sub_ext = instantiate_ext_ty(ext, &cl.type_params, args);
                if let Some(found) = lookup_method_on_ty(ctx, &sub_ext, name, visited) {
                    return Some(found);
                }
            }
            None
        }
        Ty::Trait { id, args, .. } => {
            if !visited.insert(*id) {
                return None;
            }
            let tr = ctx.trait_decl(*id)?;
            for mid in &tr.methods {
                if let Some(m) = ctx.method(*mid)
                    && m.name == name
                {
                    return Some((*mid, args.clone()));
                }
            }
            for ext in &tr.extends {
                let sub_ext = instantiate_ext_ty(ext, &tr.type_params, args);
                if let Some(found) = lookup_method_on_ty(ctx, &sub_ext, name, visited) {
                    return Some(found);
                }
            }
            None
        }
        Ty::Datatype { id, args, .. } => {
            let dt = ctx.datatype(*id)?;
            for mid in &dt.methods {
                if let Some(m) = ctx.method(*mid)
                    && m.name == name
                {
                    return Some((*mid, args.clone()));
                }
            }
            for ext in &dt.extends {
                let sub_ext = instantiate_ext_ty(ext, &dt.type_params, args);
                if let Some(found) = lookup_method_on_ty(ctx, &sub_ext, name, visited) {
                    return Some(found);
                }
            }
            None
        }
        Ty::Newtype { id, .. } => {
            let nt = ctx.newtype(*id)?;
            for mid in &nt.methods {
                if let Some(m) = ctx.method(*mid)
                    && m.name == name
                {
                    return Some((*mid, Vec::new()));
                }
            }
            for ext in &nt.extends {
                if let Some(found) = lookup_method_on_ty(ctx, ext, name, visited) {
                    return Some(found);
                }
            }
            lookup_method_on_ty(ctx, &nt.base, name, visited)
        }
        Ty::Opaque { id, args, .. } => {
            let op = ctx.opaque(*id)?;
            for mid in &op.methods {
                if let Some(m) = ctx.method(*mid)
                    && m.name == name
                {
                    return Some((*mid, args.clone()));
                }
            }
            for ext in &op.extends {
                let sub_ext = instantiate_ext_ty(ext, &op.type_params, args);
                if let Some(found) = lookup_method_on_ty(ctx, &sub_ext, name, visited) {
                    return Some(found);
                }
            }
            None
        }
        _ => None,
    }
}

fn instantiate_ext_ty(ext: &Ty, tps: &[TypeParamHir], args: &[Ty]) -> Ty {
    let mapping: Vec<(u32, Ty)> = tps.iter().map(|tp| tp.id).zip(args.to_vec()).collect();
    ext.substitute_params(&mapping)
}

fn lookup_method_in_typedef(ctx: &ResolverCtx, tdef: &TypeDef, name: &str) -> Option<DefId> {
    let mut visited = HashSet::new();
    let owner_id = match tdef {
        TypeDef::Datatype(id)
        | TypeDef::Class { id, .. }
        | TypeDef::Trait { id, .. }
        | TypeDef::Newtype { id, .. }
        | TypeDef::Opaque(id) => *id,
        TypeDef::Subset(_) | TypeDef::Synonym { .. } => return None,
    };
    lookup_method_in_owner(ctx, owner_id, name, &mut visited)
}

fn lookup_method_in_owner(
    ctx: &ResolverCtx,
    owner_id: DefId,
    name: &str,
    visited: &mut HashSet<DefId>,
) -> Option<DefId> {
    if !visited.insert(owner_id) {
        return None;
    }
    let (method_ids, extends): (&[DefId], &[Ty]) = if let Some(d) = ctx.datatype(owner_id) {
        (&d.methods, &d.extends)
    } else if let Some(c) = ctx.class_decl(owner_id) {
        (&c.methods, &c.extends)
    } else if let Some(t) = ctx.trait_decl(owner_id) {
        (&t.methods, &t.extends)
    } else if let Some(n) = ctx.newtype(owner_id) {
        (&n.methods, &n.extends)
    } else {
        let o = ctx.opaque(owner_id)?;
        (&o.methods, &o.extends)
    };
    if let Some(mid) = method_ids
        .iter()
        .copied()
        .find(|mid| ctx.method(*mid).is_some_and(|m| m.name == name))
    {
        return Some(mid);
    }
    extends.iter().find_map(|ext| {
        if let Ty::Trait { id: tid, .. } = ext {
            lookup_method_in_owner(ctx, *tid, name, visited)
        } else {
            None
        }
    })
}

struct ResolvedMethodCall {
    method: DefId,
    type_args: Vec<Ty>,
    receiver: Option<TypedExpr>,
    prefix_k: Option<TypedExpr>,
    args: Vec<TypedExpr>,
    returns: Vec<Ty>,
}

type MethodCalleeResolution = (DefId, Option<TypedExpr>, Option<usize>, Vec<Ty>);
type ExportMethodSig = (Vec<Ty>, Vec<Ty>);

struct MethodCallSubsts {
    mapping: Vec<(u32, Ty)>,
    osubst: Vec<(DefId, Ty)>,
    p_osubst: Vec<(DefId, Vec<u32>, Ty)>,
    export_sig: Option<ExportMethodSig>,
}

type MethodCallParts<'a> = (&'a Expr, &'a [TypeExpr], Option<&'a Expr>, &'a [Expr]);

fn extract_method_call_parts(expr: &Expr) -> Option<MethodCallParts<'_>> {
    match expr {
        Expr::Call {
            callee,
            type_args,
            args,
            ..
        } => Some((callee.as_ref(), type_args.as_slice(), None, args.as_slice())),
        Expr::PrefixCall {
            callee,
            type_args,
            k,
            args,
            ..
        } => Some((
            callee.as_ref(),
            type_args.as_slice(),
            Some(k.as_ref()),
            args.as_slice(),
        )),
        Expr::Apply { callee, args, .. } => Some((callee.as_ref(), &[][..], None, args.as_slice())),
        _ => None,
    }
}

fn resolve_method_callee(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    callee: &Expr,
) -> Option<MethodCalleeResolution> {
    match callee {
        Expr::Ident(id) => {
            if scope.lookup(&id.name).is_some() {
                return None;
            }
            if let Some((this_ty, _)) = scope.this_binding.clone()
                && let Some((mid, rec_ta)) = {
                    let mut visited = HashSet::new();
                    lookup_method_on_ty(ctx, &this_ty, &id.name, &mut visited)
                }
            {
                Some((
                    mid,
                    Some(TypedExpr {
                        kind: TypedExprKind::This,
                        ty: this_ty,
                        span: id.span,
                    }),
                    None,
                    rec_ta,
                ))
            } else if let Some(owner_id) = scope.enclosing_datatype
                && let Some(mid) = lookup_method_by_owner(ctx, owner_id, &id.name)
            {
                Some((mid, None, None, Vec::new()))
            } else if let Some(val) = ctx.lookup_value_in_mod(scope.mod_idx, &id.name)
                && let Some(mid) = extract_method_def(val)
            {
                Some((mid, None, None, Vec::new()))
            } else {
                None
            }
        }
        Expr::Member {
            receiver, member, ..
        } => {
            let type_path_opt: Option<Vec<String>> = match receiver.as_ref() {
                Expr::TypeAppliedIdent { ident, .. } => Some(vec![ident.name.clone()]),
                _ => try_extract_module_path(receiver),
            };
            if let Some(mod_path) = type_path_opt {
                let shadowed_by_local = mod_path.len() == 1 && scope.lookup(&mod_path[0]).is_some();
                if !shadowed_by_local
                    && let Some(tdef) = ctx.lookup_type_def(scope.mod_idx, &mod_path)
                {
                    let mid = lookup_method_in_typedef(ctx, &tdef, &member.name)?;
                    return Some((mid, None, None, Vec::new()));
                }
                if !shadowed_by_local
                    && let Some(raw_t_mod) = ctx.lookup_module_path(scope.mod_idx, &mod_path)
                {
                    let t_mod = ctx.effective_mod_view(scope.mod_idx, raw_t_mod);
                    if let Some(val) = ctx.lookup_value_in_mod(t_mod, &member.name) {
                        let mid = extract_method_def(val)?;
                        return Some((mid, None, Some(t_mod), Vec::new()));
                    }
                    if ctx.modules[t_mod].submodules.contains_key(&member.name)
                        || ctx.modules[t_mod].alias_imports.contains_key(&member.name)
                    {
                        return None;
                    }
                }
            }
            let (mid, rec, rec_ta) =
                resolve_instance_method_call(ctx, scope, receiver, &member.name)?;
            Some((mid, rec, None, rec_ta))
        }
        _ => None,
    }
}

fn build_method_type_substs(
    ctx: &ResolverCtx,
    scope: &LocalScope,
    m: &crate::model::hir::MethodHir,
    receiver: Option<&TypedExpr>,
    target_mod: Option<usize>,
    targs: &[Ty],
    extra_type_args: &[Ty],
) -> MethodCallSubsts {
    let mut mapping: Vec<(u32, Ty)> = Vec::new();
    if let Some(owner_id) = m.enclosing_datatype {
        let owner_tps = owner_type_param_ids(ctx, owner_id);
        let rec_args: Vec<Ty> = receiver.map_or_else(
            || extra_type_args.to_vec(),
            |rec| {
                let rty = ctx.unifier.resolve(&rec.ty);
                crate::passes::expr_resolve::project_owner_type_args(ctx, &rty, owner_id)
                    .unwrap_or_else(|| extra_type_args.to_vec())
            },
        );
        for (idx, tp_id) in owner_tps.into_iter().enumerate() {
            if let Some(arg_ty) = rec_args.get(idx) {
                mapping.push((tp_id, arg_ty.clone()));
            }
        }
    }
    let fn_mapping: Vec<(u32, Ty)> = m
        .type_params
        .iter()
        .map(|tp| tp.id)
        .zip(targs.iter().cloned())
        .collect();
    mapping.extend(fn_mapping);
    let mut osubst: Vec<(DefId, Ty)> =
        target_mod.map_or_else(Vec::new, |tm| ctx.modules[tm].opaque_subst.clone());
    if target_mod != Some(scope.mod_idx) {
        osubst.extend(ctx.modules[scope.mod_idx].opaque_subst.iter().cloned());
    }
    let mut p_osubst: Vec<(DefId, Vec<u32>, Ty)> =
        target_mod.map_or_else(Vec::new, |tm| ctx.modules[tm].param_opaque_subst.clone());
    if target_mod != Some(scope.mod_idx) {
        p_osubst.extend(
            ctx.modules[scope.mod_idx]
                .param_opaque_subst
                .iter()
                .cloned(),
        );
    }
    let export_sig = target_mod.and_then(|tm| ctx.export_method_sigs.get(&(tm, m.id)).cloned());
    MethodCallSubsts {
        mapping,
        osubst,
        p_osubst,
        export_sig,
    }
}

fn apply_method_ty_substs(ctx: &ResolverCtx, raw: &Ty, substs: &MethodCallSubsts) -> Ty {
    let mut ty = ctx.unifier.resolve(raw).substitute_params(&substs.mapping);
    if !substs.osubst.is_empty() {
        ty = ty.substitute_opaques(&substs.osubst);
    }
    if !substs.p_osubst.is_empty() {
        ty = ty.substitute_param_opaques(&substs.p_osubst);
    }
    ty
}

fn freshen_raw_proxies(ctx: &mut ResolverCtx, ty: &Ty, cache: &mut HashMap<u32, Ty>) -> Ty {
    match ty {
        Ty::Proxy(pid) => cache
            .entry(*pid)
            .or_insert_with(|| ctx.unifier.fresh_proxy())
            .clone(),
        Ty::Newtype { .. } | Ty::Subset { .. } => ctx.unifier.resolve(ty),
        _ => ty.map_children(&mut |child| freshen_raw_proxies(ctx, child, cache)),
    }
}

fn method_param_expected(
    ctx: &mut ResolverCtx,
    m: &crate::model::hir::MethodHir,
    substs: &MethodCallSubsts,
    pidx: usize,
    proxy_cache: &mut HashMap<u32, Ty>,
) -> Option<Ty> {
    let raw = substs
        .export_sig
        .as_ref()
        .and_then(|(ep, _)| ep.get(pidx).cloned())
        .or_else(|| m.params.get(pidx).map(|p| p.ty.clone()))?;
    let freshened = freshen_raw_proxies(ctx, &raw, proxy_cache);
    Some(apply_method_ty_substs(ctx, &freshened, substs))
}

fn resolve_named_method_args(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    m: &crate::model::hir::MethodHir,
    target_mod: Option<usize>,
    clean_receiver: Option<&TypedExpr>,
    substs: &MethodCallSubsts,
    args: &[Expr],
) -> Vec<TypedExpr> {
    let mut proxy_cache = HashMap::new();
    let mut ordered: Vec<Option<TypedExpr>> = vec![None; m.params.len()];
    for (pos, arg) in args.iter().enumerate() {
        match arg {
            Expr::NamedArg { name, value, span } => {
                if let Some(pidx) = m.params.iter().position(|p| p.name == name.name) {
                    if ordered[pidx].is_some() {
                        ctx.error(*span, format!("duplicate binding named '{}'", name.name));
                    }
                    let exp = method_param_expected(ctx, m, substs, pidx, &mut proxy_cache);
                    ordered[pidx] = Some(resolve_expr(ctx, scope, value, exp.as_ref()));
                } else {
                    ctx.error(
                        name.span,
                        format!(
                            "the binding named '{}' does not correspond to any formal parameter",
                            name.name
                        ),
                    );
                    let _ = resolve_expr(ctx, scope, value, None);
                }
            }
            other => {
                if pos < m.params.len() {
                    let exp = method_param_expected(ctx, m, substs, pos, &mut proxy_cache);
                    ordered[pos] = Some(resolve_expr(ctx, scope, other, exp.as_ref()));
                }
            }
        }
    }
    let param_defaults: Vec<(LocalId, Option<&TypedExpr>)> = m
        .params
        .iter()
        .map(|p| (p.id, p.default.as_deref()))
        .collect();
    fill_default_arg_slots(
        ctx,
        target_mod,
        clean_receiver,
        &param_defaults,
        &substs.mapping,
        &mut ordered,
    );
    ordered
        .into_iter()
        .map(|opt| {
            opt.unwrap_or_else(|| TypedExpr {
                kind: TypedExprKind::Error,
                ty: Ty::Error,
                span: Span::dummy(),
            })
        })
        .collect()
}

fn resolve_method_call_args(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    m: &crate::model::hir::MethodHir,
    target_mod: Option<usize>,
    clean_receiver: Option<&TypedExpr>,
    substs: &MethodCallSubsts,
    args: &[Expr],
) -> Vec<TypedExpr> {
    let has_named = args.iter().any(|a| matches!(a, Expr::NamedArg { .. }));
    let prev_call_args = scope.in_call_args;
    scope.in_call_args = true;
    let r_args: Vec<TypedExpr> = if has_named {
        resolve_named_method_args(ctx, scope, m, target_mod, clean_receiver, substs, args)
    } else {
        let mut proxy_cache = HashMap::new();
        let mut pos_args = Vec::with_capacity(args.len().max(m.params.len()));
        for (idx, a) in args.iter().enumerate() {
            let exp = method_param_expected(ctx, m, substs, idx, &mut proxy_cache);
            pos_args.push(resolve_expr(ctx, scope, a, exp.as_ref()));
        }
        if pos_args.len() < m.params.len() {
            let mut slots: Vec<Option<TypedExpr>> = vec![None; m.params.len()];
            for (i, e) in pos_args.into_iter().enumerate() {
                slots[i] = Some(e);
            }
            let param_defaults: Vec<(LocalId, Option<&TypedExpr>)> = m
                .params
                .iter()
                .map(|p| (p.id, p.default.as_deref()))
                .collect();
            fill_default_arg_slots(
                ctx,
                target_mod,
                clean_receiver,
                &param_defaults,
                &substs.mapping,
                &mut slots,
            );
            let mut filled = Vec::with_capacity(slots.len());
            for s in slots {
                let Some(e) = s else { break };
                filled.push(e);
            }
            filled
        } else {
            pos_args
        }
    };
    scope.in_call_args = prev_call_args;
    r_args
}

fn try_resolve_method_call(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    expr: &Expr,
) -> Option<ResolvedMethodCall> {
    let (callee, type_args, prefix_k, args) = extract_method_call_parts(expr)?;
    let (m_id, receiver, target_mod, extra_type_args) = resolve_method_callee(ctx, scope, callee)?;
    let m = ctx.method(m_id)?.clone();
    let rk = prefix_k.map(|k| resolve_expr(ctx, scope, k, Some(&Ty::Ordinal)));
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
    let clean_receiver = match receiver {
        Some(TypedExpr {
            kind: TypedExprKind::This,
            ..
        }) => None,
        other => other,
    };
    let mut substs = build_method_type_substs(
        ctx,
        scope,
        &m,
        clean_receiver.as_ref(),
        target_mod,
        &targs,
        &extra_type_args,
    );
    // Ensure all owner type params have an entry (fresh proxy if receiver lacked one).
    if let Some(owner_id) = m.enclosing_datatype {
        let owner_tps = owner_type_param_ids(ctx, owner_id);
        for tp_id in owner_tps {
            if !substs.mapping.iter().any(|(id, _)| *id == tp_id) {
                substs.mapping.push((tp_id, ctx.unifier.fresh_proxy()));
            }
        }
    }
    let r_args = resolve_method_call_args(
        ctx,
        scope,
        &m,
        target_mod,
        clean_receiver.as_ref(),
        &substs,
        args,
    );
    let raw_rets: Vec<Ty> = substs.export_sig.as_ref().map_or_else(
        || m.returns.iter().map(|r| r.ty.clone()).collect(),
        |(_, er)| er.clone(),
    );
    let sub_returns: Vec<Ty> = raw_rets
        .iter()
        .map(|r| {
            let ty = apply_method_ty_substs(ctx, r, &substs);
            ctx.unifier.resolve(&ty)
        })
        .collect();
    Some(ResolvedMethodCall {
        method: m_id,
        type_args: targs.into_iter().map(|t| ctx.unifier.resolve(&t)).collect(),
        receiver: clean_receiver,
        prefix_k: rk,
        args: r_args,
        returns: sub_returns,
    })
}

fn extract_method_def(val: ValueDef) -> Option<DefId> {
    match val {
        ValueDef::Method(id) => Some(id),
        ValueDef::Overloaded(candidates) => candidates.into_iter().find_map(|v| match v {
            ValueDef::Method(id) => Some(id),
            _ => None,
        }),
        _ => None,
    }
}

fn resolve_instance_method_call(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    receiver: &Expr,
    method_name: &str,
) -> Option<(DefId, Option<TypedExpr>, Vec<Ty>)> {
    if !ctx.program.methods.iter().any(|m| m.name == method_name) {
        return None;
    }
    let unifier_snap = ctx.unifier.clone();
    let diag_len = ctx.diagnostics.len();
    let dm_len = ctx.deferred_members.len();
    let dib_len = ctx.deferred_in_bounds.len();
    let scope_snap = scope.clone();

    let rec = resolve_expr(ctx, scope, receiver, None);
    let rec_ty = ctx.unifier.resolve(&rec.ty);
    let mut visited = HashSet::new();
    if let Some((mid, type_args)) = lookup_method_on_ty(ctx, &rec_ty, method_name, &mut visited) {
        Some((mid, Some(rec), type_args))
    } else {
        ctx.unifier = unifier_snap;
        ctx.diagnostics.truncate(diag_len);
        ctx.deferred_members.truncate(dm_len);
        ctx.deferred_in_bounds.truncate(dib_len);
        *scope = scope_snap;
        None
    }
}

fn lookup_method_by_owner(ctx: &ResolverCtx, owner_id: DefId, name: &str) -> Option<DefId> {
    let mut visited = HashSet::new();
    lookup_method_by_owner_inner(ctx, owner_id, name, &mut visited)
}

fn lookup_method_by_owner_inner(
    ctx: &ResolverCtx,
    owner_id: DefId,
    name: &str,
    visited: &mut HashSet<DefId>,
) -> Option<DefId> {
    if !visited.insert(owner_id) {
        return None;
    }
    let (method_ids, extends): (&[DefId], &[Ty]) = if let Some(d) = ctx.datatype(owner_id) {
        (&d.methods, &d.extends)
    } else if let Some(c) = ctx.class_decl(owner_id) {
        (&c.methods, &c.extends)
    } else if let Some(t) = ctx.trait_decl(owner_id) {
        (&t.methods, &t.extends)
    } else if let Some(n) = ctx.newtype(owner_id) {
        (&n.methods, &n.extends)
    } else {
        let o = ctx.opaque(owner_id)?;
        (&o.methods, &o.extends)
    };
    if let Some(mid) = method_ids
        .iter()
        .copied()
        .find(|mid| ctx.method(*mid).is_some_and(|m| m.name == name))
    {
        return Some(mid);
    }
    extends.iter().find_map(|ext| {
        if let Ty::Trait { id: tid, .. } = ext {
            lookup_method_by_owner_inner(ctx, *tid, name, visited)
        } else {
            None
        }
    })
}

enum RevealLookup {
    Def(DefId),
    MethodError(bayleaf_core::Span),
    Missing,
}

fn resolve_reveal_target(ctx: &ResolverCtx, scope: &LocalScope, expr: &Expr) -> RevealLookup {
    let target = match expr {
        Expr::Call { callee, args, .. } | Expr::Apply { callee, args, .. } if args.is_empty() => {
            callee.as_ref()
        }
        _ => expr,
    };
    let Some(segs) = try_extract_module_path(target) else {
        return RevealLookup::Missing;
    };
    let Some(last) = segs.last() else {
        return RevealLookup::Missing;
    };
    if segs.len() == 1
        && let Some(owner_id) = scope.enclosing_datatype
    {
        let fn_ids: &[DefId] = if let Some(d) = ctx.datatype(owner_id) {
            &d.functions
        } else if let Some(c) = ctx.class_decl(owner_id) {
            &c.functions
        } else if let Some(t) = ctx.trait_decl(owner_id) {
            &t.functions
        } else if let Some(n) = ctx.newtype(owner_id) {
            &n.functions
        } else if let Some(o) = ctx.opaque(owner_id) {
            &o.functions
        } else {
            &[]
        };
        if let Some(fid) = fn_ids
            .iter()
            .copied()
            .find(|fid| ctx.function(*fid).is_some_and(|f| f.name == *last))
        {
            return RevealLookup::Def(fid);
        }
    }
    if segs.len() >= 2
        && let Some(tdef) = ctx.lookup_type_def(scope.mod_idx, &segs[..segs.len() - 1])
    {
        if let Some(fid) = crate::passes::expr_resolve::lookup_fn_in_typedef(ctx, &tdef, last) {
            return RevealLookup::Def(fid);
        }
        if let Some(cid) = crate::passes::expr_resolve::lookup_const_in_typedef(ctx, &tdef, last) {
            return RevealLookup::Def(cid);
        }
    }
    let target_mod = if segs.len() == 1 {
        scope.mod_idx
    } else {
        let Some(tm) = ctx.lookup_module_path(scope.mod_idx, &segs[..segs.len() - 1]) else {
            return RevealLookup::Missing;
        };
        tm
    };
    match ctx.lookup_value_in_mod(target_mod, last) {
        Some(ValueDef::Function(fid) | ValueDef::Const(fid)) => RevealLookup::Def(fid),
        Some(ValueDef::Method(_)) => {
            RevealLookup::MethodError(crate::passes::stmt_resolve::reveal_expr_span(expr))
        }
        Some(ValueDef::Overloaded(candidates)) => candidates
            .into_iter()
            .find_map(|v| match v {
                ValueDef::Function(fid) | ValueDef::Const(fid) => Some(fid),
                _ => None,
            })
            .map_or(RevealLookup::Missing, RevealLookup::Def),
        _ => RevealLookup::Missing,
    }
}

fn strip_reveal_prefix_expr(expr: &Expr) -> Option<Expr> {
    match expr {
        Expr::Ident(id) if id.name.starts_with("reveal_") => {
            Some(Expr::Ident(bayleaf_syntax::Ident {
                name: id.name.strip_prefix("reveal_")?.to_owned(),
                span: id.span,
            }))
        }
        Expr::Member {
            receiver,
            member,
            type_args,
            span,
        } if member.name.starts_with("reveal_") => Some(Expr::Member {
            receiver: receiver.clone(),
            member: bayleaf_syntax::Ident {
                name: member.name.strip_prefix("reveal_")?.to_owned(),
                span: member.span,
            },
            type_args: type_args.clone(),
            span: *span,
        }),
        _ => None,
    }
}

#[must_use]
fn reveal_expr_span(expr: &Expr) -> bayleaf_core::Span {
    match expr {
        Expr::Ident(id) => id.span,
        Expr::Member { member, .. } => member.span,
        _ => bayleaf_core::Span::dummy(),
    }
}

#[must_use]
pub(crate) fn find_destruct_ctor<'a>(
    dt: &'a crate::model::hir::DatatypeHir,
    ctor_opt: Option<&str>,
) -> Option<&'a crate::model::hir::DatatypeCtorHir> {
    ctor_opt.map_or_else(
        || (dt.ctors.len() == 1).then(|| &dt.ctors[0]),
        |cname| dt.ctors.iter().find(|c| c.name == cname),
    )
}

pub(crate) fn is_zero_arg_destruct_ctor(
    ctx: &ResolverCtx,
    ty: &Ty,
    name: &str,
) -> Option<(DefId, usize)> {
    let Ty::Datatype { id, .. } = ty.unwrap_ghost().unwrap_subset_base() else {
        return None;
    };
    let dt = ctx.datatype(*id)?;
    dt.ctors
        .iter()
        .enumerate()
        .find(|(_, c)| c.name == name && c.params.is_empty())
        .map(|(idx, _)| (*id, idx))
}

#[must_use]
pub fn resolve_destructured_ty(
    ctx: &ResolverCtx,
    rhs_ty: &Ty,
    path: &[(Option<String>, usize)],
) -> Option<Ty> {
    let mut cur = rhs_ty.clone();
    for (ctor_opt, idx) in path {
        let idx = *idx;
        cur = match cur.unwrap_ghost().unwrap_subset_base().clone() {
            Ty::Tuple(elems) => elems.get(idx)?.unwrap_ghost().clone(),
            Ty::Datatype {
                id: dt_id, args, ..
            } => {
                let dt = ctx.datatype(dt_id)?;
                let ctor = find_destruct_ctor(dt, ctor_opt.as_deref())?;
                let map: Vec<(u32, Ty)> = dt
                    .type_params
                    .iter()
                    .map(|tp| tp.id)
                    .zip(args.iter().cloned())
                    .collect();
                ctor.params.get(idx)?.ty.substitute_params(&map)
            }
            _ => return None,
        };
    }
    Some(cur)
}

#[must_use]
pub fn is_destructured_ghost(
    ctx: &ResolverCtx,
    rhs_ty: &Ty,
    path: &[(Option<String>, usize)],
) -> bool {
    let mut cur = rhs_ty.clone();
    for (ctor_opt, idx) in path {
        let idx = *idx;
        match cur.unwrap_ghost().unwrap_subset_base().clone() {
            Ty::Tuple(elems) => {
                let Some(elem) = elems.get(idx) else {
                    return false;
                };
                if matches!(elem, Ty::Ghost(_)) {
                    return true;
                }
                cur = elem.clone();
            }
            Ty::Datatype {
                id: dt_id, args, ..
            } => {
                let Some(dt) = ctx.datatype(dt_id) else {
                    return false;
                };
                let Some(ctor) = find_destruct_ctor(dt, ctor_opt.as_deref()) else {
                    return false;
                };
                let Some(field) = ctor.params.get(idx) else {
                    return false;
                };
                if field.is_ghost {
                    return true;
                }
                let map: Vec<(u32, Ty)> = dt
                    .type_params
                    .iter()
                    .map(|tp| tp.id)
                    .zip(args.iter().cloned())
                    .collect();
                cur = field.ty.substitute_params(&map);
            }
            _ => return false,
        }
    }
    false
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

fn resolve_guard_vars(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    guard_vars: &[bayleaf_syntax::BoundVar],
) -> Vec<VarDeclHir> {
    if guard_vars.is_empty() {
        return Vec::new();
    }
    scope.push_frame();
    let mut bs = resolve_bound_vars(ctx, scope, guard_vars);
    if !scope.in_ghost_or_spec {
        for b in &mut bs {
            b.is_ghost = false;
        }
        if let Some(frame) = scope.frames.last_mut() {
            for lb in frame.values_mut() {
                lb.is_ghost = false;
            }
        }
    }
    bs
}

fn wrap_guard_vars_branch(
    ctx: &ResolverCtx,
    mut r_binders: Vec<VarDeclHir>,
    cond_expr: TypedExpr,
    body: &mut Vec<TypedStmt>,
    span: Span,
) -> TypedExpr {
    if r_binders.is_empty() {
        return cond_expr;
    }
    for b in &mut r_binders {
        b.ty = ctx.unifier.resolve(&b.ty);
    }
    let cond_span = cond_expr.span;
    body.insert(
        0,
        TypedStmt {
            kind: TypedStmtKind::VarDecl {
                vars: r_binders.clone(),
                init: Some(TypedVarInit::SuchThat {
                    predicate: cond_expr.clone(),
                    has_assume: true,
                }),
            },
            span,
        },
    );
    TypedExpr {
        kind: TypedExprKind::Quantifier {
            kind: QuantKind::Exists,
            binders: r_binders,
            range: None,
            body: Box::new(cond_expr),
            triggers: Vec::new(),
            has_induction: false,
            induction_disabled: false,
            no_split: false,
            allow_matching_loop: false,
            no_matching_loop_rewrite: false,
        },
        ty: Ty::Bool,
        span: cond_span,
    }
}

fn is_nullable_ref(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::Class { nullable: true, .. }
            | Ty::Trait { nullable: true, .. }
            | Ty::Array { nullable: true, .. }
            | Ty::Object { nullable: true }
    )
}

fn widen_nullable_ref(program: &ResolvedProgram, lt: &Ty, rt: &Ty) -> Option<Ty> {
    if !is_nullable_ref(rt) {
        return None;
    }
    let compatible = matches!(rt, Ty::Object { nullable: true })
        || crate::passes::expr_resolve::is_assignable_subtype(program, rt, lt);
    if !compatible {
        return None;
    }
    match lt {
        Ty::Class {
            id,
            name,
            args,
            nullable: false,
        } => Some(Ty::Class {
            id: *id,
            name: name.clone(),
            args: args.clone(),
            nullable: true,
        }),
        Ty::Trait {
            id,
            name,
            args,
            nullable: false,
        } => Some(Ty::Trait {
            id: *id,
            name: name.clone(),
            args: args.clone(),
            nullable: true,
        }),
        Ty::Array {
            dims,
            elem,
            nullable: false,
        } => Some(Ty::Array {
            dims: *dims,
            elem: elem.clone(),
            nullable: true,
        }),
        Ty::Object { nullable: false } => Some(Ty::Object { nullable: true }),
        _ => None,
    }
}

fn update_widened_local_binding(scope: &mut LocalScope, lid: LocalId, sup: &Ty) {
    for frame in &mut scope.frames {
        for b in frame.values_mut() {
            if b.id == lid {
                b.ty = sup.clone();
            }
        }
    }
    scope.widened_locals.insert(lid, sup.clone());
}
