use bayleaf_core::Span;
use bayleaf_syntax::{BinOp, CompKind, Expr, Pattern, QuantKind, UnOp};

use crate::decl_resolve::resolve_type_expr;
use crate::hir::{
    MapMemberKind, TypedExpr, TypedExprKind, TypedMatchCaseExpr, TypedPattern, VarDeclHir,
};
use crate::scope::{LocalBinding, LocalScope, ResolverCtx, ValueDef};
use crate::types::{DefId, Ty};

pub fn resolve_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    expr: &Expr,
    expected: Option<&Ty>,
) -> TypedExpr {
    let resolved = resolve_expr_inner(ctx, scope, expr, expected);
    if let Some(exp) = expected
        && !ctx.unifier.unify(&resolved.ty, exp)
    {
        let got = ctx.unifier.resolve(&resolved.ty);
        let want = ctx.unifier.resolve(exp);
        if !matches!(got, Ty::Error | Ty::Proxy(_)) && !matches!(want, Ty::Error | Ty::Proxy(_)) {
            ctx.error(
                resolved.span,
                format!("type mismatch: expected '{want}', got '{got}'"),
            );
        }
    }
    TypedExpr {
        kind: resolved.kind,
        ty: ctx.unifier.resolve(&resolved.ty),
        span: resolved.span,
    }
}

fn err_expr(span: Span) -> TypedExpr {
    TypedExpr {
        kind: TypedExprKind::Error,
        ty: Ty::Error,
        span,
    }
}

#[allow(clippy::too_many_lines)]
fn resolve_expr_inner(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    expr: &Expr,
    expected: Option<&Ty>,
) -> TypedExpr {
    match expr {
        Expr::BoolLit(b, sp) => TypedExpr {
            kind: TypedExprKind::BoolLit(*b),
            ty: Ty::Bool,
            span: *sp,
        },
        Expr::IntLit(s, sp) => TypedExpr {
            kind: TypedExprKind::IntLit(s.clone()),
            ty: match expected.map(|t| ctx.unifier.resolve(t)) {
                Some(Ty::BitVec(w)) => Ty::BitVec(w),
                Some(Ty::Ordinal) => Ty::Ordinal,
                Some(Ty::Nat) => Ty::Nat,
                _ => Ty::Int,
            },
            span: *sp,
        },
        Expr::RealLit(s, sp) => TypedExpr {
            kind: TypedExprKind::RealLit(s.clone()),
            ty: Ty::Real,
            span: *sp,
        },
        Expr::CharLit(s, sp) => TypedExpr {
            kind: TypedExprKind::CharLit(s.clone()),
            ty: Ty::Char,
            span: *sp,
        },
        Expr::StringLit(s, sp) => TypedExpr {
            kind: TypedExprKind::StringLit(s.clone()),
            ty: Ty::string(),
            span: *sp,
        },
        Expr::Null(sp) => TypedExpr {
            kind: TypedExprKind::Null,
            ty: expected.cloned().unwrap_or(Ty::Object { nullable: true }),
            span: *sp,
        },
        Expr::This(sp) => {
            let ty = scope
                .this_binding
                .as_ref()
                .map_or(Ty::Error, |(t, _)| t.clone());
            TypedExpr {
                kind: TypedExprKind::This,
                ty,
                span: *sp,
            }
        }
        Expr::Wildcard(sp) => TypedExpr {
            kind: TypedExprKind::Error,
            ty: ctx.unifier.fresh_proxy(),
            span: *sp,
        },
        Expr::Paren(inner, _) => resolve_expr_inner(ctx, scope, inner, expected),
        Expr::NamedArg { value, .. } => resolve_expr_inner(ctx, scope, value, expected),
        Expr::Ident(ident) => {
            resolve_ident_expr(ctx, scope, &ident.name, &[], ident.span, expected)
        }
        Expr::TypeAppliedIdent {
            ident,
            type_args,
            span,
        } => {
            let targs: Vec<Ty> = type_args
                .iter()
                .map(|t| resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t))
                .collect();
            resolve_ident_expr(ctx, scope, &ident.name, &targs, *span, expected)
        }
        Expr::Tuple(elems, sp) => {
            let mut resolved = Vec::with_capacity(elems.len());
            let exp_elems = match expected.map(|t| ctx.unifier.resolve(t)) {
                Some(Ty::Tuple(ts)) if ts.len() == elems.len() => Some(ts),
                _ => None,
            };
            for (idx, e) in elems.iter().enumerate() {
                let exp_i = exp_elems.as_ref().and_then(|v| v.get(idx));
                resolved.push(resolve_expr(ctx, scope, e, exp_i));
            }
            let ty = if resolved.is_empty() {
                Ty::Tuple(Vec::new())
            } else {
                Ty::Tuple(resolved.iter().map(|e| e.ty.clone()).collect())
            };
            TypedExpr {
                kind: TypedExprKind::Tuple(resolved),
                ty,
                span: *sp,
            }
        }
        Expr::TupleIndex {
            receiver,
            index,
            span,
        } => {
            let rec = resolve_expr(ctx, scope, receiver, None);
            let idx = index.parse::<usize>().unwrap_or(0);
            let ty = if let Ty::Tuple(elems) = ctx.unifier.resolve(&rec.ty) {
                elems.get(idx).cloned().unwrap_or(Ty::Error)
            } else {
                ctx.error(
                    *span,
                    format!("tuple index '.{index}' on non-tuple type '{}'", rec.ty),
                );
                Ty::Error
            };
            TypedExpr {
                kind: TypedExprKind::TupleIndex {
                    receiver: Box::new(rec),
                    index: idx,
                },
                ty,
                span: *span,
            }
        }
        Expr::SeqDisplay(elems, sp) => {
            let exp_elem = match expected.map(|t| ctx.unifier.resolve(t)) {
                Some(Ty::Seq(inner)) => Some(*inner),
                _ => None,
            };
            let elem_ty = exp_elem.unwrap_or_else(|| ctx.unifier.fresh_proxy());
            let mut out = Vec::with_capacity(elems.len());
            for e in elems {
                let r = resolve_expr(ctx, scope, e, Some(&elem_ty));
                out.push(r);
            }
            let final_elem = ctx.unifier.resolve(&elem_ty);
            TypedExpr {
                kind: TypedExprKind::SeqDisplay(out),
                ty: Ty::Seq(Box::new(final_elem)),
                span: *sp,
            }
        }
        Expr::SeqComprehension { len, init, span } => {
            let r_len = resolve_expr(ctx, scope, len, Some(&Ty::Int));
            let r_init = resolve_expr(ctx, scope, init, None);
            let elem_ty = match ctx.unifier.resolve(&r_init.ty) {
                Ty::Arrow { ret, .. } => *ret,
                _ => ctx.unifier.fresh_proxy(),
            };
            TypedExpr {
                kind: TypedExprKind::SeqComprehension {
                    len: Box::new(r_len),
                    init: Box::new(r_init),
                },
                ty: Ty::Seq(Box::new(elem_ty)),
                span: *span,
            }
        }
        Expr::SetDisplay {
            is_iset,
            elems,
            span,
        } => {
            let exp_elem = match expected.map(|t| ctx.unifier.resolve(t)) {
                Some(Ty::Set(inner) | Ty::ISet(inner)) => Some(*inner),
                _ => None,
            };
            let elem_ty = exp_elem.unwrap_or_else(|| ctx.unifier.fresh_proxy());
            let mut out = Vec::with_capacity(elems.len());
            for e in elems {
                out.push(resolve_expr(ctx, scope, e, Some(&elem_ty)));
            }
            let final_elem = ctx.unifier.resolve(&elem_ty);
            let ty = if *is_iset {
                Ty::ISet(Box::new(final_elem))
            } else {
                Ty::Set(Box::new(final_elem))
            };
            TypedExpr {
                kind: TypedExprKind::SetDisplay {
                    is_iset: *is_iset,
                    elems: out,
                },
                ty,
                span: *span,
            }
        }
        Expr::MultisetDisplay { elems, span } => {
            let exp_elem = match expected.map(|t| ctx.unifier.resolve(t)) {
                Some(Ty::MultiSet(inner)) => Some(*inner),
                _ => None,
            };
            let elem_ty = exp_elem.unwrap_or_else(|| ctx.unifier.fresh_proxy());
            let mut out = Vec::with_capacity(elems.len());
            for e in elems {
                out.push(resolve_expr(ctx, scope, e, Some(&elem_ty)));
            }
            TypedExpr {
                kind: TypedExprKind::MultiSetDisplay(out),
                ty: Ty::MultiSet(Box::new(ctx.unifier.resolve(&elem_ty))),
                span: *span,
            }
        }
        Expr::MapDisplay {
            is_imap,
            entries,
            span,
        } => {
            let (exp_k, exp_v) = match expected.map(|t| ctx.unifier.resolve(t)) {
                Some(Ty::Map(k, v) | Ty::IMap(k, v)) => (Some(*k), Some(*v)),
                _ => (None, None),
            };
            let key_ty = exp_k.unwrap_or_else(|| ctx.unifier.fresh_proxy());
            let val_ty = exp_v.unwrap_or_else(|| ctx.unifier.fresh_proxy());
            let mut out = Vec::with_capacity(entries.len());
            for (k, v) in entries {
                let rk = resolve_expr(ctx, scope, k, Some(&key_ty));
                let rv = resolve_expr(ctx, scope, v, Some(&val_ty));
                out.push((rk, rv));
            }
            let k_res = ctx.unifier.resolve(&key_ty);
            let v_res = ctx.unifier.resolve(&val_ty);
            let ty = if *is_imap {
                Ty::IMap(Box::new(k_res), Box::new(v_res))
            } else {
                Ty::Map(Box::new(k_res), Box::new(v_res))
            };
            TypedExpr {
                kind: TypedExprKind::MapDisplay {
                    is_imap: *is_imap,
                    entries: out,
                },
                ty,
                span: *span,
            }
        }
        Expr::SetComprehension {
            kind,
            attrs,
            binders,
            range,
            term,
            map_val,
            span,
        } => resolve_comprehension(
            ctx,
            scope,
            *kind,
            attrs,
            binders,
            range.as_deref(),
            term.as_deref(),
            map_val.as_deref(),
            *span,
        ),
        Expr::Cardinality(inner, sp) => {
            let r = resolve_expr(ctx, scope, inner, None);
            TypedExpr {
                kind: TypedExprKind::Cardinality(Box::new(r)),
                ty: Ty::Nat,
                span: *sp,
            }
        }
        Expr::Unary { op, expr, span } => {
            let r = resolve_expr(ctx, scope, expr, expected);
            let ty = match op {
                UnOp::Not => {
                    let _ = ctx.unifier.unify(&r.ty, &Ty::Bool);
                    Ty::Bool
                }
                UnOp::Neg | UnOp::BitNot => ctx.unifier.resolve(&r.ty),
            };
            TypedExpr {
                kind: TypedExprKind::Unary {
                    op: *op,
                    expr: Box::new(r),
                },
                ty,
                span: *span,
            }
        }
        Expr::Binary {
            op,
            left,
            right,
            span,
        } => resolve_binary(ctx, scope, *op, left, right, *span, expected),
        Expr::ChainedRel { first, ops, span } => {
            let mut r_first = resolve_expr(ctx, scope, first, None);
            let mut resolved_ops = Vec::with_capacity(ops.len());
            let mut prev_ty = r_first.ty.clone();
            for (op, rhs) in ops {
                let exp_rhs = if matches!(op, BinOp::In | BinOp::NotIn) {
                    None
                } else {
                    Some(&prev_ty)
                };
                let r_rhs = resolve_expr(ctx, scope, rhs, exp_rhs);
                if matches!(op, BinOp::In | BinOp::NotIn) {
                    let elem = collection_elem_ty(ctx, &r_rhs.ty);
                    let _ = ctx.unifier.unify(&prev_ty, &elem);
                } else {
                    let _ = ctx.unifier.unify(&prev_ty, &r_rhs.ty);
                }
                prev_ty = ctx.unifier.resolve(&r_rhs.ty);
                resolved_ops.push((*op, r_rhs));
            }
            r_first.ty = ctx.unifier.resolve(&r_first.ty);
            TypedExpr {
                kind: TypedExprKind::ChainedRel {
                    first: Box::new(r_first),
                    ops: resolved_ops,
                },
                ty: Ty::Bool,
                span: *span,
            }
        }
        Expr::As { expr, ty, span } => {
            let target = resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, ty);
            let r = resolve_expr(ctx, scope, expr, None);
            TypedExpr {
                kind: TypedExprKind::Cast {
                    expr: Box::new(r),
                    to: target.clone(),
                },
                ty: target,
                span: *span,
            }
        }
        Expr::Is { expr, ty, span } => {
            let target = resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, ty);
            let r = resolve_expr(ctx, scope, expr, None);
            TypedExpr {
                kind: TypedExprKind::IsType {
                    expr: Box::new(r),
                    target,
                },
                ty: Ty::Bool,
                span: *span,
            }
        }
        Expr::Member {
            receiver,
            member,
            type_args,
            span,
        } => resolve_member_expr(
            ctx,
            scope,
            receiver,
            &member.name,
            type_args,
            *span,
            expected,
        ),
        Expr::Call {
            callee,
            type_args,
            args,
            span,
        } => resolve_call_expr(ctx, scope, callee, type_args, args, *span, expected),
        Expr::Apply { callee, args, span } => resolve_apply_expr(ctx, scope, callee, args, *span),
        Expr::Index {
            receiver,
            indices,
            span,
        } => {
            let rec = resolve_expr(ctx, scope, receiver, None);
            let rec_ty = ctx.unifier.resolve(&rec.ty);
            let mut r_indices = Vec::with_capacity(indices.len());
            let elem_ty = match &rec_ty {
                Ty::Seq(inner) => {
                    for idx in indices {
                        r_indices.push(resolve_expr(ctx, scope, idx, Some(&Ty::Int)));
                    }
                    (**inner).clone()
                }
                Ty::Map(k, v) | Ty::IMap(k, v) => {
                    for idx in indices {
                        r_indices.push(resolve_expr(ctx, scope, idx, Some(k)));
                    }
                    (**v).clone()
                }
                Ty::MultiSet(elem) => {
                    for idx in indices {
                        r_indices.push(resolve_expr(ctx, scope, idx, Some(elem)));
                    }
                    Ty::Nat
                }
                Ty::Array { elem, .. } => {
                    for idx in indices {
                        r_indices.push(resolve_expr(ctx, scope, idx, Some(&Ty::Int)));
                    }
                    (**elem).clone()
                }
                _ => {
                    for idx in indices {
                        r_indices.push(resolve_expr(ctx, scope, idx, None));
                    }
                    ctx.unifier.fresh_proxy()
                }
            };
            TypedExpr {
                kind: TypedExprKind::Index {
                    receiver: Box::new(rec),
                    indices: r_indices,
                },
                ty: elem_ty,
                span: *span,
            }
        }
        Expr::IndexUpdate {
            receiver,
            index,
            value,
            span,
        } => {
            let rec = resolve_expr(ctx, scope, receiver, expected);
            let rec_ty = ctx.unifier.resolve(&rec.ty);
            let (exp_idx, exp_val) = match &rec_ty {
                Ty::Seq(v) => (Some(Ty::Int), Some((**v).clone())),
                Ty::Map(k, v) | Ty::IMap(k, v) => (Some((**k).clone()), Some((**v).clone())),
                Ty::MultiSet(k) => (Some((**k).clone()), Some(Ty::Nat)),
                _ => (None, None),
            };
            let r_idx = resolve_expr(ctx, scope, index, exp_idx.as_ref());
            let r_val = resolve_expr(ctx, scope, value, exp_val.as_ref());
            TypedExpr {
                kind: TypedExprKind::IndexUpdate {
                    receiver: Box::new(rec),
                    index: Box::new(r_idx),
                    value: Box::new(r_val),
                },
                ty: rec_ty,
                span: *span,
            }
        }
        Expr::MultiIndexUpdate {
            receiver,
            indices,
            value,
            span,
        } => {
            let rec = resolve_expr(ctx, scope, receiver, expected);
            let rec_ty = ctx.unifier.resolve(&rec.ty);
            let idx = indices
                .first()
                .map_or_else(|| err_expr(*span), |i| resolve_expr(ctx, scope, i, None));
            let val = resolve_expr(ctx, scope, value, None);
            TypedExpr {
                kind: TypedExprKind::IndexUpdate {
                    receiver: Box::new(rec),
                    index: Box::new(idx),
                    value: Box::new(val),
                },
                ty: rec_ty,
                span: *span,
            }
        }
        Expr::Slice {
            receiver,
            start,
            end,
            span,
        } => {
            let rec = resolve_expr(ctx, scope, receiver, expected);
            let rec_ty = ctx.unifier.resolve(&rec.ty);
            let r_start = start
                .as_ref()
                .map(|s| Box::new(resolve_expr(ctx, scope, s, Some(&Ty::Int))));
            let r_end = end
                .as_ref()
                .map(|e| Box::new(resolve_expr(ctx, scope, e, Some(&Ty::Int))));
            TypedExpr {
                kind: TypedExprKind::Slice {
                    receiver: Box::new(rec),
                    start: r_start,
                    end: r_end,
                },
                ty: rec_ty,
                span: *span,
            }
        }
        Expr::SubseqLengths {
            receiver,
            lengths,
            span,
            ..
        } => {
            let rec = resolve_expr(ctx, scope, receiver, None);
            let elem_ty = match ctx.unifier.resolve(&rec.ty) {
                Ty::Seq(t) => *t,
                _ => ctx.unifier.fresh_proxy(),
            };
            for l in lengths {
                let _ = resolve_expr(ctx, scope, l, Some(&Ty::Int));
            }
            TypedExpr {
                kind: TypedExprKind::Slice {
                    receiver: Box::new(rec),
                    start: None,
                    end: None,
                },
                ty: Ty::Seq(Box::new(Ty::Seq(Box::new(elem_ty)))),
                span: *span,
            }
        }
        Expr::DatatypeUpdate {
            receiver,
            updates,
            span,
        } => {
            let rec = resolve_expr(ctx, scope, receiver, expected);
            let rec_ty = ctx.unifier.resolve(&rec.ty);
            let mut r_updates = Vec::with_capacity(updates.len());
            if let Ty::Datatype { id, args, .. } = &rec_ty {
                let dt = ctx.datatype(*id).cloned();
                for (field_ident, rhs) in updates {
                    let field_ty = dt.as_ref().and_then(|d| {
                        let map: Vec<(u32, Ty)> = d
                            .type_params
                            .iter()
                            .map(|tp| tp.id)
                            .zip(args.iter().cloned())
                            .collect();
                        d.ctors
                            .iter()
                            .flat_map(|c| c.params.iter())
                            .find(|p| p.name == field_ident.name)
                            .map(|p| p.ty.substitute_params(&map))
                    });
                    let r_rhs = resolve_expr(ctx, scope, rhs, field_ty.as_ref());
                    r_updates.push((field_ident.name.clone(), r_rhs));
                }
                return TypedExpr {
                    kind: TypedExprKind::DatatypeUpdate {
                        receiver: Box::new(rec),
                        datatype: *id,
                        updates: r_updates,
                    },
                    ty: rec_ty,
                    span: *span,
                };
            }
            err_expr(*span)
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
            span,
        } => {
            let r_cond = resolve_expr(ctx, scope, cond, Some(&Ty::Bool));
            let r_then = resolve_expr(ctx, scope, then_branch, expected);
            let r_else = resolve_expr(ctx, scope, else_branch, expected.or(Some(&r_then.ty)));
            let _ = ctx.unifier.unify(&r_then.ty, &r_else.ty);
            let ty = ctx.unifier.resolve(&r_then.ty);
            TypedExpr {
                kind: TypedExprKind::If {
                    cond: Box::new(r_cond),
                    then_branch: Box::new(r_then),
                    else_branch: Box::new(r_else),
                },
                ty,
                span: *span,
            }
        }
        Expr::Let {
            is_ghost,
            vars,
            is_such_that,
            rhs,
            body,
            span,
            ..
        } => {
            let mut r_rhs = Vec::with_capacity(rhs.len());
            if !*is_such_that {
                for (idx, r) in rhs.iter().enumerate() {
                    let ann = vars
                        .get(idx)
                        .and_then(|bv| bv.ty.as_ref())
                        .map(|t| resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t));
                    r_rhs.push(resolve_expr(ctx, scope, r, ann.as_ref()));
                }
            }
            scope.push_frame();
            let mut r_vars = Vec::with_capacity(vars.len());
            for (idx, bv) in vars.iter().enumerate() {
                let id = ctx.alloc_local();
                let ty = match &bv.ty {
                    Some(te) => resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, te),
                    None if !*is_such_that => r_rhs
                        .get(idx)
                        .map_or_else(|| ctx.unifier.fresh_proxy(), |e| e.ty.clone()),
                    None => ctx.unifier.fresh_proxy(),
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
            if *is_such_that {
                for r in rhs {
                    r_rhs.push(resolve_expr(ctx, scope, r, Some(&Ty::Bool)));
                }
            }
            let r_body = resolve_expr(ctx, scope, body, expected);
            let out_ty = r_body.ty.clone();
            scope.pop_frame();
            TypedExpr {
                kind: TypedExprKind::Let {
                    is_ghost: *is_ghost,
                    vars: r_vars,
                    is_such_that: *is_such_that,
                    rhs: r_rhs,
                    body: Box::new(r_body),
                },
                ty: out_ty,
                span: *span,
            }
        }
        Expr::Match {
            scrutinee,
            cases,
            span,
        } => {
            let r_scrut = resolve_expr(ctx, scope, scrutinee, None);
            let scrut_ty = ctx.unifier.resolve(&r_scrut.ty);
            let mut r_cases = Vec::with_capacity(cases.len());
            let mut result_ty = expected.cloned();
            for case in cases {
                scope.push_frame();
                let pat = resolve_pattern(ctx, scope, &case.pattern, &scrut_ty);
                let body = resolve_expr(ctx, scope, &case.body, result_ty.as_ref());
                if let Some(rt) = &result_ty {
                    let _ = ctx.unifier.unify(rt, &body.ty);
                } else {
                    result_ty = Some(body.ty.clone());
                }
                scope.pop_frame();
                r_cases.push(TypedMatchCaseExpr {
                    pattern: pat,
                    body,
                    span: case.span,
                });
            }
            let ty = match result_ty {
                Some(t) => ctx.unifier.resolve(&t),
                None => ctx.unifier.fresh_proxy(),
            };
            TypedExpr {
                kind: TypedExprKind::Match {
                    scrutinee: Box::new(r_scrut),
                    cases: r_cases,
                },
                ty,
                span: *span,
            }
        }
        Expr::Quantifier {
            kind,
            attrs,
            binders,
            range,
            body,
            span,
        } => resolve_quantifier(
            ctx,
            scope,
            *kind,
            attrs,
            binders,
            range.as_deref(),
            body,
            *span,
        ),
        Expr::Lambda {
            params,
            specs,
            body,
            span,
        } => {
            scope.push_frame();
            let mut r_params = Vec::with_capacity(params.len());
            for p in params {
                let id = ctx.alloc_local();
                let ty = match &p.ty {
                    Some(te) => resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, te),
                    None => ctx.unifier.fresh_proxy(),
                };
                scope.insert(
                    p.name.name.clone(),
                    LocalBinding {
                        id,
                        ty: ty.clone(),
                        is_ghost: false,
                    },
                );
                r_params.push(VarDeclHir {
                    id,
                    name: p.name.name.clone(),
                    ty,
                    is_ghost: false,
                    span: p.span,
                });
            }
            let mut reqs = Vec::new();
            for s in specs {
                if let bayleaf_syntax::SpecClause::Requires { expr, .. } = s {
                    reqs.push(resolve_expr(ctx, scope, expr, Some(&Ty::Bool)));
                }
            }
            let r_body = resolve_expr(ctx, scope, body, None);
            let arrow_ty = Ty::Arrow {
                kind: bayleaf_syntax::ArrowKind::Total,
                params: r_params.iter().map(|p| p.ty.clone()).collect(),
                ret: Box::new(r_body.ty.clone()),
            };
            scope.pop_frame();
            TypedExpr {
                kind: TypedExprKind::Lambda {
                    params: r_params,
                    requires: reqs,
                    body: Box::new(r_body),
                },
                ty: arrow_ty,
                span: *span,
            }
        }
        Expr::Old {
            at_label,
            expr,
            span,
        } => {
            let r = resolve_expr(ctx, scope, expr, expected);
            let ty = r.ty.clone();
            TypedExpr {
                kind: TypedExprKind::Old {
                    at_label: at_label.as_ref().map(|i| i.name.clone()),
                    expr: Box::new(r),
                },
                ty,
                span: *span,
            }
        }
        Expr::Fresh {
            at_label,
            expr,
            span,
        } => {
            let r = resolve_expr(ctx, scope, expr, None);
            TypedExpr {
                kind: TypedExprKind::Fresh {
                    at_label: at_label.as_ref().map(|i| i.name.clone()),
                    expr: Box::new(r),
                },
                ty: Ty::Bool,
                span: *span,
            }
        }
        Expr::Allocated(inner, sp) => {
            let _ = resolve_expr(ctx, scope, inner, None);
            TypedExpr {
                kind: TypedExprKind::BoolLit(true),
                ty: Ty::Bool,
                span: *sp,
            }
        }
        Expr::Unchanged { span, .. } => TypedExpr {
            kind: TypedExprKind::BoolLit(true),
            ty: Ty::Bool,
            span: *span,
        },
        Expr::StmtExpr { stmt, expr, span } => {
            let r_stmt = crate::stmt_resolve::resolve_stmt(ctx, scope, stmt);
            let r_expr = resolve_expr(ctx, scope, expr, expected);
            let ty = r_expr.ty.clone();
            TypedExpr {
                kind: TypedExprKind::StmtExpr {
                    stmt: Box::new(r_stmt),
                    expr: Box::new(r_expr),
                },
                ty,
                span: *span,
            }
        }
    }
}

fn resolve_ident_expr(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    name: &str,
    type_args: &[Ty],
    span: Span,
    expected: Option<&Ty>,
) -> TypedExpr {
    if let Some(local) = scope.lookup(name) {
        return TypedExpr {
            kind: TypedExprKind::Local(local.id, name.to_owned()),
            ty: local.ty.clone(),
            span,
        };
    }
    if let Some(val) = ctx.lookup_value_in_mod(scope.mod_idx, name) {
        return resolve_value_def(ctx, &val, type_args, span, expected);
    }
    // Also check if expected type is a datatype that owns a matching constructor!
    if let Some(exp) = expected
        && let Ty::Datatype { id, args, .. } = ctx.unifier.resolve(exp)
        && let Some(dt) = ctx.datatype(id).cloned()
        && let Some(cidx) = dt.ctors.iter().position(|c| c.name == name)
        && dt.ctors[cidx].params.is_empty()
    {
        return instantiate_ctor(ctx, &dt, cidx, &args, Vec::new(), span);
    }
    ctx.error(span, format!("unresolved identifier: {name}"));
    err_expr(span)
}

fn resolve_value_def(
    ctx: &mut ResolverCtx,
    val: &ValueDef,
    type_args: &[Ty],
    span: Span,
    expected: Option<&Ty>,
) -> TypedExpr {
    match val {
        ValueDef::Const(id) => {
            let ty = ctx.const_decl(*id).map_or(Ty::Error, |c| c.ty.clone());
            let name = ctx
                .const_decl(*id)
                .map_or_else(|| "const".to_owned(), |c| c.name.clone());
            TypedExpr {
                kind: TypedExprKind::ConstRef(*id, name),
                ty,
                span,
            }
        }
        ValueDef::DatatypeCtor {
            datatype, ctor_idx, ..
        } => {
            let Some(dt) = ctx.datatype(*datatype).cloned() else {
                return err_expr(span);
            };
            let targs = choose_ctor_type_args(ctx, &dt, type_args, expected);
            instantiate_ctor(ctx, &dt, *ctor_idx, &targs, Vec::new(), span)
        }
        ValueDef::Function(fid) => {
            let Some(f) = ctx.function(*fid).cloned() else {
                return err_expr(span);
            };
            let targs = if type_args.is_empty() {
                f.type_params
                    .iter()
                    .map(|_| ctx.unifier.fresh_proxy())
                    .collect()
            } else {
                type_args.to_vec()
            };
            let mapping: Vec<(u32, Ty)> = f.type_params.iter().map(|tp| tp.id).zip(targs).collect();
            let arrow = Ty::Arrow {
                kind: bayleaf_syntax::ArrowKind::Pure,
                params: f
                    .params
                    .iter()
                    .map(|p| p.ty.substitute_params(&mapping))
                    .collect(),
                ret: Box::new(f.return_ty.substitute_params(&mapping)),
            };
            TypedExpr {
                kind: TypedExprKind::FunctionCall {
                    func: *fid,
                    type_args: mapping.into_iter().map(|(_, t)| t).collect(),
                    receiver: None,
                    args: Vec::new(),
                },
                ty: arrow,
                span,
            }
        }
        ValueDef::Overloaded(candidates) => {
            if let Some(Ty::Datatype { id, .. }) = expected.map(|t| ctx.unifier.resolve(t))
                && let Some(c) = candidates.iter().find(
                    |v| matches!(v, ValueDef::DatatypeCtor { datatype, .. } if *datatype == id),
                )
            {
                return resolve_value_def(ctx, c, type_args, span, expected);
            }
            if let Some(c) = candidates.iter().find(|v| {
                matches!(
                    v,
                    ValueDef::Const(_) | ValueDef::DatatypeCtor { .. } | ValueDef::Function(_)
                )
            }) {
                return resolve_value_def(ctx, c, type_args, span, expected);
            }
            err_expr(span)
        }
        ValueDef::Method(_) | ValueDef::Module(_) => err_expr(span),
    }
}

fn choose_ctor_type_args(
    ctx: &mut ResolverCtx,
    dt: &crate::hir::DatatypeHir,
    explicit: &[Ty],
    expected: Option<&Ty>,
) -> Vec<Ty> {
    if !explicit.is_empty() {
        return explicit.to_vec();
    }
    if let Some(exp) = expected
        && let Ty::Datatype { id, args, .. } = ctx.unifier.resolve(exp)
        && id == dt.id
        && args.len() == dt.type_params.len()
    {
        return args;
    }
    dt.type_params
        .iter()
        .map(|_| ctx.unifier.fresh_proxy())
        .collect()
}

fn instantiate_ctor(
    ctx: &ResolverCtx,
    dt: &crate::hir::DatatypeHir,
    ctor_idx: usize,
    type_args: &[Ty],
    args: Vec<TypedExpr>,
    span: Span,
) -> TypedExpr {
    let resolved_targs: Vec<Ty> = type_args.iter().map(|t| ctx.unifier.resolve(t)).collect();
    TypedExpr {
        kind: TypedExprKind::DatatypeCtor {
            datatype: dt.id,
            ctor_idx,
            type_args: resolved_targs.clone(),
            args,
        },
        ty: Ty::Datatype {
            id: dt.id,
            name: dt.name.clone(),
            args: resolved_targs,
        },
        span,
    }
}

#[allow(clippy::too_many_lines)]
fn resolve_member_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    receiver: &Expr,
    member_name: &str,
    type_args: &[bayleaf_syntax::TypeExpr],
    span: Span,
    expected: Option<&Ty>,
) -> TypedExpr {
    // Check if receiver is a module path or datatype qualifier: M.x or Datatype.Ctor
    if let Some(mod_path) = try_extract_module_path(receiver) {
        if mod_path.len() == 1
            && let Some(crate::scope::TypeDef::Datatype(dt_id)) =
                ctx.lookup_type_def(scope.mod_idx, &mod_path)
            && let Some(dt) = ctx.datatype(dt_id).cloned()
            && let Some(cidx) = dt.ctors.iter().position(|c| c.name == member_name)
        {
            let resolved_ta: Vec<Ty> = type_args
                .iter()
                .map(|t| resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t))
                .collect();
            let targs = choose_ctor_type_args(ctx, &dt, &resolved_ta, expected);
            return instantiate_ctor(ctx, &dt, cidx, &targs, Vec::new(), span);
        }
        if let Some(target_mod) = ctx.lookup_module_path(scope.mod_idx, &mod_path)
            && let Some(val) = ctx.lookup_value_in_mod(target_mod, member_name)
        {
            let resolved_ta: Vec<Ty> = type_args
                .iter()
                .map(|t| resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t))
                .collect();
            return resolve_value_def(ctx, &val, &resolved_ta, span, expected);
        }
    }

    let rec = resolve_expr(ctx, scope, receiver, None);
    let rec_ty = ctx.unifier.resolve(&rec.ty);

    match (&rec_ty, member_name) {
        (Ty::Real, "Floor") => {
            return TypedExpr {
                kind: TypedExprKind::RealFloor(Box::new(rec)),
                ty: Ty::Int,
                span,
            };
        }
        (Ty::Map(k, _) | Ty::IMap(k, _), "Keys") => {
            let set_ty = if matches!(rec_ty, Ty::Map(_, _)) {
                Ty::Set(k.clone())
            } else {
                Ty::ISet(k.clone())
            };
            return TypedExpr {
                kind: TypedExprKind::MapMember {
                    receiver: Box::new(rec),
                    member: MapMemberKind::Keys,
                },
                ty: set_ty,
                span,
            };
        }
        (Ty::Map(_, v) | Ty::IMap(_, v), "Values") => {
            let set_ty = if matches!(rec_ty, Ty::Map(_, _)) {
                Ty::Set(v.clone())
            } else {
                Ty::ISet(v.clone())
            };
            return TypedExpr {
                kind: TypedExprKind::MapMember {
                    receiver: Box::new(rec),
                    member: MapMemberKind::Values,
                },
                ty: set_ty,
                span,
            };
        }
        (Ty::Map(k, v) | Ty::IMap(k, v), "Items") => {
            let elem = Ty::Tuple(vec![(**k).clone(), (**v).clone()]);
            let set_ty = if matches!(rec_ty, Ty::Map(_, _)) {
                Ty::Set(Box::new(elem))
            } else {
                Ty::ISet(Box::new(elem))
            };
            return TypedExpr {
                kind: TypedExprKind::MapMember {
                    receiver: Box::new(rec),
                    member: MapMemberKind::Items,
                },
                ty: set_ty,
                span,
            };
        }
        _ => {}
    }

    if let Ty::Datatype { id, args, .. } = &rec_ty
        && let Some(dt) = ctx.datatype(*id).cloned()
    {
        if let Some(ctor_name) = member_name.strip_suffix('?')
            && let Some(cidx) = dt.ctors.iter().position(|c| c.name == ctor_name)
        {
            return TypedExpr {
                kind: TypedExprKind::DatatypeDiscriminator {
                    receiver: Box::new(rec),
                    datatype: *id,
                    ctor_idx: cidx,
                },
                ty: Ty::Bool,
                span,
            };
        }
        let map: Vec<(u32, Ty)> = dt
            .type_params
            .iter()
            .map(|tp| tp.id)
            .zip(args.iter().cloned())
            .collect();
        for ctor in &dt.ctors {
            if let Some(field) = ctor.params.iter().find(|p| p.name == member_name) {
                return TypedExpr {
                    kind: TypedExprKind::DatatypeDestructor {
                        receiver: Box::new(rec),
                        datatype: *id,
                        field_name: member_name.to_owned(),
                    },
                    ty: field.ty.substitute_params(&map),
                    span,
                };
            }
        }
    }

    ctx.error(
        span,
        format!("unresolved member '{member_name}' on type '{rec_ty}'"),
    );
    err_expr(span)
}

#[allow(clippy::too_many_lines)]
fn resolve_call_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    callee: &Expr,
    type_args: &[bayleaf_syntax::TypeExpr],
    args: &[Expr],
    span: Span,
    expected: Option<&Ty>,
) -> TypedExpr {
    let resolved_ta: Vec<Ty> = type_args
        .iter()
        .map(|t| resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, t))
        .collect();

    match callee {
        Expr::Ident(id) if id.name == "multiset" && args.len() == 1 => {
            let inner = resolve_expr(ctx, scope, &args[0], None);
            let elem_ty = collection_elem_ty(ctx, &inner.ty);
            return TypedExpr {
                kind: TypedExprKind::MultiSetFrom(Box::new(inner)),
                ty: Ty::MultiSet(Box::new(elem_ty)),
                span,
            };
        }
        Expr::Ident(id) => {
            if let Some(val) = ctx.lookup_value_in_mod(scope.mod_idx, &id.name) {
                return resolve_call_target(
                    ctx,
                    scope,
                    &val,
                    None,
                    &resolved_ta,
                    args,
                    span,
                    expected,
                );
            }
        }
        Expr::Member {
            receiver, member, ..
        } => {
            if let Some(mod_path) = try_extract_module_path(receiver) {
                if mod_path.len() == 1
                    && let Some(crate::scope::TypeDef::Datatype(dt_id)) =
                        ctx.lookup_type_def(scope.mod_idx, &mod_path)
                    && let Some(dt) = ctx.datatype(dt_id).cloned()
                    && let Some(cidx) = dt.ctors.iter().position(|c| c.name == member.name)
                {
                    let val = ValueDef::DatatypeCtor {
                        datatype: dt_id,
                        ctor_idx: cidx,
                        ambiguous: false,
                    };
                    return resolve_call_target(
                        ctx,
                        scope,
                        &val,
                        None,
                        &resolved_ta,
                        args,
                        span,
                        expected,
                    );
                }
                if let Some(target_mod) = ctx.lookup_module_path(scope.mod_idx, &mod_path)
                    && let Some(val) = ctx.lookup_value_in_mod(target_mod, &member.name)
                {
                    return resolve_call_target(
                        ctx,
                        scope,
                        &val,
                        None,
                        &resolved_ta,
                        args,
                        span,
                        expected,
                    );
                }
            }
            let rec = resolve_expr(ctx, scope, receiver, None);
            let rec_ty = ctx.unifier.resolve(&rec.ty);
            if let Ty::Datatype {
                id: dt_id,
                args: dt_args,
                ..
            } = &rec_ty
                && let Some(dt) = ctx.datatype(*dt_id).cloned()
            {
                for fid in &dt.functions {
                    if let Some(f) = ctx.function(*fid).cloned()
                        && f.name == member.name
                    {
                        let val = ValueDef::Function(*fid);
                        let merged_ta = if resolved_ta.is_empty() {
                            dt_args.clone()
                        } else {
                            resolved_ta
                        };
                        return resolve_call_target(
                            ctx,
                            scope,
                            &val,
                            Some(rec),
                            &merged_ta,
                            args,
                            span,
                            expected,
                        );
                    }
                }
            }
            ctx.error(
                span,
                format!("unresolved method/function '{}' on '{rec_ty}'", member.name),
            );
            return err_expr(span);
        }
        _ => {}
    }

    resolve_apply_expr(ctx, scope, callee, args, span)
}

#[allow(clippy::too_many_arguments)]
fn resolve_fn_call_target(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    fid: DefId,
    receiver: Option<TypedExpr>,
    type_args: &[Ty],
    args: &[Expr],
    span: Span,
    expected: Option<&Ty>,
) -> TypedExpr {
    let Some(f) = ctx.function(fid).cloned() else {
        return err_expr(span);
    };
    let targs: Vec<Ty> = if type_args.is_empty() {
        f.type_params
            .iter()
            .map(|_| ctx.unifier.fresh_proxy())
            .collect()
    } else {
        type_args.to_vec()
    };
    let mapping: Vec<(u32, Ty)> = f
        .type_params
        .iter()
        .map(|tp| tp.id)
        .zip(targs.clone())
        .collect();
    let ret_ty = f.return_ty.substitute_params(&mapping);
    if let Some(exp) = expected {
        let _ = ctx.unifier.unify(&ret_ty, exp);
    }
    let r_args = resolve_positional_or_named_args(ctx, scope, &f.params, &mapping, args);
    let final_targs: Vec<Ty> = targs.iter().map(|t| ctx.unifier.resolve(t)).collect();
    let final_ret = ctx.unifier.resolve(&ret_ty);
    TypedExpr {
        kind: TypedExprKind::FunctionCall {
            func: fid,
            type_args: final_targs,
            receiver: receiver.map(Box::new),
            args: r_args,
        },
        ty: final_ret,
        span,
    }
}

#[allow(clippy::too_many_arguments)]
fn resolve_call_target(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    val: &ValueDef,
    receiver: Option<TypedExpr>,
    type_args: &[Ty],
    args: &[Expr],
    span: Span,
    expected: Option<&Ty>,
) -> TypedExpr {
    match val {
        ValueDef::Function(fid) => {
            resolve_fn_call_target(ctx, scope, *fid, receiver, type_args, args, span, expected)
        }
        ValueDef::DatatypeCtor {
            datatype, ctor_idx, ..
        } => {
            let Some(dt) = ctx.datatype(*datatype).cloned() else {
                return err_expr(span);
            };
            let targs = choose_ctor_type_args(ctx, &dt, type_args, expected);
            let mapping: Vec<(u32, Ty)> = dt
                .type_params
                .iter()
                .map(|tp| tp.id)
                .zip(targs.clone())
                .collect();
            let ctor_params = &dt.ctors[*ctor_idx].params;
            let mut r_args = Vec::with_capacity(args.len());
            for (idx, a) in args.iter().enumerate() {
                let exp = ctor_params
                    .get(idx)
                    .map(|p| p.ty.substitute_params(&mapping));
                r_args.push(resolve_expr(ctx, scope, a, exp.as_ref()));
            }
            let final_targs: Vec<Ty> = targs.iter().map(|t| ctx.unifier.resolve(t)).collect();
            instantiate_ctor(ctx, &dt, *ctor_idx, &final_targs, r_args, span)
        }
        ValueDef::Overloaded(candidates) => {
            if let Some(Ty::Datatype { id, .. }) = expected.map(|t| ctx.unifier.resolve(t))
                && let Some(c) = candidates.iter().find(
                    |v| matches!(v, ValueDef::DatatypeCtor { datatype, .. } if *datatype == id),
                )
            {
                return resolve_call_target(
                    ctx, scope, c, receiver, type_args, args, span, expected,
                );
            }
            if let Some(c) = candidates.iter().find(|v| match v {
                ValueDef::Function(fid) => ctx
                    .function(*fid)
                    .is_some_and(|f| f.params.len() == args.len()),
                ValueDef::DatatypeCtor {
                    datatype, ctor_idx, ..
                } => ctx
                    .datatype(*datatype)
                    .and_then(|d| d.ctors.get(*ctor_idx))
                    .is_some_and(|c| c.params.len() == args.len()),
                _ => false,
            }) {
                return resolve_call_target(
                    ctx, scope, c, receiver, type_args, args, span, expected,
                );
            }
            if let Some(c) = candidates
                .iter()
                .find(|v| matches!(v, ValueDef::Function(_) | ValueDef::DatatypeCtor { .. }))
            {
                return resolve_call_target(
                    ctx, scope, c, receiver, type_args, args, span, expected,
                );
            }
            ctx.error(span, "target is not a callable function");
            err_expr(span)
        }
        ValueDef::Const(_) | ValueDef::Method(_) | ValueDef::Module(_) => {
            ctx.error(span, "target is not a callable function");
            err_expr(span)
        }
    }
}

fn resolve_positional_or_named_args(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    params: &[VarDeclHir],
    mapping: &[(u32, Ty)],
    args: &[Expr],
) -> Vec<TypedExpr> {
    let has_named = args.iter().any(|a| matches!(a, Expr::NamedArg { .. }));
    if !has_named {
        let mut out = Vec::with_capacity(args.len());
        for (idx, a) in args.iter().enumerate() {
            let exp = params.get(idx).map(|p| p.ty.substitute_params(mapping));
            out.push(resolve_expr(ctx, scope, a, exp.as_ref()));
        }
        return out;
    }
    let mut ordered: Vec<Option<TypedExpr>> = vec![None; params.len()];
    for (pos, arg) in args.iter().enumerate() {
        match arg {
            Expr::NamedArg { name, value, .. } => {
                if let Some(pidx) = params.iter().position(|p| p.name == name.name) {
                    let exp = params[pidx].ty.substitute_params(mapping);
                    ordered[pidx] = Some(resolve_expr(ctx, scope, value, Some(&exp)));
                } else {
                    let _ = resolve_expr(ctx, scope, value, None);
                }
            }
            other => {
                if pos < params.len() {
                    let exp = params[pos].ty.substitute_params(mapping);
                    ordered[pos] = Some(resolve_expr(ctx, scope, other, Some(&exp)));
                }
            }
        }
    }
    ordered
        .into_iter()
        .map(|opt| opt.unwrap_or_else(|| err_expr(Span::dummy())))
        .collect()
}

fn resolve_apply_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    callee: &Expr,
    args: &[Expr],
    span: Span,
) -> TypedExpr {
    if let Expr::Ident(id) = callee
        && scope.lookup(&id.name).is_none()
        && ctx.lookup_value_in_mod(scope.mod_idx, &id.name).is_some()
    {
        return resolve_call_expr(ctx, scope, callee, &[], args, span, None);
    }
    let r_callee = resolve_expr(ctx, scope, callee, None);
    let callee_ty = ctx.unifier.resolve(&r_callee.ty);
    let mut r_args = Vec::with_capacity(args.len());
    if let Ty::Arrow { params, ret, .. } = callee_ty {
        for (idx, a) in args.iter().enumerate() {
            r_args.push(resolve_expr(ctx, scope, a, params.get(idx)));
        }
        TypedExpr {
            kind: TypedExprKind::Apply {
                callee: Box::new(r_callee),
                args: r_args,
            },
            ty: ctx.unifier.resolve(&ret),
            span,
        }
    } else {
        for a in args {
            r_args.push(resolve_expr(ctx, scope, a, None));
        }
        TypedExpr {
            kind: TypedExprKind::Apply {
                callee: Box::new(r_callee),
                args: r_args,
            },
            ty: ctx.unifier.fresh_proxy(),
            span,
        }
    }
}

fn resolve_binary(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    op: BinOp,
    left: &Expr,
    right: &Expr,
    span: Span,
    expected: Option<&Ty>,
) -> TypedExpr {
    let hint = match op {
        BinOp::And | BinOp::Or | BinOp::Implies | BinOp::Explies | BinOp::Equiv => Some(Ty::Bool),
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod => expected.cloned(),
        _ => None,
    };
    let r_left = resolve_expr(ctx, scope, left, hint.as_ref());
    let exp_right = match op {
        BinOp::In | BinOp::NotIn | BinOp::DecreasesTo => None,
        BinOp::Sub
            if matches!(
                ctx.unifier.resolve(&r_left.ty),
                Ty::Map(_, _) | Ty::IMap(_, _)
            ) =>
        {
            None
        }
        _ => Some(r_left.ty.clone()),
    };
    let mut r_right = resolve_expr(ctx, scope, right, exp_right.as_ref());
    let mut r_left = r_left;

    let out_ty = match op {
        BinOp::And | BinOp::Or | BinOp::Implies | BinOp::Explies | BinOp::Equiv => {
            let _ = ctx.unifier.unify(&r_left.ty, &Ty::Bool);
            let _ = ctx.unifier.unify(&r_right.ty, &Ty::Bool);
            Ty::Bool
        }
        BinOp::Eq
        | BinOp::Neq
        | BinOp::Lt
        | BinOp::Le
        | BinOp::Gt
        | BinOp::Ge
        | BinOp::Disjoint => {
            let _ = ctx.unifier.unify(&r_left.ty, &r_right.ty);
            Ty::Bool
        }
        BinOp::DecreasesTo => Ty::Bool,
        BinOp::In | BinOp::NotIn => {
            let elem = collection_elem_ty(ctx, &r_right.ty);
            let _ = ctx.unifier.unify(&r_left.ty, &elem);
            Ty::Bool
        }
        BinOp::Sub
            if matches!(
                ctx.unifier.resolve(&r_left.ty),
                Ty::Map(_, _) | Ty::IMap(_, _)
            ) =>
        {
            ctx.unifier.resolve(&r_left.ty)
        }
        BinOp::Add
        | BinOp::Sub
        | BinOp::Mul
        | BinOp::Div
        | BinOp::Mod
        | BinOp::ShiftLeft
        | BinOp::ShiftRight
        | BinOp::BitAnd
        | BinOp::BitOr
        | BinOp::BitXor => {
            let _ = ctx.unifier.unify(&r_left.ty, &r_right.ty);
            let res = ctx.unifier.resolve(&r_left.ty);
            if matches!(op, BinOp::Sub) && matches!(res, Ty::Nat) {
                Ty::Int
            } else {
                res
            }
        }
    };

    r_left.ty = ctx.unifier.resolve(&r_left.ty);
    r_right.ty = ctx.unifier.resolve(&r_right.ty);
    TypedExpr {
        kind: TypedExprKind::Binary {
            op,
            left: Box::new(r_left),
            right: Box::new(r_right),
        },
        ty: ctx.unifier.resolve(&out_ty),
        span,
    }
}

#[allow(clippy::too_many_arguments)]
fn resolve_comprehension(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    kind: CompKind,
    attrs: &[bayleaf_syntax::Attribute],
    binders: &[bayleaf_syntax::BoundVar],
    range: Option<&Expr>,
    term: Option<&Expr>,
    map_val: Option<&Expr>,
    span: Span,
) -> TypedExpr {
    scope.push_frame();
    let r_binders = resolve_bound_vars(ctx, scope, binders);
    let r_range = range.map(|r| Box::new(resolve_expr(ctx, scope, r, Some(&Ty::Bool))));
    let r_term = term.map(|t| Box::new(resolve_expr(ctx, scope, t, None)));
    let r_map_val = map_val.map(|v| Box::new(resolve_expr(ctx, scope, v, None)));
    let r_triggers = resolve_attr_triggers(ctx, scope, attrs);

    let key_ty = r_term
        .as_ref()
        .map(|t| ctx.unifier.resolve(&t.ty))
        .or_else(|| r_binders.first().map(|b| ctx.unifier.resolve(&b.ty)))
        .unwrap_or_else(|| ctx.unifier.fresh_proxy());

    let out_ty = match kind {
        CompKind::Set => Ty::Set(Box::new(key_ty)),
        CompKind::Iset => Ty::ISet(Box::new(key_ty)),
        CompKind::Map | CompKind::Imap => {
            let val_ty = match r_map_val.as_ref() {
                Some(v) => ctx.unifier.resolve(&v.ty),
                None => ctx.unifier.fresh_proxy(),
            };
            if kind == CompKind::Map {
                Ty::Map(Box::new(key_ty), Box::new(val_ty))
            } else {
                Ty::IMap(Box::new(key_ty), Box::new(val_ty))
            }
        }
    };
    scope.pop_frame();

    TypedExpr {
        kind: TypedExprKind::SetComprehension {
            kind,
            binders: r_binders,
            range: r_range,
            term: r_term,
            map_val: r_map_val,
            triggers: r_triggers,
        },
        ty: out_ty,
        span,
    }
}

#[allow(clippy::too_many_arguments)]
fn resolve_quantifier(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    kind: QuantKind,
    attrs: &[bayleaf_syntax::Attribute],
    binders: &[bayleaf_syntax::BoundVar],
    range: Option<&Expr>,
    body: &Expr,
    span: Span,
) -> TypedExpr {
    scope.push_frame();
    let r_binders = resolve_bound_vars(ctx, scope, binders);
    let r_range = range.map(|r| Box::new(resolve_expr(ctx, scope, r, Some(&Ty::Bool))));
    let r_body = resolve_expr(ctx, scope, body, Some(&Ty::Bool));
    let r_triggers = resolve_attr_triggers(ctx, scope, attrs);
    scope.pop_frame();

    let resolved_binders = r_binders
        .into_iter()
        .map(|mut b| {
            b.ty = ctx.unifier.resolve(&b.ty);
            b
        })
        .collect();

    TypedExpr {
        kind: TypedExprKind::Quantifier {
            kind,
            binders: resolved_binders,
            range: r_range,
            body: Box::new(r_body),
            triggers: r_triggers,
        },
        ty: Ty::Bool,
        span,
    }
}

pub fn resolve_bound_vars(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    binders: &[bayleaf_syntax::BoundVar],
) -> Vec<VarDeclHir> {
    let mut out = Vec::with_capacity(binders.len());
    for bv in binders {
        let id = ctx.alloc_local();
        let dom_ty = bv.domain.as_ref().map(|d| {
            let rd = resolve_expr(ctx, scope, d, None);
            collection_elem_ty(ctx, &rd.ty)
        });
        let ty = match &bv.ty {
            Some(te) => resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, te),
            None => dom_ty.unwrap_or_else(|| ctx.unifier.fresh_proxy()),
        };
        scope.insert(
            bv.name.name.clone(),
            LocalBinding {
                id,
                ty: ty.clone(),
                is_ghost: true,
            },
        );
        out.push(VarDeclHir {
            id,
            name: bv.name.name.clone(),
            ty,
            is_ghost: true,
            span: bv.span,
        });
    }
    out
}

fn resolve_attr_triggers(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    attrs: &[bayleaf_syntax::Attribute],
) -> Vec<Vec<TypedExpr>> {
    let mut triggers = Vec::new();
    for attr in attrs {
        if attr.name == "trigger" && !attr.args.is_empty() {
            let group = attr
                .args
                .iter()
                .map(|a| resolve_expr(ctx, scope, a, None))
                .collect();
            triggers.push(group);
        }
    }
    triggers
}

#[allow(clippy::too_many_lines)]
pub fn resolve_pattern(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    pat: &Pattern,
    expected_ty: &Ty,
) -> TypedPattern {
    let exp = ctx.unifier.resolve(expected_ty);
    match pat {
        Pattern::Wildcard(sp) => TypedPattern::Wildcard(exp, *sp),
        Pattern::Lit(e) => {
            let re = resolve_expr(ctx, scope, e, Some(&exp));
            TypedPattern::Lit(re)
        }
        Pattern::Tuple { elems, span } => {
            let exp_elems = match &exp {
                Ty::Tuple(ts) => ts.clone(),
                _ => vec![ctx.unifier.fresh_proxy(); elems.len()],
            };
            let mut r_elems = Vec::with_capacity(elems.len());
            for (idx, p) in elems.iter().enumerate() {
                let ety = exp_elems
                    .get(idx)
                    .cloned()
                    .unwrap_or_else(|| ctx.unifier.fresh_proxy());
                r_elems.push(resolve_pattern(ctx, scope, p, &ety));
            }
            TypedPattern::Tuple {
                elems: r_elems,
                ty: exp,
                span: *span,
            }
        }
        Pattern::Typed { inner, ty, .. } => {
            let explicit = resolve_type_expr(ctx, scope.mod_idx, &scope.type_params, ty);
            let _ = ctx.unifier.unify(&exp, &explicit);
            resolve_pattern(ctx, scope, inner, &explicit)
        }
        Pattern::Or { left, right, span } => {
            let rl = resolve_pattern(ctx, scope, left, &exp);
            let rr = resolve_pattern(ctx, scope, right, &exp);
            TypedPattern::Or {
                left: Box::new(rl),
                right: Box::new(rr),
                ty: exp,
                span: *span,
            }
        }
        Pattern::Ident(ident) => {
            if let Ty::Datatype {
                id: dt_id, args, ..
            } = &exp
                && let Some(dt) = ctx.datatype(*dt_id).cloned()
                && let Some(cidx) = dt.ctors.iter().position(|c| c.name == ident.name)
            {
                return TypedPattern::Ctor {
                    datatype: *dt_id,
                    ctor_idx: cidx,
                    type_args: args.clone(),
                    args: Vec::new(),
                    ty: exp,
                    span: ident.span,
                };
            }
            let id = ctx.alloc_local();
            scope.insert(
                ident.name.clone(),
                LocalBinding {
                    id,
                    ty: exp.clone(),
                    is_ghost: false,
                },
            );
            TypedPattern::Var(VarDeclHir {
                id,
                name: ident.name.clone(),
                ty: exp,
                is_ghost: false,
                span: ident.span,
            })
        }
        Pattern::Ctor {
            path, args, span, ..
        } => {
            let ctor_name = path.last().map_or("", |i| i.name.as_str());
            if let Some((dt_id, cidx, dt_targs)) =
                resolve_pattern_ctor(ctx, scope, path, ctor_name, &exp)
            {
                let dt = ctx.datatype(dt_id).cloned();
                let mut r_args = Vec::with_capacity(args.len());
                if let Some(d) = dt {
                    let map: Vec<(u32, Ty)> = d
                        .type_params
                        .iter()
                        .map(|tp| tp.id)
                        .zip(dt_targs.iter().cloned())
                        .collect();
                    let ctor_params = &d.ctors[cidx].params;
                    for (idx, sub) in args.iter().enumerate() {
                        let sub_ty = ctor_params.get(idx).map_or_else(
                            || ctx.unifier.fresh_proxy(),
                            |p| p.ty.substitute_params(&map),
                        );
                        r_args.push(resolve_pattern(ctx, scope, sub, &sub_ty));
                    }
                }
                return TypedPattern::Ctor {
                    datatype: dt_id,
                    ctor_idx: cidx,
                    type_args: dt_targs,
                    args: r_args,
                    ty: exp,
                    span: *span,
                };
            }
            ctx.error(
                *span,
                format!("unresolved constructor pattern '{ctor_name}'"),
            );
            TypedPattern::Wildcard(exp, *span)
        }
    }
}

fn resolve_pattern_ctor(
    ctx: &ResolverCtx,
    scope: &LocalScope,
    path: &[bayleaf_syntax::Ident],
    ctor_name: &str,
    expected: &Ty,
) -> Option<(DefId, usize, Vec<Ty>)> {
    if let Ty::Datatype { id, args, .. } = expected
        && let Some(dt) = ctx.datatype(*id)
        && let Some(cidx) = dt.ctors.iter().position(|c| c.name == ctor_name)
    {
        return Some((*id, cidx, args.clone()));
    }
    if path.len() >= 2 {
        let type_path: Vec<String> = path[..path.len() - 1]
            .iter()
            .map(|i| i.name.clone())
            .collect();
        if let Some(crate::scope::TypeDef::Datatype(dt_id)) =
            ctx.lookup_type_def(scope.mod_idx, &type_path)
            && let Some(dt) = ctx.datatype(dt_id)
            && let Some(cidx) = dt.ctors.iter().position(|c| c.name == ctor_name)
        {
            return Some((dt_id, cidx, Vec::new()));
        }
    }
    match ctx.lookup_value_in_mod(scope.mod_idx, ctor_name) {
        Some(ValueDef::DatatypeCtor {
            datatype, ctor_idx, ..
        }) => return Some((datatype, ctor_idx, Vec::new())),
        Some(ValueDef::Overloaded(candidates)) => {
            for v in candidates {
                if let ValueDef::DatatypeCtor {
                    datatype, ctor_idx, ..
                } = v
                {
                    return Some((datatype, ctor_idx, Vec::new()));
                }
            }
        }
        _ => {}
    }
    None
}

fn collection_elem_ty(ctx: &mut ResolverCtx, col_ty: &Ty) -> Ty {
    match ctx.unifier.resolve(col_ty) {
        Ty::Seq(t) | Ty::Set(t) | Ty::ISet(t) | Ty::MultiSet(t) => *t,
        Ty::Map(k, _) | Ty::IMap(k, _) => *k,
        _ => ctx.unifier.fresh_proxy(),
    }
}

#[must_use]
pub fn try_extract_module_path(expr: &Expr) -> Option<Vec<String>> {
    match expr {
        Expr::Ident(id) => Some(vec![id.name.clone()]),
        Expr::Member {
            receiver, member, ..
        } => {
            let mut path = try_extract_module_path(receiver)?;
            path.push(member.name.clone());
            Some(path)
        }
        _ => None,
    }
}
