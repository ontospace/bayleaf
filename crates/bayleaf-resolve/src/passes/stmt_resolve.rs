use std::collections::{HashMap, HashSet};

use bayleaf_core::{DafnyOptions, Span};
use bayleaf_syntax::{
    AssignRhs, Attribute, BinOp, BlockStmt, BoundVar, CalcLine, DecreasesItem, ExpectKind, Expr,
    ForDir, FrameExpr, Ident, MatchCaseStmt, MethodKind, QuantKind, SpecClause, Stmt, TypeExpr,
    TypeSynonymRhs, UnOp, VarInit, Witness, error_token, expr_span,
};

use crate::model::datatypes::reference_traits;
use crate::model::hir::{
    AssertOnly, FieldHir, MethodHir, NEXT_STMT_PROOF, REVEAL_ALL, ResolvedProgram, SpecClauseHir,
    SpecKind, SubsetTypeHir, TypeParamHir, TypedAssignLhs, TypedAssignRhs, TypedCalcLine,
    TypedDecreases, TypedExpr, TypedExprKind, TypedMatchCaseStmt, TypedStmt, TypedStmtKind,
    TypedVarInit, TypedWitness, VarDeclHir,
};
use crate::model::scope::{
    DeferredMemberCheck, FirstType, LocalBinding, LocalScope, ResolverCtx, TypeDef, ValueDef,
};
use crate::model::types::{DefId, LocalId, Ty, arrow_generality};
use crate::passes::decl_resolve::{
    PendingSubset, PendingUnits, attr_bool, has_attr, make_local_scope_for_callable,
    resolve_local_type_expr,
};
use crate::passes::expr_resolve::check_index_type;
use crate::passes::expr_resolve::{
    conjoin_binder_ranges, fill_default_arg_slots, has_match_source_type, infer_omitted_type_args,
    is_assignable_subtype, is_assignable_subtype_opts, join_types, makes_collection,
    report_unknown_source, resolve_bound_vars, resolve_bound_vars_with_domains, resolve_expr,
    resolve_failed_ty, resolve_frame, resolve_new_expr, resolve_pattern, try_extract_module_path,
    without_number_constraints,
};
use crate::passes::local_types::{
    check_method_results, declare_open_var, deep_base_type, inferred_type, is_display_with_type,
    is_open_object, is_reference, is_wrong_sum, needs_downcast, number_type, resolve_body,
    resolve_call_args,
};
use crate::passes::local_types::{check_value, method_kind, note_array};
use crate::passes::mismatch::{
    Callee, Target, has_other_arguments, inferred, report, report_value, resolve_value, retarget,
};
use crate::passes::warnings::{
    warn_assert, warn_function, warn_lemma_induction_trigger, warn_method,
};

pub fn resolve_all_bodies(ctx: &mut ResolverCtx, pending: &PendingUnits, opts: &DafnyOptions) {
    ctx.declaration_error_count = ctx.diagnostics.len();
    resolve_newtype_constraints(ctx, pending);
    resolve_subset_constraints(ctx, pending);
    resolve_const_inits(ctx, pending);
    resolve_param_defaults(ctx, pending);
    resolve_iterator_specs(ctx, pending, opts);
    for it in &pending.iterators {
        resolve_iterator_body(ctx, it);
    }
    let autocontracts = collect_autocontracts_owners(pending);
    resolve_function_bodies(ctx, pending, &autocontracts, opts);
    resolve_method_bodies(ctx, pending, &autocontracts, opts);
}

fn can_skip_library_body(opts: &DafnyOptions) -> bool {
    !opts.verify_included_files
        && matches!(
            opts.command,
            bayleaf_core::Command::Verify
                | bayleaf_core::Command::Resolve
                | bayleaf_core::Command::Format
                | bayleaf_core::Command::MeasureComplexity
        )
}

#[allow(clippy::too_many_lines)]
fn resolve_iterator_specs(ctx: &mut ResolverCtx, pending: &PendingUnits, opts: &DafnyOptions) {
    let reference_traits = reference_traits(&ctx.program.traits, opts.general_traits);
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
        let sp = it.decl.name.span;
        let this_ty = Ty::Class {
            id: it.class_id,
            name: cls.name.clone(),
            args: type_param_args(&cls.type_params),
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
        let valid_call = make_valid_call_expr(it.valid_fn_id, this_expr.clone(), sp);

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
                attrs,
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
                    error_message: custom_error(attrs),
                    kind: SpecKind::Requires,
                    is_free: *is_free,
                    label: label.as_ref().map(|i| i.name.clone()),
                    expr: re,
                    span: *span,
                });
            }
        }
        let (iterator_reads, _, _) = resolve_reads_clauses(ctx, &mut ctor_scope, &it.decl.specs);
        let iterator_modifies = resolve_modifies_clauses(ctx, &mut ctor_scope, &it.decl.specs);
        ctor_scope.in_ghost_or_spec = true;
        let mut ctor_ensures = Vec::new();
        for p in &ctor_m.params {
            let f_expr = mk_field(&p.name, p.ty.clone());
            let p_expr = TypedExpr {
                kind: TypedExprKind::Local(p.id, p.name.clone()),
                ty: p.ty.clone(),
                span: p.span,
            };
            let eq = make_bin_bool(BinOp::Eq, f_expr, p_expr, sp);
            ctor_ensures.push(synth_spec(SpecKind::Ensures, eq, sp));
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
                let eq = make_bin_bool(BinOp::Eq, h_expr, empty_seq, sp);
                ctor_ensures.push(synth_spec(SpecKind::Ensures, eq, sp));
            }
        }
        ctor_ensures.push(synth_spec(SpecKind::Ensures, valid_call.clone(), sp));
        let new_ty = Ty::Set(Box::new(Ty::Object { nullable: true }));
        for (name, frame) in [
            ("_reads", &iterator_reads),
            ("_modifies", &iterator_modifies),
        ] {
            let set = make_old(iterator_frame_set(frame, &new_ty, sp), sp);
            let eq = make_bin_bool(BinOp::Eq, mk_field(name, new_ty.clone()), set, sp);
            ctor_ensures.push(synth_spec(SpecKind::Ensures, eq, sp));
        }
        let new_field = mk_field("_new", new_ty.clone());
        let empty_set = TypedExpr {
            kind: TypedExprKind::SetDisplay {
                is_iset: false,
                elems: Vec::new(),
            },
            ty: new_ty.clone(),
            span: sp,
        };
        let eq = make_bin_bool(BinOp::Eq, new_field.clone(), empty_set, sp);
        ctor_ensures.push(synth_spec(SpecKind::Ensures, eq, sp));
        let mut iterator_decreases =
            resolve_iterator_decreases(ctx, &mut ctor_scope, &it.decl.specs);
        let has_explicit_decreases = !iterator_decreases.is_empty();
        if !has_explicit_decreases {
            iterator_decreases = ctor_m
                .params
                .iter()
                .filter(|p| is_ordered_ty(ctx, &p.ty, &reference_traits))
                .map(|p| TypedExpr {
                    kind: TypedExprKind::Local(p.id, p.name.clone()),
                    ty: p.ty.clone(),
                    span: p.span,
                })
                .collect();
        }
        let mut mn_decreases = Vec::new();
        let mut decreases_fields = Vec::new();
        for (idx, dec) in iterator_decreases.iter().enumerate() {
            let name = format!("_decreases{idx}");
            let measure = mk_field(&name, dec.ty.clone());
            let eq = make_bin_bool(BinOp::Eq, measure.clone(), make_old(dec.clone(), sp), sp);
            ctor_ensures.push(synth_spec(SpecKind::Ensures, eq, sp));
            mn_decreases.push(TypedDecreases::Expr(measure));
            decreases_fields.push(FieldHir {
                name,
                ty: dec.ty.clone(),
                is_ghost: true,
                span: sp,
            });
        }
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

        let mut mn_requires = vec![synth_spec(SpecKind::Requires, valid_call.clone(), sp)];
        let more_expr = TypedExpr {
            kind: TypedExprKind::Local(more_var.id, more_var.name),
            ty: Ty::Bool,
            span: sp,
        };
        let not_more = make_not(more_expr.clone(), sp);
        let more_implies_valid = make_bin_bool(BinOp::Implies, more_expr.clone(), valid_call, sp);
        let mut mn_ensures = vec![synth_spec(SpecKind::Ensures, more_implies_valid, sp)];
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
                let appended = make_bin(BinOp::Add, old_h.clone(), singleton, h_ty, sp);
                let grown = make_bin_bool(BinOp::Eq, cur_h.clone(), appended, sp);
                let kept = make_bin_bool(BinOp::Eq, cur_h, old_h, sp);
                mn_ensures.push(synth_spec(
                    SpecKind::Ensures,
                    make_bin_bool(BinOp::Implies, more_expr.clone(), grown, sp),
                    sp,
                ));
                mn_ensures.push(synth_spec(
                    SpecKind::Ensures,
                    make_bin_bool(BinOp::Implies, not_more.clone(), kept, sp),
                    sp,
                ));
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
        let new_diff = make_bin(BinOp::Sub, new_field.clone(), old_new, new_ty.clone(), sp);
        mn_ensures.push(make_fresh_clause(new_diff, sp));
        let null = TypedExpr {
            kind: TypedExprKind::Null,
            ty: Ty::Object { nullable: true },
            span: sp,
        };
        let no_null = make_bin_bool(BinOp::NotIn, null, new_field.clone(), sp);
        mn_ensures.push(synth_spec(SpecKind::Ensures, no_null, sp));

        let mut yield_ensures_raw = Vec::new();
        for spec in &it.decl.specs {
            match spec {
                SpecClause::Requires {
                    attrs,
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
                        error_message: custom_error(attrs),
                        kind: SpecKind::Requires,
                        is_free: *is_free,
                        label: label.as_ref().map(|i| i.name.clone()),
                        expr: re,
                        span: *span,
                    });
                }
                SpecClause::Ensures {
                    attrs,
                    is_free,
                    is_yield,
                    expr,
                    span,
                    ..
                } => {
                    let re = resolve_expr(ctx, &mut mn_scope, expr, Some(&Ty::Bool));
                    if *is_yield {
                        yield_ensures_raw.push(SpecClauseHir {
                            error_message: custom_error(attrs),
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
                        error_message: custom_error(attrs),
                        kind: SpecKind::Ensures,
                        is_free: *is_free,
                        label: None,
                        expr: make_bin_bool(BinOp::Implies, guard, re, sp),
                        span: *span,
                    });
                }
                _ => {}
            }
        }
        let mn_modifies = vec![
            this_expr.clone(),
            mk_field("_modifies", new_ty.clone()),
            new_field.clone(),
        ];
        let valid_reads = vec![this_expr.clone(), mk_field("_reads", new_ty), new_field];
        if let Some(vf) = ctx.function_mut(it.valid_fn_id) {
            vf.reads = valid_reads;
            vf.reads_star = false;
        }
        if let Some(mm) = ctx.method_mut(it.move_next_id) {
            mm.requires = mn_requires;
            mm.ensures = mn_ensures;
            mm.modifies = mn_modifies;
            mm.decreases = mn_decreases;
            mm.has_explicit_decreases = has_explicit_decreases;
        }
        if let Some(ch) = ctx.program.classes.iter_mut().find(|c| c.id == it.class_id) {
            ch.yield_ensures = yield_ensures_raw;
            ch.iterator_reads = iterator_reads;
            ch.iterator_modifies = iterator_modifies;
            ch.iterator_decreases = iterator_decreases;
            (ch.immutable_fields).extend(decreases_fields.iter().map(|f| f.name.clone()));
            ch.fields.extend(decreases_fields);
        }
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
    body_scope.in_ghost_or_spec = false;
    let fields = ctx.class_decl(it.class_id).map_or(&[][..], |c| &c.fields);
    body_scope.yield_tys = Some(
        (it.decl.yields.iter())
            .filter_map(|y| y.name.as_ref())
            .filter_map(|name| fields.iter().find(|f| f.name == name.name))
            .map(|f| f.ty.clone())
            .collect(),
    );
    let iter_body = it
        .decl
        .body
        .as_ref()
        .map(|blk| resolve_stmts(ctx, &mut body_scope, &blk.stmts));
    let iter_yields: Vec<String> = it
        .decl
        .yields
        .iter()
        .filter(|y| !y.is_ghost)
        .filter_map(|y| y.name.as_ref().map(|n| n.name.clone()))
        .collect();
    if let Some(ch) = ctx.program.classes.iter_mut().find(|c| c.id == it.class_id) {
        ch.iterator_body = iter_body;
        // A normal fall-through is reported at the opening brace, including
        // when the entire body is on one line.
        ch.iterator_body_span = it
            .decl
            .body
            .as_ref()
            .map(|b| Span::new(b.span.file, b.span.start, b.span.start + 1));
        ch.iterator_yields = iter_yields;
    }
}

/// The measures of the `decreases` clauses of an iterator.
fn resolve_iterator_decreases(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    specs: &[SpecClause],
) -> Vec<TypedExpr> {
    let mut decreases = Vec::new();
    for spec in specs {
        if let SpecClause::Decreases { items, .. } = spec {
            for item in items {
                if let DecreasesItem::Expr(e) = item {
                    let mut measure = resolve_expr(ctx, scope, e, None);
                    measure.ty = ctx.unifier.resolve(&measure.ty);
                    decreases.push(measure);
                }
            }
        }
    }
    decreases
}

/// The set of the objects of a frame clause: `{r1, r2} + s1 + s2`.
fn iterator_frame_set(frame: &[TypedExpr], set_ty: &Ty, span: Span) -> TypedExpr {
    let (sets, elems): (Vec<_>, Vec<_>) = frame.iter().cloned().partition(|e| {
        matches!(
            e.ty.unwrap_newtype_and_subset_base(),
            Ty::Set(_) | Ty::ISet(_) | Ty::Seq(_) | Ty::MultiSet(_)
        )
    });
    let display = TypedExpr {
        kind: TypedExprKind::SetDisplay {
            is_iset: false,
            elems,
        },
        ty: set_ty.clone(),
        span,
    };
    sets.into_iter().fold(display, |acc, set| {
        make_bin(BinOp::Add, acc, set, set_ty.clone(), span)
    })
}

fn make_old(expr: TypedExpr, span: Span) -> TypedExpr {
    TypedExpr {
        ty: expr.ty.clone(),
        kind: TypedExprKind::Old {
            at_label: None,
            expr: Box::new(expr),
        },
        span,
    }
}

/// Whether parameters of the type are part of a default `decreases` clause (`Type.IsOrdered`).
fn is_ordered_ty(ctx: &ResolverCtx, ty: &Ty, reference_traits: &HashSet<DefId>) -> bool {
    match ty.unwrap_newtype_and_subset_base() {
        Ty::TypeParam { .. }
        | Ty::Opaque { .. }
        | Ty::Arrow { .. }
        | Ty::IMap(..)
        | Ty::ISet(_) => false,
        Ty::Trait { id, .. } => reference_traits.contains(id),
        Ty::Datatype { id, .. } => {
            !(ctx.program.datatypes.iter()).any(|d| d.id == *id && d.is_codatatype)
        }
        _ => true,
    }
}

fn collect_autocontracts_owners(pending: &PendingUnits) -> HashSet<DefId> {
    pending
        .classes
        .iter()
        .map(|pc| (pc.id, &pc.decl.attrs))
        .chain(pending.traits.iter().map(|pt| (pt.id, &pt.decl.attrs)))
        .filter(|(_, attrs)| has_attr(attrs, "autocontracts"))
        .map(|(id, _)| id)
        .collect()
}

fn synthesized_autocontract_frame(
    ctx: &ResolverCtx,
    scope: &LocalScope,
    owner: DefId,
    span: Span,
) -> Option<Vec<TypedExpr>> {
    let (this_ty, _) = scope.this_binding.as_ref()?;
    let (this_expr, repr_expr) = make_this_and_repr(ctx, this_ty, owner, span);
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

fn make_bin(op: BinOp, left: TypedExpr, right: TypedExpr, ty: Ty, span: Span) -> TypedExpr {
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

fn make_bin_bool(op: BinOp, left: TypedExpr, right: TypedExpr, span: Span) -> TypedExpr {
    make_bin(op, left, right, Ty::Bool, span)
}

fn make_not(expr: TypedExpr, span: Span) -> TypedExpr {
    TypedExpr {
        kind: TypedExprKind::Unary {
            op: UnOp::Not,
            expr: Box::new(expr),
        },
        ty: Ty::Bool,
        span,
    }
}

fn make_valid_call_expr(valid_id: DefId, receiver: TypedExpr, span: Span) -> TypedExpr {
    TypedExpr {
        kind: TypedExprKind::FunctionCall {
            at_label: None,
            func: valid_id,
            owner_args: match &receiver.ty {
                Ty::Class { args, .. } | Ty::Trait { args, .. } => args.clone(),
                _ => Vec::new(),
            },
            type_args: Vec::new(),
            receiver: Some(Box::new(receiver)),
            prefix_k: None,
            args: Vec::new(),
        },
        ty: Ty::Bool,
        span,
    }
}

/// A non-free, unlabeled clause synthesized by the resolver.
fn synth_spec(kind: SpecKind, expr: TypedExpr, span: Span) -> SpecClauseHir {
    SpecClauseHir {
        error_message: None,
        kind,
        is_free: false,
        label: None,
        expr,
        span,
    }
}

fn local_decl(id: LocalId, name: String, ty: Ty, is_ghost: bool, span: Span) -> VarDeclHir {
    VarDeclHir {
        id,
        name,
        ty,
        is_ghost,
        is_assumption: false,
        is_new: false,
        is_older: false,
        default: None,
        span,
    }
}

fn type_param_args(tps: &[TypeParamHir]) -> Vec<Ty> {
    tps.iter()
        .map(|tp| Ty::TypeParam {
            id: tp.id,
            name: tp.name.clone(),
        })
        .collect()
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
            let this_not_in_frepr = make_not(this_in_frepr, span);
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
    conjs.push(make_not(null_in_repr, span));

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
    ctx: &mut ResolverCtx,
    autocontracts: &HashSet<DefId>,
    owner: DefId,
    this_ty: &Ty,
    kind: MethodKind,
    span: Span,
) -> Vec<TypedStmt> {
    let (this_expr, this_repr) = make_this_and_repr(ctx, this_ty, owner, span);
    let repr_ty = this_repr.ty.clone();
    let field_lhs = TypedAssignLhs::Field {
        receiver: Box::new(this_expr.clone()),
        owner: Some(owner),
        const_id: None,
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
        let f_not_in_repr = make_not(f_in_repr, span);
        let plus_f = make_bin(
            BinOp::Add,
            this_repr.clone(),
            f_singleton,
            repr_ty.clone(),
            span,
        );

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
            let frepr_not_sub = make_not(frepr_sub, span);
            let need_add = make_bin_bool(BinOp::Or, f_not_in_repr, frepr_not_sub, span);
            let cond = wrap_nullable_guard(nullable, f_expr, need_add, span);
            let new_repr = make_bin(BinOp::Add, plus_f, f_repr, repr_ty.clone(), span);
            out.push(make_guarded_repr_add(&field_lhs, cond, new_repr, span));
        } else if let Some(nullable) = is_other_ref_ty(&fld.ty, ctx) {
            let cond = wrap_nullable_guard(nullable, f_expr, f_not_in_repr, span);
            out.push(make_guarded_repr_add(&field_lhs, cond, plus_f, span));
        }
    }
    if !out.is_empty() {
        // Generated if statements originate at the declaration. As with a
        // parsed if, the then block starts at its opening token (constructor
        // or method). The implicit else uses the declaration's reported name.
        let width = if kind == MethodKind::Constructor {
            11
        } else {
            6
        };
        ctx.program
            .then_blocks
            .insert(span, Span::new(span.file, span.start, span.start + width));
    }
    out
}

fn resolve_witness(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    witness: Option<&Witness>,
    base: &Ty,
) -> TypedWitness {
    match witness {
        Some(Witness::Star) => TypedWitness::Star,
        Some(Witness::Expr { is_ghost, expr }) => {
            let rw = resolve_expr(ctx, scope, expr, Some(base));
            let _ = ctx.unifier.unify(base, &rw.ty);
            if *is_ghost {
                TypedWitness::Ghost(rw)
            } else {
                TypedWitness::Expr(rw)
            }
        }
        None => TypedWitness::Default,
    }
}

/// Infers the base type of `type T = x | P(x)`. A comparison with a value of a subset type gives
/// `x` the base type of that subset type, not the subset type itself.
fn infer_subset_base(
    ctx: &mut ResolverCtx,
    ps: &PendingSubset,
    sub: &SubsetTypeHir,
    constraint: &Expr,
) {
    let trial = ctx.unifier.fresh_proxy();
    let mut scope = LocalScope::new(ps.mod_idx, ps.decl.span.file, false);
    scope.type_params.clone_from(&ps.type_param_map);
    scope.insert(
        sub.binder.name.clone(),
        LocalBinding {
            id: sub.binder.id,
            ty: trial.clone(),
            is_ghost: false,
            is_mutable: false,
        },
    );
    // Only the type is of interest: the constraint is resolved again with the final base type.
    let errors = ctx.diagnostics.len();
    let warnings = ctx.warnings.len();
    let members = ctx.deferred_members.len();
    let in_bounds = ctx.deferred_in_bounds.len();
    let casts = ctx.casts.len();
    let _ = resolve_expr(ctx, &mut scope, constraint, Some(&Ty::Bool));
    ctx.diagnostics.truncate(errors);
    ctx.warnings.truncate(warnings);
    ctx.deferred_members.truncate(members);
    ctx.deferred_in_bounds.truncate(in_bounds);
    ctx.casts.truncate(casts);
    let inferred = ctx.unifier.resolve(&trial);
    if matches!(inferred, Ty::Subset { .. }) {
        let _ = ctx.unifier.unify(&sub.base, inferred.unwrap_subset_base());
    }
}

fn resolve_subset_constraints(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for ps in &pending.subsets {
        let Some(TypeSynonymRhs::Subset {
            base,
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
        if base.is_none() {
            infer_subset_base(ctx, ps, &sub, constraint);
        }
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
        scope.pop_names();
        let r_witness = resolve_witness(ctx, &mut scope, Option::as_ref(witness), &sub.base);
        let resolved_base = match ctx.unifier.resolve(&sub.base) {
            ty @ Ty::Proxy(id) => ctx.unifier.default_number(id).unwrap_or(ty),
            other => other,
        };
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
        scope.pop_names();
        let r_witness = resolve_witness(ctx, &mut scope, pn.decl.witness.as_ref(), &nt.base);
        let unresolved_base = pn.decl.base.is_none()
            && !pn.decl.is_refining
            && !ctx.included_files.contains(&pn.decl.span.file.source())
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
            Ty::Proxy(id) => ctx.unifier.default_number(id).unwrap_or(Ty::Int),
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

pub(crate) fn owner_type_info(ctx: &ResolverCtx, owner: DefId) -> Option<(Vec<TypeParamHir>, Ty)> {
    if let Some(dt) = ctx.datatype(owner) {
        let args = type_param_args(&dt.type_params);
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
        let args = type_param_args(&cl.type_params);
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
        let args = type_param_args(&tr.type_params);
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
        let args = type_param_args(&op.type_params);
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
        let target = Target::Constant {
            name: pc.decl.name.name.clone(),
            span: pc.decl.name.span,
        };
        let r_init = resolve_value(ctx, &mut scope, init, Some(&c_hir.ty), &target);
        default_open_numbers(ctx, &r_init.ty);
        let final_ty = ctx.unifier.resolve(&r_init.ty);
        if let Some(target) = ctx.program.consts.iter_mut().find(|c| c.id == pc.id) {
            // The declared type stays: the initializer can have a narrower one.
            if pc.decl.ty.is_none() {
                target.ty = final_ty;
            }
            target.init = Some(r_init);
        }
    }
}

/// Makes each number in the type an `int` or a `real` when no other type is known for it.
fn default_open_numbers(ctx: &mut ResolverCtx, ty: &Ty) {
    let mut proxies = HashSet::new();
    ctx.unifier.resolve(ty).collect_proxy_ids(&mut proxies);
    for id in proxies {
        if let Some(ty) = ctx.unifier.default_number(id) {
            let _ = ctx.unifier.unify(&Ty::Proxy(id), &ty);
        }
    }
}

fn resolve_datatype_param_defaults(ctx: &mut ResolverCtx, pending: &PendingUnits) {
    for pdt in &pending.datatypes {
        let Some(dt) = ctx.datatype(pdt.id).cloned() else {
            continue;
        };
        let is_included = ctx.included_files.contains(&pdt.decl.span.file.source());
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

fn params_except(params: &[VarDeclHir], skip: usize) -> Vec<VarDeclHir> {
    params
        .iter()
        .enumerate()
        .filter(|(j, _)| *j != skip)
        .map(|(_, p)| p.clone())
        .collect()
}

fn rhs_token(rhs: &AssignRhs) -> Span {
    match rhs {
        AssignRhs::Expr(e) | AssignRhs::BindOrReturn(e, _) | AssignRhs::Expect { expr: e, .. } => {
            error_token(e)
        }
        AssignRhs::Havoc(span) | AssignRhs::New { span, .. } => *span,
    }
}

/// Keeps the token of the first `modifies` expression of a loop.
fn record_loop_frame(ctx: &mut ResolverCtx, specs: &[SpecClause], span: Span) {
    let first = specs.iter().find_map(|spec| match spec {
        SpecClause::Modifies { frames, .. } => frames.first(),
        _ => None,
    });
    let token = match first {
        Some(FrameExpr::Expr(e)) => error_token(e),
        Some(FrameExpr::Backtick(field)) => field.span,
        Some(FrameExpr::Star(span) | FrameExpr::StarStar(span)) => *span,
        None => return,
    };
    ctx.loop_frame_tokens.insert(span, token);
}

#[must_use]
pub fn is_lemma_kind(kind: MethodKind) -> bool {
    matches!(
        kind,
        MethodKind::Lemma
            | MethodKind::LeastLemma
            | MethodKind::GreatestLemma
            | MethodKind::TwostateLemma
    )
}

/// Declares the implicit `_k` of least/greatest predicates and lemmas.
/// Returns the local ID and whether `_k` was explicitly declared as `nat`.
fn bind_k_param_with_kind(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    k_type: Option<&TypeExpr>,
) -> (LocalId, bool) {
    let ty = k_type.map_or(Ty::Ordinal, |kt| {
        resolve_local_type_expr(ctx, scope.mod_idx, &scope.type_params, kt)
    });
    let is_nat = matches!(ty, Ty::Nat);
    let id = ctx.alloc_local();
    scope.insert(
        "_k".to_owned(),
        LocalBinding {
            id,
            ty,
            is_ghost: true,
            is_mutable: false,
        },
    );
    (id, is_nat)
}

fn bind_k_param(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    k_type: Option<&TypeExpr>,
) -> LocalId {
    bind_k_param_with_kind(ctx, scope, k_type).0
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
            let sib_params = params_except(&f.params, pi);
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
        resolve_method_defaults(
            ctx,
            pm.id,
            pm.mod_idx,
            &pm.decl.params,
            pm.enclosing_datatype,
        );
    }
    for it in &pending.iterators {
        let class = Some(it.class_id);
        resolve_method_defaults(ctx, it.ctor_id, it.mod_idx, &it.decl.params, class);
    }
}

fn resolve_method_defaults(
    ctx: &mut ResolverCtx,
    method: DefId,
    mod_idx: usize,
    params: &[bayleaf_syntax::Param],
    enclosing_type: Option<DefId>,
) {
    let Some(m) = ctx.method(method).cloned() else {
        return;
    };
    for (pi, param) in params.iter().enumerate() {
        let (Some(def_ast), Some(p_hir)) = (&param.default, m.params.get(pi)) else {
            continue;
        };
        let sib_params = params_except(&m.params, pi);
        let mut scope = make_local_scope_for_callable(
            ctx,
            mod_idx,
            m.file_id,
            m.is_included,
            &m.type_params,
            m.this_param.as_ref(),
            &sib_params,
            &[],
            enclosing_type,
        );
        scope.in_ghost_or_spec = p_hir.is_ghost || is_lemma_kind(m.kind);
        let def_hir = resolve_expr(ctx, &mut scope, def_ast, Some(&p_hir.ty));
        if let Some(target_m) = ctx.method_mut(method)
            && let Some(tp) = target_m.params.get_mut(pi)
        {
            tp.default = Some(Box::new(def_hir));
        }
    }
}

fn resolve_function_bodies(
    ctx: &mut ResolverCtx,
    pending: &PendingUnits,
    autocontracts: &HashSet<DefId>,
    opts: &DafnyOptions,
) {
    let skip_lib_body = can_skip_library_body(opts);
    for pf in &pending.functions {
        let Some(f) = ctx.function(pf.id).cloned() else {
            continue;
        };
        let mut scope = make_local_scope_for_callable(
            ctx,
            pf.mod_idx,
            f.file_id,
            f.is_included,
            &f.type_params,
            f.this_param.as_ref(),
            &f.params,
            f.return_var.as_slice(),
            pf.enclosing_datatype,
        );
        let fn_k_param = matches!(
            f.kind,
            bayleaf_syntax::FunctionKind::LeastPredicate
                | bayleaf_syntax::FunctionKind::GreatestPredicate
        )
        .then(|| bind_k_param(ctx, &mut scope, pf.decl.k_type.as_ref()));

        let prev_ghost = scope.in_ghost_or_spec;
        scope.in_ghost_or_spec = true;
        scope.in_ghost_code = f.is_ghost;
        let warn_shadowing = ctx.enter_shadow_attr(&pf.decl.attrs);
        warn_function(ctx, pf.mod_idx, &pf.decl, &f);
        let (mut requires, mut ensures, mut decreases, has_explicit_decreases) =
            resolve_specs(ctx, &mut scope, &pf.decl.specs, Some(&f.return_ty));
        let (mut reads, reads_star, reads_star_star) =
            resolve_reads_clauses(ctx, &mut scope, &pf.decl.specs);
        // The name of the result is only for the specification and the body of `by method`.
        let result = f.return_var.as_ref().map(|var| &var.name);
        let hidden = result.and_then(|name| scope.frames.first_mut()?.remove_entry(name));
        let mut body = pf.decl.body.as_ref().map(|b| {
            let target = Target::Body {
                name: pf.decl.name.span,
            };
            resolve_value(ctx, &mut scope, b, Some(&f.return_ty), &target)
        });
        if let Some((name, binding)) = hidden {
            scope.insert(name, binding);
        }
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
            &mut ensures,
            &mut reads,
            &mut decreases,
            &mut body,
        );
        scope.in_ghost_or_spec = prev_ghost;

        scope.in_ghost_code = false;
        let by_method = pf.decl.by_method.as_ref().map(|blk| {
            if skip_lib_body && ctx.library_files.contains(&f.file_id) {
                return Vec::new();
            }
            if f.return_var.is_none() {
                let id = ctx.alloc_local();
                scope.return_vars.push(LocalBinding {
                    id,
                    ty: f.return_ty.clone(),
                    is_ghost: false,
                    is_mutable: true,
                });
            }
            resolve_body(ctx, &mut scope, blk)
        });

        ctx.warn_shadowing = warn_shadowing;
        if let Some(target) = ctx.function_mut(pf.id) {
            target.k_param = fn_k_param;
            target.requires = requires;
            target.ensures = ensures;
            target.reads = reads;
            target.reads_star = reads_star;
            target.reads_star_star = reads_star_star;
            target.decreases = decreases;
            target.has_explicit_decreases = has_explicit_decreases;
            target.body = body;
            target.by_method = by_method;
            target.by_span = pf.decl.by_span;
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
                is_nonempty: false,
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

/// The variables named by an induction attribute are a subsequence of the
/// formals. Resolve them once so the warning and the proof use the same IDs.
fn resolve_lemma_induction(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    decl: &bayleaf_syntax::MethodDecl,
    m: &MethodHir,
    requires: &[SpecClauseHir],
    ensures: &[SpecClauseHir],
) -> Vec<LocalId> {
    let Some(attr) = decl.attrs.iter().find(|a| a.name == "induction") else {
        return Vec::new();
    };
    if !m.is_ghost || !m.returns.is_empty() {
        return Vec::new();
    }
    if attr.args.is_empty() || matches!(attr.args.as_slice(), [Expr::BoolLit(true, _)]) {
        ctx.program.requested_induction.insert(m.id);
        return Vec::new();
    }
    let mut params = m.params.iter();
    let mut binders = Vec::new();
    for arg in &attr.args {
        let Expr::Ident(name) = arg else {
            return Vec::new();
        };
        let Some(param) = params.find(|p| p.name == name.name) else {
            return Vec::new();
        };
        binders.push(param.id);
    }
    if has_attr(&decl.attrs, "inductionTrigger") {
        let groups = decl
            .attrs
            .iter()
            .filter(|a| a.name == "inductionTrigger" && !a.args.is_empty())
            .map(|a| {
                a.args
                    .iter()
                    .map(|e| resolve_expr(ctx, scope, e, None))
                    .collect()
            })
            .collect();
        ctx.program.induction_triggers.insert(m.id, groups);
    } else if !super::triggers::has_induction_trigger(&ctx.program, &binders, requires, ensures) {
        ctx.program.induction_triggers.insert(m.id, Vec::new());
        if !has_attr(&decl.attrs, "nowarn") {
            let span = decl.name.as_ref().map_or(decl.span, |n| n.span);
            warn_lemma_induction_trigger(ctx, span);
        }
    }
    binders
}

fn resolve_method_bodies(
    ctx: &mut ResolverCtx,
    pending: &PendingUnits,
    autocontracts: &HashSet<DefId>,
    opts: &DafnyOptions,
) {
    let skip_lib_body = can_skip_library_body(opts);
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
        scope.in_ghost_code = m.is_ghost || is_lemma_kind(m.kind);

        let prev_ghost = scope.in_ghost_or_spec;
        if is_lemma_kind(m.kind) {
            scope.in_ghost_or_spec = true;
        }
        let m_k_param = matches!(m.kind, MethodKind::LeastLemma | MethodKind::GreatestLemma)
            .then(|| bind_k_param_with_kind(ctx, &mut scope, pm.decl.k_type.as_ref()));
        let warn_shadowing = ctx.enter_shadow_attr(&pm.decl.attrs);
        warn_method(ctx, pm.mod_idx, &pm.decl, &m);
        let (requires, ensures, decreases, has_explicit_decreases) =
            resolve_specs(ctx, &mut scope, &pm.decl.specs, None);
        let induction_vars = if pm.decl.body.is_some() && opts.induction_mode != Some(0) {
            resolve_lemma_induction(ctx, &mut scope, &pm.decl, &m, &requires, &ensures)
        } else {
            Vec::new()
        };
        let has_explicit_reads = pm
            .decl
            .specs
            .iter()
            .any(|sp| matches!(sp, SpecClause::Reads { .. }));
        let (reads, reads_star, reads_star_star) =
            resolve_reads_clauses(ctx, &mut scope, &pm.decl.specs);
        let modifies = resolve_modifies_clauses(ctx, &mut scope, &pm.decl.specs);

        scope.in_prefix_lemma_body = m_k_param.is_some();
        let body = pm.decl.body.as_ref().map(|blk| {
            if skip_lib_body && ctx.library_files.contains(&m.file_id) {
                Vec::new()
            } else {
                resolve_body(ctx, &mut scope, blk)
            }
        });
        ctx.warn_shadowing = warn_shadowing;
        scope.in_ghost_or_spec = prev_ghost;

        if let Some(target) = ctx.method_mut(pm.id) {
            target.induction_vars = induction_vars;
            target.k_param = m_k_param.map(|(id, _)| id);
            target.k_is_nat = m_k_param.is_some_and(|(_, is_nat)| is_nat);
            target.requires = requires;
            target.ensures = ensures;
            target.reads = reads;
            target.has_explicit_reads = has_explicit_reads;
            target.reads_star = reads_star;
            target.reads_star_star = reads_star_star;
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
        | TypedExprKind::Allocated(e)
        | TypedExprKind::Assigned(e) => expr_contains_alloc(e),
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

fn is_heap_lhs(lhs: &TypedAssignLhs) -> bool {
    matches!(
        lhs,
        TypedAssignLhs::Field { .. } | TypedAssignLhs::Index { .. }
    )
}

fn rhs_contains_alloc(rhs: &[TypedAssignRhs]) -> bool {
    rhs.iter()
        .any(|r| matches!(r, TypedAssignRhs::Expr(e) if expr_contains_alloc(e)))
}

fn stmt_is_mutating(stmt: &TypedStmt, read_only: &HashSet<DefId>) -> bool {
    match &stmt.kind {
        TypedStmtKind::Block(xs) | TypedStmtKind::Opaque { body: xs, .. } => {
            xs.iter().any(|s| stmt_is_mutating(s, read_only))
        }
        TypedStmtKind::VarDecl {
            init: Some(TypedVarInit::Assign(rhs)),
            ..
        } => rhs_contains_alloc(rhs),
        TypedStmtKind::VarDecl {
            init: Some(TypedVarInit::SuchThat { predicate, .. }),
            ..
        } => expr_contains_alloc(predicate),
        TypedStmtKind::Assign { lhs, rhs } => {
            lhs.iter().any(is_heap_lhs) || rhs_contains_alloc(rhs)
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            lhs.iter().any(is_heap_lhs) || expr_contains_alloc(predicate)
        }
        TypedStmtKind::MethodCall {
            method,
            receiver,
            args,
            outs,
            ..
        } => {
            !read_only.contains(method)
                || outs.iter().any(is_heap_lhs)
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
        TypedStmtKind::While { body, .. }
        | TypedStmtKind::For { body, .. }
        | TypedStmtKind::Forall { body, .. } => body
            .as_ref()
            .is_some_and(|xs| xs.iter().any(|s| stmt_is_mutating(s, read_only))),
        TypedStmtKind::Match { cases, .. } => cases
            .iter()
            .any(|c| c.body.iter().any(|s| stmt_is_mutating(s, read_only))),
        TypedStmtKind::Label { stmt: inner, .. } => stmt_is_mutating(inner, read_only),
        _ => false,
    }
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
    ensures: &mut Vec<SpecClauseHir>,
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
        if !ctx
            .function(pf.id)
            .is_some_and(|f| f.params.is_empty() && f.return_ty == Ty::Bool)
        {
            return;
        }
        // AutoContracts exposes this implication even when the predicate's
        // definition is hidden. Prove it against the generated body as usual.
        let (this, repr) = make_this_and_repr(ctx, this_ty, owner, span);
        let valid = make_valid_call_expr(pf.id, this.clone(), span);
        let member = make_bin_bool(BinOp::In, this, repr.clone(), span);
        let post = make_bin_bool(BinOp::Implies, valid, member, span);
        ensures.insert(0, synth_spec(SpecKind::Ensures, post, span));
        if !has_explicit_decreases && decreases.is_empty() {
            *decreases = vec![TypedDecreases::Expr(repr)];
        }
        if pf.decl.is_ghost {
            let prefix = build_autocontracts_valid_prefix(ctx, autocontracts, owner, this_ty, span);
            *body = Some(match body.take() {
                Some(user_body) => make_bin_bool(BinOp::And, prefix, user_body, span),
                None => prefix,
            });
        }
    } else if fn_name != "Valid'"
        && let Some(valid_id) = find_owner_valid_fn(ctx, owner)
    {
        let (this_expr, _) = make_this_and_repr(ctx, this_ty, owner, span);
        let valid_call = make_valid_call_expr(valid_id, this_expr, span);
        requires.insert(0, synth_spec(SpecKind::Requires, valid_call, span));
    }
}

fn make_fresh_clause(expr: TypedExpr, span: Span) -> SpecClauseHir {
    let fresh = TypedExpr {
        kind: TypedExprKind::Fresh {
            at_label: None,
            expr: Box::new(expr),
        },
        ty: Ty::Bool,
        span,
    };
    synth_spec(SpecKind::Ensures, fresh, span)
}

/// The generated constructor assignment `Repr := {this}`.
fn initialize_repr(this_expr: TypedExpr, owner: DefId, repr_ty: Ty, span: Span) -> TypedStmt {
    TypedStmt {
        kind: TypedStmtKind::Assign {
            lhs: vec![TypedAssignLhs::Field {
                receiver: Box::new(this_expr.clone()),
                owner: Some(owner),
                const_id: None,
                field: "Repr".to_owned(),
                ty: repr_ty.clone(),
                span,
            }],
            rhs: vec![TypedAssignRhs::Expr(TypedExpr {
                kind: TypedExprKind::SetDisplay {
                    is_iset: false,
                    elems: vec![this_expr],
                },
                ty: repr_ty,
                span,
            })],
        },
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
    let valid_call = make_valid_call_expr(valid_id, this_expr.clone(), span);
    let valid_req_clause = synth_spec(SpecKind::Requires, valid_call.clone(), span);
    let valid_ens_clause = synth_spec(SpecKind::Ensures, valid_call, span);
    let maintenance = if m.kind == MethodKind::Constructor
        || (!read_only.contains(&pm.id) && m.modifies.is_empty())
    {
        build_autocontracts_repr_maintenance(ctx, autocontracts, owner, &this_tp.ty, m.kind, span)
    } else {
        Vec::new()
    };

    if m.kind == MethodKind::Constructor {
        let fresh_repr = make_fresh_clause(this_repr.clone(), span);
        let init_repr = initialize_repr(this_expr, owner, this_repr.ty, span);
        if let Some(target) = ctx.method_mut(pm.id) {
            // Dafny checks user postconditions in a state satisfying Valid().
            // In particular, a later postcondition can index a non-empty array.
            target.ensures.insert(0, valid_ens_clause);
            target.ensures.insert(1, fresh_repr);
            if let Some(stmts) = &mut target.body {
                // DividedBlockStmt.AppendStmt adds the ghost writes to the
                // post-allocation part, even when the source omits `new;`.
                if !stmts
                    .iter()
                    .any(|s| matches!(s.kind, TypedStmtKind::ConstructorDivider))
                {
                    stmts.push(TypedStmt {
                        kind: TypedStmtKind::ConstructorDivider,
                        span: Span::new(span.file, span.end.saturating_sub(1), span.end),
                    });
                }
                stmts.push(init_repr);
                stmts.extend(maintenance);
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
        let repr_diff = make_bin(
            BinOp::Sub,
            this_repr.clone(),
            old_repr,
            this_repr.ty.clone(),
            span,
        );
        let fresh_new_repr = make_fresh_clause(repr_diff, span);
        if let Some(target) = ctx.method_mut(pm.id) {
            target.requires.insert(0, valid_req_clause);
            if !read_only.contains(&pm.id) {
                target.ensures.insert(0, valid_ens_clause);
                target.ensures.insert(1, fresh_new_repr);
                // AutoContractsRewriter only adds ghost updates when it also
                // supplies the frame. With an explicit frame the user must
                // maintain Repr, even when assigning a fresh reference.
                if target.modifies.is_empty() {
                    target.modifies = vec![this_repr];
                    if let Some(stmts) = &mut target.body {
                        // A return exits before these statements. It must prove
                        // the same postconditions with the Repr it leaves behind.
                        stmts.extend(maintenance);
                    }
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
                attrs,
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
                    error_message: custom_error(attrs),
                    kind: SpecKind::Requires,
                    is_free: *is_free,
                    label: label.as_ref().map(|i| i.name.clone()),
                    expr: re,
                    span: *span,
                });
            }
            SpecClause::Ensures {
                attrs,
                is_free,
                expr,
                span,
                ..
            } => {
                let re = resolve_expr(ctx, scope, expr, Some(&Ty::Bool));
                ensures.push(SpecClauseHir {
                    error_message: custom_error(attrs),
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
                            if let Expr::Paren(_, span) = e {
                                let open = Span::new(span.file, span.start, span.start + 1);
                                ctx.program.decreases_tokens.insert(re.span, open);
                            }
                            decreases.push(TypedDecreases::Expr(re));
                        }
                    }
                }
            }
            SpecClause::Invariant { attrs, expr, .. } => {
                let re = resolve_expr(ctx, scope, expr, Some(&Ty::Bool));
                ensures.push(SpecClauseHir {
                    error_message: custom_error(attrs),
                    kind: SpecKind::Invariant,
                    is_free: false,
                    label: None,
                    expr: re,
                    span: expr.span(),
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
) -> (Vec<TypedExpr>, bool, bool) {
    let mut reads = Vec::new();
    let mut reads_star = false;
    let mut reads_star_star = false;
    let prev_ghost = scope.in_ghost_or_spec;
    scope.in_ghost_or_spec = true;
    for sp in specs {
        if let SpecClause::Reads { frames, .. } = sp {
            for fr in frames {
                match fr {
                    FrameExpr::Star(_) => reads_star = true,
                    FrameExpr::StarStar(_) => {
                        reads_star = true;
                        reads_star_star = true;
                    }
                    _ => {}
                }
                if let Some(re) = resolve_frame(ctx, scope, fr) {
                    let resolved_ty = ctx.unifier.resolve(&re.ty);
                    if matches!(
                        resolved_ty.unwrap_newtype_and_subset_base(),
                        Ty::Arrow { .. }
                    ) {
                        bind_arrow_read_elem_proxies(ctx, &resolved_ty);
                    }
                    reads.push(re);
                }
            }
        }
    }
    scope.in_ghost_or_spec = prev_ghost;
    (reads, reads_star, reads_star_star)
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

/// Resolves a frame of a `modifies` clause or a `modify` statement; the frame `*` has no expression.
pub(super) fn resolve_modified_frame(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    frame: &FrameExpr,
) -> Option<TypedExpr> {
    if let FrameExpr::Expr(e) = frame
        && let Some(ty) = type_of_empty_display(e)
    {
        return Some(resolve_expr(ctx, scope, e, Some(&ty)));
    }
    resolve_frame(ctx, scope, frame)
}

/// The type of a frame whose value is an empty display, which does not give the type of the
/// elements.
fn type_of_empty_display(e: &Expr) -> Option<Ty> {
    let objects = || Box::new(Ty::Object { nullable: true });
    match e {
        Expr::SetDisplay { elems, is_iset, .. } if elems.is_empty() => Some(if *is_iset {
            Ty::ISet(objects())
        } else {
            Ty::Set(objects())
        }),
        Expr::MultisetDisplay { elems, .. } if elems.is_empty() => Some(Ty::MultiSet(objects())),
        Expr::SeqDisplay(elems, _) if elems.is_empty() => Some(Ty::Seq(objects())),
        Expr::Paren(e, _) | Expr::StmtExpr { expr: e, .. } | Expr::Let { body: e, .. } => {
            type_of_empty_display(e)
        }
        Expr::If {
            then_branch,
            else_branch,
            ..
        } => type_of_empty_display(then_branch).and_then(|_| type_of_empty_display(else_branch)),
        Expr::Match { cases, .. } => {
            let mut types = cases.iter().map(|c| type_of_empty_display(&c.body));
            types.try_fold(None, |_, ty| ty.map(Some)).flatten()
        }
        _ => None,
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
                modifies.extend(resolve_modified_frame(ctx, scope, fr));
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
    let saved_assert_labels = scope.assert_labels.clone();
    scope.push_frame();
    let mut out = resolve_stmts(ctx, scope, &block.stmts);
    if !scope.widened_locals.is_empty() {
        apply_widened_local_tys_stmts(&mut out, &scope.widened_locals);
    }
    scope.pop_frame();
    scope.assert_labels = saved_assert_labels;
    out
}

fn resolve_stmts(ctx: &mut ResolverCtx, scope: &mut LocalScope, stmts: &[Stmt]) -> Vec<TypedStmt> {
    let mut out = Vec::with_capacity(stmts.len());
    for stmt in stmts {
        if let Stmt::ByProof { stmt, proof } = stmt {
            out.extend(resolve_with_proof(ctx, scope, stmt, proof));
        } else {
            out.push(resolve_stmt(ctx, scope, stmt));
        }
    }
    out
}

/// Resolves the proof of a statement whose value is `call`. The proof of a recursive call may name
/// the parameters of the call, as in ``M(x) by { assert M`x != locals`x; }``.
fn resolve_call_proof(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    call: Option<&Expr>,
    proof: &BlockStmt,
) -> Vec<TypedStmt> {
    let callee = call
        .and_then(extract_method_call_parts)
        .and_then(|(callee, ..)| match callee {
            Expr::Ident(name) | Expr::Member { member: name, .. } => Some(name.name.as_str()),
            _ => None,
        });
    let is_recursive = (scope.current_method_id)
        .and_then(|id| ctx.method(id))
        .is_some_and(|m| Some(m.name.as_str()) == callee);
    let outer = scope.in_call_args;
    scope.in_call_args = is_recursive;
    let stmts = resolve_block(ctx, scope, proof);
    scope.in_call_args = outer;
    stmts
}

/// The proof is for the checks of `stmt` only: all of them, also those of an assignment of the
/// results of a call. A statement that is only a call has a place for its proof.
fn resolve_with_proof(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    stmt: &Stmt,
    proof: &BlockStmt,
) -> Vec<TypedStmt> {
    let call = match stmt {
        Stmt::Assign { rhs, .. }
        | Stmt::VarDecl {
            init: Some(VarInit::Assign(rhs)),
            ..
        } => match rhs.as_slice() {
            [AssignRhs::Expr(e)] => Some(e),
            _ => None,
        },
        _ => None,
    };
    let by_block = resolve_call_proof(ctx, scope, call, proof);
    let mut stmt = resolve_stmt(ctx, scope, stmt);
    if let TypedStmtKind::MethodCall {
        by_block: place, ..
    } = &mut stmt.kind
    {
        *place = Some(by_block);
        return vec![stmt];
    }
    let kind = TypedStmtKind::Assert {
        label: Some(NEXT_STMT_PROOF.to_owned()),
        expr: TypedExpr {
            kind: TypedExprKind::BoolLit(true),
            ty: Ty::Bool,
            span: proof.span,
        },
        by_block: Some(by_block),
        is_split_here: false,
        is_focus: false,
        is_calc_step: false,
        is_contradiction: false,
        from_by_block: false,
        error_message: None,
    };
    let proof = TypedStmt {
        kind,
        span: proof.span,
    };
    vec![proof, stmt]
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
        | TypedExprKind::FieldRead { receiver: e, .. }
        | TypedExprKind::RealFloor(e)
        | TypedExprKind::Old { expr: e, .. }
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e)
        | TypedExprKind::Assigned(e) => apply_widened_local_tys_expr(e, widened),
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
        TypedExprKind::ArrayLength { receiver: e, .. } => {
            apply_widened_local_tys_expr(e, widened);
        }
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            for e in receiver.as_deref_mut().into_iter().chain(indices) {
                apply_widened_local_tys_expr(e, widened);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for e in dims.iter_mut().chain(init.as_deref_mut()) {
                apply_widened_local_tys_expr(e, widened);
            }
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::NewObject { args: xs, .. }
        | TypedExprKind::Unchanged { exprs: xs, .. }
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

fn apply_widened_local_tys_decreases(
    decreases: &mut [TypedDecreases],
    widened: &HashMap<LocalId, Ty>,
) {
    for measure in decreases {
        if let TypedDecreases::Expr(e) = measure {
            apply_widened_local_tys_expr(e, widened);
        }
    }
}

fn apply_widened_local_tys_rhs(rhs: &mut [TypedAssignRhs], widened: &HashMap<LocalId, Ty>) {
    for r in rhs {
        if let TypedAssignRhs::Expr(e) = r {
            apply_widened_local_tys_expr(e, widened);
        }
    }
}

#[allow(clippy::too_many_lines)]
fn apply_widened_local_tys_stmts(stmts: &mut [TypedStmt], widened: &HashMap<LocalId, Ty>) {
    for stmt in stmts {
        match &mut stmt.kind {
            TypedStmtKind::Block(xs) => {
                apply_widened_local_tys_stmts(xs, widened);
            }
            TypedStmtKind::Opaque {
                modifies,
                ensures,
                body,
            } => {
                for m in modifies {
                    apply_widened_local_tys_expr(m, widened);
                }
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
                    Some(TypedVarInit::Assign(rhs)) => apply_widened_local_tys_rhs(rhs, widened),
                    Some(TypedVarInit::SuchThat { predicate, .. }) => {
                        apply_widened_local_tys_expr(predicate, widened);
                    }
                    None => {}
                }
            }
            TypedStmtKind::Assign { lhs, rhs } => {
                apply_widened_local_tys_lhs(lhs, widened);
                apply_widened_local_tys_rhs(rhs, widened);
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
                by_block,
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
                if let Some(blk) = by_block {
                    apply_widened_local_tys_stmts(blk, widened);
                }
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
                decreases,
                modifies,
                body,
            } => {
                if let Some(c) = cond {
                    apply_widened_local_tys_expr(c, widened);
                }
                apply_widened_local_tys_decreases(decreases, widened);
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
                decreases,
                modifies,
                body,
                ..
            } => {
                apply_widened_local_tys_expr(start, widened);
                apply_widened_local_tys_decreases(decreases, widened);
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
            | TypedStmtKind::Modify { frames: values, .. }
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
    super::determinism::check_stmt(ctx, scope, stmt);
    if let Stmt::Assert { attrs, .. }
    | Stmt::Assume { attrs, .. }
    | Stmt::Expect { attrs, .. }
    | Stmt::Forall { attrs, .. }
    | Stmt::Modify { attrs, .. } = stmt
        && has_attr(attrs, "fuel")
    {
        ctx.program.explicit_fuel_scopes.insert(stmt.span());
    }
    if super::determinism::is_case_loop(stmt) {
        scope.case_loop = Some(stmt.span());
    }
    match stmt {
        Stmt::Block(blk) => TypedStmt {
            kind: TypedStmtKind::Block(resolve_block(ctx, scope, blk)),
            span: blk.span,
        },
        Stmt::ByProof { stmt, proof } => TypedStmt {
            kind: TypedStmtKind::Block(resolve_with_proof(ctx, scope, stmt, proof)),
            span: stmt.span(),
        },
        Stmt::VarDecl {
            attrs,
            is_ghost,
            vars,
            init,
            span,
        } => resolve_var_decl_stmt(ctx, scope, attrs, *is_ghost, vars, init.as_ref(), *span),
        Stmt::Assign { lhs, op, rhs, span } => {
            let tokens = if lhs.len() > 1 {
                rhs.iter().map(rhs_token).collect()
            } else {
                vec![*op]
            };
            ctx.assign_tokens.insert(*span, tokens);
            resolve_assign_stmt(ctx, scope, lhs, rhs, *span)
        }
        Stmt::AssignSuchThat {
            lhs,
            attrs,
            assume,
            predicate,
            span,
            ..
        } => {
            warn_assume_without_axiom(ctx, *assume, attrs, "assign-such-that");
            resolve_assign_such_that_stmt(ctx, scope, lhs, assume.is_some(), predicate, *span)
        }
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
        } => {
            record_loop_frame(ctx, specs, *span);
            resolve_while_stmt(ctx, scope, cond.as_ref(), specs, body.as_ref(), *span)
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
            record_loop_frame(ctx, specs, *span);
            resolve_for_stmt(
                ctx,
                scope,
                var,
                (start.as_ref(), *dir, end.as_deref()),
                specs,
                body.as_ref(),
                *span,
            )
        }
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
            attrs,
            binders,
            range,
            ensures,
            body,
            span,
            ..
        } => resolve_forall_stmt(
            ctx,
            scope,
            attrs,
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

fn return_var_lhs(scope: &LocalScope, var: &LocalBinding, span: Span) -> TypedAssignLhs {
    let mut bindings = scope.frames.iter().rev().flat_map(|f| f.iter());
    let name = bindings
        .find_map(|(n, b)| (b.id == var.id).then(|| n.clone()))
        .unwrap_or_default();
    TypedAssignLhs::Local(var.id, name, var.ty.clone(), span)
}

/// The parts of `new C.Name(args)` or `new T[dims]`.
struct NewParts<'a> {
    ty: Option<&'a TypeExpr>,
    ctor: Option<&'a bayleaf_syntax::CtorName>,
    dims: &'a [Expr],
    init: Option<&'a Expr>,
    span: Span,
    assign_span: Span,
}

impl<'a> NewParts<'a> {
    fn of_expr(expr: &'a Expr) -> Option<Self> {
        let Expr::New {
            ty,
            ctor,
            dims,
            init,
            span,
            assign_span,
            ..
        } = expr
        else {
            return None;
        };
        Some(Self {
            ty: ty.as_ref(),
            ctor: ctor.as_ref(),
            dims,
            init: init.as_deref(),
            span: *span,
            assign_span: *assign_span,
        })
    }

    fn of_rhs(rhs: &'a AssignRhs) -> Option<Self> {
        let AssignRhs::New {
            ty,
            ctor,
            dims,
            init,
            span,
            assign_span,
            ..
        } = rhs
        else {
            return None;
        };
        Some(Self {
            ty: ty.as_ref(),
            ctor: ctor.as_ref(),
            dims,
            init: init.as_ref(),
            span: *span,
            assign_span: *assign_span,
        })
    }
}

const EFFECT_IN_ASSIGNMENT: &str =
    "an update statement is allowed an effectful RHS only if there is just one RHS";
const EFFECT_IN_RETURN: &str = "cannot have effectful parameter in multi-return statement.";

/// Reports a constructor call in a list of values. Dafny then does not compare the types.
fn has_effect_in_list<'a>(
    ctx: &mut ResolverCtx,
    values: impl ExactSizeIterator<Item = Option<NewParts<'a>>>,
    message: &str,
) -> bool {
    if values.len() < 2 {
        return false;
    }
    let calls_constructor = |new: &NewParts<'_>| {
        new.dims.is_empty()
            && new
                .init
                .is_some_and(|init| !matches!(init, Expr::SeqDisplay(..)))
    };
    let Some(first) = values.flatten().find(calls_constructor) else {
        return false;
    };
    ctx.error(first.span, message.to_owned());
    true
}

/// Whether the verifier compares the types of an array element and its value, and not the resolver.
fn is_element_checked_later(ctx: &ResolverCtx, got: &Ty, want: &Ty) -> bool {
    let (got, want) = (ctx.unifier.resolve(got), ctx.unifier.resolve(want));
    if !is_reference(&got) || !is_reference(&want) {
        return false;
    }
    let needs_check = needs_downcast(&ctx.program, &got, &want);
    match (got.unwrap_subset_base(), want.unwrap_subset_base()) {
        (Ty::Class { id: a, args: x, .. }, Ty::Class { id: b, args: y, .. }) if a == b => x == y,
        (
            Ty::Array {
                dims: a, elem: x, ..
            },
            Ty::Array {
                dims: b, elem: y, ..
            },
        ) if a == b => x == y,
        (_, Ty::Trait { .. }) if ctx.type_system_refresh => !needs_check,
        (Ty::Trait { id, .. }, want) if ctx.type_system_refresh => {
            crate::passes::pretype::implements_trait(&ctx.program, want, *id)
        }
        _ => true,
    }
}

/// Whether the target is an element of an array with one dimension.
fn is_array_element(ctx: &ResolverCtx, target: Option<&TypedAssignLhs>) -> bool {
    matches!(
        target,
        Some(TypedAssignLhs::Index { receiver, .. }) if matches!(
            ctx.unifier.resolve(&receiver.ty).unwrap_newtype_and_subset_base(),
            Ty::Array { dims: 1, .. }
        )
    )
}

/// Resolves a new object or array for a target of the type `expected`.
fn resolve_new_value(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    new: &NewParts<'_>,
    expected: Option<&Ty>,
    op: Option<Span>,
    is_element: bool,
) -> TypedExpr {
    let start = ctx.diagnostics.len();
    // The text for an array has the type that `new` names, so compare the types only here.
    let is_typed_array = new.ty.is_some() && !new.dims.is_empty();
    let value = resolve_new_expr(
        ctx,
        scope,
        new.ty,
        new.ctor,
        new.dims,
        new.init,
        expected.filter(|_| !is_typed_array),
        new.span,
        new.assign_span,
    );
    if let Some(expected) = expected
        && ctx.diagnostics.len() == start
        && !(is_element && is_element_checked_later(ctx, &value.ty, expected))
    {
        infer_omitted_type_args(ctx, &value.ty, expected, false);
        check_value(ctx, scope, &value, expected);
        if ctx.diagnostics.len() == start {
            check_new_type(ctx, &value, expected);
        }
    }
    retarget(ctx, scope, start, &value, &Target::New { op });
    value
}

/// Resolves a value for an element of an array with one dimension.
fn resolve_element_value(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    expr: &Expr,
    expected: Option<&Ty>,
    op: Option<Span>,
) -> TypedExpr {
    let start = ctx.diagnostics.len();
    let value = resolve_value(ctx, scope, expr, expected, &Target::Element);
    let is_type_error = ctx.diagnostics.len() == start + 1
        && (ctx.mismatches.last())
            .is_some_and(|last| last.diagnostic == start && last.span == value.span);
    if is_type_error
        && let Some(want) = expected
        && let Some(got) = ctx.mismatches.last().map(|last| last.got.clone())
        && is_element_checked_later(ctx, &got, want)
    {
        ctx.mismatches.pop();
        ctx.diagnostics.truncate(start);
    }
    retarget(ctx, scope, start, &value, &Target::Assignment { op });
    value
}

/// The type of a new object is known, so each other class or type is an error.
fn check_new_type(ctx: &mut ResolverCtx, value: &TypedExpr, expected: &Ty) {
    let got = resolve_failed_ty(&ctx.unifier, &value.ty);
    let want = resolve_failed_ty(&ctx.unifier, expected);
    if matches!(got, Ty::Error | Ty::Proxy(_)) || matches!(want, Ty::Error | Ty::Proxy(_)) {
        return;
    }
    if needs_downcast(&ctx.program, &got, &want)
        || !ctx.unifier.unify(&got, &want)
            && !is_assignable_subtype_opts(ctx.type_system_refresh, &ctx.program, &got, &want)
    {
        report_value(ctx, value, &got, &want);
    }
}

/// `yield e;` assigns the values to the yield parameters.
fn resolve_yield_values(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    values: &[Expr],
    span: Span,
) -> Vec<TypedExpr> {
    let mut tys = scope.yield_tys.clone().unwrap_or_default();
    if !values.is_empty() && values.len() != tys.len() {
        let (found, expected) = (values.len(), tys.len());
        ctx.error(
            span,
            format!(
                "number of yield parameters does not match declaration (found {found}, expected {expected})"
            ),
        );
        tys.clear();
    }
    if has_effect_in_list(ctx, values.iter().map(NewParts::of_expr), EFFECT_IN_RETURN) {
        tys.clear();
    }
    // With one value, the error is at `yield`. With more, it is at the value.
    let is_single = values.len() == 1;
    let resolve = |(i, value): (usize, &Expr)| {
        let at = if is_single { span } else { value.span() };
        if let Some(new) = NewParts::of_expr(value) {
            return resolve_new_value(ctx, scope, &new, tys.get(i), Some(at), false);
        }
        if matches!(value, Expr::Wildcard(_)) {
            return resolve_expr(ctx, scope, value, None);
        }
        let target = Target::Assignment { op: Some(at) };
        resolve_value(ctx, scope, value, tys.get(i), &target)
    };
    values.iter().enumerate().map(resolve).collect()
}

/// `return *, e;` is `x, y := *, e; return;`, where `x` and `y` are the out-parameters.
fn resolve_return_havoc(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    values: &[Expr],
    span: Span,
) -> TypedStmt {
    let vars = scope.return_vars.clone();
    let lhs = vars
        .iter()
        .map(|v| return_var_lhs(scope, v, span))
        .collect();
    let rhs = vars
        .iter()
        .zip(values)
        .map(|(var, value)| match value {
            Expr::Wildcard(sp) => TypedAssignRhs::Havoc(*sp),
            _ => TypedAssignRhs::Expr(resolve_expr(ctx, scope, value, Some(&var.ty))),
        })
        .collect();
    let kinds = [
        TypedStmtKind::Assign { lhs, rhs },
        TypedStmtKind::Return { values: Vec::new() },
    ];
    TypedStmt {
        kind: TypedStmtKind::Block(kinds.map(|kind| TypedStmt { kind, span }).into()),
        span,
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
                ctx.warning(
                    super::warnings::keyword(*span, "assume"),
                    "program contains an assume statement (to suppress this warning, annotate the statement with {:axiom})",
                );
            }
            let prev_ghost = scope.in_ghost_or_spec;
            scope.in_ghost_or_spec = true;
            let re = resolve_expr(ctx, scope, expr, Some(&Ty::Bool));
            scope.in_ghost_or_spec = prev_ghost;
            TypedStmt {
                kind: TypedStmtKind::Assume {
                    expr: re,
                    assume_wf: false,
                    origin: crate::model::hir::AssumeOrigin::User,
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
        Stmt::Return { values, span }
            if values.iter().any(|v| matches!(v, Expr::Wildcard(_)))
                && values.len() == scope.return_vars.len() =>
        {
            resolve_return_havoc(ctx, scope, values, *span)
        }
        Stmt::Return { values, span } => {
            if scope.yield_tys.is_some() {
                ctx.error(
                    *span,
                    "return statement is allowed only in method".to_owned(),
                );
            }
            let mut ret_tys: Vec<Ty> = scope.return_vars.iter().map(|r| r.ty.clone()).collect();
            if has_effect_in_list(ctx, values.iter().map(NewParts::of_expr), EFFECT_IN_RETURN) {
                ret_tys.clear();
            }
            let stmt = (values.len() == 1 || ctx.type_system_refresh).then_some(*span);
            let target = Target::Return { stmt };
            let r_vals = values
                .iter()
                .enumerate()
                .map(|(idx, v)| match NewParts::of_expr(v) {
                    Some(new) => resolve_new_value(ctx, scope, &new, ret_tys.get(idx), stmt, false),
                    None => resolve_value(ctx, scope, v, ret_tys.get(idx), &target),
                })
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
        Stmt::Label { label, stmt, span } => TypedStmt {
            kind: TypedStmtKind::Label {
                label: label.name.clone(),
                stmt: Box::new(resolve_stmt(ctx, scope, stmt)),
            },
            span: *span,
        },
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
            let r_body = resolve_block(ctx, scope, body);
            let modifies = resolve_modifies_clauses(ctx, scope, specs);
            let (_, ens, _, _) = resolve_specs(ctx, scope, specs, None);
            TypedStmt {
                kind: TypedStmtKind::Opaque {
                    modifies,
                    ensures: ens,
                    body: r_body,
                },
                span: *span,
            }
        }
        Stmt::Yield { values, span } => TypedStmt {
            kind: TypedStmtKind::Yield(resolve_yield_values(ctx, scope, values, *span)),
            span: *span,
        },
        Stmt::New(span) => {
            ctx.new_phase_spans.insert(*span);
            TypedStmt {
                kind: TypedStmtKind::ConstructorDivider,
                span: *span,
            }
        }
        Stmt::Skeleton(span) => TypedStmt {
            kind: TypedStmtKind::Block(Vec::new()),
            span: *span,
        },
        _ => TypedStmt {
            kind: TypedStmtKind::Block(Vec::new()),
            span: stmt.span(),
        },
    }
}

/// Warns about `assume` after `:|` or `:-`, unless it has the attribute `{:axiom}`.
fn warn_assume_without_axiom(
    ctx: &mut ResolverCtx,
    assume: Option<Span>,
    attrs: &[Attribute],
    statement: &str,
) {
    if let Some(span) = assume
        && !ctx.allow_axioms
        && !attrs.iter().any(|a| !a.is_at_attr && a.name == "axiom")
    {
        ctx.warning(
            span,
            format!("assume keyword in {statement} statement has no {{:axiom}} annotation"),
        );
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
    if !has_assume {
        for target in (r_lhs.iter()).filter(|l| !matches!(l, TypedAssignLhs::Local(..))) {
            ctx.error(
                target_token(target),
                "an assign-such-that statement (without an 'assume' clause) currently only supports local-variable LHSs",
            );
        }
    }
    TypedStmt {
        kind: TypedStmtKind::AssignSuchThat {
            lhs: r_lhs,
            predicate: pred,
        },
        span,
    }
}

fn bind_op_span(rhs: &AssignRhs) -> Option<Span> {
    match rhs {
        AssignRhs::BindOrReturn(_, op_span) | AssignRhs::Expect { op_span, .. } => Some(*op_span),
        _ => None,
    }
}

fn expect_info(rhs: &AssignRhs) -> (Option<(ExpectKind, Span)>, Option<&Expr>) {
    match rhs {
        AssignRhs::Expect {
            kind, msg, span, ..
        } => (Some((*kind, *span)), msg.as_ref()),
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

pub(crate) fn ty_has_proxy(ty: &Ty) -> bool {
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

/// The return type that feeds out-parameter `idx`; under `:-` the first one
/// receives the extracted value.
fn method_out_ty(
    returns: &[Ty],
    idx: usize,
    first_extracted: Option<&Option<Ty>>,
    shift_void: bool,
) -> Option<Ty> {
    if shift_void {
        return returns.get(idx + 1).cloned();
    }
    first_extracted
        .filter(|_| idx == 0)
        .cloned()
        .flatten()
        .or_else(|| returns.get(idx).cloned())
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
        let inferred_ret = method_out_ty(m_returns, idx, first_extracted, shift_void);
        let ty = if let Some(t) = bv.ty.as_ref() {
            let resolved_ty = resolve_local_type_expr(ctx, scope.mod_idx, &scope.type_params, t);
            if let Some(rt) = inferred_ret {
                let rt_r = ctx.unifier.resolve(&rt);
                if ty_has_proxy(&rt_r) {
                    let hint = super::local_types::call_result_hint(ctx, &rt_r, &resolved_ty);
                    let _ = ctx.unifier.unify(&rt_r, &hint);
                }
                infer_omitted_type_args(ctx, &rt_r, &resolved_ty, false);
            }
            resolved_ty
        } else {
            let first = inferred_ret.unwrap_or_else(|| {
                if shift_void {
                    Ty::Tuple(Vec::new())
                } else {
                    ctx.unifier.fresh_proxy()
                }
            });
            declare_inferred_local(ctx, scope, id, bv.name.span, first)
        };
        ctx.check_new_name(scope, "local-variable", &bv.name.name, bv.name.span);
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
            bv.name.span,
        ));
        r_vars.push(local_decl(id, bv.name.name.clone(), ty, is_ghost, bv.span));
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
        AssignRhs::BindOrReturn(e, _) | AssignRhs::Expect { expr: e, .. } => (e, true),
        AssignRhs::Havoc(_) | AssignRhs::New { .. } => return None,
    };
    let call = try_resolve_method_call(ctx, scope, call_expr)?;
    if call.returns.is_empty() && !matches!(rhs0, AssignRhs::Expr(_)) {
        let name = ctx.method(call.method).map_or("", |m| m.name.as_str());
        let message = format!(
            "Expected {name} to have a Success/Failure output value, but the method returns nothing."
        );
        ctx.error(open_paren_span(call_expr), message);
    }
    let first_ty = call.returns.first().map(|ty| ctx.unifier.resolve(ty));
    let values = BoundValues::Call(call.returns.len());
    let is_ok = check_bind_stmt(ctx, scope, rhs0, vars.len(), first_ty.as_ref(), values);
    if matches!(rhs0, AssignRhs::BindOrReturn(..))
        && let Some(ty) = first_ty
    {
        ctx.bind_or_return_info.insert(span, (ty, true));
    }
    let first_extracted = is_bind.then(|| {
        call.returns
            .first()
            .and_then(|rt| resolve_extract_ty(ctx, rt))
    });
    let shift_void = matches!(first_extracted, Some(None));
    let (r_vars, outs) = build_var_decl_method_outs(
        ctx,
        scope,
        is_ghost,
        vars,
        &call.returns,
        first_extracted.as_ref(),
        shift_void,
    );
    if !is_ok {
        return Some(TypedStmt {
            kind: TypedStmtKind::VarDecl {
                vars: r_vars,
                init: None,
            },
            span,
        });
    }
    if !is_bind {
        check_method_results(
            ctx,
            call.method,
            &call.returns,
            &outs,
            call_paren(call_expr),
        );
    }
    if is_bind {
        let (expect_kind, expect_msg) = expect_info(rhs0);
        let spec = BindCheckSpec {
            is_ghost,
            op_span: bind_op_span(rhs0),
            expect_kind,
            expect_msg,
            span,
        };
        if let Some(stmts) = build_bind_or_return_method_stmts(
            ctx,
            scope,
            Some(r_vars.clone()),
            &call,
            &outs,
            shift_void,
            spec,
        ) {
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
            call.into_stmt(ctx, outs, None, span),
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
                Some(inferred_type(ctx, e))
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
            resolved
        } else if vars_len > 1 && pre_rhs.len() == 1 && !shift_void {
            rhs_extracted(0)
                .and_then(|bt| resolve_destructured_ty(ctx, &bt, &[(None, idx)]))
                .unwrap_or_else(|| ctx.unifier.fresh_proxy())
        } else if shift_void && pre_rhs.len() == 1 {
            // The value of an `Extract` with the type `()`.
            Ty::Tuple(Vec::new())
        } else {
            ctx.unifier.fresh_proxy()
        }
    }
}

/// The position of an error in an assignment. The old type system has an assignment for each value.
fn assign_op(ctx: &ResolverCtx, stmt: Span, values: usize) -> Option<Span> {
    let op = ctx.assign_ops.get(&stmt).copied();
    op.filter(|_| values == 1 || ctx.type_system_refresh)
}

fn resolve_var_decl_rhs_list(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    vars_len: usize,
    pre_exps: &[Option<Ty>],
    init: Option<&VarInit>,
    span: Span,
) -> (Vec<TypedAssignRhs>, bool, bool, bool) {
    let mut is_ok = true;
    let mut pre_rhs = Vec::new();
    let mut is_bind0 = false;
    if let Some(VarInit::Assign(rhs_list)) = init {
        let op = assign_op(ctx, span, rhs_list.len());
        let news = rhs_list.iter().map(NewParts::of_rhs);
        let has_effect = has_effect_in_list(ctx, news, EFFECT_IN_ASSIGNMENT);
        for (idx, r) in rhs_list.iter().enumerate() {
            if idx == 0 {
                is_bind0 = matches!(r, AssignRhs::BindOrReturn(..) | AssignRhs::Expect { .. });
            }
            let exp = (pre_exps.get(idx).and_then(Option::as_ref)).filter(|_| !has_effect);
            pre_rhs.push(resolve_assign_rhs(ctx, scope, r, exp, op, false));
        }
        if let Some(rhs0) = rhs_list.first()
            && let Some(TypedAssignRhs::Expr(e0)) = pre_rhs.first()
        {
            let ty = ctx.unifier.resolve(&e0.ty);
            let values = BoundValues::Exprs(rhs_list.len());
            is_ok = check_bind_stmt(ctx, scope, rhs0, vars_len, Some(&ty), values);
            if matches!(rhs0, AssignRhs::BindOrReturn(..)) {
                ctx.bind_or_return_info.insert(span, (ty, true));
            }
        }
    }
    let shift_void = is_bind0
        && pre_rhs.first().is_some_and(|r| match r {
            TypedAssignRhs::Expr(e) => {
                let t = ctx.unifier.resolve(&e.ty);
                has_failure_member(ctx, &t, "IsFailure") && resolve_extract_ty(ctx, &t).is_none()
            }
            TypedAssignRhs::Havoc(_) => false,
        });
    (pre_rhs, is_bind0, shift_void, is_ok)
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
            resolve_local_type_expr(ctx, scope.mod_idx, &scope.type_params, te)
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
        let final_ty = if bv.ty.is_none() {
            let ty = declare_inferred_local(ctx, scope, id, bv.name.span, final_ty);
            if let Some(TypedAssignRhs::Expr(value)) = rhs_state.pre_rhs.get(idx) {
                note_array(ctx, id, value);
            }
            let is_null = matches!(
                rhs_state.pre_rhs.get(idx),
                Some(TypedAssignRhs::Expr(value)) if can_be_null_literal(scope, value)
            );
            if let Some(first) = scope.first_types.get_mut(&id) {
                first.is_null = is_null;
            }
            ty
        } else {
            ctx.typed_locals.insert(id);
            final_ty
        };
        if !is_zero_ctor {
            let kind = match (&bv.destruct_path, ctx.type_system_refresh) {
                (None, _) => "local-variable",
                (Some(_), false) => "local_variable",
                (Some(_), true) => "local variable",
            };
            ctx.check_new_name(scope, kind, &bv.name.name, bv.name.span);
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
            is_assumption: (idx == 0 && has_attr(attrs, "assumption"))
                || has_attr(&bv.attrs, "assumption"),
            ..local_decl(id, bv.name.name.clone(), final_ty, is_ghost, bv.span)
        });
    }
    r_vars
}

/// Whether the value is `null` or a variable that got it first.
fn can_be_null_literal(scope: &LocalScope, value: &TypedExpr) -> bool {
    match &value.kind {
        TypedExprKind::Null => true,
        TypedExprKind::Local(id, _) => scope.first_types.get(id).is_some_and(|first| first.is_null),
        _ => false,
    }
}

/// Records the type of the first value of a local variable, and returns the type of the variable.
fn declare_inferred_local(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    id: LocalId,
    name: Span,
    first: Ty,
) -> Ty {
    scope.unannotated_locals.insert(id);
    ctx.inferred_locals.insert(id);
    let known = scope.final_locals.get(&name).map(|l| l.ty.clone());
    if let Some(ty) = &known {
        let _ = ctx.unifier.unify(&first, ty);
    }
    let mut proxies = HashSet::new();
    ctx.unifier.resolve(&first).collect_proxy_ids(&mut proxies);
    let is_known = (proxies.iter()).all(|id| ctx.unifier.is_numeric_proxy(*id));
    let is_number = matches!(ctx.unifier.resolve(&first), Ty::Proxy(_)) && is_known;
    let ty = first.clone();
    scope.first_types.insert(
        id,
        FirstType {
            name,
            ty,
            is_known,
            is_number,
            is_null: false,
        },
    );
    known.unwrap_or(first)
}

#[allow(clippy::too_many_lines)]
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
                .map(|t| resolve_local_type_expr(ctx, scope.mod_idx, &scope.type_params, t))
        })
        .collect();
    let object_types: Vec<Option<Ty>> = (vars.iter().zip(&pre_exps))
        .map(|(var, declared)| {
            let known = || scope.object_types.get(&var.name.span).cloned();
            declared.clone().or_else(known)
        })
        .collect();
    let (pre_rhs, is_bind0, shift_void, is_ok) =
        resolve_var_decl_rhs_list(ctx, scope, vars.len(), &object_types, init, span);

    let rhs_state = VarDeclRhsState {
        pre_exps: &pre_exps,
        pre_rhs: &pre_rhs,
        is_bind0,
        shift_void,
        is_assign: matches!(init, Some(VarInit::Assign(_))),
    };
    let mut r_vars = build_var_decl_bindings(ctx, scope, attrs, is_ghost, vars, &rhs_state);
    for (var, value) in r_vars.iter().zip(&pre_rhs) {
        if let TypedAssignRhs::Expr(value) = value
            && scope.unannotated_locals.contains(&var.id)
            && is_open_object(ctx, value)
        {
            scope.open_objects.insert(var.id);
        }
    }
    if matches!(init, Some(VarInit::SuchThat { .. })) {
        for (bv, var) in vars.iter().zip(&r_vars).filter(|(bv, _)| bv.ty.is_none()) {
            declare_open_var(ctx, scope, var.id, bv.name.span);
        }
    }

    let in_start = ctx.deferred_in_bounds.len();
    let r_init = init.map(|vi| match vi {
        VarInit::Assign(_) => TypedVarInit::Assign(pre_rhs),
        VarInit::SuchThat {
            attrs,
            pred,
            assume,
            ..
        } => {
            warn_assume_without_axiom(ctx, *assume, attrs, "assign-such-that");
            if assume.is_some() {
                ctx.assume_such_that_spans.insert(span);
            }
            TypedVarInit::SuchThat {
                predicate: resolve_expr(ctx, scope, pred, Some(&Ty::Bool)),
                has_assume: assume.is_some(),
            }
        }
    });
    crate::passes::expr_resolve::flush_deferred_in_bounds(ctx, in_start);
    for v in &mut r_vars {
        v.ty = ctx.unifier.resolve(&v.ty);
    }
    if !is_ok {
        scope.in_ghost_or_spec = prev_ghost;
        return TypedStmt {
            kind: TypedStmtKind::VarDecl {
                vars: r_vars,
                init: None,
            },
            span,
        };
    }
    if let Some(VarInit::Assign(rhs_list)) = init
        && let Some(first_rhs) = rhs_list.first()
        && matches!(
            first_rhs,
            AssignRhs::BindOrReturn(..) | AssignRhs::Expect { .. }
        )
        && let Some(TypedVarInit::Assign(mut resolved_rhs_vec)) = r_init.clone()
        && let Some(TypedAssignRhs::Expr(rhs0_expr)) = resolved_rhs_vec.first().cloned()
    {
        let (expect_kind, expect_msg) = expect_info(first_rhs);
        let spec = BindCheckSpec {
            is_ghost,
            op_span: bind_op_span(first_rhs),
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
    {
        rhs_vec
            .iter()
            .map(|r| match r {
                TypedAssignRhs::Expr(e) => Some(e.clone()),
                TypedAssignRhs::Havoc(_) => None,
            })
            .collect::<Option<Vec<_>>>()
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
    scope: &mut LocalScope,
    outs: &mut [TypedAssignLhs],
    m_returns: &[Ty],
    first_extracted: Option<&Option<Ty>>,
    shift_void: bool,
) {
    for (idx, out) in outs.iter_mut().enumerate() {
        let local = match out {
            TypedAssignLhs::Local(lid, ..) if scope.unannotated_locals.contains(lid) => Some(*lid),
            _ => None,
        };
        let lhs_ty = match out {
            TypedAssignLhs::Local(_, _, ty, _)
            | TypedAssignLhs::Field { ty, .. }
            | TypedAssignLhs::Index { ty, .. } => ty,
        };
        let lhs_resolved = ctx.unifier.resolve(lhs_ty);
        let ret_ty = method_out_ty(m_returns, idx, first_extracted, shift_void);
        if let Some(rt) = ret_ty {
            let rhs_resolved = ctx.unifier.resolve(&rt);
            if let Some(lid) = local
                && needs_downcast(&ctx.program, &rhs_resolved, &lhs_resolved)
            {
                let refresh = ctx.type_system_refresh;
                let joined = join_types(&ctx.program, refresh, &lhs_resolved, &rhs_resolved);
                if let Some(joined) = joined {
                    update_widened_local_binding(scope, lid, &joined);
                    *lhs_ty = joined;
                }
            } else if local.is_some()
                || matches!(lhs_resolved, Ty::Proxy(_))
                || ty_has_proxy(&rhs_resolved)
            {
                if let Ty::Proxy(pid) = lhs_resolved
                    && ctx.unifier.is_numeric_proxy(pid)
                    && matches!(rhs_resolved, Ty::Nat)
                {
                    let _ = ctx.unifier.unify(lhs_ty, &Ty::Int);
                } else {
                    let hint = super::local_types::call_result_hint(ctx, &rhs_resolved, lhs_ty);
                    let _ = ctx.unifier.unify(&hint, &rhs_resolved);
                }
            } else {
                infer_omitted_type_args(ctx, &rhs_resolved, lhs_ty, false);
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
        AssignRhs::Expr(e) | AssignRhs::BindOrReturn(e, _) | AssignRhs::Expect { expr: e, .. } => e,
        AssignRhs::Havoc(_) | AssignRhs::New { .. } => return None,
    };
    let call = try_resolve_method_call(ctx, scope, call_expr)?;
    if call.returns.is_empty() && !matches!(rhs0, AssignRhs::Expr(_)) {
        let name = ctx.method(call.method).map_or("", |m| m.name.as_str());
        let message = format!(
            "Expected {name} to have a Success/Failure output value, but the method returns nothing."
        );
        ctx.error(open_paren_span(call_expr), message);
    }
    let first_ty = call.returns.first().map(|ty| ctx.unifier.resolve(ty));
    let values = BoundValues::Call(call.returns.len());
    let is_ok = check_bind_stmt(ctx, scope, rhs0, lhs.len(), first_ty.as_ref(), values);
    if !is_ok {
        return Some(TypedStmt {
            kind: TypedStmtKind::Block(Vec::new()),
            span,
        });
    }
    if matches!(rhs0, AssignRhs::BindOrReturn(..))
        && let Some(ty) = first_ty
    {
        ctx.bind_or_return_info.insert(span, (ty, false));
    }
    let mut outs: Vec<TypedAssignLhs> = lhs
        .iter()
        .filter_map(|l| resolve_assign_lhs(ctx, scope, l))
        .collect();
    let is_bind = matches!(rhs0, AssignRhs::BindOrReturn(..) | AssignRhs::Expect { .. });
    let first_extracted = is_bind.then(|| {
        call.returns
            .first()
            .and_then(|rt| resolve_extract_ty(ctx, rt))
    });
    let shift_void = matches!(first_extracted, Some(None));
    unify_method_assign_outs(
        ctx,
        scope,
        &mut outs,
        &call.returns,
        first_extracted.as_ref(),
        shift_void,
    );
    if !is_bind {
        check_method_results(
            ctx,
            call.method,
            &call.returns,
            &outs,
            call_paren(call_expr),
        );
    }
    if is_bind {
        let (expect_kind, expect_msg) = expect_info(rhs0);
        let spec = BindCheckSpec {
            is_ghost: scope.in_ghost_or_spec,
            op_span: bind_op_span(rhs0),
            expect_kind,
            expect_msg,
            span,
        };
        if let Some(stmts) =
            build_bind_or_return_method_stmts(ctx, scope, None, &call, &outs, shift_void, spec)
        {
            return Some(TypedStmt {
                kind: TypedStmtKind::Block(stmts),
                span,
            });
        }
    }
    Some(call.into_stmt(ctx, outs, None, span))
}

/// The type of a local variable that started as `null` and now gets a value of type `rhs_ty`.
fn type_of_null_local(ctx: &ResolverCtx, lhs_ty: &Ty, rhs_ty: &Ty) -> Option<Ty> {
    if !matches!(ctx.unifier.resolve(lhs_ty), Ty::Object { nullable: true }) {
        return None;
    }
    let mut wide = ctx.unifier.resolve(rhs_ty);
    match &mut wide {
        Ty::Class { nullable, .. } | Ty::Trait { nullable, .. } | Ty::Array { nullable, .. } => {
            *nullable = true;
            Some(wide)
        }
        _ => None,
    }
}

#[allow(clippy::too_many_lines)]
fn try_resolve_unannotated_local_rhs(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    lhs: Option<&mut TypedAssignLhs>,
    rhs: &AssignRhs,
    op: Option<Span>,
) -> Option<TypedAssignRhs> {
    let TypedAssignLhs::Local(lid, _, lhs_ty, _) = lhs? else {
        return None;
    };
    if !scope.unannotated_locals.contains(lid) {
        return None;
    }
    // In the new type system a literal has the type `int`.
    let is_wider_literal = ctx.type_system_refresh
        && matches!(rhs, AssignRhs::Expr(Expr::IntLit(..)))
        && matches!(ctx.unifier.resolve(lhs_ty), Ty::Nat);
    let is_value = is_wider_literal
        || matches!(rhs, AssignRhs::Expr(e) if !matches!(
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
    ) || is_display_with_type(e));
    let is_new = matches!(rhs, AssignRhs::New { .. })
        && !matches!(ctx.unifier.resolve(lhs_ty), Ty::Proxy(_));
    if !is_value && !is_new {
        return None;
    }
    let TypedAssignRhs::Expr(rr) = resolve_assign_rhs(ctx, scope, rhs, None, op, false) else {
        return None;
    };
    let mut lt = ctx.unifier.resolve(lhs_ty);
    let rt = ctx.unifier.resolve(&rr.ty);
    let started_as_null =
        (scope.first_types.get(lid)).is_none_or(|first| first.is_null || !first.is_known);
    if matches!(lt, Ty::Proxy(_))
        && !can_be_null_literal(scope, &rr)
        && let Some(first) = scope.first_types.get_mut(lid)
    {
        first.is_known = true;
    }
    // A function without parameter types takes the type of the variable.
    let is_untyped_function = matches!(rt, Ty::Arrow { .. }) && {
        let mut proxies = HashSet::new();
        rt.collect_proxy_ids(&mut proxies);
        !proxies.is_empty()
    };
    let widened = if matches!(lt, Ty::Object { nullable: true }) && started_as_null {
        type_of_null_local(ctx, &lt, &rt)
    } else if matches!(
        (&lt, &rt),
        (Ty::Proxy(id), Ty::Nat)
            if ctx.type_system_refresh && ctx.unifier.is_numeric_proxy(*id)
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
    } else {
        let _ = ctx.unifier.unify(&lt, &rt);
        let first = resolve_failed_ty(&ctx.unifier, &lt);
        let later = if ctx.type_system_refresh {
            resolve_failed_ty(&ctx.unifier, &rt)
        } else {
            with_known_nulls(ctx, &first, &rr)
        };
        let later = match later {
            Ty::Nat | Ty::Int => number_type(ctx, scope, *lid, &rr, later),
            _ => later,
        };
        let is_fixed = (scope.first_types.get(lid))
            .and_then(|first| scope.final_locals.get(&first.name))
            .is_some_and(|known| known.is_fixed);
        let is_wider = needs_downcast(&ctx.program, &later, &first);
        let is_sum_wrong = is_wrong_sum(ctx, *lid, &first, &rr);
        let joined = if is_wider && (is_fixed || is_typed_constructor(ctx, scope, *lid, &rr))
            || is_sum_wrong
        {
            None
        } else {
            join_types(&ctx.program, ctx.type_system_refresh, &first, &later)
        };
        let agree_in_parts = joined.is_none()
            && !ctx.type_system_refresh
            && deep_base_type(&first) == deep_base_type(&later);
        let has_other_arguments =
            agree_in_parts && has_other_arguments(&ctx.program, &later, &first);
        let joined = if has_other_arguments && scope.open_objects.contains(lid) {
            Some(later.clone())
        } else {
            joined
        };
        // The verifier finds the differences inside of a type argument.
        if joined.is_none()
            && (!agree_in_parts || has_other_arguments)
            && (is_wider || is_sum_wrong || !agree_in_base_types(ctx, &first, &later))
        {
            let start = ctx.diagnostics.len();
            let class_type = ctx.type_system_refresh.then(|| inferred(&first));
            let shown = class_type.as_ref().unwrap_or(&first);
            if matches!(lt, Ty::Proxy(_)) {
                report(ctx, rr.span, false, &later, shown);
            } else {
                report_value(ctx, &rr, &later, shown);
            }
            let target = if is_new {
                Target::New { op }
            } else {
                Target::Assignment { op }
            };
            retarget(ctx, scope, start, &rr, &target);
        }
        joined.filter(|ty| *ty != first && !is_untyped_function)
    };
    if let Some(sup) = widened {
        update_widened_local_binding(scope, *lid, &sup);
        *lhs_ty = sup;
    }
    Some(TypedAssignRhs::Expr(rr))
}

/// Whether the types agree without the parts that Dafny can still choose or checks later:
/// - A number can come from a literal.
/// - The new type system does not compare subset types at this point.
fn agree_in_base_types(ctx: &ResolverCtx, first: &Ty, later: &Ty) -> bool {
    fn base(ctx: &ResolverCtx, ty: &Ty) -> Ty {
        let refresh = ctx.type_system_refresh;
        match ty {
            Ty::Newtype { base: inner, .. } if refresh && ctx.general_newtypes => base(ctx, inner),
            Ty::Subset { base: inner, .. } if refresh => base(ctx, inner),
            Ty::Nat if refresh => Ty::Int,
            _ => {
                let mut ty = ty.map_children(&mut |child| base(ctx, child));
                if let Ty::Class { nullable, .. }
                | Ty::Trait { nullable, .. }
                | Ty::Array { nullable, .. }
                | Ty::Object { nullable } = &mut ty
                {
                    *nullable |= refresh;
                }
                ty
            }
        }
    }
    let (first, later) = (base(ctx, first), base(ctx, later));
    join_types(&ctx.program, ctx.type_system_refresh, &first, &later).is_some()
}

/// The old type system gives a variable that starts with a tuple or a constructor the types of
/// these arguments, so the arguments of a later tuple or constructor cannot be wider.
fn is_typed_constructor(
    ctx: &ResolverCtx,
    scope: &LocalScope,
    local: LocalId,
    value: &TypedExpr,
) -> bool {
    fn has_constructor(value: &TypedExpr) -> bool {
        match &value.kind {
            TypedExprKind::Tuple(..) | TypedExprKind::DatatypeCtor { .. } => true,
            TypedExprKind::SeqDisplay(elems) => elems.iter().any(has_constructor),
            _ => false,
        }
    }
    !ctx.type_system_refresh
        && has_constructor(value)
        && scope
            .first_types
            .get(&local)
            .is_some_and(|first| first.is_known)
}

fn wider_collection_hint(
    ctx: &ResolverCtx,
    lhs: Option<&TypedAssignLhs>,
    rhs: &AssignRhs,
) -> Option<Ty> {
    match (lhs, rhs) {
        (Some(TypedAssignLhs::Index { indices, ty, .. }), AssignRhs::Expr(e))
            if indices.len() == 1 && !ctx.type_system_refresh && makes_collection(e) =>
        {
            Some(without_number_constraints(ctx, &ctx.unifier.resolve(ty)))
        }
        _ => None,
    }
}

fn is_same_element_array_local(
    ctx: &ResolverCtx,
    scope: &LocalScope,
    lhs_ty: Option<&Ty>,
    rhs: &AssignRhs,
) -> bool {
    if ctx.type_system_refresh {
        return false;
    }
    let (AssignRhs::Expr(Expr::Ident(rid)), Some(lhs_ty)) = (rhs, lhs_ty) else {
        return false;
    };
    let Ty::Array {
        dims: d1, elem: e1, ..
    } = ctx.unifier.resolve(lhs_ty)
    else {
        return false;
    };
    let Some(rb) = scope.lookup(&rid.name) else {
        return false;
    };
    if !scope.unannotated_locals.contains(&rb.id) {
        return false;
    }
    let Ty::Array {
        dims: d2, elem: e2, ..
    } = ctx.unifier.resolve(&rb.ty)
    else {
        return false;
    };
    d1 == d2
        && is_assignable_subtype(&ctx.program, &e2, &e1)
        && is_assignable_subtype(&ctx.program, &e1, &e2)
}

/// The token of an assignment target: the name of the variable or the field, or the `[`.
#[must_use]
pub fn target_token(lhs: &TypedAssignLhs) -> Span {
    match lhs {
        TypedAssignLhs::Local(_, _, _, span) => *span,
        TypedAssignLhs::Field { field, span, .. } => {
            let len = u32::try_from(field.len()).unwrap_or(0);
            let start = span.end.saturating_sub(len).max(span.start);
            Span::new(span.file, start, span.end)
        }
        TypedAssignLhs::Index { receiver, span, .. } => {
            Span::new(span.file, receiver.span.end.max(span.start), span.end)
        }
    }
}

/// The value `rhs` for the array element `lhs`, which has its own error text in the new type system.
fn resolve_array_element_value(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    lhs: Option<&TypedAssignLhs>,
    rhs: &AssignRhs,
) -> Option<TypedAssignRhs> {
    let (AssignRhs::Expr(e), Some(element @ TypedAssignLhs::Index { .. })) = (rhs, lhs) else {
        return None;
    };
    if !ctx.type_system_refresh {
        return None;
    }
    let target = Target::ArrayElement(target_token(element));
    let value = resolve_value(ctx, scope, e, Some(element.ty()), &target);
    Some(TypedAssignRhs::Expr(value))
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
    let op = assign_op(ctx, span, rhs.len());
    let has_effect =
        has_effect_in_list(ctx, rhs.iter().map(NewParts::of_rhs), EFFECT_IN_ASSIGNMENT);
    for (idx, r) in rhs.iter().enumerate() {
        if let Some(resolved) =
            try_resolve_unannotated_local_rhs(ctx, scope, r_lhs.get_mut(idx), r, op)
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
        let exp = (r_lhs.get(idx).map(TypedAssignLhs::ty)).filter(|_| !has_effect);
        if let Some(value) = resolve_array_element_value(ctx, scope, r_lhs.get(idx), r) {
            r_rhs.push(value);
            continue;
        }
        if is_same_element_array_local(ctx, scope, exp, r)
            && let AssignRhs::Expr(e) = r
        {
            r_rhs.push(TypedAssignRhs::Expr(resolve_expr(ctx, scope, e, None)));
            continue;
        }
        // As in Dafny, the element type of an array does not decide the type of a new collection.
        let wider = wider_collection_hint(ctx, r_lhs.get(idx), r);
        let is_element = is_array_element(ctx, r_lhs.get(idx));
        r_rhs.push(resolve_assign_rhs(
            ctx,
            scope,
            r,
            wider.as_ref().or(exp),
            op,
            is_element,
        ));
    }
    for (l, r) in r_lhs.iter_mut().zip(&r_rhs) {
        widen_arrow_local(ctx, scope, l, r);
    }
    if let Some(rhs0) = rhs.first()
        && let Some(TypedAssignRhs::Expr(e0)) = r_rhs.first()
    {
        let ty = ctx.unifier.resolve(&e0.ty);
        let values = BoundValues::Exprs(rhs.len());
        if !check_bind_stmt(ctx, scope, rhs0, r_lhs.len(), Some(&ty), values) {
            return TypedStmt {
                kind: TypedStmtKind::Block(Vec::new()),
                span,
            };
        }
        if matches!(rhs0, AssignRhs::BindOrReturn(..)) {
            ctx.bind_or_return_info.insert(span, (ty, false));
        }
    }
    if let Some(first_rhs) = rhs.first()
        && matches!(
            first_rhs,
            AssignRhs::BindOrReturn(..) | AssignRhs::Expect { .. }
        )
        && let Some(TypedAssignRhs::Expr(rhs0_expr)) = r_rhs.first().cloned()
    {
        let (expect_kind, expect_msg) = expect_info(first_rhs);
        let spec = BindCheckSpec {
            is_ghost: scope.in_ghost_or_spec,
            op_span: bind_op_span(first_rhs),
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
        let r_by = by_block.map(|b| resolve_call_proof(ctx, scope, Some(expr), b));
        return call.into_stmt(ctx, Vec::new(), r_by, span);
    }
    if let Expr::Call { callee, args, .. } | Expr::Apply { callee, args, .. } = expr
        && args.is_empty()
        && let Some(reveal_expr) = strip_reveal_prefix_expr(callee)
    {
        let (lookup, const_ref) = resolve_reveal(ctx, scope, &reveal_expr);
        if let RevealLookup::Def(id) = lookup {
            return TypedStmt {
                kind: TypedStmtKind::Reveal {
                    targets: vec![id],
                    consts: const_ref.into_iter().collect(),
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
                    consts: Vec::new(),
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
    let block = then_branch.span;
    ctx.program
        .then_blocks
        .insert(span, Span::new(block.file, block.start, block.start + 1));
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
        let saved_assert_labels = scope.assert_labels.clone();
        // The variables of the guard and the locals of the body share one scope.
        if guard_vars.is_empty() {
            scope.push_frame();
        }
        let r_binders = resolve_guard_vars(ctx, scope, guard_vars);
        let rg = resolve_expr(ctx, scope, g, Some(&Ty::Bool));
        let mut rb = resolve_stmts(ctx, scope, b);
        scope.pop_frame();
        scope.assert_labels = saved_assert_labels;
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
        .map(|t| resolve_local_type_expr(ctx, scope.mod_idx, &scope.type_params, t));
    let (r_start, r_end, inferred_ty) = match (&explicit_ty, end) {
        (Some(et), _) => {
            let rs = resolve_expr(ctx, scope, start, Some(et));
            let re = end.map(|e| resolve_expr(ctx, scope, e, Some(et)));
            (rs, re, et.clone())
        }
        (None, Some(end_e)) => {
            let before = (ctx.warnings.len(), ctx.diagnostics.len());
            let re = resolve_expr(ctx, scope, end_e, None);
            let of_end = (
                ctx.warnings.len() - before.0,
                ctx.diagnostics.len() - before.1,
            );
            let end_ty = ctx.unifier.resolve(&re.ty);
            let hint = if matches!(end_ty, Ty::Int | Ty::Nat) || !end_ty.is_int_family() {
                ctx.unifier.fresh_int_proxy()
            } else {
                end_ty
            };
            let errors = ctx.diagnostics.len();
            let rs = resolve_expr(ctx, scope, start, Some(&hint));
            // Dafny resolves the start before the end.
            if let Some(added) = ctx.warnings.get_mut(before.0..) {
                added.rotate_left(of_end.0);
            }
            if let Some(added) = ctx.diagnostics.get_mut(before.1..) {
                added.rotate_left(of_end.1);
            }
            let _ = ctx.unifier.unify(&rs.ty, &hint);
            if !ctx.unifier.unify(&re.ty, &hint) && ctx.diagnostics.len() == errors {
                let got = resolve_failed_ty(&ctx.unifier, &re.ty);
                let want = resolve_failed_ty(&ctx.unifier, &hint);
                ctx.error(
                    re.span,
                    format!(
                        "upper bound (of type {got}) not assignable to index variable (of type {want})"
                    ),
                );
            }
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
    ctx.check_new_name(scope, "index-variable", &var.name.name, var.name.span);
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
    let var_hir = local_decl(id, var.name.name.clone(), final_ty, false, var.span);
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
    let mut has_type = has_match_source_type(ctx, scope, &r_scrut, "statement", span);
    let cases = if has_type || ctx.type_system_refresh {
        cases
    } else {
        &[]
    };
    let mut r_cases = Vec::with_capacity(cases.len());
    let (errors, mut pattern_errors) = (ctx.diagnostics.len(), Vec::new());
    for c in cases {
        let saved_assert_labels = scope.assert_labels.clone();
        scope.push_frame();
        let before = ctx.diagnostics.len();
        let cur_scrut_ty = ctx.unifier.resolve(&r_scrut.ty);
        let pat = resolve_pattern(ctx, scope, &c.pattern, &cur_scrut_ty);
        let after = ctx.diagnostics.len();
        pattern_errors.append(&mut ctx.pattern_errors);
        if !has_type && !matches!(ctx.unifier.resolve(&r_scrut.ty), Ty::Proxy(_)) {
            has_type = true;
        }
        if !has_type {
            report_unknown_source(ctx, &c.pattern, &pat, r_scrut.span);
        }
        let body = resolve_stmts(ctx, scope, &c.body);
        if after > before {
            ctx.drop_case_errors(after);
        }
        scope.pop_frame();
        scope.assert_labels = saved_assert_labels;
        r_cases.push(TypedMatchCaseStmt {
            pattern: pat,
            body,
            span: c.span,
        });
    }
    ctx.keep_pattern_errors(errors, pattern_errors);
    TypedStmt {
        kind: TypedStmtKind::Match {
            scrutinee: r_scrut,
            cases: r_cases,
        },
        span,
    }
}

fn custom_error(attrs: &[Attribute]) -> Option<String> {
    attrs
        .iter()
        .rev()
        .find(|a| a.name == "error")
        .and_then(|a| a.error_message.clone())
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
    warn_assert(ctx, attrs, expr, span);
    if let Some(only) = attrs.iter().rev().find(|a| a.name == "only") {
        let selection = match only.args.as_slice() {
            [Expr::StringLit(text, ..)] => match text.trim_matches('"') {
                "before" => AssertOnly::Before,
                "after" => AssertOnly::After,
                _ => AssertOnly::Single,
            },
            _ => AssertOnly::Single,
        };
        ctx.program
            .assert_only
            .insert((span.file, span.start), (span, selection));
    }
    let is_split_here = attrs.iter().any(|a| a.name == "split_here");
    let is_focus = attrs.iter().any(|a| a.name == "focus");
    let is_contradiction = attrs.iter().any(|a| a.name == "contradiction");
    let re = resolve_expr(ctx, scope, expr, Some(&Ty::Bool));
    let r_by = by_block.map(|b| resolve_block(ctx, scope, b));
    if let Some(l) = label {
        scope.assert_labels.insert(l.name.clone());
    }
    scope.in_ghost_or_spec = prev_ghost;
    TypedStmt {
        kind: TypedStmtKind::Assert {
            label: label.map(|i| i.name.clone()),
            expr: re,
            by_block: r_by,
            is_split_here,
            is_focus,
            is_calc_step: false,
            is_contradiction,
            from_by_block: false,
            error_message: custom_error(attrs),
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
    let mut consts = Vec::new();
    let mut labels = Vec::new();
    let mut hide_all = false;
    let err_msg = if is_reveal {
        "only functions and constants can be revealed"
    } else {
        "only functions and constants can be hidden"
    };
    for t in targets {
        if matches!(t, Expr::Wildcard(_)) {
            if is_reveal {
                labels.push(REVEAL_ALL.to_owned());
            } else {
                hide_all = true;
            }
            continue;
        }
        // A label can be a number, and it comes before a function of the same name.
        if is_reveal
            && let Expr::Ident(Ident { name, .. }) | Expr::IntLit(name, _) = t
            && scope.assert_labels.contains(name)
        {
            labels.push(name.clone());
            continue;
        }
        let (lookup, const_ref) = if is_local_reveal_target(scope, t) {
            resolve_revealed_member(ctx, scope, t, err_msg, span)
        } else {
            resolve_reveal(ctx, scope, t)
        };
        match lookup {
            RevealLookup::Def(id) => {
                ids.push(id);
                consts.extend(const_ref);
            }
            RevealLookup::MethodError(sp) => ctx.error(sp, err_msg),
            RevealLookup::Reported => {}
            RevealLookup::Missing => match t {
                Expr::Ident(Ident { name, .. }) | Expr::IntLit(name, _)
                    if scope.assert_labels.contains(name) => {}
                Expr::Ident(id) if id.name == "*" => hide_all |= !is_reveal,
                _ => {
                    let (lookup, const_ref) = resolve_revealed_member(ctx, scope, t, err_msg, span);
                    if let RevealLookup::Def(id) = lookup {
                        ids.push(id);
                        consts.extend(const_ref);
                    }
                }
            },
        }
    }
    let kind = if is_reveal {
        TypedStmtKind::Reveal {
            targets: ids,
            consts,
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
    let default_op_k =
        op_k.map(|k| crate::passes::expr_resolve::resolve_prefix_bound(ctx, scope, k));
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
            .map(|k| crate::passes::expr_resolve::resolve_prefix_bound(ctx, scope, k));
        r_lines.push(TypedCalcLine {
            expr: re,
            span: line.expr.span(),
            op: line_op,
            op_k: line_op_k,
            hints: Vec::new(),
        });
    }
    // Dafny resolves the hints after all lines.
    for (r_line, line) in r_lines.iter_mut().zip(lines) {
        r_line.hints = (line.hints.iter())
            .map(|hint| resolve_block(ctx, scope, hint))
            .collect();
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

#[allow(clippy::too_many_arguments)]
fn resolve_forall_stmt(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    attrs: &[Attribute],
    binders: &[BoundVar],
    range: Option<&Expr>,
    ensures: &[(Vec<Attribute>, Expr)],
    body: Option<&BlockStmt>,
    span: Span,
) -> TypedStmt {
    crate::passes::expr_resolve::note_trigger_attrs(ctx, attrs, span);
    scope.push_frame();
    let (r_binders, dom_preds) =
        resolve_bound_vars_with_domains(ctx, scope, "local-variable", binders);
    let r_range = conjoin_binder_ranges(ctx, scope, binders, dom_preds, range, span);
    let r_ensures: Vec<TypedExpr> = ensures
        .iter()
        .map(|(_, e)| resolve_expr(ctx, scope, e, Some(&Ty::Bool)))
        .collect();
    let errors = ctx.diagnostics.len();
    let r_body = body.map(|b| resolve_block(ctx, scope, b));
    scope.pop_frame();
    let is_known = body.map_or(r_binders.is_empty(), super::warnings::has_known_conclusion);
    if ensures.is_empty() && errors == ctx.diagnostics.len() && !is_known {
        ctx.warning(span, "the conclusion of the body of this forall statement will not be known outside the forall statement; consider using an 'ensures' clause");
    }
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
    let frames = frames
        .iter()
        .filter_map(|fr| resolve_modified_frame(ctx, scope, fr))
        .collect();
    scope.in_ghost_or_spec = prev_ghost;
    let modify = TypedStmt {
        kind: TypedStmtKind::Modify {
            frames,
            is_block_start: body.is_some(),
        },
        span,
    };
    let Some(body) = body else {
        return modify;
    };
    let mut stmts = vec![modify];
    // Dafny does not open a scope: the locals of the body stay visible.
    stmts.extend(resolve_stmts(ctx, scope, &body.stmts));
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
                    let message = "LHS of assignment must denote a mutable variable";
                    ctx.error(id.span, message.to_owned());
                }
                return Some(TypedAssignLhs::Local(b.id, id.name.clone(), b.ty, id.span));
            }
            if let Some((this_ty, _)) = scope.this_binding.clone()
                && let Some(field_ty) =
                    crate::passes::pretype::lookup_member_type_on_ty(ctx, &this_ty, &id.name)
            {
                let owner =
                    crate::passes::expr_resolve::lookup_field_owner_on_ty(ctx, &this_ty, &id.name);
                let const_id = instance_const_on_ty(ctx, &this_ty, &id.name);
                return Some(TypedAssignLhs::Field {
                    receiver: Box::new(TypedExpr {
                        kind: TypedExprKind::This,
                        ty: this_ty,
                        span: id.span,
                    }),
                    owner,
                    const_id,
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
                Ty::Array { elem, .. } | Ty::Seq(elem) => {
                    for index in &r_indices {
                        check_index_type(ctx, &rec_ty, index, indices.len());
                    }
                    (**elem).clone()
                }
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

fn instance_const_on_ty(ctx: &ResolverCtx, ty: &Ty, name: &str) -> Option<DefId> {
    crate::passes::expr_resolve::lookup_const_on_ty(ctx, ty, name)
        .filter(|cid| ctx.const_decl(*cid).is_some_and(|c| !c.is_static))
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
    let const_id = instance_const_on_ty(ctx, &rec_ty, field_name);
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
        crate::passes::pretype::lookup_member_type_on_ty(ctx, &rec_ty, field_name)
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
        const_id,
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
    op: Option<Span>,
    is_element: bool,
) -> TypedAssignRhs {
    if let Some(new) = NewParts::of_rhs(rhs) {
        let value = resolve_new_value(ctx, scope, &new, expected, op, is_element);
        return TypedAssignRhs::Expr(value);
    }
    match rhs {
        AssignRhs::Expr(e) => {
            if is_element {
                return TypedAssignRhs::Expr(resolve_element_value(ctx, scope, e, expected, op));
            }
            let target = Target::Assignment { op };
            TypedAssignRhs::Expr(resolve_value(ctx, scope, e, expected, &target))
        }
        AssignRhs::Havoc(sp) => TypedAssignRhs::Havoc(*sp),
        AssignRhs::New { span, .. } => TypedAssignRhs::Havoc(*span),
        AssignRhs::Expect { expr, msg, .. } => {
            let re = resolve_failure_rhs(ctx, scope, expr, expected);
            if let Some(m) = msg {
                let _ = resolve_expr(ctx, scope, m, Some(&Ty::string()));
            }
            TypedAssignRhs::Expr(re)
        }
        AssignRhs::BindOrReturn(e, _) => {
            TypedAssignRhs::Expr(resolve_failure_rhs(ctx, scope, e, expected))
        }
    }
}

/// Resolves the right-hand side of `:-`, typing the extracted value as `expected`.
fn resolve_failure_rhs(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    expr: &Expr,
    expected: Option<&Ty>,
) -> TypedExpr {
    let re = resolve_expr(ctx, scope, expr, None);
    let rhs_ty = ctx.unifier.resolve(&re.ty);
    if let Some(exp) = expected
        && let Some(val_ty) = resolve_extract_ty(ctx, &rhs_ty)
    {
        let _ = ctx.unifier.unify(&val_ty, exp);
    }
    re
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
        crate::passes::pretype::lookup_member_type_on_ty(ctx, &resolved, "Extract")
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

/// What is on the right of `:-`.
#[derive(Clone, Copy)]
enum BoundValues {
    /// A call of a method with this number of results.
    Call(usize),
    Exprs(usize),
}

/// The location of the `(` of a call.
fn open_paren_span(call: &Expr) -> Span {
    let mut span = expr_span(call);
    if let Expr::Call { callee, .. } | Expr::Apply { callee, .. } = call {
        span.start = expr_span(callee).end;
        span.end = span.start + 1;
    }
    span
}

/// Checks the first value and the number of values of a statement with `:-`. After an error, returns
/// `false`: Dafny then does not check the rest of the statement.
fn check_bind_stmt(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    rhs0: &AssignRhs,
    lhs_len: usize,
    first_ty: Option<&Ty>,
    values: BoundValues,
) -> bool {
    let (op_span, has_keyword) = match rhs0 {
        AssignRhs::BindOrReturn(_, op_span) => (*op_span, false),
        AssignRhs::Expect {
            attrs,
            kind,
            op_span,
            span,
            ..
        } => {
            let assume = (*kind == ExpectKind::Assume).then_some(*span);
            warn_assume_without_axiom(ctx, assume, attrs, "update-with-failure");
            (*op_span, true)
        }
        _ => return true,
    };
    let op_span = crate::passes::warnings::keyword(op_span, ":-");
    let caller = scope.current_method_id.and_then(|id| ctx.method(id));
    if let Some(caller) = caller.filter(|m| !has_keyword && m.returns.is_empty()) {
        let message = format!(
            "A method containing a :- statement must have an out-parameter ({})",
            caller.name
        );
        ctx.error(op_span, message);
        return false;
    }
    let Some(ty) = first_ty else {
        ctx.error(
            op_span,
            "Internal Error: Unknown failure type in :- statement",
        );
        return false;
    };
    let base = ty.unwrap_subset_base();
    let nullable = nullable_name(ty);
    let has_members = matches!(
        base,
        Ty::Datatype { .. }
            | Ty::Class { .. }
            | Ty::Trait { .. }
            | Ty::Newtype { .. }
            | Ty::Opaque { .. }
            | Ty::Tuple(_)
            | Ty::Array { .. }
            | Ty::Object { .. }
            | Ty::Arrow { .. }
    );
    if !has_members {
        let shown = match base {
            Ty::Proxy(id) if ctx.unifier.is_numeric_proxy(*id) => "int".to_owned(),
            Ty::Proxy(_) | Ty::Error => "?".to_owned(),
            _ => ty.to_string(),
        };
        ctx.error(
            op_span,
            format!("The type of the first expression to the right of ':-' could not be determined to be a failure type (got '{shown}')"),
        );
        return false;
    }
    if !has_failure_member(ctx, base, "IsFailure") {
        let message = format!("member IsFailure does not exist in {nullable}, in :- statement");
        ctx.error(op_span, message);
        return false;
    }
    let has_extract = has_failure_member(ctx, base, "Extract");
    let with = if has_extract { "with" } else { "without" };
    let message = match values {
        BoundValues::Call(outs) => {
            let expected = if has_extract { outs } else { outs - 1 };
            (lhs_len != expected).then(|| {
                format!("wrong number of method result arguments (got {lhs_len}, expected {expected}) for a rhs type ({nullable}) {with} member Extract")
            })
        }
        BoundValues::Exprs(count) => {
            let (expected, rule) = if has_extract {
                (count, "match")
            } else {
                (count - 1, "be one less than")
            };
            (lhs_len != expected).then(|| {
                format!("number of lhs ({lhs_len}) must {rule} number of rhs ({count}) for a rhs type ({nullable}) {with} member Extract")
            })
        }
    };
    if let Some(message) = message {
        ctx.error(op_span, message);
        return false;
    }
    check_failure_methods(ctx, base, &nullable, op_span, !has_keyword);
    true
}

/// The name of a type for Dafny in the messages about `:-`: that of the type with `null`.
fn nullable_name(ty: &Ty) -> String {
    let name = ty.to_string();
    if !matches!(ty, Ty::Class { .. } | Ty::Trait { .. }) || name.contains('?') {
        return name;
    }
    match name.split_once('<') {
        Some((name, args)) => format!("{name}?<{args}"),
        None => format!("{name}?"),
    }
}

/// `IsFailure` must be a function. The other members can be methods, but that is deprecated.
fn check_failure_methods(
    ctx: &mut ResolverCtx,
    base: &Ty,
    ty: &str,
    op_span: Span,
    has_propagate: bool,
) {
    let is_method = |ctx: &ResolverCtx, name: &str| {
        lookup_method_on_ty(ctx, base, name, &mut HashSet::new()).is_some()
    };
    if is_method(ctx, "IsFailure") {
        for message in [
            "expression is not allowed to invoke a method (IsFailure)".to_owned(),
            "method call is not allowed to be used in an expression context (IsFailure)".to_owned(),
            format!(
                "Member 'IsFailure' in type '{ty}' (used indirectly via a :- statement) is expected to be a function"
            ),
        ] {
            ctx.error(op_span, message);
        }
    }
    for (name, is_used) in [("PropagateFailure", has_propagate), ("Extract", true)] {
        if is_used && is_method(ctx, name) {
            ctx.warning(op_span, format!("Support for member '{name}' in type '{ty}' (used indirectly via a :- statement) being a method is deprecated; declare it to be a function instead"));
        }
    }
}

pub(crate) enum TmpMemberResolved {
    Expr(TypedExpr),
    /// The method, its owner type arguments, its type arguments, the receiver and the arguments.
    Method(DefId, Vec<Ty>, Vec<Ty>, Option<TypedExpr>, Vec<TypedExpr>),
}

pub(crate) fn has_failure_member(ctx: &ResolverCtx, ty: &Ty, member: &str) -> bool {
    let base = ty.unwrap_subset_base();
    if crate::passes::pretype::lookup_member_type_on_ty(ctx, base, member).is_some() {
        return true;
    }
    let mut visited = HashSet::new();
    lookup_method_on_ty(ctx, base, member, &mut visited).is_some()
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn resolve_tmp_member(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    tmp_name: &str,
    tmp_ty: &Ty,
    member: &str,
    expected: Option<&Ty>,
    span: Span,
    op_span: Option<Span>,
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
        at_label: None,
        callee: Box::new(member_ast.clone()),
        type_args: Vec::new(),
        args: Vec::new(),
        open: span,
        span,
    };
    let mut visited = HashSet::new();
    if lookup_method_on_ty(ctx, tmp_ty.unwrap_subset_base(), member, &mut visited).is_some()
        && let Some(call) = try_resolve_method_call(ctx, scope, &call_ast)
    {
        return TmpMemberResolved::Method(
            call.method,
            call.owner_args,
            call.type_args,
            call.receiver,
            call.args,
        );
    }
    if matches!(
        crate::passes::pretype::lookup_member_type_on_ty(ctx, tmp_ty.unwrap_subset_base(), member),
        Some(Ty::Arrow { .. })
    ) {
        TmpMemberResolved::Expr(super::expr_resolve::resolve_assigned_expr(
            ctx, scope, &call_ast, expected, op_span,
        ))
    } else {
        TmpMemberResolved::Expr(super::expr_resolve::resolve_assigned_expr(
            ctx,
            scope,
            &member_ast,
            expected,
            op_span,
        ))
    }
}

#[derive(Clone, Copy)]
struct BindTmp<'a> {
    name: &'a str,
    ty: &'a Ty,
    is_ghost: bool,
    span: Span,
    /// The statement from `:-` to its end.
    op_span: Option<Span>,
}

/// Declares the resolver temporary `{prefix}_{id}`.
fn push_temp_decl(
    ctx: &mut ResolverCtx,
    prefix: &str,
    ty: Ty,
    is_ghost: bool,
    init: Option<TypedVarInit>,
    span: Span,
    stmts: &mut Vec<TypedStmt>,
) -> (LocalId, String) {
    let id = ctx.alloc_local();
    let name = format!("{prefix}_{}", id.0);
    stmts.push(TypedStmt {
        kind: TypedStmtKind::VarDecl {
            vars: vec![local_decl(id, name.clone(), ty, is_ghost, span)],
            init,
        },
        span,
    });
    (id, name)
}

/// The statement storing a resolved member (value or method call) into `lhs`.
fn store_member_stmt(member: TmpMemberResolved, lhs: TypedAssignLhs, span: Span) -> TypedStmt {
    let kind = match member {
        TmpMemberResolved::Expr(e) => TypedStmtKind::Assign {
            lhs: vec![lhs],
            rhs: vec![TypedAssignRhs::Expr(e)],
        },
        TmpMemberResolved::Method(method, owner_args, type_args, receiver, args) => {
            TypedStmtKind::MethodCall {
                at_label: None,
                method,
                owner_args,
                type_args,
                receiver,
                prefix_k: None,
                args,
                outs: vec![lhs],
                by_block: None,
            }
        }
    };
    TypedStmt { kind, span }
}

/// A resolved member as an expression; method calls are first run into a temporary.
fn member_value(
    ctx: &mut ResolverCtx,
    member: TmpMemberResolved,
    prefix: &str,
    ty: Option<&Ty>,
    tmp: BindTmp<'_>,
    stmts: &mut Vec<TypedStmt>,
) -> TypedExpr {
    if let TmpMemberResolved::Expr(e) = member {
        return e;
    }
    let ty = ty.cloned().unwrap_or_else(|| ctx.unifier.fresh_proxy());
    let (id, name) = push_temp_decl(ctx, prefix, ty.clone(), tmp.is_ghost, None, tmp.span, stmts);
    let out = TypedAssignLhs::Local(id, name.clone(), ty.clone(), tmp.span);
    stmts.push(store_member_stmt(member, out, tmp.span));
    TypedExpr {
        kind: TypedExprKind::Local(id, name),
        ty,
        span: tmp.span,
    }
}

fn resolve_is_failure_expr(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    tmp: BindTmp<'_>,
    stmts: &mut Vec<TypedStmt>,
) -> TypedExpr {
    let member = resolve_tmp_member(
        ctx,
        scope,
        tmp.name,
        tmp.ty,
        "IsFailure",
        Some(&Ty::Bool),
        tmp.span,
        tmp.op_span,
    );
    member_value(ctx, member, "$bind_fail", Some(&Ty::Bool), tmp, stmts)
}

fn append_bind_check_stmts(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    tmp: BindTmp<'_>,
    expect_kind: Option<(ExpectKind, Span)>,
    expect_msg: Option<&Expr>,
    stmts: &mut Vec<TypedStmt>,
) {
    let fail_expr = resolve_is_failure_expr(ctx, scope, tmp, stmts);
    if let Some((kind, span)) = expect_kind {
        let mut span_of_check = tmp.span;
        let rm = expect_msg.map(|m| resolve_expr(ctx, scope, m, Some(&Ty::string())));
        let ok_expr = make_not(fail_expr, tmp.span);
        let stmt_kind = match kind {
            ExpectKind::Expect => {
                // The program halts at the word `expect`, with the failure value as the message.
                span_of_check = span;
                let failure = (scope.lookup(tmp.name)).map(|binding| TypedExpr {
                    kind: TypedExprKind::Local(binding.id, tmp.name.to_owned()),
                    ty: tmp.ty.clone(),
                    span,
                });
                TypedStmtKind::Expect {
                    expr: ok_expr,
                    msg: rm.or(failure),
                }
            }
            ExpectKind::Assert => TypedStmtKind::Assert {
                label: None,
                expr: ok_expr,
                by_block: None,
                is_split_here: false,
                is_focus: false,
                is_calc_step: false,
                is_contradiction: false,
                from_by_block: false,
                error_message: None,
            },
            ExpectKind::Assume => TypedStmtKind::Assume {
                expr: ok_expr,
                assume_wf: false,
                origin: crate::model::hir::AssumeOrigin::Synthetic,
            },
        };
        stmts.push(TypedStmt {
            kind: stmt_kind,
            span: span_of_check,
        });
        return;
    }
    let mut then_branch = Vec::new();
    if let Some(ret0) = scope.return_vars.first().cloned()
        && has_failure_member(ctx, tmp.ty, "PropagateFailure")
    {
        let ret0_lhs = return_var_lhs(scope, &ret0, tmp.span);
        let member = resolve_tmp_member(
            ctx,
            scope,
            tmp.name,
            tmp.ty,
            "PropagateFailure",
            Some(&ret0.ty),
            tmp.span,
            tmp.op_span,
        );
        then_branch.push(store_member_stmt(member, ret0_lhs, tmp.span));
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
    let member = resolve_tmp_member(
        ctx,
        scope,
        tmp.name,
        tmp.ty,
        "Extract",
        expected,
        tmp.span,
        tmp.op_span,
    );
    member_value(ctx, member, "$bind_ext", expected, tmp, stmts)
}

fn hoist_expr_to_local(
    ctx: &mut ResolverCtx,
    expr: TypedExpr,
    prefix: &str,
    is_ghost: bool,
    stmts: &mut Vec<TypedStmt>,
) -> TypedExpr {
    let ty = expr.ty.clone();
    let sp = expr.span;
    let (lid, lname) = push_temp_decl(
        ctx,
        prefix,
        ty.clone(),
        is_ghost,
        Some(TypedVarInit::Assign(vec![TypedAssignRhs::Expr(expr)])),
        sp,
        stmts,
    );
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
                const_id,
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
                        const_id: *const_id,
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
    op_span: Option<Span>,
    expect_kind: Option<(ExpectKind, Span)>,
    expect_msg: Option<&'a Expr>,
    span: Span,
}

struct OwnedBindTmp {
    id: LocalId,
    name: String,
    ty: Ty,
    is_ghost: bool,
    span: Span,
    op_span: Option<Span>,
}

impl OwnedBindTmp {
    fn as_bind_tmp(&self) -> BindTmp<'_> {
        BindTmp {
            name: &self.name,
            ty: &self.ty,
            is_ghost: self.is_ghost,
            span: self.span,
            op_span: self.op_span,
        }
    }

    fn as_lhs(&self) -> TypedAssignLhs {
        TypedAssignLhs::Local(self.id, self.name.clone(), self.ty.clone(), self.span)
    }
}

fn alloc_bind_tmp(
    ctx: &mut ResolverCtx,
    tmp_ty: Ty,
    spec: BindCheckSpec<'_>,
    init: Option<TypedVarInit>,
    stmts: &mut Vec<TypedStmt>,
) -> OwnedBindTmp {
    let BindCheckSpec { is_ghost, span, .. } = spec;
    let (id, name) = push_temp_decl(
        ctx,
        "$bind_tmp",
        tmp_ty.clone(),
        is_ghost,
        init,
        span,
        stmts,
    );
    OwnedBindTmp {
        id,
        name,
        ty: tmp_ty,
        is_ghost,
        span,
        op_span: spec.op_span,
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
        let member = resolve_tmp_member(
            ctx,
            scope,
            &tmp.name,
            &tmp.ty,
            "Extract",
            Some(&exp0),
            span,
            tmp.op_span,
        );
        stmts.push(store_member_stmt(member, lhs0, span));
    }
}

fn build_bind_or_return_method_stmts(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    r_vars: Option<Vec<VarDeclHir>>,
    call: &ResolvedMethodCall,
    outs: &[TypedAssignLhs],
    shift_void: bool,
    spec: BindCheckSpec<'_>,
) -> Option<Vec<TypedStmt>> {
    let tmp_ty = ctx.unifier.resolve(call.returns.first()?);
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
    let tmp = alloc_bind_tmp(ctx, tmp_ty, spec, None, &mut stmts);

    let use_parallel = hoisted_outs.len() >= 2 || (shift_void && !hoisted_outs.is_empty());
    let mut mc_outs = Vec::with_capacity(hoisted_outs.len() + 1);
    mc_outs.push(tmp.as_lhs());
    let mut captured_outs: Vec<(LocalId, String, Ty)> = Vec::new();
    let start_idx = usize::from(!shift_void);
    if use_parallel {
        for lhs_i in hoisted_outs.iter().skip(start_idx) {
            let oty = lhs_i.ty().clone();
            let (oid, oname) = push_temp_decl(
                ctx,
                "$bind_out",
                oty.clone(),
                spec.is_ghost,
                None,
                span,
                &mut stmts,
            );
            mc_outs.push(TypedAssignLhs::Local(oid, oname.clone(), oty.clone(), span));
            captured_outs.push((oid, oname, oty));
        }
    } else {
        mc_outs.extend(hoisted_outs.iter().skip(start_idx).cloned());
    }

    stmts.push(call.clone().into_stmt(ctx, mc_outs, None, span));

    push_bind_tmp_check(ctx, scope, &tmp, spec, &mut stmts);
    append_bind_method_assign_stmts(
        ctx,
        scope,
        &tmp,
        hoisted_outs,
        captured_outs,
        shift_void,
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
    let shift_void = ext_opt.is_none();
    let mut stmts = Vec::new();
    let tmp = alloc_bind_tmp(
        ctx,
        tmp_ty,
        spec,
        Some(TypedVarInit::Assign(vec![TypedAssignRhs::Expr(rhs0_expr)])),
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
    let shift_void = ext_opt.is_none();
    let mut stmts = Vec::new();
    let hoisted_lhs = hoist_bind_lhs(ctx, r_lhs, spec.is_ghost, &mut stmts);
    let tmp = alloc_bind_tmp(
        ctx,
        tmp_ty,
        spec,
        Some(TypedVarInit::Assign(vec![TypedAssignRhs::Expr(rhs0_expr)])),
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
    let (methods, extends, tps, args): (&[DefId], &[Ty], &[TypeParamHir], &[Ty]) =
        match ty.unwrap_subset_base() {
            Ty::Class { id, args, .. } => {
                let cl = ctx.class_decl(*id)?;
                (&cl.methods, &cl.extends, &cl.type_params, args)
            }
            Ty::Trait { id, args, .. } => {
                if !visited.insert(*id) {
                    return None;
                }
                let tr = ctx.trait_decl(*id)?;
                (&tr.methods, &tr.extends, &tr.type_params, args)
            }
            Ty::Datatype { id, args, .. } => {
                let dt = ctx.datatype(*id)?;
                (&dt.methods, &dt.extends, &dt.type_params, args)
            }
            Ty::Opaque { id, args, .. } => {
                let op = ctx.opaque(*id)?;
                (&op.methods, &op.extends, &op.type_params, args)
            }
            Ty::Newtype { id, .. } => {
                let nt = ctx.newtype(*id)?;
                return find_method_named(ctx, &nt.methods, name)
                    .map(|mid| (mid, Vec::new()))
                    .or_else(|| {
                        nt.extends
                            .iter()
                            .find_map(|ext| lookup_method_on_ty(ctx, ext, name, visited))
                    })
                    .or_else(|| lookup_method_on_ty(ctx, &nt.base, name, visited));
            }
            _ => return None,
        };
    find_method_named(ctx, methods, name)
        .map(|mid| (mid, args.to_vec()))
        .or_else(|| {
            extends.iter().find_map(|ext| {
                let sub_ext = instantiate_ext_ty(ext, tps, args);
                lookup_method_on_ty(ctx, &sub_ext, name, visited)
            })
        })
}

fn find_method_named(ctx: &ResolverCtx, methods: &[DefId], name: &str) -> Option<DefId> {
    methods
        .iter()
        .copied()
        .find(|mid| ctx.method(*mid).is_some_and(|m| m.name == name))
}

fn instantiate_ext_ty(ext: &Ty, tps: &[TypeParamHir], args: &[Ty]) -> Ty {
    let mapping: Vec<(u32, Ty)> = tps.iter().map(|tp| tp.id).zip(args.to_vec()).collect();
    ext.substitute_params(&mapping)
}

fn lookup_method_in_typedef(ctx: &ResolverCtx, tdef: &TypeDef, name: &str) -> Option<DefId> {
    let owner_id = match tdef {
        TypeDef::Datatype(id)
        | TypeDef::Class { id, .. }
        | TypeDef::Trait { id, .. }
        | TypeDef::Newtype { id, .. }
        | TypeDef::Opaque(id) => *id,
        TypeDef::Subset(_) | TypeDef::Synonym { .. } => return None,
    };
    lookup_method_by_owner(ctx, owner_id, name)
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
    if let Some(mid) = find_method_named(ctx, method_ids, name) {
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

#[derive(Clone)]
struct ResolvedMethodCall {
    at_label: Option<Box<str>>,
    method: DefId,
    owner_args: Vec<Ty>,
    type_args: Vec<Ty>,
    receiver: Option<TypedExpr>,
    prefix_k: Option<TypedExpr>,
    args: Vec<TypedExpr>,
    returns: Vec<Ty>,
    /// The type arguments are in the text.
    has_written_types: bool,
    /// The `(` of the call.
    open: Span,
}

impl ResolvedMethodCall {
    fn into_stmt(
        self,
        ctx: &mut ResolverCtx,
        outs: Vec<TypedAssignLhs>,
        by_block: Option<Vec<TypedStmt>>,
        span: Span,
    ) -> TypedStmt {
        ctx.call_tokens.entry(span).or_insert(self.open);
        if self.has_written_types {
            ctx.explicit_type_args.insert(span);
        }
        TypedStmt {
            kind: TypedStmtKind::MethodCall {
                at_label: self.at_label,
                method: self.method,
                owner_args: self.owner_args,
                type_args: self.type_args,
                receiver: self.receiver,
                prefix_k: self.prefix_k.map(Box::new),
                args: self.args,
                outs,
                by_block,
            },
            span,
        }
    }
}

/// The parts of a method that a call site reads. A clone of the full `MethodHir` would also copy
/// its specs and body.
struct MethodSig {
    id: DefId,
    enclosing_datatype: Option<DefId>,
    type_params: Vec<TypeParamHir>,
    params: Vec<VarDeclHir>,
    returns: Vec<Ty>,
}

impl MethodSig {
    fn new(m: &crate::model::hir::MethodHir) -> Self {
        Self {
            id: m.id,
            enclosing_datatype: m.enclosing_datatype,
            type_params: m.type_params.clone(),
            params: m.params.clone(),
            returns: m.returns.iter().map(|r| r.ty.clone()).collect(),
        }
    }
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
            let (type_path_opt, receiver_ta) =
                crate::passes::expr_resolve::extract_receiver_type_path(ctx, scope, receiver, true);
            if let Some(mod_path) = type_path_opt {
                let shadowed_by_local = mod_path.len() == 1 && scope.lookup(&mod_path[0]).is_some();
                if !shadowed_by_local
                    && let Some(tdef) = ctx.lookup_type_def(scope.mod_idx, &mod_path)
                {
                    let mid = lookup_method_in_typedef(ctx, &tdef, &member.name)?;
                    let decl = ctx.method(mid).and_then(|m| m.enclosing_datatype);
                    let owner_args = crate::passes::expr_resolve::typedef_owner_args(
                        ctx,
                        &tdef,
                        decl,
                        &receiver_ta,
                    );
                    return Some((mid, None, None, owner_args));
                }
                if !shadowed_by_local
                    && let Some(raw_t_mod) = ctx.visible_module_path(scope.mod_idx, &mod_path)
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
    m: &MethodSig,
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
    m: &MethodSig,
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

fn param_defaults(m: &MethodSig) -> Vec<(LocalId, Option<&TypedExpr>)> {
    m.params
        .iter()
        .map(|p| (p.id, p.default.as_deref()))
        .collect()
}

/// The position of `(` in a call.
fn call_paren(call: &Expr) -> Span {
    match call {
        Expr::Call {
            callee, type_args, ..
        } if type_args.is_empty() => {
            let callee = expr_span(callee);
            Span {
                start: callee.end,
                end: callee.end + 1,
                ..callee
            }
        }
        Expr::Apply { callee, .. } => {
            let callee = expr_span(callee);
            Span {
                start: callee.end,
                end: callee.end + 1,
                ..callee
            }
        }
        _ => expr_span(call),
    }
}

fn method_callee(ctx: &ResolverCtx, m: &MethodSig) -> Callee {
    let kind = ctx
        .method(m.id)
        .map_or("method", |decl| method_kind(decl.kind));
    Callee {
        kind: format!("{kind} in-parameter"),
        names: m.params.iter().map(|p| p.name.clone()).collect(),
    }
}

fn resolve_named_method_args(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    m: &MethodSig,
    target_mod: Option<usize>,
    clean_receiver: Option<&TypedExpr>,
    substs: &MethodCallSubsts,
    args: &[Expr],
) -> Vec<TypedExpr> {
    let mut proxy_cache = HashMap::new();
    let mut ordered: Vec<Option<TypedExpr>> = vec![None; m.params.len()];
    let callee = method_callee(ctx, m);
    for (pos, arg) in args.iter().enumerate() {
        match arg {
            Expr::NamedArg { name, value, span } => {
                if let Some(pidx) = m.params.iter().position(|p| p.name == name.name) {
                    if ordered[pidx].is_some() {
                        ctx.error(*span, format!("duplicate binding named '{}'", name.name));
                    }
                    let exp = method_param_expected(ctx, m, substs, pidx, &mut proxy_cache);
                    let target = callee.argument_for(pidx, pos, args.len());
                    ordered[pidx] = Some(resolve_value(ctx, scope, value, exp.as_ref(), &target));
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
                    let target = callee.argument(pos, args.len());
                    ordered[pos] = Some(resolve_value(ctx, scope, other, exp.as_ref(), &target));
                }
            }
        }
    }
    fill_default_arg_slots(
        ctx,
        target_mod,
        clean_receiver,
        &param_defaults(m),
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
    m: &MethodSig,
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
        let formals: Vec<Option<Ty>> = (0..args.len())
            .map(|idx| method_param_expected(ctx, m, substs, idx, &mut proxy_cache))
            .collect();
        let callee = method_callee(ctx, m);
        let pos_args = resolve_call_args(ctx, scope, &callee, &formals, args);
        if pos_args.len() < m.params.len() {
            let mut slots: Vec<Option<TypedExpr>> = pos_args.into_iter().map(Some).collect();
            slots.resize(m.params.len(), None);
            fill_default_arg_slots(
                ctx,
                target_mod,
                clean_receiver,
                &param_defaults(m),
                &substs.mapping,
                &mut slots,
            );
            slots
                .into_iter()
                .map_while(std::convert::identity)
                .collect()
        } else {
            pos_args
        }
    };
    scope.in_call_args = prev_call_args;
    r_args
}

/// The label of the call `expr` of the method `callee`, which must be a two-state lemma.
fn two_state_lemma_label(ctx: &mut ResolverCtx, callee: DefId, expr: &Expr) -> Option<Box<str>> {
    let Expr::Call {
        at_label: Some(label),
        ..
    } = expr
    else {
        return None;
    };
    if ctx
        .method(callee)
        .is_none_or(|m| m.kind != bayleaf_syntax::MethodKind::TwostateLemma)
    {
        ctx.error(
            label.span,
            "an @-label can only be applied to a two-state lemma",
        );
    }
    Some(label.name.as_str().into())
}

#[allow(clippy::too_many_lines)]
fn try_resolve_method_call(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    expr: &Expr,
) -> Option<ResolvedMethodCall> {
    let (callee, type_args, prefix_k, args) = extract_method_call_parts(expr)?;
    let (Expr::Call { open, .. } | Expr::PrefixCall { open, .. } | Expr::Apply { open, .. }) =
        *expr
    else {
        return None;
    };
    let (m_id, receiver, target_mod, extra_type_args) = resolve_method_callee(ctx, scope, callee)?;
    let m = MethodSig::new(ctx.method(m_id)?);
    if let Some(name) = crate::passes::expr_resolve::callee_name(callee)
        && let Some(decl) = ctx.method(m_id)
    {
        let method_name = match prefix_k {
            Some(_) => format!("{}#", decl.name),
            None => decl.name.clone(),
        };
        if let Some(message) = crate::passes::expr_resolve::wrong_type_arg_count(
            "method",
            &method_name,
            decl.type_params.len(),
            type_args.len(),
        ) {
            ctx.error(name.span, message);
        }
    }
    let rk = prefix_k.map(|k| crate::passes::expr_resolve::resolve_prefix_bound(ctx, scope, k));
    let mut targs: Vec<Ty> = if type_args.is_empty() {
        m.type_params
            .iter()
            .map(|_| ctx.unifier.fresh_proxy())
            .collect()
    } else {
        type_args
            .iter()
            .map(|t| resolve_local_type_expr(ctx, scope.mod_idx, &scope.type_params, t))
            .collect()
    };
    while targs.len() < m.type_params.len() {
        targs.push(ctx.unifier.fresh_proxy());
    }
    let clean_receiver = match receiver {
        Some(TypedExpr {
            kind: TypedExprKind::This,
            span,
            ..
        }) => {
            // A written receiver is observable to the constructor check,
            // including an explicit this on a static method.
            if matches!(callee, Expr::Member { .. })
                || ctx
                    .method(m_id)
                    .is_some_and(|decl| decl.this_param.is_some())
            {
                ctx.this_method_receivers.insert(open, span);
            }
            None
        }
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
    if let Expr::Call { span, .. } | Expr::Apply { span, .. } | Expr::PrefixCall { span, .. } = expr
    {
        let parenthesis = r_args.first().map_or_else(
            || span.end.saturating_sub(2),
            |arg| arg.span.start.saturating_sub(1),
        );
        ctx.call_positions.push((
            m_id,
            Span {
                start: parenthesis,
                ..*span
            },
        ));
    }
    let raw_rets: Vec<Ty> = substs
        .export_sig
        .as_ref()
        .map_or_else(|| m.returns.clone(), |(_, er)| er.clone());
    if type_args.is_empty() {
        let tp_ids: Vec<u32> = m.type_params.iter().map(|tp| tp.id).collect();
        let param_tys: Vec<Ty> = m.params.iter().map(|p| p.ty.clone()).collect();
        targs =
            crate::passes::expr_resolve::widen_type_args(ctx, &tp_ids, &param_tys, &r_args, &targs);
        for (id, ty) in &mut substs.mapping {
            if let Some(i) = tp_ids.iter().position(|tp| tp == id) {
                *ty = targs[i].clone();
            }
        }
    }
    let sub_returns: Vec<Ty> = raw_rets
        .iter()
        .map(|r| {
            let ty = apply_method_ty_substs(ctx, r, &substs);
            ctx.unifier.resolve(&ty)
        })
        .collect();
    let owner_args = m.enclosing_datatype.map_or_else(Vec::new, |owner_id| {
        owner_type_param_ids(ctx, owner_id)
            .into_iter()
            .filter_map(|tp| substs.mapping.iter().find(|(id, _)| *id == tp))
            .map(|(_, t)| ctx.unifier.resolve(t))
            .collect()
    });
    Some(ResolvedMethodCall {
        at_label: two_state_lemma_label(ctx, m_id, expr),
        method: m_id,
        owner_args,
        has_written_types: !type_args.is_empty(),
        type_args: targs.into_iter().map(|t| ctx.unifier.resolve(&t)).collect(),
        receiver: clean_receiver,
        prefix_k: rk,
        args: r_args,
        returns: sub_returns,
        open,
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

/// Whether the resolution of `expr` cannot change the local scope. These forms only read it; all
/// other forms are treated as if they change it.
fn leaves_scope_unchanged(expr: &Expr) -> bool {
    match expr {
        Expr::Ident(_) | Expr::This(_) | Expr::TypeAppliedIdent { .. } | Expr::IntLit(..) => true,
        Expr::Paren(inner, _) => leaves_scope_unchanged(inner),
        Expr::Member { receiver, .. } => leaves_scope_unchanged(receiver),
        Expr::Index {
            receiver, indices, ..
        } => leaves_scope_unchanged(receiver) && indices.iter().all(leaves_scope_unchanged),
        _ => false,
    }
}

fn resolve_instance_method_call(
    ctx: &mut ResolverCtx,
    scope: &mut LocalScope,
    receiver: &Expr,
    method_name: &str,
) -> Option<(DefId, Option<TypedExpr>, Vec<Ty>)> {
    if !ctx.has_method_named(method_name) {
        return None;
    }
    let checkpoint = ctx.unifier.checkpoint();
    let diag_len = ctx.diagnostics.len();
    let dm_len = ctx.deferred_members.len();
    let dib_len = ctx.deferred_in_bounds.len();
    let scope_snap = (!leaves_scope_unchanged(receiver)).then(|| scope.clone());

    let rec = resolve_expr(ctx, scope, receiver, None);
    let rec_ty = ctx.unifier.resolve(&rec.ty);
    let mut visited = HashSet::new();
    if let Some((mid, type_args)) = lookup_method_on_ty(ctx, &rec_ty, method_name, &mut visited) {
        ctx.unifier.commit(checkpoint);
        Some((mid, Some(rec), type_args))
    } else {
        ctx.unifier.rollback(checkpoint);
        ctx.diagnostics.truncate(diag_len);
        ctx.deferred_members.truncate(dm_len);
        ctx.deferred_in_bounds.truncate(dib_len);
        if let Some(snap) = scope_snap {
            *scope = snap;
        }
        None
    }
}

fn lookup_method_by_owner(ctx: &ResolverCtx, owner_id: DefId, name: &str) -> Option<DefId> {
    lookup_method_in_owner(ctx, owner_id, name, &mut HashSet::new())
}

enum RevealLookup {
    Def(DefId),
    MethodError(bayleaf_core::Span),
    Missing,
    /// The target has an error, or it is in an included file.
    Reported,
}

/// The definition that `expr` names in a `reveal` or `hide`, with its `ConstRef` if it is a const.
fn resolve_reveal(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    expr: &Expr,
) -> (RevealLookup, Option<TypedExpr>) {
    let target = match expr {
        Expr::Call { callee, args, .. } | Expr::Apply { callee, args, .. } if args.is_empty() => {
            callee.as_ref()
        }
        _ => expr,
    };
    let is_value_member = match target {
        Expr::Ident(id) => {
            scope.lookup(&id.name).is_none()
                && scope
                    .enclosing_datatype
                    .and_then(|owner| owner_type_info(ctx, owner))
                    .is_some_and(|(_, ty)| {
                        crate::passes::expr_resolve::lookup_const_on_ty(ctx, &ty, &id.name)
                            .is_some()
                    })
        }
        Expr::Member { receiver, .. } => try_extract_module_path(receiver)
            .is_none_or(|p| p.first().is_some_and(|x| scope.lookup(x).is_some())),
        _ => false,
    };
    let lookup = if is_value_member {
        RevealLookup::Missing
    } else {
        resolve_reveal_target(ctx, scope, expr)
    };
    let needs_expr = match lookup {
        RevealLookup::Def(id) => ctx.const_decl(id).is_some(),
        RevealLookup::Missing => is_value_member,
        RevealLookup::MethodError(_) | RevealLookup::Reported => false,
    };
    if !needs_expr {
        return (lookup, None);
    }
    let diag_len = ctx.diagnostics.len();
    let resolved = resolve_expr(ctx, &mut scope.clone(), target, None);
    match &resolved.kind {
        TypedExprKind::ConstRef(id, ..) => (RevealLookup::Def(*id), Some(resolved)),
        TypedExprKind::FunctionCall { func, .. } => (RevealLookup::Def(*func), None),
        _ => {
            ctx.diagnostics.truncate(diag_len);
            (lookup, None)
        }
    }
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
        let Some(tm) = ctx.visible_module_path(scope.mod_idx, &segs[..segs.len() - 1]) else {
            return RevealLookup::Missing;
        };
        tm
    };
    match ctx.lookup_value_in_mod(target_mod, last) {
        Some(ValueDef::Function(fid) | ValueDef::Const(fid)) => RevealLookup::Def(fid),
        Some(ValueDef::Method(_)) => RevealLookup::MethodError(reveal_expr_span(expr)),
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

/// Whether the target of `reveal` or `hide` is a local variable or parameter.
fn is_local_reveal_target(scope: &LocalScope, target: &Expr) -> bool {
    let name = match target {
        Expr::Call { callee, .. } | Expr::Apply { callee, .. } => callee.as_ref(),
        _ => target,
    };
    matches!(name, Expr::Ident(id) if scope.lookup(&id.name).is_some())
}

/// The function or constant that a target of `reveal` or `hide` names through an object, or an
/// error if the target is something else.
fn resolve_revealed_member(
    ctx: &mut ResolverCtx,
    scope: &LocalScope,
    target: &Expr,
    not_a_function: &str,
    statement: Span,
) -> (RevealLookup, Option<TypedExpr>) {
    // Dafny forgets the name if there are parentheses after it.
    let (target, is_call) = match target {
        Expr::Call { callee, .. } | Expr::Apply { callee, .. } => (callee.as_ref(), true),
        _ => (target, false),
    };
    if ctx.included_files.contains(&statement.file.source()) {
        return (RevealLookup::Reported, None);
    }
    if !matches!(target, Expr::Ident(_) | Expr::Member { .. }) {
        ctx.error(statement, "can't use parenthesis when hiding or revealing");
        return (RevealLookup::Reported, None);
    }
    let position = reveal_expr_span(target);
    let errors = ctx.diagnostics.len();
    let resolved = resolve_expr(ctx, &mut scope.clone(), target, None);
    match &resolved.kind {
        TypedExprKind::FunctionCall { func, .. } => return (RevealLookup::Def(*func), None),
        TypedExprKind::ConstRef(constant, ..) => {
            return (RevealLookup::Def(*constant), Some(resolved));
        }
        _ if ctx.diagnostics.len() != errors => return (RevealLookup::Reported, None),
        _ => {}
    }
    if let TypedExprKind::Local(_, name) = &resolved.kind {
        let name = if is_call { "" } else { name };
        ctx.error(
            position,
            format!(
                "cannot reveal '{name}' because no revealable constant, function, assert label, or requires label in the current scope is named '{name}'"
            ),
        );
    } else {
        ctx.error(position, not_a_function);
    }
    (RevealLookup::Reported, None)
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
        Expr::Call { callee, .. } | Expr::Apply { callee, .. } => reveal_expr_span(callee),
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
    let first_warning = ctx.warnings.len();
    let mut bs = resolve_bound_vars(ctx, scope, guard_vars);
    // Dafny resolves the variables of a binding guard two times: for the guard and for the branch.
    ctx.warnings.extend_from_within(first_warning..);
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
            no_auto_triggers: false,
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
    let compatible =
        matches!(rt, Ty::Object { nullable: true }) || is_assignable_subtype(program, rt, lt);
    if !compatible {
        return None;
    }
    let mut wide = lt.clone();
    match &mut wide {
        Ty::Class { nullable, .. }
        | Ty::Trait { nullable, .. }
        | Ty::Array { nullable, .. }
        | Ty::Object { nullable }
            if !*nullable =>
        {
            *nullable = true;
        }
        _ => return None,
    }
    Some(wide)
}

/// The type of a value for a variable of type `first`. A `null` in a tuple has the class of its
/// element in `first`.
fn with_known_nulls(ctx: &ResolverCtx, first: &Ty, value: &TypedExpr) -> Ty {
    match (&value.kind, first.unwrap_subset_base()) {
        (TypedExprKind::Tuple(elems), Ty::Tuple(types)) if elems.len() == types.len() => Ty::Tuple(
            (elems.iter().zip(types))
                .map(|(elem, ty)| with_known_nulls(ctx, ty, elem))
                .collect(),
        ),
        // The verifier rejects `null` if the class does not have it.
        (TypedExprKind::Null, _) if is_reference(first) => first.clone(),
        _ => resolve_failed_ty(&ctx.unifier, &value.ty),
    }
}

/// Gives a local without a declared type the more general arrow type if it is assigned a function
/// with a precondition or with read effects.
fn widen_arrow_local(
    ctx: &ResolverCtx,
    scope: &mut LocalScope,
    lhs: &mut TypedAssignLhs,
    rhs: &TypedAssignRhs,
) {
    let (TypedAssignLhs::Local(lid, _, lhs_ty, _), TypedAssignRhs::Expr(e)) = (lhs, rhs) else {
        return;
    };
    if !scope.unannotated_locals.contains(lid) {
        return;
    }
    let mut wide = ctx.unifier.resolve(lhs_ty);
    let rt = ctx.unifier.resolve(&e.ty);
    let (
        Ty::Arrow { kind, params, .. },
        Ty::Arrow {
            kind: rhs_kind,
            params: rhs_params,
            ..
        },
    ) = (&mut wide, rt.unwrap_subset_base())
    else {
        return;
    };
    let more_general = arrow_generality(*rhs_kind) > arrow_generality(*kind);
    if params.len() != rhs_params.len() || !more_general {
        return;
    }
    *kind = *rhs_kind;
    update_widened_local_binding(scope, *lid, &wide);
    *lhs_ty = wide;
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
