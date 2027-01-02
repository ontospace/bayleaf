use std::collections::{HashMap, HashSet};

use bayleaf_core::Span;
use bayleaf_resolve::visitor::{method_contains_hide, statements_contain_hide};
use bayleaf_resolve::{
    AssumeOrigin, DatatypeHir, DefId, LocalId, NEXT_STMT_PROOF, REVEAL_SCOPE_END,
    REVEAL_SCOPE_START, ResolvedProgram, SpecClauseHir, SpecKind, Ty, TypedAssignLhs,
    TypedAssignRhs, TypedCalcLine, TypedDecreases, TypedExpr, TypedExprKind, TypedMatchCaseStmt,
    TypedPattern, TypedStmt, TypedStmtKind, TypedVarInit, VarDeclHir,
};
use bayleaf_syntax::{BinOp, ForDir, FunctionKind, MethodKind, QuantKind, UnOp};

use crate::induction::{
    bin, expr_mentions_any_local, for_each_child_mut, ghost_var, is_codatatype_ty, local_ref,
    subst_locals_with_this,
};

type LemmaEnsuresEntry = (
    MethodKind,
    Vec<u32>,
    Option<LocalId>,
    Vec<LocalId>,
    Vec<TypedExpr>,
);

struct DesugarCtx<'a> {
    datatypes: &'a [DatatypeHir],
    inferred_binder_types: &'a HashMap<LocalId, Ty>,
    codatatypes: HashSet<DefId>,
    greatest_preds: HashSet<DefId>,
    lemma_ensures: HashMap<DefId, LemmaEnsuresEntry>,
    next_temp_id: &'a mut u32,
    /// Whether the statement is the last one of the body, or the last one of a statement that is.
    /// `None` in a body without a `hide` statement.
    ///
    /// The blocks of a statement are scopes for `hide` and `reveal`. As in Dafny, those of the last
    /// statement are not: what they show is also visible in the postconditions.
    is_last: Option<bool>,
}

impl DesugarCtx<'_> {
    /// Makes the statements after the first `start` ones a scope for `hide` and `reveal`.
    fn add_reveal_scope(&self, stmts: &mut Vec<TypedStmt>, start: usize, span: Span) {
        if self.is_last != Some(false) {
            return;
        }
        let marker = |label: &str| TypedStmt {
            kind: TypedStmtKind::Reveal {
                targets: Vec::new(),
                consts: Vec::new(),
                labels: vec![label.to_owned()],
            },
            span,
        };
        stmts.insert(start, marker(REVEAL_SCOPE_START));
        stmts.push(marker(REVEAL_SCOPE_END));
    }

    fn fresh_local(&mut self, prefix: &str, ty: Ty, span: Span) -> VarDeclHir {
        let id = LocalId(*self.next_temp_id);
        *self.next_temp_id = self.next_temp_id.saturating_add(1);
        ghost_var(id, format!("{prefix}_{}", id.0), ty, span)
    }
}

fn bool_lit(value: bool, span: Span) -> TypedExpr {
    TypedExpr {
        kind: TypedExprKind::BoolLit(value),
        ty: Ty::Bool,
        span,
    }
}

fn assert_stmt(expr: TypedExpr, span: Span, error_message: Option<&str>) -> TypedStmt {
    TypedStmt {
        kind: TypedStmtKind::Assert {
            label: None,
            expr,
            by_block: None,
            is_split_here: false,
            is_focus: false,
            is_calc_step: false,
            is_contradiction: false,
            from_by_block: false,
            error_message: error_message.map(str::to_owned),
        },
        span,
    }
}

fn assume_stmt(expr: TypedExpr, span: Span) -> TypedStmt {
    TypedStmt {
        kind: TypedStmtKind::Assume {
            expr,
            assume_wf: false,
            origin: AssumeOrigin::Synthetic,
        },
        span,
    }
}

/// `if * { stmts; assume false; }`: checks `stmts` without leaking their facts.
fn isolated_branch(mut stmts: Vec<TypedStmt>, span: Span) -> TypedStmt {
    stmts.push(assume_stmt(bool_lit(false, span), span));
    TypedStmt {
        kind: TypedStmtKind::If {
            cond: None,
            then_branch: stmts,
            else_branch: None,
        },
        span,
    }
}

#[allow(clippy::too_many_lines)]
pub(crate) fn desugar_program_with_id(prog: &mut ResolvedProgram, next_temp_id: &mut u32) {
    let datatypes = prog.datatypes.clone();
    let lemma_ensures: HashMap<DefId, LemmaEnsuresEntry> = prog
        .methods
        .iter()
        .filter(|m| {
            matches!(
                m.kind,
                MethodKind::Lemma
                    | MethodKind::LeastLemma
                    | MethodKind::GreatestLemma
                    | MethodKind::TwostateLemma
            ) && !m.ensures.is_empty()
        })
        .map(|m| {
            (
                m.id,
                (
                    m.kind,
                    m.type_params.iter().map(|tp| tp.id).collect(),
                    m.this_param.as_ref().map(|tp| tp.id),
                    m.params.iter().map(|p| p.id).collect(),
                    m.ensures.iter().map(|e| e.expr.clone()).collect(),
                ),
            )
        })
        .collect();
    let codatatypes: HashSet<DefId> = prog
        .datatypes
        .iter()
        .filter(|d| d.is_codatatype)
        .map(|d| d.id)
        .collect();
    let greatest_preds: HashSet<DefId> = prog
        .functions
        .iter()
        .filter(|f| f.kind == FunctionKind::GreatestPredicate)
        .map(|f| f.id)
        .collect();
    let mut ctx = DesugarCtx {
        datatypes: &datatypes,
        inferred_binder_types: &prog.inferred_binder_types,
        codatatypes,
        greatest_preds,
        lemma_ensures,
        next_temp_id,
        is_last: None,
    };

    for dt in &mut prog.datatypes {
        for ctor in &mut dt.ctors {
            for field in &mut ctor.params {
                if let Some(def) = &mut field.default {
                    desugar_expr(&mut ctx, def);
                }
            }
        }
    }
    for sub in &mut prog.subsets {
        desugar_var_decl(&mut ctx, &mut sub.binder);
        desugar_expr(&mut ctx, &mut sub.constraint);
        if let Some(w) = sub.witness.expr_mut() {
            desugar_expr(&mut ctx, w);
        }
    }
    for nt in &mut prog.newtypes {
        if let Some(binder) = &mut nt.binder {
            desugar_var_decl(&mut ctx, binder);
        }
        if let Some(constraint) = &mut nt.constraint {
            desugar_expr(&mut ctx, constraint);
        }
        if let Some(w) = nt.witness.expr_mut() {
            desugar_expr(&mut ctx, w);
        }
    }
    for c in &mut prog.consts {
        if let Some(init) = &mut c.init {
            desugar_expr(&mut ctx, init);
        }
    }
    for f in &mut prog.functions {
        if let Some(this_p) = &mut f.this_param {
            desugar_var_decl(&mut ctx, this_p);
        }
        for p in &mut f.params {
            desugar_var_decl(&mut ctx, p);
        }
        if let Some(ret) = &mut f.return_var {
            desugar_var_decl(&mut ctx, ret);
        }
        for req in &mut f.requires {
            desugar_expr(&mut ctx, &mut req.expr);
        }
        for ens in &mut f.ensures {
            desugar_expr(&mut ctx, &mut ens.expr);
        }
        for r in &mut f.reads {
            desugar_expr(&mut ctx, r);
        }
        for d in &mut f.decreases {
            if let TypedDecreases::Expr(e) = d {
                desugar_expr(&mut ctx, e);
            }
        }
        if let Some(body) = &mut f.body {
            desugar_expr(&mut ctx, body);
        }
        if let Some(stmts) = &mut f.by_method {
            ctx.is_last = statements_contain_hide(stmts).then_some(true);
            desugar_stmt_list(&mut ctx, stmts);
            ctx.is_last = None;
        }
    }
    for m in &mut prog.methods {
        if let Some(this_p) = &mut m.this_param {
            desugar_var_decl(&mut ctx, this_p);
        }
        for p in &mut m.params {
            desugar_var_decl(&mut ctx, p);
        }
        for r in &mut m.returns {
            desugar_var_decl(&mut ctx, r);
        }
        for req in &mut m.requires {
            desugar_expr(&mut ctx, &mut req.expr);
        }
        for ens in &mut m.ensures {
            desugar_expr(&mut ctx, &mut ens.expr);
        }
        for r in &mut m.reads {
            desugar_expr(&mut ctx, r);
        }
        for md in &mut m.modifies {
            desugar_expr(&mut ctx, md);
        }
        for d in &mut m.decreases {
            if let TypedDecreases::Expr(e) = d {
                desugar_expr(&mut ctx, e);
            }
        }
        let contains_hide = method_contains_hide(m);
        if let Some(body) = &mut m.body {
            ctx.is_last = contains_hide.then_some(true);
            desugar_stmt_list(&mut ctx, body);
            ctx.is_last = None;
        }
    }
    for cls in &mut prog.classes {
        if let Some(body) = &mut cls.iterator_body {
            ctx.is_last = statements_contain_hide(body).then_some(true);
            desugar_stmt_list(&mut ctx, body);
            ctx.is_last = None;
        }
    }
}

fn desugar_var_decl(ctx: &mut DesugarCtx<'_>, v: &mut VarDeclHir) {
    // Use the scope of the inferred pre-type for both the quantified
    // proposition and the well-formedness of expressions in its body.
    if let Some(ty) = ctx.inferred_binder_types.get(&v.id) {
        v.ty.clone_from(ty);
    }
    if let Some(def) = &mut v.default {
        desugar_expr(ctx, def);
    }
}

fn desugar_pattern(ctx: &mut DesugarCtx<'_>, pat: &mut TypedPattern) {
    match pat {
        TypedPattern::Wildcard(..) => {}
        TypedPattern::Var(v) => desugar_var_decl(ctx, v),
        TypedPattern::Lit(e) => desugar_expr(ctx, e),
        TypedPattern::Ctor { args, .. } | TypedPattern::Tuple { elems: args, .. } => {
            for a in args {
                desugar_pattern(ctx, a);
            }
        }
        TypedPattern::Or { left, right, .. } => {
            desugar_pattern(ctx, left);
            desugar_pattern(ctx, right);
        }
    }
}

fn desugar_assign_lhs(ctx: &mut DesugarCtx<'_>, lhs: &mut TypedAssignLhs) {
    match lhs {
        TypedAssignLhs::Local(..) => {}
        TypedAssignLhs::Field { receiver, .. } => desugar_expr(ctx, receiver),
        TypedAssignLhs::Index {
            receiver, indices, ..
        } => {
            desugar_expr(ctx, receiver);
            for i in indices {
                desugar_expr(ctx, i);
            }
        }
    }
}

#[allow(clippy::too_many_lines)]
fn desugar_expr(ctx: &mut DesugarCtx<'_>, expr: &mut TypedExpr) {
    let sp = expr.span;
    match &mut expr.kind {
        TypedExprKind::Local(id, _) => {
            if let Some(ty) = ctx.inferred_binder_types.get(id) {
                expr.ty.clone_from(ty);
            }
        }
        TypedExprKind::ChainedRel { first, ops } => {
            desugar_expr(ctx, first);
            for (_, r) in ops.iter_mut() {
                desugar_expr(ctx, r);
            }
            if let Some((first_op, first_rhs)) = ops.first() {
                let mut prev = first_rhs.clone();
                let mut acc = bin(
                    *first_op,
                    (**first).clone(),
                    first_rhs.clone(),
                    Ty::Bool,
                    first.span.merge(first_rhs.span),
                );
                for (op, rhs) in ops.iter().skip(1) {
                    let link = prev.span.merge(rhs.span);
                    let cmp = bin(*op, prev, rhs.clone(), Ty::Bool, link);
                    acc = bin(BinOp::And, acc, cmp, Ty::Bool, sp);
                    prev = rhs.clone();
                }
                *expr = acc;
            }
        }
        TypedExprKind::SetComprehension {
            binders,
            range,
            term,
            map_val,
            triggers,
            ..
        } => {
            for b in binders {
                desugar_var_decl(ctx, b);
            }
            if let Some(r) = range {
                desugar_expr(ctx, r);
            }
            if let Some(t) = term {
                desugar_expr(ctx, t);
            }
            if let Some(v) = map_val {
                desugar_expr(ctx, v);
            }
            for tg in triggers {
                for t in tg {
                    desugar_expr(ctx, t);
                }
            }
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for v in vars {
                desugar_var_decl(ctx, v);
            }
            for r in rhs {
                desugar_expr(ctx, r);
            }
            desugar_expr(ctx, body);
        }
        TypedExprKind::Match { scrutinee, cases } => {
            desugar_expr(ctx, scrutinee);
            for c in cases.iter_mut() {
                desugar_pattern(ctx, &mut c.pattern);
                desugar_expr(ctx, &mut c.body);
            }
            if let [c] = cases.as_mut_slice() {
                match &c.pattern {
                    TypedPattern::Wildcard(..) => {
                        *expr = c.body.clone();
                        return;
                    }
                    TypedPattern::Var(v) => use_at_binding(scrutinee, v),
                    _ => {}
                }
            }
            let out_ty = expr.ty.clone();
            let tmp = ctx.fresh_local("_scrut", scrutinee.ty.clone(), sp);
            let tmp_ref = local_ref(&tmp, sp);
            let case_pats: Vec<&TypedPattern> = cases.iter().map(|c| &c.pattern).collect();
            let exhaustive = !cases.is_empty()
                && match_is_syntactically_exhaustive(&scrutinee.ty, &case_pats, ctx.datatypes);
            let mut chain: Option<TypedExpr> = (!exhaustive).then(|| TypedExpr {
                kind: TypedExprKind::Unreachable,
                ty: out_ty.clone(),
                span: sp,
            });
            for c in cases.iter().rev() {
                let (cond, bindings) = compile_pattern(&tmp_ref, &c.pattern, ctx.datatypes);
                let mut body = c.body.clone();
                if !bindings.is_empty() {
                    let vars: Vec<VarDeclHir> = bindings.iter().map(|(v, _)| v.clone()).collect();
                    let rhs: Vec<TypedExpr> = bindings.into_iter().map(|(_, e)| e).collect();
                    body = TypedExpr {
                        kind: TypedExprKind::Let {
                            is_ghost: true,
                            vars,
                            is_such_that: false,
                            rhs,
                            body: Box::new(body),
                        },
                        ty: out_ty.clone(),
                        span: c.span,
                    };
                }
                chain = Some(match chain {
                    None => body,
                    Some(else_e) => TypedExpr {
                        kind: TypedExprKind::If {
                            cond: Box::new(cond),
                            then_branch: Box::new(body),
                            else_branch: Box::new(else_e),
                        },
                        ty: out_ty.clone(),
                        span: c.span,
                    },
                });
            }
            let inner = chain.unwrap_or_else(|| TypedExpr {
                kind: TypedExprKind::Error,
                ty: out_ty.clone(),
                span: sp,
            });
            *expr = TypedExpr {
                kind: TypedExprKind::Let {
                    is_ghost: true,
                    vars: vec![tmp],
                    is_such_that: false,
                    rhs: vec![(**scrutinee).clone()],
                    body: Box::new(inner),
                },
                ty: out_ty,
                span: sp,
            };
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            triggers,
            ..
        } => {
            for b in binders {
                desugar_var_decl(ctx, b);
            }
            if let Some(r) = range {
                desugar_expr(ctx, r);
            }
            desugar_expr(ctx, body);
            for tg in triggers {
                for t in tg {
                    desugar_expr(ctx, t);
                }
            }
        }
        TypedExprKind::Lambda {
            params,
            requires,
            reads,
            body,
            ..
        } => {
            for p in params {
                desugar_var_decl(ctx, p);
            }
            for r in requires {
                desugar_expr(ctx, r);
            }
            for r in reads {
                desugar_expr(ctx, r);
            }
            desugar_expr(ctx, body);
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            desugar_stmt(ctx, stmt);
            desugar_expr(ctx, inner);
        }
        _ => for_each_child_mut(expr, &mut |c| desugar_expr(ctx, c)),
    }
}

fn pat_is_irrefutable(pat: &TypedPattern) -> bool {
    match pat {
        TypedPattern::Wildcard(..) | TypedPattern::Var(..) => true,
        TypedPattern::Tuple { elems, .. } => elems.iter().all(pat_is_irrefutable),
        TypedPattern::Or { left, right, .. } => {
            pat_is_irrefutable(left) || pat_is_irrefutable(right)
        }
        TypedPattern::Lit(..) | TypedPattern::Ctor { .. } => false,
    }
}

/// Which cases are blocks after Dafny divides a `match` statement: not the cases of a constructor,
/// but those of an `if` statement, which it makes for the literals.
fn cases_that_are_blocks(cases: &[TypedMatchCaseStmt]) -> Vec<bool> {
    let has_ctor = |c: &TypedMatchCaseStmt| !head_ctors(&c.pattern).is_empty();
    if !cases.iter().any(has_ctor) {
        return vec![true; cases.len()];
    }
    let with_literal: Vec<_> = (cases.iter().filter(|c| has_literal(&c.pattern)))
        .flat_map(|c| head_ctors(&c.pattern))
        .collect();
    let is_block = |c: &TypedMatchCaseStmt| {
        let ctors = head_ctors(&c.pattern);
        ctors.iter().any(|ctor| with_literal.contains(ctor))
    };
    cases.iter().map(is_block).collect()
}

/// The constructors that `pat` tests first. A tuple has only one, with the number 0.
fn head_ctors(pat: &TypedPattern) -> Vec<usize> {
    match pat {
        TypedPattern::Ctor { ctor_idx, .. } => vec![*ctor_idx],
        TypedPattern::Tuple { .. } => vec![0],
        TypedPattern::Or { left, right, .. } => {
            let mut ctors = head_ctors(left);
            ctors.extend(head_ctors(right));
            ctors
        }
        TypedPattern::Wildcard(..) | TypedPattern::Var(..) | TypedPattern::Lit(..) => Vec::new(),
    }
}

fn has_literal(pat: &TypedPattern) -> bool {
    match pat {
        TypedPattern::Lit(..) => true,
        TypedPattern::Ctor { args: parts, .. } | TypedPattern::Tuple { elems: parts, .. } => {
            parts.iter().any(has_literal)
        }
        TypedPattern::Or { left, right, .. } => has_literal(left) || has_literal(right),
        TypedPattern::Wildcard(..) | TypedPattern::Var(..) => false,
    }
}

fn collect_covered_ctors(pat: &TypedPattern, dt_id: DefId, covered: &mut Vec<usize>) {
    match pat {
        TypedPattern::Ctor {
            datatype,
            ctor_idx,
            args,
            ..
        } if *datatype == dt_id && args.iter().all(pat_is_irrefutable) => {
            covered.push(*ctor_idx);
        }
        TypedPattern::Or { left, right, .. } => {
            collect_covered_ctors(left, dt_id, covered);
            collect_covered_ctors(right, dt_id, covered);
        }
        TypedPattern::Wildcard(..)
        | TypedPattern::Var(..)
        | TypedPattern::Lit(..)
        | TypedPattern::Ctor { .. }
        | TypedPattern::Tuple { .. } => {}
    }
}

fn collect_covered_bools(pat: &TypedPattern, seen_true: &mut bool, seen_false: &mut bool) {
    match pat {
        TypedPattern::Lit(e) => match e.kind {
            TypedExprKind::BoolLit(true) => *seen_true = true,
            TypedExprKind::BoolLit(false) => *seen_false = true,
            _ => {}
        },
        TypedPattern::Or { left, right, .. } => {
            collect_covered_bools(left, seen_true, seen_false);
            collect_covered_bools(right, seen_true, seen_false);
        }
        TypedPattern::Wildcard(..)
        | TypedPattern::Var(..)
        | TypedPattern::Ctor { .. }
        | TypedPattern::Tuple { .. } => {}
    }
}

fn match_is_syntactically_exhaustive(
    scrut_ty: &Ty,
    cases: &[&TypedPattern],
    datatypes: &[DatatypeHir],
) -> bool {
    if cases.iter().any(|p| pat_is_irrefutable(p)) {
        return true;
    }
    match scrut_ty.unwrap_newtype_and_subset_base() {
        Ty::Datatype { id, .. } => {
            let Some(dt) = datatypes.iter().find(|d| d.id == *id) else {
                return false;
            };
            let mut covered = Vec::new();
            for p in cases {
                collect_covered_ctors(p, *id, &mut covered);
            }
            (0..dt.ctors.len()).all(|idx| covered.contains(&idx))
        }
        Ty::Bool => {
            let (mut t, mut f) = (false, false);
            for p in cases {
                collect_covered_bools(p, &mut t, &mut f);
            }
            t && f
        }
        _ => false,
    }
}

fn is_trivial_for_bound(expr: &TypedExpr, body: Option<&[TypedStmt]>) -> bool {
    match &expr.kind {
        TypedExprKind::IntLit(_) | TypedExprKind::ConstRef(_, _, None, _) => true,
        TypedExprKind::Local(id, _) => !body.is_some_and(|stmts| stmts_modify_local(stmts, *id)),
        // The variables of the bound are in the frame of a loop without a body.
        _ => body.is_none(),
    }
}

fn lhs_modifies_local(lhs: &[TypedAssignLhs], target: LocalId) -> bool {
    lhs.iter()
        .any(|l| matches!(l, TypedAssignLhs::Local(id, _, _, _) if *id == target))
}

fn stmts_modify_local(stmts: &[TypedStmt], target: LocalId) -> bool {
    stmts.iter().any(|s| stmt_modifies_local(s, target))
}

fn stmt_modifies_local(stmt: &TypedStmt, target: LocalId) -> bool {
    match &stmt.kind {
        TypedStmtKind::Block(xs) | TypedStmtKind::Opaque { body: xs, .. } => {
            stmts_modify_local(xs, target)
        }
        TypedStmtKind::Assign { lhs, .. } | TypedStmtKind::AssignSuchThat { lhs, .. } => {
            lhs_modifies_local(lhs, target)
        }
        TypedStmtKind::MethodCall { outs, .. } => lhs_modifies_local(outs, target),
        TypedStmtKind::If {
            then_branch,
            else_branch,
            ..
        } => {
            stmts_modify_local(then_branch, target)
                || else_branch
                    .as_ref()
                    .is_some_and(|el| stmt_modifies_local(el, target))
        }
        TypedStmtKind::IfCase { cases } => {
            cases.iter().any(|(_, b, _)| stmts_modify_local(b, target))
        }
        TypedStmtKind::While { body, .. } | TypedStmtKind::For { body, .. } => {
            body.as_ref().is_some_and(|b| stmts_modify_local(b, target))
        }
        TypedStmtKind::Match { cases, .. } => {
            cases.iter().any(|c| stmts_modify_local(&c.body, target))
        }
        TypedStmtKind::Assert { by_block, .. } => by_block
            .as_ref()
            .is_some_and(|b| stmts_modify_local(b, target)),
        TypedStmtKind::Calc { lines, .. } => lines
            .iter()
            .any(|l| l.hints.iter().any(|h| stmts_modify_local(h, target))),
        TypedStmtKind::Forall { body, .. } => {
            body.as_ref().is_some_and(|b| stmts_modify_local(b, target))
        }
        TypedStmtKind::Label { stmt: inner, .. } => stmt_modifies_local(inner, target),
        TypedStmtKind::VarDecl { .. }
        | TypedStmtKind::ExprStmt(_)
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
        | TypedStmtKind::Yield(_) => false,
    }
}

fn desugar_stmt_list(ctx: &mut DesugarCtx<'_>, stmts: &mut [TypedStmt]) {
    let is_last = ctx.is_last;
    let mut rest = stmts;
    while let [s, next @ ..] = rest {
        // `new;` also ends a list of statements.
        let ends_list = matches!(
            next,
            [] | [
                TypedStmt {
                    kind: TypedStmtKind::ConstructorDivider,
                    ..
                },
                ..
            ]
        );
        ctx.is_last = is_last.map(|is_last| is_last && ends_list);
        desugar_stmt(ctx, s);
        rest = next;
    }
    ctx.is_last = is_last;
}

/// For the statements of a block in the source.
fn desugar_block(ctx: &mut DesugarCtx<'_>, stmts: &mut Vec<TypedStmt>, span: Span) {
    desugar_stmt_list(ctx, stmts);
    ctx.add_reveal_scope(stmts, 0, span);
}

/// Resolution also makes a block from one statement with several parts. The block then starts
/// where its parts start.
fn is_source_block(stmts: &[TypedStmt], span: Span) -> bool {
    stmts.iter().all(|s| s.span.start != span.start)
}

#[allow(clippy::too_many_lines)]
fn desugar_stmt(ctx: &mut DesugarCtx<'_>, stmt: &mut TypedStmt) {
    let sp = stmt.span;
    match &mut stmt.kind {
        TypedStmtKind::Block(xs) => {
            desugar_stmt_list(ctx, xs);
            if let [head, ..] = xs.as_slice()
                && let TypedStmtKind::Modify {
                    is_block_start: true,
                    ..
                } = head.kind
            {
                ctx.add_reveal_scope(xs, 1, sp);
            } else if is_source_block(xs, sp) {
                ctx.add_reveal_scope(xs, 0, sp);
            }
        }
        TypedStmtKind::VarDecl { vars, init } => {
            for v in vars {
                desugar_var_decl(ctx, v);
            }
            match init {
                Some(TypedVarInit::Assign(rs)) => {
                    for r in rs {
                        if let TypedAssignRhs::Expr(e) = r {
                            desugar_expr(ctx, e);
                        }
                    }
                }
                Some(TypedVarInit::SuchThat { predicate: e, .. }) => desugar_expr(ctx, e),
                None => {}
            }
        }
        TypedStmtKind::Assign { lhs, rhs } => {
            for l in lhs {
                desugar_assign_lhs(ctx, l);
            }
            for r in rhs {
                if let TypedAssignRhs::Expr(e) = r {
                    desugar_expr(ctx, e);
                }
            }
        }
        TypedStmtKind::AssignSuchThat { lhs, predicate } => {
            for l in lhs {
                desugar_assign_lhs(ctx, l);
            }
            desugar_expr(ctx, predicate);
        }
        TypedStmtKind::MethodCall {
            receiver,
            prefix_k,
            args,
            outs,
            by_block,
            ..
        } => {
            if let Some(k) = prefix_k {
                desugar_expr(ctx, k);
            }
            if let Some(r) = receiver {
                desugar_expr(ctx, r);
            }
            for a in args {
                desugar_expr(ctx, a);
            }
            for o in outs {
                desugar_assign_lhs(ctx, o);
            }
            if let Some(blk) = by_block {
                desugar_stmt_list(ctx, blk);
            }
        }
        TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e, .. }
        | TypedStmtKind::AssumeWf { expr: e } => desugar_expr(ctx, e),
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                desugar_expr(ctx, c);
            }
            desugar_block(ctx, then_branch, sp);
            if let Some(el) = else_branch {
                let is_block = matches!(el.kind, TypedStmtKind::Block(_));
                desugar_stmt(ctx, el);
                if !is_block && ctx.is_last == Some(false) {
                    let span = el.span;
                    let mut stmts = vec![std::mem::replace(
                        &mut **el,
                        assume_stmt(bool_lit(true, span), span),
                    )];
                    ctx.add_reveal_scope(&mut stmts, 0, span);
                    el.kind = TypedStmtKind::Block(stmts);
                }
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                desugar_expr(ctx, g);
                desugar_block(ctx, b, sp);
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
                desugar_expr(ctx, c);
            }
            for i in invariants {
                desugar_expr(ctx, &mut i.expr);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    desugar_expr(ctx, e);
                }
            }
            for m in modifies {
                desugar_expr(ctx, m);
            }
            if let Some(b) = body {
                // The body of `while { case .. }` is one statement with the position of the loop.
                let has_block = is_source_block(b, sp);
                desugar_stmt_list(ctx, b);
                if has_block {
                    ctx.add_reveal_scope(b, 0, sp);
                }
            }
        }
        TypedStmtKind::For {
            var,
            start,
            dir,
            end,
            invariants,
            decreases,
            modifies,
            body,
        } => {
            desugar_var_decl(ctx, var);
            desugar_expr(ctx, start);
            if let Some(e) = end {
                desugar_expr(ctx, e);
            }
            for i in invariants.iter_mut() {
                desugar_expr(ctx, &mut i.expr);
            }
            for d in decreases.iter_mut() {
                if let TypedDecreases::Expr(e) = d {
                    desugar_expr(ctx, e);
                }
            }
            for m in modifies.iter_mut() {
                desugar_expr(ctx, m);
            }
            if let Some(b) = body {
                desugar_block(ctx, b, sp);
            }

            let var_ref = local_ref(var, var.span);
            let one_ty = var.ty.unwrap_subset_base().clone();
            let one = TypedExpr {
                kind: TypedExprKind::IntLit("1".to_owned()),
                ty: one_ty,
                span: sp,
            };
            let dec_ty = match var.ty.unwrap_newtype_and_subset_base() {
                Ty::BitVec(w) if *w > 0 => var.ty.unwrap_subset_base().clone(),
                _ if matches!(var.ty.unwrap_subset_base(), Ty::Newtype { .. }) => {
                    var.ty.unwrap_subset_base().clone()
                }
                _ => Ty::Int,
            };

            let mut block_stmts = Vec::new();
            if let Some(end_e) = end {
                let (left, right) = if *dir == ForDir::To {
                    (start.clone(), end_e.clone())
                } else {
                    (end_e.clone(), start.clone())
                };
                let in_order = bin(BinOp::Le, left, right, Ty::Bool, end_e.span);
                block_stmts.push(assert_stmt(in_order, end_e.span, None));
            }
            block_stmts.push(TypedStmt {
                kind: TypedStmtKind::VarDecl {
                    vars: vec![var.clone()],
                    init: Some(TypedVarInit::Assign(vec![TypedAssignRhs::Expr(
                        start.clone(),
                    )])),
                },
                span: sp,
            });

            let bound_end = end.clone().map(|end_expr| {
                if is_trivial_for_bound(&end_expr, body.as_deref()) {
                    end_expr
                } else {
                    let end_var = ctx.fresh_local("_for_end", end_expr.ty.clone(), end_expr.span);
                    let end_ref = local_ref(&end_var, end_expr.span);
                    block_stmts.push(TypedStmt {
                        kind: TypedStmtKind::VarDecl {
                            vars: vec![end_var],
                            init: Some(TypedVarInit::Assign(vec![TypedAssignRhs::Expr(end_expr)])),
                        },
                        span: sp,
                    });
                    end_ref
                }
            });

            let dir_val = *dir;
            let (step_op, cond_expr, bounds_inv, default_dec) = match (dir_val, bound_end) {
                (ForDir::To, Some(hi)) => {
                    let cond = bin(BinOp::Lt, var_ref.clone(), hi.clone(), Ty::Bool, sp);
                    let ge_start = bin(BinOp::Le, start.clone(), var_ref.clone(), Ty::Bool, sp);
                    let le_end = bin(BinOp::Le, var_ref.clone(), hi.clone(), Ty::Bool, sp);
                    let start_le_end = bin(BinOp::Le, start.clone(), hi.clone(), Ty::Bool, sp);
                    let bound = bin(
                        BinOp::Implies,
                        start_le_end,
                        bin(BinOp::And, ge_start, le_end, Ty::Bool, sp),
                        Ty::Bool,
                        sp,
                    );
                    let dec = bin(BinOp::Sub, hi, var_ref.clone(), dec_ty, sp);
                    (BinOp::Add, Some(cond), Some(bound), Some(dec))
                }
                (ForDir::Downto, Some(lo)) => {
                    let cond = bin(BinOp::Gt, var_ref.clone(), lo.clone(), Ty::Bool, sp);
                    let ge_lo = bin(BinOp::Le, lo.clone(), var_ref.clone(), Ty::Bool, sp);
                    let le_start = bin(BinOp::Le, var_ref.clone(), start.clone(), Ty::Bool, sp);
                    let lo_le_start = bin(BinOp::Le, lo.clone(), start.clone(), Ty::Bool, sp);
                    let bound = bin(
                        BinOp::Implies,
                        lo_le_start,
                        bin(BinOp::And, ge_lo, le_start, Ty::Bool, sp),
                        Ty::Bool,
                        sp,
                    );
                    let dec = bin(BinOp::Sub, var_ref.clone(), lo, dec_ty, sp);
                    (BinOp::Sub, Some(cond), Some(bound), Some(dec))
                }
                (dir_kind, None) => {
                    let op = if dir_kind == ForDir::To {
                        BinOp::Add
                    } else {
                        BinOp::Sub
                    };
                    // Only `break` ends such a loop.
                    let always = TypedExpr {
                        kind: TypedExprKind::BoolLit(true),
                        ty: Ty::Bool,
                        span: sp,
                    };
                    (op, Some(always), None, None)
                }
            };

            let mut all_invs = Vec::new();
            if let Some(b) = bounds_inv {
                all_invs.push(SpecClauseHir {
                    error_message: None,
                    kind: SpecKind::Invariant,
                    is_free: false,
                    label: None,
                    expr: b,
                    span: sp,
                });
            }
            all_invs.extend(invariants.clone());
            let all_decs = if decreases.is_empty() {
                default_dec.map_or_default(|e| vec![TypedDecreases::Expr(e)])
            } else {
                decreases.clone()
            };
            let loop_body = body.clone().map(|mut stmts| {
                let step_stmt = TypedStmt {
                    kind: TypedStmtKind::Assign {
                        lhs: vec![TypedAssignLhs::Local(
                            var.id,
                            var.name.clone(),
                            var.ty.clone(),
                            var.span,
                        )],
                        rhs: vec![TypedAssignRhs::Expr(bin(
                            step_op,
                            var_ref,
                            one,
                            var.ty.clone(),
                            sp,
                        ))],
                    },
                    span: sp,
                };
                if dir_val == ForDir::Downto {
                    stmts.insert(0, step_stmt);
                } else {
                    stmts.push(step_stmt);
                }
                stmts
            });

            block_stmts.push(TypedStmt {
                kind: TypedStmtKind::While {
                    cond: cond_expr,
                    invariants: all_invs,
                    decreases: all_decs,
                    modifies: modifies.clone(),
                    body: loop_body,
                },
                span: sp,
            });

            *stmt = TypedStmt {
                kind: TypedStmtKind::Block(block_stmts),
                span: sp,
            };
        }
        TypedStmtKind::Match { scrutinee, cases } => {
            desugar_expr(ctx, scrutinee);
            for c in cases.iter_mut() {
                desugar_pattern(ctx, &mut c.pattern);
                desugar_stmt_list(ctx, &mut c.body);
            }
            if ctx.is_last == Some(false) {
                let is_block = cases_that_are_blocks(cases);
                for (c, _) in cases.iter_mut().zip(is_block).filter(|(_, block)| *block) {
                    ctx.add_reveal_scope(&mut c.body, 0, c.span);
                }
            }
            if let [c] = cases.as_mut_slice() {
                let uses_value = match &c.pattern {
                    TypedPattern::Wildcard(..) => false,
                    TypedPattern::Var(v) => {
                        use_at_binding(scrutinee, v);
                        !c.body.is_empty()
                    }
                    _ => true,
                };
                if !uses_value {
                    stmt.kind = TypedStmtKind::Block(std::mem::take(&mut c.body));
                    return;
                }
            }
            let tmp = ctx.fresh_local("_scrut", scrutinee.ty.clone(), sp);
            let tmp_ref = local_ref(&tmp, sp);
            let case_pats: Vec<&TypedPattern> = cases.iter().map(|c| &c.pattern).collect();
            let exhaustive = !cases.is_empty()
                && match_is_syntactically_exhaustive(&scrutinee.ty, &case_pats, ctx.datatypes);
            let mut chain: Option<TypedStmt> =
                (!exhaustive).then(|| assert_stmt(bool_lit(false, sp), sp, None));
            for c in cases.iter().rev() {
                let (cond, bindings) = compile_pattern(&tmp_ref, &c.pattern, ctx.datatypes);
                let mut branch_stmts = Vec::new();
                if !bindings.is_empty() {
                    let vars: Vec<VarDeclHir> = bindings.iter().map(|(v, _)| v.clone()).collect();
                    let rhs: Vec<TypedAssignRhs> = bindings
                        .into_iter()
                        .map(|(_, e)| TypedAssignRhs::Expr(e))
                        .collect();
                    branch_stmts.push(TypedStmt {
                        kind: TypedStmtKind::VarDecl {
                            vars,
                            init: Some(TypedVarInit::Assign(rhs)),
                        },
                        span: c.span,
                    });
                }
                branch_stmts.extend(c.body.clone());
                chain = Some(match chain {
                    None => TypedStmt {
                        kind: TypedStmtKind::Block(branch_stmts),
                        span: c.span,
                    },
                    Some(else_s) => TypedStmt {
                        kind: TypedStmtKind::If {
                            cond: Some(cond),
                            then_branch: branch_stmts,
                            else_branch: Some(Box::new(else_s)),
                        },
                        span: c.span,
                    },
                });
            }
            let mut block = vec![TypedStmt {
                kind: TypedStmtKind::VarDecl {
                    vars: vec![tmp],
                    init: Some(TypedVarInit::Assign(vec![TypedAssignRhs::Expr(
                        scrutinee.clone(),
                    )])),
                },
                span: sp,
            }];
            if let Some(ch) = chain {
                block.push(ch);
            }
            *stmt = TypedStmt {
                kind: TypedStmtKind::Block(block),
                span: sp,
            };
        }
        TypedStmtKind::Assert {
            label,
            expr: inner,
            by_block,
            error_message,
            is_contradiction,
            ..
        } => {
            desugar_expr(ctx, inner);
            if let Some(blk) = by_block {
                desugar_stmt_list(ctx, blk);
                if label.as_deref() == Some(NEXT_STMT_PROOF) {
                    return;
                }
                let mut check_branch = blk.clone();
                check_branch.push(TypedStmt {
                    kind: TypedStmtKind::Assert {
                        label: label.clone(),
                        expr: inner.clone(),
                        by_block: None,
                        is_split_here: false,
                        is_focus: false,
                        is_calc_step: false,
                        is_contradiction: *is_contradiction,
                        from_by_block: true,
                        error_message: error_message.clone(),
                    },
                    span: sp,
                });
                let mut proved = TypedStmt {
                    kind: TypedStmtKind::Assume {
                        expr: inner.clone(),
                        assume_wf: false,
                        origin: AssumeOrigin::AssumedAssert,
                    },
                    span: sp,
                };
                if label.is_some() {
                    proved.kind = TypedStmtKind::Assert {
                        label: label.clone(),
                        expr: inner.clone(),
                        by_block: Some(Vec::new()),
                        is_split_here: false,
                        is_focus: false,
                        is_calc_step: false,
                        is_contradiction: *is_contradiction,
                        from_by_block: true,
                        error_message: error_message.clone(),
                    };
                }
                *stmt = TypedStmt {
                    kind: TypedStmtKind::Block(vec![isolated_branch(check_branch, sp), proved]),
                    span: sp,
                };
            }
        }
        TypedStmtKind::Expect { expr: inner, msg } => {
            desugar_expr(ctx, inner);
            if let Some(m) = msg {
                desugar_expr(ctx, m);
            }
        }
        TypedStmtKind::Calc {
            default_op,
            default_op_k,
            lines,
        } => {
            if let Some(dk) = default_op_k {
                desugar_expr(ctx, dk);
            }
            let is_last = ctx.is_last;
            for l in lines.iter_mut() {
                desugar_expr(ctx, &mut l.expr);
                if let Some(lk) = &mut l.op_k {
                    desugar_expr(ctx, lk);
                }
                let hint_count = l.hints.len();
                for (i, h) in l.hints.iter_mut().enumerate() {
                    ctx.is_last = is_last.map(|is_last| is_last && i + 1 == hint_count);
                    desugar_block(ctx, h, sp);
                }
                ctx.is_last = is_last;
            }
            let mut stmts = Vec::new();
            for idx in 0..lines.len().saturating_sub(1) {
                let op = lines[idx].op.unwrap_or(*default_op);
                let step_k = calc_line_k(&lines[idx], default_op_k.as_ref()).cloned();
                let mut check_branch = Vec::new();
                let step_expr = if op == BinOp::Implies {
                    check_branch.push(TypedStmt {
                        kind: TypedStmtKind::Assume {
                            expr: lines[idx].expr.clone(),
                            assume_wf: true,
                            origin: AssumeOrigin::Synthetic,
                        },
                        span: lines[idx].expr.span,
                    });
                    lines[idx + 1].expr.clone()
                } else if op == BinOp::Explies {
                    check_branch.push(TypedStmt {
                        kind: TypedStmtKind::Assume {
                            expr: lines[idx + 1].expr.clone(),
                            assume_wf: true,
                            origin: AssumeOrigin::Synthetic,
                        },
                        span: lines[idx + 1].expr.span,
                    });
                    lines[idx].expr.clone()
                } else {
                    if idx > 0 && lines[idx - 1].op.unwrap_or(*default_op) != BinOp::Explies {
                        check_branch.push(TypedStmt {
                            kind: TypedStmtKind::AssumeWf {
                                expr: lines[idx].expr.clone(),
                            },
                            span: lines[idx].expr.span,
                        });
                    }
                    calc_step_expr(
                        op,
                        step_k,
                        lines[idx].expr.clone(),
                        lines[idx + 1].expr.clone(),
                        lines[idx].expr.span,
                    )
                };
                check_branch.extend(lines[idx].hints.iter().flatten().cloned());
                let mut step = assert_stmt(
                    step_expr,
                    lines[idx + 1].span,
                    Some(
                        "the calculation step between the previous line and this line could not be proved",
                    ),
                );
                if let TypedStmtKind::Assert { is_calc_step, .. } = &mut step.kind {
                    *is_calc_step = true;
                }
                check_branch.push(step);
                stmts.push(isolated_branch(check_branch, sp));
            }
            if lines.len() >= 2
                && let (Some(first), Some(last)) = (lines.first(), lines.last())
                && let Some(summary_op) = combine_calc_op(*default_op, lines)
            {
                let summary_k = combine_calc_op_k(*default_op, default_op_k.as_ref(), lines);
                let goal = calc_step_expr(
                    summary_op,
                    summary_k,
                    first.expr.clone(),
                    last.expr.clone(),
                    sp,
                );
                stmts.push(TypedStmt {
                    kind: TypedStmtKind::Assume {
                        expr: goal,
                        assume_wf: false,
                        origin: AssumeOrigin::CalcConclusion,
                    },
                    span: sp,
                });
            }
            *stmt = TypedStmt {
                kind: TypedStmtKind::Block(stmts),
                span: sp,
            };
        }
        TypedStmtKind::Forall {
            binders,
            range,
            ensures,
            body,
        } => {
            for b in binders.iter_mut() {
                desugar_var_decl(ctx, b);
            }
            let is_agg =
                ensures.is_empty() && body.as_deref().is_some_and(is_aggregate_assign_forall);
            if is_agg {
                if let Some(r) = range {
                    desugar_expr(ctx, r);
                }
                if let Some(b) = body {
                    desugar_stmt_list(ctx, b);
                }
                return;
            }

            let mut inferred_ensures = if ensures.is_empty()
                && let Some(b) = body.as_deref()
            {
                infer_forall_ensures(ctx, binders, b)
            } else {
                Vec::new()
            };
            if let Some(r) = range {
                desugar_expr(ctx, r);
            }
            for e in ensures.iter_mut() {
                desugar_expr(ctx, e);
            }
            for e in &mut inferred_ensures {
                desugar_expr(ctx, e);
            }
            if let Some(b) = body {
                desugar_block(ctx, b, sp);
            }

            let effective_ensures = if ensures.is_empty() {
                inferred_ensures
            } else {
                ensures.clone()
            };

            let mut out = Vec::new();
            if body.is_some() || !effective_ensures.is_empty() {
                let mut check_branch = Vec::new();
                if !binders.is_empty() {
                    // `var x :| assume true`: a bound variable always has a value, so it is not
                    // subject to the definite-assignment rules.
                    let predicate = TypedExpr {
                        kind: TypedExprKind::BoolLit(true),
                        ty: Ty::Bool,
                        span: sp,
                    };
                    check_branch.push(TypedStmt {
                        kind: TypedStmtKind::VarDecl {
                            vars: binders.clone(),
                            init: Some(TypedVarInit::SuchThat {
                                predicate,
                                has_assume: true,
                            }),
                        },
                        span: sp,
                    });
                }
                if let Some(r) = range {
                    check_branch.push(assume_stmt(r.clone(), r.span));
                }
                // The conclusion must be well-formed without facts established in the body.
                let conclusion_checks = ensures
                    .iter()
                    .map(|ens| assume_stmt(ens.clone(), ens.span))
                    .collect::<Vec<_>>();
                if let Some(b) = body {
                    if !conclusion_checks.is_empty() {
                        check_branch.push(isolated_branch(conclusion_checks, sp));
                    }
                    check_branch.extend(b.clone());
                    // A forall call establishes the callee's already checked postconditions.
                    for ens in ensures {
                        check_branch.push(assert_stmt(
                            ens.clone(),
                            ens.span,
                            Some("possible violation of postcondition of forall statement"),
                        ));
                    }
                } else {
                    check_branch.extend(conclusion_checks);
                }
                out.push(isolated_branch(check_branch, sp));
            }
            for ens in &effective_ensures {
                let quant = TypedExpr {
                    kind: TypedExprKind::Quantifier {
                        kind: QuantKind::Forall,
                        binders: binders.clone(),
                        range: range.clone().map(Box::new),
                        body: Box::new(ens.clone()),
                        triggers: Vec::new(),
                        has_induction: false,
                        induction_disabled: false,
                        no_split: false,
                        allow_matching_loop: false,
                        no_matching_loop_rewrite: false,
                        no_auto_triggers: false,
                    },
                    ty: Ty::Bool,
                    span: ens.span,
                };
                out.push(TypedStmt {
                    kind: TypedStmtKind::Assume {
                        expr: quant,
                        assume_wf: false,
                        origin: AssumeOrigin::ForallConclusion,
                    },
                    span: ens.span,
                });
            }
            *stmt = TypedStmt {
                kind: TypedStmtKind::Block(out),
                span: sp,
            };
        }
        TypedStmtKind::Return { values }
        | TypedStmtKind::Print(values)
        | TypedStmtKind::Modify { frames: values, .. }
        | TypedStmtKind::Yield(values) => {
            for v in values {
                desugar_expr(ctx, v);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => desugar_stmt(ctx, inner),
        TypedStmtKind::Opaque {
            modifies,
            ensures,
            body,
        } => {
            for m in modifies {
                desugar_expr(ctx, m);
            }
            for e in ensures {
                desugar_expr(ctx, &mut e.expr);
            }
            desugar_block(ctx, body, sp);
        }
        TypedStmtKind::Reveal { .. }
        | TypedStmtKind::ConstructorDivider
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => {}
    }
}

/// `match x case y => ..` is `var y := x; ..` in Dafny, and a check of `x` is at the position of
/// `y`. The value is not used if the only pattern is `_`.
fn use_at_binding(scrutinee: &mut TypedExpr, var: &VarDeclHir) {
    if matches!(scrutinee.kind, TypedExprKind::Local(..)) {
        scrutinee.span = var.span;
    }
}

fn compile_pattern(
    scrutinee: &TypedExpr,
    pat: &TypedPattern,
    datatypes: &[DatatypeHir],
) -> (TypedExpr, Vec<(VarDeclHir, TypedExpr)>) {
    let sp = scrutinee.span;
    let bool_true = bool_lit(true, sp);
    match pat {
        TypedPattern::Wildcard(_, _) => (bool_true, Vec::new()),
        TypedPattern::Var(v) => (bool_true, vec![(v.clone(), scrutinee.clone())]),
        TypedPattern::Lit(lit) => (
            bin(
                BinOp::Eq,
                scrutinee.clone(),
                lit.clone(),
                Ty::Bool,
                lit.span,
            ),
            Vec::new(),
        ),
        TypedPattern::Or { left, right, .. } => {
            let (lc, lb) = compile_pattern(scrutinee, left, datatypes);
            let (rc, _) = compile_pattern(scrutinee, right, datatypes);
            (bin(BinOp::Or, lc, rc, Ty::Bool, sp), lb)
        }
        TypedPattern::Tuple { elems, .. } => {
            let mut cond = bool_true;
            let mut binds = Vec::new();
            for (idx, sub) in elems.iter().enumerate() {
                let elem_ty = match scrutinee.ty.unwrap_subset_base() {
                    Ty::Tuple(ts) => ts.get(idx).cloned().unwrap_or(Ty::Error),
                    _ => Ty::Error,
                };
                let proj = TypedExpr {
                    kind: TypedExprKind::TupleIndex {
                        receiver: Box::new(scrutinee.clone()),
                        index: idx,
                    },
                    ty: elem_ty,
                    span: sp,
                };
                let (sc, sb) = compile_pattern(&proj, sub, datatypes);
                cond = conjoin(cond, sc, sp);
                binds.extend(sb);
            }
            (cond, binds)
        }
        TypedPattern::Ctor {
            datatype,
            ctor_idx,
            type_args,
            args,
            span,
            ..
        } => {
            let mut cond = TypedExpr {
                kind: TypedExprKind::DatatypeDiscriminator {
                    receiver: Box::new(scrutinee.clone()),
                    datatype: *datatype,
                    ctor_idx: *ctor_idx,
                },
                ty: Ty::Bool,
                span: *span,
            };
            let mut binds = Vec::new();
            if let Some(dt) = datatypes.iter().find(|d| d.id == *datatype)
                && let Some(ctor) = dt.ctors.get(*ctor_idx)
            {
                let mapping: Vec<(u32, Ty)> = dt
                    .type_params
                    .iter()
                    .map(|tp| tp.id)
                    .zip(type_args.iter().cloned())
                    .collect();
                for (idx, sub) in args.iter().enumerate() {
                    if let Some(field) = ctor.params.get(idx) {
                        let proj = TypedExpr {
                            kind: TypedExprKind::DatatypeDestructor {
                                receiver: Box::new(scrutinee.clone()),
                                datatype: *datatype,
                                field_name: field.name.clone(),
                            },
                            ty: field.ty.substitute_params(&mapping),
                            span: *span,
                        };
                        let (sc, sb) = compile_pattern(&proj, sub, datatypes);
                        cond = conjoin(cond, sc, *span);
                        binds.extend(sb);
                    }
                }
            }
            (cond, binds)
        }
    }
}

fn conjoin(a: TypedExpr, b: TypedExpr, sp: Span) -> TypedExpr {
    if matches!(a.kind, TypedExprKind::BoolLit(true)) {
        return b;
    }
    if matches!(b.kind, TypedExprKind::BoolLit(true)) {
        return a;
    }
    bin(BinOp::And, a, b, Ty::Bool, sp)
}

fn calc_step_expr(
    op: BinOp,
    op_k: Option<TypedExpr>,
    lhs: TypedExpr,
    rhs: TypedExpr,
    span: Span,
) -> TypedExpr {
    if let Some(k) = op_k
        && matches!(op, BinOp::Eq | BinOp::Neq)
    {
        return TypedExpr {
            kind: TypedExprKind::PrefixEq {
                k: Box::new(k),
                left: Box::new(lhs),
                right: Box::new(rhs),
                is_neq: op == BinOp::Neq,
            },
            ty: Ty::Bool,
            span,
        };
    }
    bin(op, lhs, rhs, Ty::Bool, span)
}

fn same_calc_k(a: &TypedExpr, b: &TypedExpr) -> bool {
    match (&a.kind, &b.kind) {
        (TypedExprKind::Local(id1, _), TypedExprKind::Local(id2, _)) => id1 == id2,
        (TypedExprKind::ConstRef(d1, _, r1, t1), TypedExprKind::ConstRef(d2, _, r2, t2)) => {
            d1 == d2
                && t1 == t2
                && match (r1, r2) {
                    (Some(r1), Some(r2)) => same_calc_k(r1, r2),
                    (None, None) => true,
                    _ => false,
                }
        }
        (TypedExprKind::This, TypedExprKind::This) => true,
        (TypedExprKind::IntLit(s1), TypedExprKind::IntLit(s2)) => s1 == s2,
        (TypedExprKind::Unary { op: o1, expr: e1 }, TypedExprKind::Unary { op: o2, expr: e2 }) => {
            o1 == o2 && same_calc_k(e1, e2)
        }
        (
            TypedExprKind::Binary {
                op: o1,
                left: l1,
                right: r1,
            },
            TypedExprKind::Binary {
                op: o2,
                left: l2,
                right: r2,
            },
        ) => o1 == o2 && same_calc_k(l1, l2) && same_calc_k(r1, r2),
        _ => false,
    }
}

/// The line's own `#[k]`, falling back to the calc default only when the line has no operator.
fn calc_line_k<'a>(
    line: &'a TypedCalcLine,
    default_op_k: Option<&'a TypedExpr>,
) -> Option<&'a TypedExpr> {
    if line.op.is_some() {
        line.op_k.as_ref()
    } else {
        line.op_k.as_ref().or(default_op_k)
    }
}

fn combine_calc_op_k(
    default_op: BinOp,
    default_op_k: Option<&TypedExpr>,
    lines: &[TypedCalcLine],
) -> Option<TypedExpr> {
    let mut found: Option<TypedExpr> = None;
    for l in lines.iter().take(lines.len().saturating_sub(1)) {
        let op = l.op.unwrap_or(default_op);
        if !matches!(op, BinOp::Eq | BinOp::Neq | BinOp::Equiv | BinOp::Implies) {
            return None;
        }
        if let Some(k) = calc_line_k(l, default_op_k) {
            match &found {
                None => found = Some(k.clone()),
                Some(prev) if !same_calc_k(prev, k) => return None,
                Some(_) => {}
            }
        }
    }
    found
}

fn combine_calc_op(default_op: BinOp, lines: &[TypedCalcLine]) -> Option<BinOp> {
    let ops: Vec<BinOp> = lines
        .iter()
        .take(lines.len().saturating_sub(1))
        .map(|l| l.op.unwrap_or(default_op))
        .collect();
    if ops.is_empty() {
        return None;
    }
    if ops.iter().all(|o| *o == BinOp::Eq) {
        return Some(BinOp::Eq);
    }
    if ops.iter().filter(|o| **o == BinOp::Neq).count() == 1
        && ops.iter().all(|o| matches!(o, BinOp::Neq | BinOp::Eq))
    {
        return Some(BinOp::Neq);
    }
    if ops.contains(&BinOp::Lt)
        && ops
            .iter()
            .all(|o| matches!(o, BinOp::Lt | BinOp::Le | BinOp::Eq))
    {
        return Some(BinOp::Lt);
    }
    if ops.iter().all(|o| matches!(o, BinOp::Le | BinOp::Eq)) {
        return Some(BinOp::Le);
    }
    if ops.contains(&BinOp::Gt)
        && ops
            .iter()
            .all(|o| matches!(o, BinOp::Gt | BinOp::Ge | BinOp::Eq))
    {
        return Some(BinOp::Gt);
    }
    if ops.iter().all(|o| matches!(o, BinOp::Ge | BinOp::Eq)) {
        return Some(BinOp::Ge);
    }
    if ops
        .iter()
        .all(|o| matches!(o, BinOp::Implies | BinOp::Equiv | BinOp::Eq))
    {
        return Some(if ops.contains(&BinOp::Implies) {
            BinOp::Implies
        } else {
            BinOp::Equiv
        });
    }
    if ops
        .iter()
        .all(|o| matches!(o, BinOp::Explies | BinOp::Equiv | BinOp::Eq))
    {
        return Some(if ops.contains(&BinOp::Explies) {
            BinOp::Explies
        } else {
            BinOp::Equiv
        });
    }
    if ops.len() == 1 {
        return ops.first().copied();
    }
    None
}

fn unwrap_single_block_stmt(mut stmts: &[TypedStmt]) -> Option<&TypedStmt> {
    loop {
        if stmts.len() != 1 {
            return None;
        }
        match &stmts[0].kind {
            TypedStmtKind::Block(inner) => stmts = inner,
            _ => return Some(&stmts[0]),
        }
    }
}

fn is_aggregate_assign_forall(stmts: &[TypedStmt]) -> bool {
    matches!(
        unwrap_single_block_stmt(stmts).map(|s| &s.kind),
        Some(TypedStmtKind::Assign { lhs, rhs })
            if lhs.len() == 1
                && rhs.len() == 1
                && matches!(
                    lhs[0],
                    TypedAssignLhs::Index { .. } | TypedAssignLhs::Field { .. }
                )
                && matches!(rhs[0], TypedAssignRhs::Expr(_))
    )
}

fn infer_forall_ensures(
    ctx: &DesugarCtx<'_>,
    binders: &[VarDeclHir],
    stmts: &[TypedStmt],
) -> Vec<TypedExpr> {
    let binder_ids: HashSet<LocalId> = binders.iter().map(|b| b.id).collect();
    let mut body_locals = HashSet::new();
    let mut out = Vec::new();
    collect_forall_ensures_walk(ctx, &binder_ids, stmts, &mut body_locals, &mut out);
    out
}

fn rewrite_forall_greatest_focal(
    expr: &TypedExpr,
    k_expr: &TypedExpr,
    greatest_preds: &HashSet<DefId>,
    codatatypes: &HashSet<DefId>,
    pos: bool,
) -> TypedExpr {
    let mut out = expr.clone();
    match &mut out.kind {
        TypedExprKind::Binary { op, left, right } => match op {
            BinOp::And | BinOp::Or => {
                **left =
                    rewrite_forall_greatest_focal(left, k_expr, greatest_preds, codatatypes, pos);
                **right =
                    rewrite_forall_greatest_focal(right, k_expr, greatest_preds, codatatypes, pos);
            }
            BinOp::Implies => {
                **left =
                    rewrite_forall_greatest_focal(left, k_expr, greatest_preds, codatatypes, !pos);
                **right =
                    rewrite_forall_greatest_focal(right, k_expr, greatest_preds, codatatypes, pos);
            }
            BinOp::Eq if pos && is_codatatype_ty(&left.ty, codatatypes) => {
                out.kind = TypedExprKind::PrefixEq {
                    k: Box::new(k_expr.clone()),
                    left: left.clone(),
                    right: right.clone(),
                    is_neq: false,
                };
            }
            _ => {}
        },
        TypedExprKind::Unary {
            op: UnOp::Not,
            expr: inner,
        } => {
            **inner =
                rewrite_forall_greatest_focal(inner, k_expr, greatest_preds, codatatypes, !pos);
        }
        TypedExprKind::FunctionCall { func, prefix_k, .. }
            if pos && prefix_k.is_none() && greatest_preds.contains(func) =>
        {
            *prefix_k = Some(Box::new(k_expr.clone()));
        }
        _ => {}
    }
    out
}

fn subst_expr_type_params(expr: &TypedExpr, mapping: &[(u32, Ty)]) -> TypedExpr {
    let mut out = expr.clone();
    out.ty = out.ty.substitute_params(mapping);
    match &mut out.kind {
        TypedExprKind::Cast { to: ty, .. } | TypedExprKind::IsType { target: ty, .. } => {
            *ty = ty.substitute_params(mapping);
        }
        TypedExprKind::DatatypeCtor { type_args, .. } => {
            for ta in type_args {
                *ta = ta.substitute_params(mapping);
            }
        }
        TypedExprKind::FunctionCall {
            owner_args,
            type_args,
            ..
        } => {
            for ta in owner_args.iter_mut().chain(type_args) {
                *ta = ta.substitute_params(mapping);
            }
        }
        TypedExprKind::ConstRef(_, _, _, owner_args) => {
            for ta in owner_args {
                *ta = ta.substitute_params(mapping);
            }
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for v in vars {
                v.ty = v.ty.substitute_params(mapping);
            }
            for r in rhs {
                *r = subst_expr_type_params(r, mapping);
            }
            **body = subst_expr_type_params(body, mapping);
        }
        TypedExprKind::Quantifier {
            binders,
            range,
            body,
            triggers,
            ..
        } => {
            for b in binders {
                b.ty = b.ty.substitute_params(mapping);
            }
            if let Some(r) = range {
                **r = subst_expr_type_params(r, mapping);
            }
            **body = subst_expr_type_params(body, mapping);
            for tg in triggers {
                for t in tg {
                    *t = subst_expr_type_params(t, mapping);
                }
            }
        }
        _ => {}
    }
    // Other expression kinds keep their children's types unsubstituted.
    if matches!(
        out.kind,
        TypedExprKind::Unary { .. }
            | TypedExprKind::Cardinality(_)
            | TypedExprKind::TupleIndex { .. }
            | TypedExprKind::DatatypeDiscriminator { .. }
            | TypedExprKind::DatatypeDestructor { .. }
            | TypedExprKind::MultiSetFrom(_)
            | TypedExprKind::MapMember { .. }
            | TypedExprKind::RealFloor(_)
            | TypedExprKind::Old { .. }
            | TypedExprKind::Fresh { .. }
            | TypedExprKind::Allocated(_)
            | TypedExprKind::Assigned(_)
            | TypedExprKind::FieldRead { .. }
            | TypedExprKind::ConstRef(..)
            | TypedExprKind::ArrayLength { .. }
            | TypedExprKind::Cast { .. }
            | TypedExprKind::IsType { .. }
            | TypedExprKind::Binary { .. }
            | TypedExprKind::PrefixEq { .. }
            | TypedExprKind::DatatypeCtor { .. }
            | TypedExprKind::Tuple(_)
            | TypedExprKind::SeqDisplay(_)
            | TypedExprKind::SetDisplay { .. }
            | TypedExprKind::MultiSetDisplay(_)
            | TypedExprKind::FunctionCall { .. }
            | TypedExprKind::Apply { .. }
            | TypedExprKind::ArrowRequires { .. }
            | TypedExprKind::ArrowReads { .. }
            | TypedExprKind::If { .. }
    ) {
        for_each_child_mut(&mut out, &mut |c| *c = subst_expr_type_params(c, mapping));
    }
    out
}

fn collect_forall_ensures_walk(
    ctx: &DesugarCtx<'_>,
    binder_ids: &HashSet<LocalId>,
    stmts: &[TypedStmt],
    body_locals: &mut HashSet<LocalId>,
    out: &mut Vec<TypedExpr>,
) {
    for stmt in stmts {
        match &stmt.kind {
            TypedStmtKind::Block(inner) => {
                collect_forall_ensures_walk(ctx, binder_ids, inner, body_locals, out);
            }
            TypedStmtKind::VarDecl { vars, .. } => {
                for v in vars {
                    if !binder_ids.contains(&v.id) {
                        body_locals.insert(v.id);
                    }
                }
            }
            TypedStmtKind::MethodCall {
                method,
                type_args,
                receiver,
                args,
                outs,
                prefix_k,
                ..
            } if outs.is_empty() => {
                if let Some((mkind, tp_ids, this_id, param_ids, callee_ens)) =
                    ctx.lemma_ensures.get(method)
                {
                    let mut sub_map = HashMap::new();
                    for (pid, arg) in param_ids.iter().zip(args.iter()) {
                        sub_map.insert(*pid, arg.clone());
                    }
                    let this_rep = receiver.as_ref();
                    if let Some(tid) = this_id
                        && let Some(rec) = this_rep
                    {
                        sub_map.insert(*tid, rec.clone());
                    }
                    let tp_map: Vec<(u32, Ty)> = tp_ids
                        .iter()
                        .copied()
                        .zip(type_args.iter().cloned())
                        .collect();
                    for ce in callee_ens {
                        let eff_ce = if *mkind == MethodKind::GreatestLemma
                            && let Some(ke) = prefix_k
                        {
                            rewrite_forall_greatest_focal(
                                ce,
                                ke,
                                &ctx.greatest_preds,
                                &ctx.codatatypes,
                                true,
                            )
                        } else {
                            ce.clone()
                        };
                        let ty_inst = if tp_map.is_empty() {
                            eff_ce
                        } else {
                            subst_expr_type_params(&eff_ce, &tp_map)
                        };
                        let inst = subst_locals_with_this(&ty_inst, &sub_map, this_rep);
                        if !expr_mentions_any_local(&inst, body_locals) {
                            out.push(inst);
                        }
                    }
                }
            }
            TypedStmtKind::Assert {
                expr,
                is_split_here: false,
                ..
            } => {
                if !expr_mentions_any_local(expr, body_locals) {
                    out.push(expr.clone());
                }
            }
            TypedStmtKind::Calc {
                default_op,
                default_op_k,
                lines,
            } if lines.len() >= 2 => {
                if let (Some(first), Some(last)) = (lines.first(), lines.last())
                    && let Some(op) = combine_calc_op(*default_op, lines)
                {
                    let op_k = combine_calc_op_k(*default_op, default_op_k.as_ref(), lines);
                    let goal =
                        calc_step_expr(op, op_k, first.expr.clone(), last.expr.clone(), stmt.span);
                    if !expr_mentions_any_local(&goal, body_locals) {
                        out.push(goal);
                    }
                }
            }
            _ => {}
        }
    }
}
