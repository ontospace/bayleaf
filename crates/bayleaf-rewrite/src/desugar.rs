use std::collections::{HashMap, HashSet};

use bayleaf_core::Span;
use bayleaf_resolve::{
    DatatypeHir, DefId, LocalId, ResolvedProgram, SpecClauseHir, SpecKind, Ty, TypedAssignLhs,
    TypedAssignRhs, TypedCalcLine, TypedDecreases, TypedExpr, TypedExprKind, TypedPattern,
    TypedStmt, TypedStmtKind, TypedVarInit, TypedWitness, VarDeclHir,
};
use bayleaf_syntax::{BinOp, ForDir, FunctionKind, MethodKind, QuantKind, UnOp};

type LemmaEnsuresEntry = (
    MethodKind,
    Vec<u32>,
    Option<LocalId>,
    Vec<LocalId>,
    Vec<TypedExpr>,
);

struct DesugarCtx<'a> {
    datatypes: &'a [DatatypeHir],
    codatatypes: HashSet<DefId>,
    greatest_preds: HashSet<DefId>,
    lemma_ensures: HashMap<DefId, LemmaEnsuresEntry>,
    next_temp_id: &'a mut u32,
}

impl DesugarCtx<'_> {
    fn fresh_local(&mut self, prefix: &str, ty: Ty, span: Span) -> VarDeclHir {
        let id = LocalId(*self.next_temp_id);
        *self.next_temp_id = self.next_temp_id.saturating_add(1);
        VarDeclHir {
            id,
            name: format!("{prefix}_{}", id.0),
            ty,
            is_ghost: true,
            is_assumption: false,
            is_new: false,
            is_older: false,
            default: None,
            span,
        }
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
        codatatypes,
        greatest_preds,
        lemma_ensures,
        next_temp_id,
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
        if let TypedWitness::Expr(w) = &mut sub.witness {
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
        if let TypedWitness::Expr(w) = &mut nt.witness {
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
            desugar_stmt_list(&mut ctx, stmts);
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
        if let Some(body) = &mut m.body {
            desugar_stmt_list(&mut ctx, body);
        }
    }
    for cls in &mut prog.classes {
        if let Some(body) = &mut cls.iterator_body {
            desugar_stmt_list(&mut ctx, body);
        }
    }
}

fn desugar_var_decl(ctx: &mut DesugarCtx<'_>, v: &mut VarDeclHir) {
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
        | TypedExprKind::ArrayLength { receiver: e, .. } => desugar_expr(ctx, e),
        TypedExprKind::Binary { left, right, .. }
        | TypedExprKind::SeqComprehension {
            len: left,
            init: right,
        } => {
            desugar_expr(ctx, left);
            desugar_expr(ctx, right);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            desugar_expr(ctx, k);
            desugar_expr(ctx, left);
            desugar_expr(ctx, right);
        }
        TypedExprKind::ChainedRel { first, ops } => {
            desugar_expr(ctx, first);
            for (_, r) in ops.iter_mut() {
                desugar_expr(ctx, r);
            }
            if let Some((first_op, first_rhs)) = ops.first() {
                let mut prev = first_rhs.clone();
                let mut acc = TypedExpr {
                    kind: TypedExprKind::Binary {
                        op: *first_op,
                        left: first.clone(),
                        right: Box::new(first_rhs.clone()),
                    },
                    ty: Ty::Bool,
                    span: sp,
                };
                for (op, rhs) in ops.iter().skip(1) {
                    let cmp = TypedExpr {
                        kind: TypedExprKind::Binary {
                            op: *op,
                            left: Box::new(prev),
                            right: Box::new(rhs.clone()),
                        },
                        ty: Ty::Bool,
                        span: sp,
                    };
                    acc = TypedExpr {
                        kind: TypedExprKind::Binary {
                            op: BinOp::And,
                            left: Box::new(acc),
                            right: Box::new(cmp),
                        },
                        ty: Ty::Bool,
                        span: sp,
                    };
                    prev = rhs.clone();
                }
                *expr = acc;
            }
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. }
        | TypedExprKind::NewObject { args: xs, .. }
        | TypedExprKind::Unchanged { exprs: xs, .. } => {
            for x in xs {
                desugar_expr(ctx, x);
            }
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                desugar_expr(ctx, k);
                desugar_expr(ctx, v);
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
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            desugar_expr(ctx, receiver);
            for (_, v) in updates {
                desugar_expr(ctx, v);
            }
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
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
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args }
        | TypedExprKind::Index {
            receiver: callee,
            indices: args,
        } => {
            desugar_expr(ctx, callee);
            for a in args {
                desugar_expr(ctx, a);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            desugar_expr(ctx, receiver);
            desugar_expr(ctx, index);
            desugar_expr(ctx, value);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            desugar_expr(ctx, receiver);
            if let Some(s) = start {
                desugar_expr(ctx, s);
            }
            if let Some(e) = end {
                desugar_expr(ctx, e);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            desugar_expr(ctx, cond);
            desugar_expr(ctx, then_branch);
            desugar_expr(ctx, else_branch);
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
            let out_ty = expr.ty.clone();
            let tmp = ctx.fresh_local("_scrut", scrutinee.ty.clone(), sp);
            let tmp_ref = TypedExpr {
                kind: TypedExprKind::Local(tmp.id, tmp.name.clone()),
                ty: tmp.ty.clone(),
                span: sp,
            };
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
        TypedExprKind::MemLoc {
            receiver, indices, ..
        } => {
            if let Some(r) = receiver {
                desugar_expr(ctx, r);
            }
            for i in indices {
                desugar_expr(ctx, i);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                desugar_expr(ctx, d);
            }
            if let Some(i) = init {
                desugar_expr(ctx, i);
            }
        }
        TypedExprKind::ConstRef(_, _, Some(r)) => desugar_expr(ctx, r),
        TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Local(_, _)
        | TypedExprKind::ConstRef(_, _, None)
        | TypedExprKind::This
        | TypedExprKind::Null
        | TypedExprKind::Unreachable
        | TypedExprKind::Error => {}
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

fn collect_covered_ctors(
    pat: &TypedPattern,
    dt_id: bayleaf_resolve::DefId,
    covered: &mut Vec<usize>,
) {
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
        TypedExprKind::IntLit(_) | TypedExprKind::ConstRef(_, _, None) => true,
        TypedExprKind::Local(id, _) => !body.is_some_and(|stmts| stmts_modify_local(stmts, *id)),
        _ => false,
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
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Return { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. }
        | TypedStmtKind::Print(_)
        | TypedStmtKind::Yield(_) => false,
    }
}

fn desugar_stmt_list(ctx: &mut DesugarCtx<'_>, stmts: &mut [TypedStmt]) {
    for s in stmts {
        desugar_stmt(ctx, s);
    }
}

#[allow(clippy::too_many_lines)]
fn desugar_stmt(ctx: &mut DesugarCtx<'_>, stmt: &mut TypedStmt) {
    let sp = stmt.span;
    match &mut stmt.kind {
        TypedStmtKind::Block(xs) => desugar_stmt_list(ctx, xs),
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
            desugar_stmt_list(ctx, then_branch);
            if let Some(el) = else_branch {
                desugar_stmt(ctx, el);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                desugar_expr(ctx, g);
                desugar_stmt_list(ctx, b);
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
                desugar_stmt_list(ctx, b);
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
                desugar_stmt_list(ctx, b);
            }

            let var_ref = TypedExpr {
                kind: TypedExprKind::Local(var.id, var.name.clone()),
                ty: var.ty.clone(),
                span: var.span,
            };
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
                block_stmts.push(TypedStmt {
                    kind: TypedStmtKind::Assert {
                        label: None,
                        expr: TypedExpr {
                            kind: TypedExprKind::Binary {
                                op: BinOp::Le,
                                left: Box::new(left),
                                right: Box::new(right),
                            },
                            ty: Ty::Bool,
                            span: end_e.span,
                        },
                        by_block: None,
                        is_split_here: false,
                        is_focus: false,
                    },
                    span: end_e.span,
                });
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
                    let end_ref = TypedExpr {
                        kind: TypedExprKind::Local(end_var.id, end_var.name.clone()),
                        ty: end_var.ty.clone(),
                        span: end_expr.span,
                    };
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
                    (op, None, None, None)
                }
            };

            let mut all_invs = Vec::new();
            if let Some(b) = bounds_inv {
                all_invs.push(SpecClauseHir {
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
            let tmp = ctx.fresh_local("_scrut", scrutinee.ty.clone(), sp);
            let tmp_ref = TypedExpr {
                kind: TypedExprKind::Local(tmp.id, tmp.name.clone()),
                ty: tmp.ty.clone(),
                span: sp,
            };
            let case_pats: Vec<&TypedPattern> = cases.iter().map(|c| &c.pattern).collect();
            let exhaustive = !cases.is_empty()
                && match_is_syntactically_exhaustive(&scrutinee.ty, &case_pats, ctx.datatypes);
            let mut chain: Option<TypedStmt> = (!exhaustive).then_some(TypedStmt {
                kind: TypedStmtKind::Assert {
                    label: None,
                    expr: TypedExpr {
                        kind: TypedExprKind::BoolLit(false),
                        ty: Ty::Bool,
                        span: sp,
                    },
                    by_block: None,
                    is_split_here: false,
                    is_focus: false,
                },
                span: sp,
            });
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
            ..
        } => {
            desugar_expr(ctx, inner);
            if let Some(blk) = by_block {
                desugar_stmt_list(ctx, blk);
                let mut check_branch = blk.clone();
                check_branch.push(TypedStmt {
                    kind: TypedStmtKind::Assert {
                        label: label.clone(),
                        expr: inner.clone(),
                        by_block: None,
                        is_split_here: false,
                        is_focus: false,
                    },
                    span: sp,
                });
                check_branch.push(TypedStmt {
                    kind: TypedStmtKind::Assume {
                        expr: TypedExpr {
                            kind: TypedExprKind::BoolLit(false),
                            ty: Ty::Bool,
                            span: sp,
                        },
                        assume_wf: false,
                    },
                    span: sp,
                });
                *stmt = TypedStmt {
                    kind: TypedStmtKind::Block(vec![
                        TypedStmt {
                            kind: TypedStmtKind::If {
                                cond: None,
                                then_branch: check_branch,
                                else_branch: None,
                            },
                            span: sp,
                        },
                        TypedStmt {
                            kind: TypedStmtKind::Assume {
                                expr: inner.clone(),
                                assume_wf: false,
                            },
                            span: sp,
                        },
                    ]),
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
            for l in lines.iter_mut() {
                desugar_expr(ctx, &mut l.expr);
                if let Some(lk) = &mut l.op_k {
                    desugar_expr(ctx, lk);
                }
                for h in &mut l.hints {
                    desugar_stmt_list(ctx, h);
                }
            }
            let mut stmts = Vec::new();
            for idx in 0..lines.len().saturating_sub(1) {
                let op = lines[idx].op.unwrap_or(*default_op);
                let step_k = if lines[idx].op.is_some() {
                    lines[idx].op_k.clone()
                } else {
                    lines[idx].op_k.clone().or_else(|| default_op_k.clone())
                };
                let mut check_branch = Vec::new();
                let step_expr = if op == BinOp::Implies {
                    check_branch.push(TypedStmt {
                        kind: TypedStmtKind::Assume {
                            expr: lines[idx].expr.clone(),
                            assume_wf: true,
                        },
                        span: lines[idx].expr.span,
                    });
                    lines[idx + 1].expr.clone()
                } else if op == BinOp::Explies {
                    check_branch.push(TypedStmt {
                        kind: TypedStmtKind::Assume {
                            expr: lines[idx + 1].expr.clone(),
                            assume_wf: true,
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
                check_branch.push(TypedStmt {
                    kind: TypedStmtKind::Assert {
                        label: None,
                        expr: step_expr,
                        by_block: None,
                        is_split_here: false,
                        is_focus: false,
                    },
                    span: lines[idx].expr.span,
                });
                check_branch.push(TypedStmt {
                    kind: TypedStmtKind::Assume {
                        expr: TypedExpr {
                            kind: TypedExprKind::BoolLit(false),
                            ty: Ty::Bool,
                            span: sp,
                        },
                        assume_wf: false,
                    },
                    span: sp,
                });
                stmts.push(TypedStmt {
                    kind: TypedStmtKind::If {
                        cond: None,
                        then_branch: check_branch,
                        else_branch: None,
                    },
                    span: sp,
                });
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
                if let Some(b) = body.as_deref_mut()
                    && let Some(TypedStmtKind::Assign { lhs, rhs }) =
                        unwrap_single_block_stmt_mut(b).map(|s| &mut s.kind)
                {
                    for l in lhs {
                        desugar_assign_lhs(ctx, l);
                    }
                    for r in rhs {
                        if let TypedAssignRhs::Expr(e) = r {
                            desugar_expr(ctx, e);
                        }
                    }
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
                desugar_stmt_list(ctx, b);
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
                    check_branch.push(TypedStmt {
                        kind: TypedStmtKind::VarDecl {
                            vars: binders.clone(),
                            init: None,
                        },
                        span: sp,
                    });
                }
                if let Some(r) = range {
                    check_branch.push(TypedStmt {
                        kind: TypedStmtKind::Assume {
                            expr: r.clone(),
                            assume_wf: false,
                        },
                        span: r.span,
                    });
                }
                if let Some(b) = body {
                    check_branch.extend(b.clone());
                }
                for ens in &effective_ensures {
                    check_branch.push(TypedStmt {
                        kind: TypedStmtKind::Assert {
                            label: None,
                            expr: ens.clone(),
                            by_block: None,
                            is_split_here: false,
                            is_focus: false,
                        },
                        span: ens.span,
                    });
                }
                check_branch.push(TypedStmt {
                    kind: TypedStmtKind::Assume {
                        expr: TypedExpr {
                            kind: TypedExprKind::BoolLit(false),
                            ty: Ty::Bool,
                            span: sp,
                        },
                        assume_wf: false,
                    },
                    span: sp,
                });
                out.push(TypedStmt {
                    kind: TypedStmtKind::If {
                        cond: None,
                        then_branch: check_branch,
                        else_branch: None,
                    },
                    span: sp,
                });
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
                    },
                    ty: Ty::Bool,
                    span: ens.span,
                };
                out.push(TypedStmt {
                    kind: TypedStmtKind::Assume {
                        expr: quant,
                        assume_wf: false,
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
        | TypedStmtKind::Yield(values) => {
            for v in values {
                desugar_expr(ctx, v);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => desugar_stmt(ctx, inner),
        TypedStmtKind::Opaque { ensures, body } => {
            for e in ensures {
                desugar_expr(ctx, &mut e.expr);
            }
            desugar_stmt_list(ctx, body);
        }
        TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Hide { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => {}
    }
}

#[allow(clippy::too_many_lines)]
fn compile_pattern(
    scrutinee: &TypedExpr,
    pat: &TypedPattern,
    datatypes: &[DatatypeHir],
) -> (TypedExpr, Vec<(VarDeclHir, TypedExpr)>) {
    let sp = scrutinee.span;
    let bool_true = TypedExpr {
        kind: TypedExprKind::BoolLit(true),
        ty: Ty::Bool,
        span: sp,
    };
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

fn bin(op: BinOp, left: TypedExpr, right: TypedExpr, ty: Ty, span: Span) -> TypedExpr {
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
        (TypedExprKind::ConstRef(d1, _, _), TypedExprKind::ConstRef(d2, _, _)) => d1 == d2,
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
        let step_k = if l.op.is_some() {
            l.op_k.as_ref()
        } else {
            l.op_k.as_ref().or(default_op_k)
        };
        if let Some(k) = step_k {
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

fn unwrap_single_block_stmt_mut(mut stmts: &mut [TypedStmt]) -> Option<&mut TypedStmt> {
    loop {
        if stmts.len() != 1 {
            return None;
        }
        let is_block = matches!(stmts[0].kind, TypedStmtKind::Block(_));
        if is_block {
            let TypedStmtKind::Block(inner) = &mut stmts[0].kind else {
                unreachable!()
            };
            stmts = inner;
        } else {
            return Some(&mut stmts[0]);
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
            BinOp::Eq
                if pos
                    && matches!(
                        left.ty.unwrap_subset_base(),
                        Ty::Datatype { id, .. } if codatatypes.contains(id)
                    ) =>
            {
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
        TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Cardinality(e)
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
        | TypedExprKind::ArrayLength { receiver: e, .. } => {
            **e = subst_expr_type_params(e, mapping);
        }
        TypedExprKind::Cast { expr: e, to } => {
            **e = subst_expr_type_params(e, mapping);
            *to = to.substitute_params(mapping);
        }
        TypedExprKind::IsType { expr: e, target } => {
            **e = subst_expr_type_params(e, mapping);
            *target = target.substitute_params(mapping);
        }
        TypedExprKind::Binary { left, right, .. } => {
            **left = subst_expr_type_params(left, mapping);
            **right = subst_expr_type_params(right, mapping);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            **k = subst_expr_type_params(k, mapping);
            **left = subst_expr_type_params(left, mapping);
            **right = subst_expr_type_params(right, mapping);
        }
        TypedExprKind::DatatypeCtor {
            type_args, args, ..
        } => {
            for ta in type_args {
                *ta = ta.substitute_params(mapping);
            }
            for a in args {
                *a = subst_expr_type_params(a, mapping);
            }
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs) => {
            for x in xs {
                *x = subst_expr_type_params(x, mapping);
            }
        }
        TypedExprKind::FunctionCall {
            type_args,
            receiver,
            args,
            prefix_k,
            ..
        } => {
            for ta in type_args {
                *ta = ta.substitute_params(mapping);
            }
            if let Some(k) = prefix_k {
                **k = subst_expr_type_params(k, mapping);
            }
            if let Some(r) = receiver {
                **r = subst_expr_type_params(r, mapping);
            }
            for a in args {
                *a = subst_expr_type_params(a, mapping);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            **callee = subst_expr_type_params(callee, mapping);
            for a in args {
                *a = subst_expr_type_params(a, mapping);
            }
        }
        TypedExprKind::If { .. } | TypedExprKind::Let { .. } | TypedExprKind::Quantifier { .. } => {
            subst_expr_compound_type_params(&mut out.kind, mapping);
        }
        _ => {}
    }
    out
}

fn subst_expr_compound_type_params(kind: &mut TypedExprKind, mapping: &[(u32, Ty)]) {
    match kind {
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            **cond = subst_expr_type_params(cond, mapping);
            **then_branch = subst_expr_type_params(then_branch, mapping);
            **else_branch = subst_expr_type_params(else_branch, mapping);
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
                        let inst =
                            crate::induction::subst_locals_with_this(&ty_inst, &sub_map, this_rep);
                        if !crate::induction::expr_mentions_any_local(&inst, body_locals) {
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
                if !crate::induction::expr_mentions_any_local(expr, body_locals) {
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
                    if !crate::induction::expr_mentions_any_local(&goal, body_locals) {
                        out.push(goal);
                    }
                }
            }
            _ => {}
        }
    }
}
