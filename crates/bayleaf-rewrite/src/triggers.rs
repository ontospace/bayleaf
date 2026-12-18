use std::collections::HashSet;

use bayleaf_resolve::{
    LocalId, ResolvedProgram, Ty, TypedDecreases, TypedExpr, TypedExprKind, TypedStmt,
    TypedStmtKind, TypedVarInit,
};
use bayleaf_syntax::{BinOp, QuantKind};

/// Split quantified conjunctions and synthesize SMT-LIB2 triggers where explicit ones are absent.
pub fn rewrite_quantifiers_and_triggers(prog: &mut ResolvedProgram, manual_triggers: bool) {
    for sub in &mut prog.subsets {
        rewrite_expr_quantifiers(&mut sub.constraint, manual_triggers);
        if let bayleaf_resolve::TypedWitness::Expr(w) = &mut sub.witness {
            rewrite_expr_quantifiers(w, manual_triggers);
        }
    }
    for nt in &mut prog.newtypes {
        if let Some(constraint) = &mut nt.constraint {
            rewrite_expr_quantifiers(constraint, manual_triggers);
        }
        if let bayleaf_resolve::TypedWitness::Expr(w) = &mut nt.witness {
            rewrite_expr_quantifiers(w, manual_triggers);
        }
    }
    for c in &mut prog.consts {
        if let Some(init) = &mut c.init {
            rewrite_expr_quantifiers(init, manual_triggers);
        }
    }
    for f in &mut prog.functions {
        for req in &mut f.requires {
            rewrite_expr_quantifiers(&mut req.expr, manual_triggers);
        }
        for ens in &mut f.ensures {
            rewrite_expr_quantifiers(&mut ens.expr, manual_triggers);
        }
        for d in &mut f.decreases {
            if let TypedDecreases::Expr(e) = d {
                rewrite_expr_quantifiers(e, manual_triggers);
            }
        }
        if let Some(body) = &mut f.body {
            rewrite_expr_quantifiers(body, manual_triggers);
        }
        if let Some(stmts) = &mut f.by_method {
            rewrite_stmt_list(stmts, manual_triggers);
        }
    }
    for m in &mut prog.methods {
        for req in &mut m.requires {
            rewrite_expr_quantifiers(&mut req.expr, manual_triggers);
        }
        for ens in &mut m.ensures {
            rewrite_expr_quantifiers(&mut ens.expr, manual_triggers);
        }
        for d in &mut m.decreases {
            if let TypedDecreases::Expr(e) = d {
                rewrite_expr_quantifiers(e, manual_triggers);
            }
        }
        if let Some(body) = &mut m.body {
            rewrite_stmt_list(body, manual_triggers);
        }
    }
}

fn rewrite_stmt_list(stmts: &mut [TypedStmt], manual_triggers: bool) {
    for s in stmts {
        rewrite_stmt(s, manual_triggers);
    }
}

#[allow(clippy::too_many_lines)]
fn rewrite_stmt(stmt: &mut TypedStmt, manual_triggers: bool) {
    match &mut stmt.kind {
        TypedStmtKind::Block(xs) | TypedStmtKind::Opaque { body: xs, .. } => {
            rewrite_stmt_list(xs, manual_triggers);
        }
        TypedStmtKind::VarDecl {
            init: Some(TypedVarInit::Assign(rs)),
            ..
        } => {
            for r in rs {
                if let bayleaf_resolve::TypedAssignRhs::Expr(e) = r {
                    rewrite_expr_quantifiers(e, manual_triggers);
                }
            }
        }
        TypedStmtKind::VarDecl {
            init: Some(TypedVarInit::SuchThat { predicate: e, .. }),
            ..
        }
        | TypedStmtKind::AssignSuchThat { predicate: e, .. }
        | TypedStmtKind::ExprStmt(e)
        | TypedStmtKind::Assume { expr: e }
        | TypedStmtKind::Assert { expr: e, .. } => rewrite_expr_quantifiers(e, manual_triggers),
        TypedStmtKind::Assign { rhs, .. } => {
            for r in rhs {
                if let bayleaf_resolve::TypedAssignRhs::Expr(e) = r {
                    rewrite_expr_quantifiers(e, manual_triggers);
                }
            }
        }
        TypedStmtKind::MethodCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                rewrite_expr_quantifiers(k, manual_triggers);
            }
            if let Some(r) = receiver {
                rewrite_expr_quantifiers(r, manual_triggers);
            }
            for a in args {
                rewrite_expr_quantifiers(a, manual_triggers);
            }
        }
        TypedStmtKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(c) = cond {
                rewrite_expr_quantifiers(c, manual_triggers);
            }
            rewrite_stmt_list(then_branch, manual_triggers);
            if let Some(el) = else_branch {
                rewrite_stmt(el, manual_triggers);
            }
        }
        TypedStmtKind::IfCase { cases } => {
            for (g, b, _) in cases {
                rewrite_expr_quantifiers(g, manual_triggers);
                rewrite_stmt_list(b, manual_triggers);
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
                rewrite_expr_quantifiers(c, manual_triggers);
            }
            for i in invariants {
                rewrite_expr_quantifiers(&mut i.expr, manual_triggers);
            }
            for d in decreases {
                if let TypedDecreases::Expr(e) = d {
                    rewrite_expr_quantifiers(e, manual_triggers);
                }
            }
            for m in modifies {
                rewrite_expr_quantifiers(m, manual_triggers);
            }
            if let Some(b) = body {
                rewrite_stmt_list(b, manual_triggers);
            }
        }
        TypedStmtKind::Expect { expr, msg } => {
            rewrite_expr_quantifiers(expr, manual_triggers);
            if let Some(m) = msg {
                rewrite_expr_quantifiers(m, manual_triggers);
            }
        }
        TypedStmtKind::Return { values } => {
            for v in values {
                rewrite_expr_quantifiers(v, manual_triggers);
            }
        }
        TypedStmtKind::Label { stmt: inner, .. } => rewrite_stmt(inner, manual_triggers),
        TypedStmtKind::Print(args) => {
            for a in args {
                rewrite_expr_quantifiers(a, manual_triggers);
            }
        }
        TypedStmtKind::Forall {
            range,
            ensures,
            body,
            ..
        } => {
            if let Some(r) = range {
                rewrite_expr_quantifiers(r, manual_triggers);
            }
            for e in ensures {
                rewrite_expr_quantifiers(e, manual_triggers);
            }
            if let Some(b) = body {
                rewrite_stmt_list(b, manual_triggers);
            }
        }
        TypedStmtKind::VarDecl { init: None, .. }
        | TypedStmtKind::For { .. }
        | TypedStmtKind::Match { .. }
        | TypedStmtKind::Reveal { .. }
        | TypedStmtKind::Calc { .. }
        | TypedStmtKind::Break { .. }
        | TypedStmtKind::Continue { .. } => {}
    }
}

#[allow(clippy::too_many_lines)]
fn rewrite_expr_quantifiers(expr: &mut TypedExpr, manual_triggers: bool) {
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
        | TypedExprKind::Allocated(e) => rewrite_expr_quantifiers(e, manual_triggers),
        TypedExprKind::Binary { left, right, .. } => {
            rewrite_expr_quantifiers(left, manual_triggers);
            rewrite_expr_quantifiers(right, manual_triggers);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            rewrite_expr_quantifiers(k, manual_triggers);
            rewrite_expr_quantifiers(left, manual_triggers);
            rewrite_expr_quantifiers(right, manual_triggers);
        }
        TypedExprKind::Tuple(xs)
        | TypedExprKind::SeqDisplay(xs)
        | TypedExprKind::SetDisplay { elems: xs, .. }
        | TypedExprKind::MultiSetDisplay(xs)
        | TypedExprKind::DatatypeCtor { args: xs, .. } => {
            for x in xs {
                rewrite_expr_quantifiers(x, manual_triggers);
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            rewrite_expr_quantifiers(len, manual_triggers);
            rewrite_expr_quantifiers(init, manual_triggers);
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                rewrite_expr_quantifiers(k, manual_triggers);
                rewrite_expr_quantifiers(v, manual_triggers);
            }
        }
        TypedExprKind::SetComprehension {
            range,
            term,
            map_val,
            binders,
            triggers,
            ..
        } => {
            if let Some(r) = range {
                rewrite_expr_quantifiers(r, manual_triggers);
            }
            if let Some(t) = term {
                rewrite_expr_quantifiers(t, manual_triggers);
            }
            if let Some(v) = map_val {
                rewrite_expr_quantifiers(v, manual_triggers);
            }
            if triggers.is_empty() {
                let bound: HashSet<LocalId> = binders.iter().map(|b| b.id).collect();
                let mut candidates = Vec::new();
                if let Some(r) = range {
                    collect_trigger_candidates(r, &bound, &mut candidates);
                }
                if let Some(t) = term {
                    collect_trigger_candidates(t, &bound, &mut candidates);
                }
                triggers.extend(select_trigger_groups(&bound, &candidates));
            }
        }
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            rewrite_expr_quantifiers(receiver, manual_triggers);
            for (_, v) in updates {
                rewrite_expr_quantifiers(v, manual_triggers);
            }
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                rewrite_expr_quantifiers(k, manual_triggers);
            }
            if let Some(r) = receiver {
                rewrite_expr_quantifiers(r, manual_triggers);
            }
            for a in args {
                rewrite_expr_quantifiers(a, manual_triggers);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            rewrite_expr_quantifiers(callee, manual_triggers);
            for a in args {
                rewrite_expr_quantifiers(a, manual_triggers);
            }
        }
        TypedExprKind::Index { receiver, indices } => {
            rewrite_expr_quantifiers(receiver, manual_triggers);
            for i in indices {
                rewrite_expr_quantifiers(i, manual_triggers);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            rewrite_expr_quantifiers(receiver, manual_triggers);
            rewrite_expr_quantifiers(index, manual_triggers);
            rewrite_expr_quantifiers(value, manual_triggers);
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            rewrite_expr_quantifiers(receiver, manual_triggers);
            if let Some(s) = start {
                rewrite_expr_quantifiers(s, manual_triggers);
            }
            if let Some(e) = end {
                rewrite_expr_quantifiers(e, manual_triggers);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            rewrite_expr_quantifiers(cond, manual_triggers);
            rewrite_expr_quantifiers(then_branch, manual_triggers);
            rewrite_expr_quantifiers(else_branch, manual_triggers);
        }
        TypedExprKind::Let { rhs, body, .. } => {
            for r in rhs {
                rewrite_expr_quantifiers(r, manual_triggers);
            }
            rewrite_expr_quantifiers(body, manual_triggers);
        }
        TypedExprKind::Quantifier {
            kind,
            binders,
            range,
            body,
            triggers,
            has_induction,
        } => {
            if let Some(r) = range {
                rewrite_expr_quantifiers(r, manual_triggers);
            }
            rewrite_expr_quantifiers(body, manual_triggers);

            // Normalize range into body: `forall x | R :: B` -> `forall x :: R ==> B`,
            // `exists x | R :: B` -> `exists x :: R && B`.
            if let Some(r) = range.take() {
                let op = match kind {
                    QuantKind::Forall => BinOp::Implies,
                    QuantKind::Exists => BinOp::And,
                };
                let old_body = (**body).clone();
                **body = TypedExpr {
                    kind: TypedExprKind::Binary {
                        op,
                        left: r,
                        right: Box::new(old_body),
                    },
                    ty: Ty::Bool,
                    span: expr.span,
                };
            }

            if *kind == QuantKind::Forall && triggers.is_empty() {
                let mut conjuncts = Vec::new();
                collect_forall_conjuncts(body, &mut conjuncts);
                if conjuncts.len() > 1 {
                    let mut parts = Vec::with_capacity(conjuncts.len());
                    for conj in conjuncts {
                        let mut auto_t = Vec::new();
                        if !manual_triggers {
                            let bound: HashSet<LocalId> = binders.iter().map(|b| b.id).collect();
                            let mut cands = Vec::new();
                            collect_trigger_candidates(&conj, &bound, &mut cands);
                            auto_t.extend(select_trigger_groups(&bound, &cands));
                        }
                        parts.push(TypedExpr {
                            kind: TypedExprKind::Quantifier {
                                kind: QuantKind::Forall,
                                binders: binders.clone(),
                                range: None,
                                body: Box::new(conj),
                                triggers: auto_t,
                                has_induction: *has_induction,
                            },
                            ty: Ty::Bool,
                            span: expr.span,
                        });
                    }
                    if let Some(mut acc) = parts.into_iter().reduce(|l, r| TypedExpr {
                        kind: TypedExprKind::Binary {
                            op: BinOp::And,
                            left: Box::new(l),
                            right: Box::new(r),
                        },
                        ty: Ty::Bool,
                        span: expr.span,
                    }) {
                        acc.span = expr.span;
                        *expr = acc;
                        return;
                    }
                }
            }

            if !manual_triggers && triggers.is_empty() && !binders.is_empty() {
                let bound: HashSet<LocalId> = binders.iter().map(|b| b.id).collect();
                let mut cands = Vec::new();
                collect_trigger_candidates(body, &bound, &mut cands);
                triggers.extend(select_trigger_groups(&bound, &cands));
            }
        }
        TypedExprKind::Lambda {
            requires,
            reads,
            body,
            ..
        } => {
            for r in requires {
                rewrite_expr_quantifiers(r, manual_triggers);
            }
            for r in reads {
                rewrite_expr_quantifiers(r, manual_triggers);
            }
            rewrite_expr_quantifiers(body, manual_triggers);
        }
        TypedExprKind::StmtExpr { stmt, expr: inner } => {
            rewrite_stmt(stmt, manual_triggers);
            rewrite_expr_quantifiers(inner, manual_triggers);
        }
        TypedExprKind::FieldRead { receiver, .. } | TypedExprKind::ArrayLength { receiver, .. } => {
            rewrite_expr_quantifiers(receiver, manual_triggers);
        }
        TypedExprKind::NewObject { args, .. } => {
            for a in args {
                rewrite_expr_quantifiers(a, manual_triggers);
            }
        }
        TypedExprKind::NewArray { dims, init, .. } => {
            for d in dims {
                rewrite_expr_quantifiers(d, manual_triggers);
            }
            if let Some(i) = init {
                rewrite_expr_quantifiers(i, manual_triggers);
            }
        }
        TypedExprKind::Unchanged { exprs, .. } => {
            for e in exprs {
                rewrite_expr_quantifiers(e, manual_triggers);
            }
        }
        TypedExprKind::ChainedRel { .. }
        | TypedExprKind::Match { .. }
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::IntLit(_)
        | TypedExprKind::RealLit(_)
        | TypedExprKind::CharLit(..)
        | TypedExprKind::StringLit(..)
        | TypedExprKind::Local(_, _)
        | TypedExprKind::ConstRef(_, _)
        | TypedExprKind::This
        | TypedExprKind::MemLoc { .. }
        | TypedExprKind::Null
        | TypedExprKind::Error
        | TypedExprKind::Unreachable => {}
    }
}

fn collect_forall_conjuncts(expr: &TypedExpr, out: &mut Vec<TypedExpr>) {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::And,
            left,
            right,
        } => {
            collect_forall_conjuncts(left, out);
            collect_forall_conjuncts(right, out);
        }
        TypedExprKind::Binary {
            op: BinOp::Implies,
            left,
            right,
        } => {
            let mut inner = Vec::new();
            collect_forall_conjuncts(right, &mut inner);
            if inner.len() > 1 {
                for r in inner {
                    out.push(TypedExpr {
                        kind: TypedExprKind::Binary {
                            op: BinOp::Implies,
                            left: left.clone(),
                            right: Box::new(r),
                        },
                        ty: Ty::Bool,
                        span: expr.span,
                    });
                }
            } else {
                out.push(expr.clone());
            }
        }
        _ => out.push(expr.clone()),
    }
}

#[allow(clippy::too_many_lines)]
fn collect_trigger_candidates(
    expr: &TypedExpr,
    bound: &HashSet<LocalId>,
    out: &mut Vec<(TypedExpr, HashSet<LocalId>)>,
) {
    match &expr.kind {
        TypedExprKind::Index { receiver, indices } => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() {
                out.push((expr.clone(), vars));
            }
            collect_trigger_candidates(receiver, bound, out);
            for i in indices {
                collect_trigger_candidates(i, bound, out);
            }
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() {
                out.push((expr.clone(), vars));
            }
            if let Some(k) = prefix_k {
                collect_trigger_candidates(k, bound, out);
            }
            if let Some(r) = receiver {
                collect_trigger_candidates(r, bound, out);
            }
            for a in args {
                collect_trigger_candidates(a, bound, out);
            }
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() {
                out.push((expr.clone(), vars));
            }
            collect_trigger_candidates(k, bound, out);
            collect_trigger_candidates(left, bound, out);
            collect_trigger_candidates(right, bound, out);
        }
        TypedExprKind::DatatypeDestructor { receiver, .. }
        | TypedExprKind::DatatypeDiscriminator { receiver, .. }
        | TypedExprKind::MapMember { receiver, .. }
        | TypedExprKind::Cardinality(receiver)
        | TypedExprKind::Cast { expr: receiver, .. } => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() && !matches!(expr.kind, TypedExprKind::Cast { .. }) {
                out.push((expr.clone(), vars));
            }
            collect_trigger_candidates(receiver, bound, out);
        }
        TypedExprKind::DatatypeCtor { args, .. }
        | TypedExprKind::SeqDisplay(args)
        | TypedExprKind::SetDisplay { elems: args, .. }
        | TypedExprKind::MultiSetDisplay(args)
        | TypedExprKind::Tuple(args) => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() && matches!(expr.kind, TypedExprKind::DatatypeCtor { .. }) {
                out.push((expr.clone(), vars));
            }
            for a in args {
                collect_trigger_candidates(a, bound, out);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() {
                out.push((expr.clone(), vars));
            }
            collect_trigger_candidates(callee, bound, out);
            for a in args {
                collect_trigger_candidates(a, bound, out);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() {
                out.push((expr.clone(), vars));
            }
            collect_trigger_candidates(receiver, bound, out);
            collect_trigger_candidates(index, bound, out);
            collect_trigger_candidates(value, bound, out);
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                collect_trigger_candidates(k, bound, out);
                collect_trigger_candidates(v, bound, out);
            }
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for r in rhs {
                collect_trigger_candidates(r, bound, out);
            }
            let let_ids: HashSet<LocalId> = vars.iter().map(|v| v.id).collect();
            let mut body_out = Vec::new();
            collect_trigger_candidates(body, bound, &mut body_out);
            for (cand, cvars) in body_out {
                let mut used_let = HashSet::new();
                collect_free_locals(&cand, &let_ids, &mut used_let);
                if used_let.is_empty() {
                    out.push((cand, cvars));
                }
            }
        }
        TypedExprKind::SeqComprehension { len, init } => {
            collect_trigger_candidates(len, bound, out);
            collect_trigger_candidates(init, bound, out);
        }
        TypedExprKind::Binary {
            op: BinOp::In,
            left,
            right,
        } => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() {
                out.push((expr.clone(), vars));
            }
            collect_trigger_candidates(left, bound, out);
            collect_trigger_candidates(right, bound, out);
        }
        TypedExprKind::Binary { left, right, .. } => {
            collect_trigger_candidates(left, bound, out);
            collect_trigger_candidates(right, bound, out);
        }
        TypedExprKind::Unary { expr: inner, .. } | TypedExprKind::RealFloor(inner) => {
            collect_trigger_candidates(inner, bound, out);
        }
        TypedExprKind::Old {
            expr: inner,
            at_label,
        } => {
            let mut inner_cands = Vec::new();
            collect_trigger_candidates(inner, bound, &mut inner_cands);
            for (cand, vars) in inner_cands {
                if matches!(cand.kind, TypedExprKind::Old { .. }) {
                    out.push((cand, vars));
                } else {
                    let ty = cand.ty.clone();
                    let span = cand.span;
                    out.push((
                        TypedExpr {
                            kind: TypedExprKind::Old {
                                expr: Box::new(cand),
                                at_label: at_label.clone(),
                            },
                            ty,
                            span,
                        },
                        vars,
                    ));
                }
            }
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            let mut vars = HashSet::new();
            collect_free_locals(expr, bound, &mut vars);
            if !vars.is_empty() {
                out.push((expr.clone(), vars));
            }
            collect_trigger_candidates(receiver, bound, out);
            if let Some(s) = start {
                collect_trigger_candidates(s, bound, out);
            }
            if let Some(e) = end {
                collect_trigger_candidates(e, bound, out);
            }
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_trigger_candidates(cond, bound, out);
            collect_trigger_candidates(then_branch, bound, out);
            collect_trigger_candidates(else_branch, bound, out);
        }
        // Do not descend into inner quantifiers or lambdas when finding triggers for outer quantifier.
        _ => {}
    }
}

#[allow(clippy::too_many_lines)]
fn collect_free_locals(expr: &TypedExpr, target: &HashSet<LocalId>, out: &mut HashSet<LocalId>) {
    match &expr.kind {
        TypedExprKind::Local(id, _) => {
            if target.contains(id) {
                out.insert(*id);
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
        | TypedExprKind::Old { expr: e, .. } => collect_free_locals(e, target, out),
        TypedExprKind::Binary { left, right, .. } => {
            collect_free_locals(left, target, out);
            collect_free_locals(right, target, out);
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            collect_free_locals(k, target, out);
            collect_free_locals(left, target, out);
            collect_free_locals(right, target, out);
        }
        TypedExprKind::Index { receiver, indices } => {
            collect_free_locals(receiver, target, out);
            for i in indices {
                collect_free_locals(i, target, out);
            }
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            collect_free_locals(receiver, target, out);
            if let Some(s) = start {
                collect_free_locals(s, target, out);
            }
            if let Some(e) = end {
                collect_free_locals(e, target, out);
            }
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            if let Some(k) = prefix_k {
                collect_free_locals(k, target, out);
            }
            if let Some(r) = receiver {
                collect_free_locals(r, target, out);
            }
            for a in args {
                collect_free_locals(a, target, out);
            }
        }
        TypedExprKind::DatatypeCtor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::SeqDisplay(args)
        | TypedExprKind::SetDisplay { elems: args, .. }
        | TypedExprKind::MultiSetDisplay(args) => {
            for a in args {
                collect_free_locals(a, target, out);
            }
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            collect_free_locals(callee, target, out);
            for a in args {
                collect_free_locals(a, target, out);
            }
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            collect_free_locals(receiver, target, out);
            collect_free_locals(index, target, out);
            collect_free_locals(value, target, out);
        }
        TypedExprKind::MapDisplay { entries, .. } => {
            for (k, v) in entries {
                collect_free_locals(k, target, out);
                collect_free_locals(v, target, out);
            }
        }
        TypedExprKind::Let {
            vars, rhs, body, ..
        } => {
            for r in rhs {
                collect_free_locals(r, target, out);
            }
            let bound_ids: HashSet<LocalId> = vars.iter().map(|v| v.id).collect();
            let mut inner_target = target.clone();
            inner_target.retain(|id| !bound_ids.contains(id));
            collect_free_locals(body, &inner_target, out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_free_locals(cond, target, out);
            collect_free_locals(then_branch, target, out);
            collect_free_locals(else_branch, target, out);
        }
        _ => {}
    }
}

fn expr_strictly_contains(outer: &TypedExpr, inner: &TypedExpr) -> bool {
    match (&outer.kind, &inner.kind) {
        (
            TypedExprKind::Old {
                expr: oe,
                at_label: ol,
            },
            TypedExprKind::Old {
                expr: ie,
                at_label: il,
            },
        ) => ol == il && expr_strictly_contains(oe, ie),
        (TypedExprKind::Old { .. }, _) | (_, TypedExprKind::Old { .. }) => false,
        _ => {
            let inner_key = expr_key(inner);
            contains_expr_key(outer, &inner_key, true)
        }
    }
}

fn contains_expr_key(expr: &TypedExpr, needle_key: &str, is_root: bool) -> bool {
    if !is_root && expr_key(expr) == needle_key {
        return true;
    }
    match &expr.kind {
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
        | TypedExprKind::Fresh { expr: e, .. }
        | TypedExprKind::Allocated(e) => contains_expr_key(e, needle_key, false),
        TypedExprKind::Binary { left, right, .. } => {
            contains_expr_key(left, needle_key, false)
                || contains_expr_key(right, needle_key, false)
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            contains_expr_key(k, needle_key, false)
                || contains_expr_key(left, needle_key, false)
                || contains_expr_key(right, needle_key, false)
        }
        TypedExprKind::Index { receiver, indices } => {
            contains_expr_key(receiver, needle_key, false)
                || indices
                    .iter()
                    .any(|i| contains_expr_key(i, needle_key, false))
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            contains_expr_key(receiver, needle_key, false)
                || contains_expr_key(index, needle_key, false)
                || contains_expr_key(value, needle_key, false)
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            contains_expr_key(receiver, needle_key, false)
                || start
                    .as_ref()
                    .is_some_and(|s| contains_expr_key(s, needle_key, false))
                || end
                    .as_ref()
                    .is_some_and(|e| contains_expr_key(e, needle_key, false))
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            prefix_k
                .as_ref()
                .is_some_and(|k| contains_expr_key(k, needle_key, false))
                || receiver
                    .as_ref()
                    .is_some_and(|r| contains_expr_key(r, needle_key, false))
                || args.iter().any(|a| contains_expr_key(a, needle_key, false))
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            contains_expr_key(callee, needle_key, false)
                || args.iter().any(|a| contains_expr_key(a, needle_key, false))
        }
        TypedExprKind::DatatypeCtor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::SeqDisplay(args)
        | TypedExprKind::SetDisplay { elems: args, .. }
        | TypedExprKind::MultiSetDisplay(args) => {
            args.iter().any(|a| contains_expr_key(a, needle_key, false))
        }
        TypedExprKind::MapDisplay { entries, .. } => entries.iter().any(|(k, v)| {
            contains_expr_key(k, needle_key, false) || contains_expr_key(v, needle_key, false)
        }),
        TypedExprKind::DatatypeUpdate { .. }
        | TypedExprKind::Let { .. }
        | TypedExprKind::SeqComprehension { .. }
        | TypedExprKind::If { .. } => contains_expr_key_compound(&expr.kind, needle_key),
        _ => false,
    }
}

fn contains_expr_key_compound(kind: &TypedExprKind, needle_key: &str) -> bool {
    match kind {
        TypedExprKind::DatatypeUpdate {
            receiver, updates, ..
        } => {
            contains_expr_key(receiver, needle_key, false)
                || updates
                    .iter()
                    .any(|(_, v)| contains_expr_key(v, needle_key, false))
        }
        TypedExprKind::Let { rhs, body, .. } => {
            rhs.iter().any(|r| contains_expr_key(r, needle_key, false))
                || contains_expr_key(body, needle_key, false)
        }
        TypedExprKind::SeqComprehension { len, init } => {
            contains_expr_key(len, needle_key, false) || contains_expr_key(init, needle_key, false)
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            contains_expr_key(cond, needle_key, false)
                || contains_expr_key(then_branch, needle_key, false)
                || contains_expr_key(else_branch, needle_key, false)
        }
        _ => false,
    }
}

fn uses_arith_on_bound(expr: &TypedExpr, bound: &HashSet<LocalId>) -> bool {
    match &expr.kind {
        TypedExprKind::Binary {
            op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod,
            left,
            right,
        } => {
            let mut vars = HashSet::new();
            collect_free_locals(left, bound, &mut vars);
            collect_free_locals(right, bound, &mut vars);
            !vars.is_empty()
                || uses_arith_on_bound(left, bound)
                || uses_arith_on_bound(right, bound)
        }
        TypedExprKind::Unary {
            op: bayleaf_syntax::UnOp::Neg,
            expr: inner,
        } => {
            let mut vars = HashSet::new();
            collect_free_locals(inner, bound, &mut vars);
            !vars.is_empty() || uses_arith_on_bound(inner, bound)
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
        | TypedExprKind::Old { expr: e, .. } => uses_arith_on_bound(e, bound),
        TypedExprKind::Binary { left, right, .. } => {
            uses_arith_on_bound(left, bound) || uses_arith_on_bound(right, bound)
        }
        TypedExprKind::PrefixEq { k, left, right, .. } => {
            uses_arith_on_bound(k, bound)
                || uses_arith_on_bound(left, bound)
                || uses_arith_on_bound(right, bound)
        }
        TypedExprKind::Index { receiver, indices } => {
            uses_arith_on_bound(receiver, bound)
                || indices.iter().any(|i| uses_arith_on_bound(i, bound))
        }
        TypedExprKind::IndexUpdate {
            receiver,
            index,
            value,
        } => {
            uses_arith_on_bound(receiver, bound)
                || uses_arith_on_bound(index, bound)
                || uses_arith_on_bound(value, bound)
        }
        TypedExprKind::Slice {
            receiver,
            start,
            end,
        } => {
            uses_arith_on_bound(receiver, bound)
                || start
                    .as_ref()
                    .is_some_and(|s| uses_arith_on_bound(s, bound))
                || end.as_ref().is_some_and(|e| uses_arith_on_bound(e, bound))
        }
        TypedExprKind::FunctionCall {
            receiver,
            args,
            prefix_k,
            ..
        } => {
            prefix_k
                .as_ref()
                .is_some_and(|k| uses_arith_on_bound(k, bound))
                || receiver
                    .as_ref()
                    .is_some_and(|r| uses_arith_on_bound(r, bound))
                || args.iter().any(|a| uses_arith_on_bound(a, bound))
        }
        TypedExprKind::Apply { callee, args }
        | TypedExprKind::ArrowRequires { callee, args }
        | TypedExprKind::ArrowReads { callee, args } => {
            uses_arith_on_bound(callee, bound) || args.iter().any(|a| uses_arith_on_bound(a, bound))
        }
        TypedExprKind::DatatypeCtor { args, .. }
        | TypedExprKind::Tuple(args)
        | TypedExprKind::SeqDisplay(args)
        | TypedExprKind::SetDisplay { elems: args, .. }
        | TypedExprKind::MultiSetDisplay(args) => {
            args.iter().any(|a| uses_arith_on_bound(a, bound))
        }
        _ => false,
    }
}

fn expr_key(expr: &TypedExpr) -> String {
    format!("{:?}", expr.kind)
}

fn select_trigger_groups(
    bound: &HashSet<LocalId>,
    candidates: &[(TypedExpr, HashSet<LocalId>)],
) -> Vec<Vec<TypedExpr>> {
    if bound.is_empty() || candidates.is_empty() {
        return Vec::new();
    }
    // Filter out outer expressions that strictly contain simpler non-arithmetic sub-candidates
    // whose union covers the same bound variables (matching Dafny FilterMoreSpecificCandidates).
    let general_candidates: Vec<(TypedExpr, HashSet<LocalId>)> = candidates
        .iter()
        .filter(|(t, vars)| {
            let mut sub_cov = HashSet::new();
            for (sub, sv) in candidates {
                if expr_strictly_contains(t, sub) && !uses_arith_on_bound(sub, bound) {
                    sub_cov.extend(sv.iter().copied());
                }
            }
            !vars.iter().all(|v| sub_cov.contains(v))
        })
        .cloned()
        .collect();
    let cand_pool = if general_candidates.is_empty() {
        candidates
    } else {
        &general_candidates
    };
    let full: Vec<&(TypedExpr, HashSet<LocalId>)> = cand_pool
        .iter()
        .filter(|(_, vars)| bound.iter().all(|b| vars.contains(b)))
        .collect();
    let non_card: Vec<&(TypedExpr, HashSet<LocalId>)> = full
        .iter()
        .copied()
        .filter(|(t, _)| !matches!(t.kind, TypedExprKind::Cardinality(_)))
        .collect();
    let pool = if non_card.is_empty() { full } else { non_card };

    if !pool.is_empty() {
        let minimal: Vec<&TypedExpr> = pool
            .iter()
            .map(|(t, _)| t)
            .filter(|t| {
                !pool
                    .iter()
                    .any(|(other, _)| expr_strictly_contains(t, other))
            })
            .collect();
        let no_arith: Vec<&TypedExpr> = minimal
            .iter()
            .copied()
            .filter(|t| !uses_arith_on_bound(t, bound))
            .collect();
        let chosen = if no_arith.is_empty() {
            minimal
        } else {
            no_arith
        };

        let mut seen = HashSet::new();
        let mut groups = Vec::new();
        for term in chosen {
            if seen.insert(expr_key(term)) {
                groups.push(vec![term.clone()]);
                if groups.len() >= 4 {
                    break;
                }
            }
        }
        if !groups.is_empty() {
            return groups;
        }
    }

    // Greedy set cover for multi-variable triggers, filtering out non-minimal outer wrappers.
    let minimal_cands: Vec<&(TypedExpr, HashSet<LocalId>)> = cand_pool
        .iter()
        .filter(|(t, vars)| {
            !cand_pool
                .iter()
                .any(|(other, ov)| ov == vars && expr_strictly_contains(t, other))
        })
        .collect();
    let active = if minimal_cands.is_empty() {
        cand_pool.iter().collect::<Vec<_>>()
    } else {
        minimal_cands
    };
    let mut covered = HashSet::new();
    let mut selected = Vec::new();
    while covered.len() < bound.len() {
        let best = active
            .iter()
            .filter(|(_, vars)| vars.iter().any(|v| !covered.contains(v)))
            .max_by_key(|(_, vars)| vars.iter().filter(|v| !covered.contains(*v)).count());
        let Some((term, vars)) = best else {
            return Vec::new();
        };
        selected.push(term.clone());
        covered.extend(vars.iter().copied());
    }
    if selected.is_empty() {
        Vec::new()
    } else {
        vec![selected]
    }
}
